#!/usr/bin/env bash
# HoTTLean smoke test for an edge node: WSL2 Ubuntu (aarch64) on Windows 11 ARM.
#
# Answers four questions before any proof service is built on the node:
#   1. Does HoTTLean build and pass its tests on this machine (aarch64 Linux Lean)?
#   2. Does the axiom audit hold (no sorryAx, only the allowed axioms)?
#   3. How long does one proof file take, and how much memory (the unit of a paid proof job)?
#   4. Does the checker reject a false proof, and is a `sorry` visible to the audit?
#
# Usage (inside WSL, on the ext4 home, not /mnt/c):
#   bash node-smoke.sh            # everything; several hours on a fresh machine
#   COMMIT=<sha> bash node-smoke.sh
# Results: ~/hottlean-smoke-results/{summary.txt,steps.tsv,*.log}
set -uo pipefail

COMMIT=${COMMIT:-a454ff8}
REPO=${REPO:-https://github.com/fastflair/HoTTLean.git}
DIR=${DIR:-$HOME/hottlean-smoke}
OUT=${OUT:-$HOME/hottlean-smoke-results}
ALLOWED='propext|Classical.choice|Quot.sound|SynthLean.EqTp.inv_pi|SynthLean.EqTp.inv_sigma|SynthLean.EqTp.inv_Id'
mkdir -p "$OUT"; : > "$OUT/steps.tsv"

log() { echo "[$(date -Is)] $*" | tee -a "$OUT/run.log"; }
# step <name> <command…>: runs at low priority, records exit code, seconds and peak memory.
step() {
  local name=$1; shift
  log "start $name: $*"
  /usr/bin/time -f "%e %M" -o "$OUT/$name.time" nice -n 19 "$@" > "$OUT/$name.log" 2>&1
  local rc=$?
  local secs kb; read -r secs kb < <(tail -1 "$OUT/$name.time")
  log "end   $name: rc=$rc ${secs}s peak=$((kb / 1024))MB"
  printf '%s\t%s\t%s\t%s\n' "$name" "$rc" "$secs" "$((kb / 1024))" >> "$OUT/steps.tsv"
  return $rc
}

# ── 0. Machine facts ────────────────────────────────────────────────
{
  echo "date: $(date -Is)"; echo "arch: $(uname -m)"; echo "kernel: $(uname -r)"
  echo "cpus: $(nproc)"; free -g | sed -n 2p | awk '{print "memGB: " $2}'
  df -h "$HOME" | tail -1 | awk '{print "diskFree: " $4}'
  . /etc/os-release && echo "os: $PRETTY_NAME"
} | tee "$OUT/machine.txt"
[ "$(uname -m)" = aarch64 ] || log "WARNING: not aarch64; this is not the native ARM path"
case "$PWD" in /mnt/*) log "WARNING: run from the Linux home, not /mnt (10x slower I/O)";; esac
command -v /usr/bin/time >/dev/null || { log "installing time"; sudo apt-get install -y time; }
for t in git curl zstd; do command -v $t >/dev/null || sudo apt-get install -y $t; done

# ── 1. Lean toolchain manager (elan publishes aarch64-unknown-linux-gnu) ─
if ! command -v elan >/dev/null; then
  log "installing elan"
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
fi
# shellcheck disable=SC1091
. "$HOME/.elan/env"

# ── 2. Source at the pinned commit ───────────────────────────────────
[ -d "$DIR/.git" ] || git clone "$REPO" "$DIR"
cd "$DIR" && git fetch -q origin && git checkout -q "$COMMIT" || { log "cannot check out $COMMIT"; exit 1; }
echo "commit: $(git rev-parse HEAD)" | tee -a "$OUT/machine.txt"
echo "toolchain: $(cat lean-toolchain)" | tee -a "$OUT/machine.txt"
lean --version 2>/dev/null | tee -a "$OUT/machine.txt"   # elan fetches the pinned toolchain on first use

# ── 3. Mathlib cache, then build and test ───────────────────────────
step cache lake exe cache get || log "cache get failed: the build will compile Mathlib from source (much longer)"
step build-core lake build HoTTLean || { log "core build failed; see $OUT/build-core.log"; }
step build-tests lake build NaturalModel HoTTLeanTest
step lake-test lake test
SORRY=$(grep -h "declaration uses 'sorry'" "$OUT"/build-*.log "$OUT"/lake-test.log 2>/dev/null | wc -l)
log "sorry warnings in build logs: $SORRY"

# ── 4. Axiom audit of the soundness theorems ───────────────────────
cat > "$OUT/audit.lean" <<'EOF'
import HoTTLeanTest
#print axioms CubicalUnivalenceSemantics.cubicalHottInterp_wf_all
#print axioms CubicalHITsSemantics.cubicalHitsInterp_wf_all
#print axioms HoTT0.TruncQuotSemantics.hott0FullSetModelInterp_wf_all
#print axioms HoTT0.setModelHott₀Interp_wf_all
EOF
step audit lake env lean "$OUT/audit.lean"
AUDITED=$(grep -c "depends on axioms" "$OUT/audit.log")
BAD_AX=$(grep -o "depends on axioms: \[.*\]" "$OUT/audit.log" | sed 's/.*\[\(.*\)\]/\1/' | tr ',' '\n' | sed 's/^ *//;s/ *$//' | grep -Ev "^($ALLOWED)$" | sort -u | tr '\n' ' ')
log "audit: $AUDITED/4 theorems printed; axioms outside the allowed set: ${BAD_AX:-none}"

# ── 5. One proof file = one paid proof job: time and memory ────────
step file-magma lake env lean HoTTLeanTest/magma.lean
step file-cubical-ua lake env lean HoTTLeanTest/cubical_univalence_semantics.lean

# ── 6. Negative controls: the checker must not wave anything through ─
printf 'import HoTTLeanTest.hott0\nexample : (1 : Nat) = 2 := rfl\n' > "$OUT/neg-false.lean"
step neg-false lake env lean "$OUT/neg-false.lean"; NEG_FALSE=$?
printf 'import HoTTLeanTest.hott0\ntheorem smoke_sorry : (1 : Nat) = 2 := sorry\n#print axioms smoke_sorry\n' > "$OUT/neg-sorry.lean"
step neg-sorry lake env lean "$OUT/neg-sorry.lean"; NEG_SORRY_RC=$?
grep -q sorryAx "$OUT/neg-sorry.log"; NEG_SORRY_SEEN=$?

# ── 7. Summary ──────────────────────────────────────────────────────
rc_of() { awk -v n="$1" '$1==n{print $2}' "$OUT/steps.tsv"; }
verdict() { [ "$1" = "$2" ] && echo PASS || echo FAIL; }
{
  cat "$OUT/machine.txt"; echo
  echo "== steps (name rc seconds peakMB)"; column -t "$OUT/steps.tsv"; echo
  echo "build-core         $(verdict "$(rc_of build-core)" 0)"
  echo "build-tests        $(verdict "$(rc_of build-tests)" 0)"
  echo "lake-test          $(verdict "$(rc_of lake-test)" 0)"
  echo "no sorry warnings  $(verdict "$SORRY" 0)"
  echo "audit printed 4/4  $(verdict "$AUDITED" 4)"
  echo "allowed axioms     $(verdict "${BAD_AX:-}" "")  ${BAD_AX:-}"
  echo "rejects false      $( [ "$NEG_FALSE" -ne 0 ] && echo PASS || echo FAIL)"
  echo "sorry exits 0      $( [ "$NEG_SORRY_RC" -eq 0 ] && echo 'EXPECTED (exit code alone is not enough)' || echo "rc=$NEG_SORRY_RC")"
  echo "sorry seen by audit $(verdict "$NEG_SORRY_SEEN" 0)"
  echo "disk used: $(du -sh "$DIR" | cut -f1) (+ $(du -sh "$HOME/.elan" | cut -f1) toolchain)"
} | tee "$OUT/summary.txt"
