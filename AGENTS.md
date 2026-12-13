# HoTTLean

Lean `4.36.0` + Mathlib `v4.36.0` fork of `sinhp/HoTTLean`: deep embedding of MLTT (`HoTTLean.Syntax`), the certifying **SynthLean** proof assistant (`HoTTLean.Frontend`, `HoTTLean.Typechecker`), unstructured and natural model semantics (`HoTTLean.Model`), and `sorry`-free Groupoid (`GroupoidModel.uHomSeq`) and Set-Univalent Groupoid (`GroupoidModel.SetModel.uHomSeq`) models (`HoTTLean.Groupoids`).

## Invariants

- **Zero `sorry` / custom `axiom` in `HoTTLean/`:** Never introduce `sorry`, `admit`, or custom `axiom` in `HoTTLean/` or semantic test suites (`HoTTLeanTest/{unitt,hott0,magma,poly}.lean`). Only the pre-existing `SynthLean.EqTp.inv_*` axioms in `HoTTLean/Syntax/Injectivity.lean` are permitted.
- **Lean `4.36.0` `module` hygiene:** Put `module` on line 1 and wrap exported APIs in `@[expose] public section ... end` across `HoTTLean/`, `ForPoly`, and `Model/Natural/*`.
- **`Ctx` / `SetModel` proof hygiene:** Avoid `rw` on goals containing `Δ : Ctx` or `Γ.1` under `implicit` transparency (it fails due to `Ctx` vs. `Bundled Groupoid`); use pure term proofs (`Eq.trans`, `congrArg`, `subst`) and annotate `toCoreAsSmallEquiv` universes explicitly.
- **No builds on `roger`:** `roger` has `/etc/vbm/no-build-host`. Run all `lake` commands on `mcfeely`.
- **Fork-only by default:** Default branch is `master` (`origin` = `witt3rd/HoTTLean`, `upstream` = `sinhp/HoTTLean`, `Poly` pinned to `witt3rd/Poly`). Do not open upstream PRs unless explicitly asked.

## Build & Verify (`mcfeely`)

```bash
# Sync local edits to mcfeely
rsync -az --delete --exclude .lake --exclude .git \
  ~/src/witt3rd/HoTTLean/ mcfeely:~/src/witt3rd/HoTTLean/

# Build all libraries and run test suite (run `lake exe cache get` once on a fresh clone)
ssh mcfeely 'cd ~/src/witt3rd/HoTTLean && mise exec github:leanprover/lean4@4.36.0 -- bash -c "lake build HoTTLean NaturalModel HoTTLeanTest && lake test"'
```

Confirm axioms on new theorems via `lake env lean --stdin` with `#print axioms <decl>`.

## Map

- `HoTTLean/Syntax/` — deep MLTT syntax, substitution, inversion, and injectivity axioms.
- `HoTTLean/Typechecker/` — certifying NbE typechecker with syntactic fast-paths (`#142`).
- `HoTTLean/Frontend/` — SynthLean elaborator and commands, including universe-polymorphic monomorphization (`#143`).
- `HoTTLean/Model/` — `Unstructured/` (`UnstructuredUniverse`, `UHom`, `Interpretation`, `InternalTheory`) and `Natural/` (`NaturalModel`, `Pi`, `Sigma`, `Id`).
- `HoTTLean/Groupoids/` — Groupoid model (`UnstructuredModel`, `Pi`, `Sigma`, `Id`, `Truncated`, `Funext`, `FunextEquiv*`, `SetUnivalenceRefutation`) and Set-Univalent Groupoid model (`SetModel`, `SetModelWitnesses`, `SetModelUnivalence`, `SetModelUnivalenceBridge`).
- `HoTTLeanTest/` — `basic.lean`, `import.lean`, `poly.lean` (universe polymorphism), `unitt.lean` (full UniTT Groupoid semantics), `hott0.lean` (`{isGrpd₀_all, funext₀₀}` soundness + `setUv₀₀` refutation in `uHomSeq`; full `{isGrpd₀_all, funext₀₀, setUv₀₀}` joint soundness in `SetModel.uHomSeq`), `magma.lean` (Magma SIP).
- `README.md` — upstream-fork overview and usage guide (kept separate from `AGENTS.md` because this is an upstream fork).
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` — Lean `4.36.0` / Mathlib `v4.36.0` / `witt3rd/Poly` manifest.

## House Rules

Git and repo-steward conventions live in `fleet-git` and `fleet-caretaker`.
