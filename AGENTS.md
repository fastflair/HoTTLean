# HoTTLean

Lean `4.36.0` + Mathlib `v4.36.0` fork of `sinhp/HoTTLean`: deep embedding of MLTT (`HoTTLean.Syntax`), the certifying **SynthLean** proof assistant (`HoTTLean.Frontend`, `HoTTLean.Typechecker`), unstructured and natural model semantics (`HoTTLean.Model`), `sorry`-free Groupoid (`GroupoidModel.uHomSeq`) and Set-Univalent Groupoid (`GroupoidModel.SetModel.uHomSeq`) models (`HoTTLean.Groupoids`), and the CCHM Cubical Sets model (`Cubical.cubicalUHomSeq`, `HoTTLean.Cubical`).

## Invariants

- **Zero `sorry` / custom `axiom` in `HoTTLean/`:** Never introduce `sorry`, `admit`, or custom `axiom` in `HoTTLean/` or semantic test suites (`HoTTLeanTest/{unitt,hott0,magma,poly,finite,nat,circle*,trunc_quot*,wtype*,cubical*}.lean`). Only the pre-existing `SynthLean.EqTp.inv_*` axioms in `HoTTLean/Syntax/Injectivity.lean` are permitted.
- **Joint-soundness regression invariants:** Preserve `circleSetModelInterp_wf_all` (12 axioms), `hott0FullSetModelInterp_wf_all` (23 axioms), and `hott0WSetModelInterp_wf_all` (27 axioms) in `GroupoidModel.SetModel.uHomSeq`, and `cubicalHottInterp_wf_all` (`{funext₀₀, ua₀}`) and `cubicalHitsInterp_wf_all` (11 axioms: `{funext₀₀, ua₀, S1, S1.base, S1.loop, S1.rec₀, S1.rec₁, S2, S2.north, S2.south, S2.merid}`) in `Cubical.cubicalUHomSeq`.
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
- `HoTTLean/Groupoids/` — Groupoid model (`UnstructuredModel`, `Pi`, `Sigma`, `Id`, `FiniteTypes`, `NatType`, `Truncated`, `Funext`, `FunextEquiv*`, `SetUnivalenceRefutation`) and Set-Univalent Groupoid model (`SetModel`, `SetModelFiniteTypes`, `SetModelNatType`, `SetModelWitnesses`, `SetModelUnivalence*`, `Circle*` for M1 `S¹`, `SetModelTrunc*`/`SetModelQuot*` for M1.5 `Trunc`+`SetQuot`, and `SetModelWType*` for M2.3 `Poly.{0}`-backed W-types).
- `HoTTLean/Cubical/` — CCHM Cubical Sets model (`M4.1`–`M4.7`): `CubeCat`, `Basic`, `PresheafModel`, `Kan`, `Fibrations`, `PiSigma`, `Equiv`, `Glue`, `Univalence`, `Unstructured`, `UnstructuredId`, `SwanId` (Andrew Swan's strict identity types), `CoeEquiv`, `UniverseFib` (universe fibrancy & cumulative `cubicalUHomSeq : UHomSeq cSet.{4}`), `UHomSeqModel` (`PiSeq`, `SigSeq`, `FiniteSeq`, `NatSeq`), `UHomSeqId` (strict `IdSeq`), `CubicalFunext{,Bridge}`, `StrictUnivalence`, `CubicalUnivalence{,Witness,Bridge}` (closed `funext₀₀` & untruncated `ua₀` witnesses + `ofType` bridges), `FaceCompact` (finite-face compactness & sequential ω-colimits), `FibrantReplacement` (universal CCHM Kan-fibrant replacement `fibReplFam`), `CubicalCircle` (`cubicalS1`, `cubicalS1Rec`, `cubicalS1Ind`), `CubicalSuspension` (`cubicalSusp`, 2-sphere `cubicalS2` + `cubicalS2Surface`), `CubicalCircleBridge`, and `CubicalHITsBridge` (`cubicalUHomSeq` witnesses & `ofType` bridges for `S¹` and `S²`).
- `HoTTLeanTest/` — `basic.lean`, `import.lean`, `poly.lean`, `unitt.lean`, `hott0.lean`, `magma.lean`, `finite.lean`, `nat.lean`, `circle{,_semantics}.lean` (M1 $\pi_1(S^1) \simeq \mathbb{Z}$, 12-axiom soundness), `trunc_quot{,_semantics}.lean` (M1.5 `Trunc`+`SetQuot`, 23-axiom soundness), `wtype{,_semantics}.lean` (M2.3 W-types + `WNat ≃ Nat`, 27-axiom soundness `hott0WSetModelInterp_wf_all`), and `cubical{,_kan,_univalence,_unstructured,_interpretation,_univalence_semantics,_hits,_hits_semantics}.lean` (M4.1–M4.7 Cubical model + end-to-end `SynthLean` compilation into `cubicalUHomSeq` with `cubicalHottInterp_wf_all` and 11-axiom `cubicalHitsInterp_wf_all`).
- `README.md` — upstream-fork overview and usage guide (kept separate from `AGENTS.md` because this is an upstream fork).
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` — Lean `4.36.0` / Mathlib `v4.36.0` / `witt3rd/Poly` manifest.

## House Rules

Git and repo-steward conventions live in `fleet-git` and `fleet-caretaker`.
