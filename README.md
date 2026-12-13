# **HoTTLean**: Semantics of HoTT in Lean

[Built with Lean 4.36.0](lean-toolchain)

**HoTTLean** is a Lean 4 formalization of the groupoid model of homotopy type theory,
as well as of category-theoretic models of Martin-Löf type theories in general,
together with a proof mode for developing mathematics synthetically in those type theories.

It currently contains the following components (all `sorry`-free in `HoTTLean/`):
- A deep embedding of MLTT syntax with Π, Σ, Id types, and base constants (`HoTTLean.Syntax`).
- **SynthLean**, a proof assistant for these deeply embedded theories (`HoTTLean.Frontend`),
  supporting universe-polymorphic `def`s and `axiom`s via on-demand monomorphization
  and backed by a certifying typechecker (`HoTTLean.Typechecker`) with syntactic fast-paths.
- Unstructured and natural model semantics of MLTT (`HoTTLean.Model`), including `InternalTheory`
  and a proof that this semantics is sound for the syntax (`ofType_ofTerm_sound`).
- A `sorry`-free construction of the groupoid model (`GroupoidModel.uHomSeq`) and the
  set-univalent groupoid model (`GroupoidModel.SetModel.uHomSeq`) with Π, Σ, Id types,
  categorical cubical function extensionality, 1-truncation, and set univalence (`HoTTLean.Groupoids`).
- Pieces of general mathematics and category theory
  such as the Grothendieck construction for groupoids
  (`HoTTLean.ForMathlib`, `HoTTLean.Grothendieck`, `HoTTLean.Pointed`).
  These are being upstreamed to Mathlib.

### Fork Updates (`witt3rd/HoTTLean`)

This fork (tracking [sinhp/HoTTLean](https://github.com/sinhp/HoTTLean)) includes the following verified enhancements:
- **Lean `4.36.0` & `module` system:** Upgraded to Lean `4.36.0` / Mathlib `v4.36.0`, migrated all `HoTTLean/`, `ForPoly`, and `Model/Natural/*` modules to the Lean `4.36.0` `module` system, and closed all `sorry`s in `HoTTLean/ForPoly.lean` (`verticalNatTrans`).
- **Syntax, Frontend & Typechecker:**
  - Dropped redundant universe level annotations from `Expr`, `Val`, `Neut`, and `equate` (`sinhp/HoTTLean#123`).
  - Added syntactic fast-paths in the certifying typechecker for `Nat`, WHNF, `bvar` lookup, and axiom prefixes (`sinhp/HoTTLean#142`).
  - Added universe-polymorphic `def`s and `axiom`s via on-demand monomorphization (`sinhp/HoTTLean#143`).
  - Ported `UHomSeq.univMax_le` and `InternalTheory` (`sinhp/HoTTLean#168`).
- **End-to-End Groupoid & Set-Univalent Model Semantics (all `sorry`-free):**
  - **UniTT** (`HoTTLeanTest/unitt.lean`, `HoTTLean/Groupoids/Funext.lean`): Complete Groupoid model interpretation of all UniTT axioms (`Unit`, `u`, `uniq_u`, `funext`, `uniq_fn`) with semantic readout witnesses.
  - **HoTT0 in `GroupoidModel.uHomSeq`** (`HoTTLean/Groupoids/{Truncated,FunextEquiv*,SetUnivalenceRefutation}.lean`, `HoTTLeanTest/hott0.lean`): Joint soundness of `{HoTT0.isGrpd₀_all, HoTT0.funext₀₀}` (`hott₀Interp_wf_both`), plus a formal **refutation** of `HoTT0.setUv₀₀` in `GroupoidModel.uHomSeq` (`not_exists_setUv₀₀_witness`, via `Discrete Unit` vs. `Codiscrete Bool`).
  - **HoTT0 in `GroupoidModel.SetModel.uHomSeq`** (`HoTTLean/Groupoids/{SetModel,SetModelWitnesses,SetModelUnivalence,SetModelUnivalenceBridge}.lean`, `HoTTLeanTest/hott0.lean`): Set-univalent groupoid model whose level-0 universe classifies `Core (AsSmall (Type 0))` inside `Grpd.{4, 4}`, proving **joint soundness of all three `HoTT0` axioms** `{HoTT0.isGrpd₀_all, HoTT0.funext₀₀, HoTT0.setUv₀₀}` (`setModelHott₀Interp_wf_all`) with kernel-checked `equateTp`/`equateTm` bridges and semantic readout witnesses.
  - **Magma SIP** (`HoTTLeanTest/magma.lean`): Structure Identity Principle for set-magmas in `hott0` (`sinhp/HoTTLean#172`).

Documentation of the Lean code can be found
[here](https://sinhp.github.io/HoTTLean/docs/).
(We also have [a blueprint](https://sinhp.github.io/HoTTLean/),
but it is very outdated.)
Relevant papers to this project are listed below
- [A Certifying Proof Assistant for Synthetic
Mathematics in Lean](https://voidma.in/assets/papers/2026nawrocki_certifying_proof_assistant_synthetic_mathematics_lean.pdf)
- [Path Types in Algebraic Type Theory](https://arxiv.org/abs/2601.06567v1)
- [Polynomial Functors in π-clans for the Semantics of Type Theory](https://arxiv.org/pdf/2602.05689)

### Dependencies

We rely on [Mathlib](https://github.com/leanprover-community/mathlib4) (`v4.36.0`)
and [Poly](https://github.com/witt3rd/Poly/) (fork of [sinhp/Poly](https://github.com/sinhp/Poly/)),
a formalization of polynomial functors.

### How can I try out HoTTLean?

First make sure that [Lean is installed](https://lean-lang.org/install/).
Clone this repository,
then in a terminal execute

```shell
# Fetch pre-built Mathlib cache
lake exe cache get
# Build the project
lake build
# Run tests (optional)
lake test
```

Examples demonstrating the usage of SynthLean (for internal reasoning)
and of our model definitions (for external reasoning)
can be found under `HoTTLeanTest/` (all verified by `lake test`):
- `HoTTLeanTest/basic` and `HoTTLeanTest/import` exercise core MLTT syntax and module imports.
- `HoTTLeanTest/poly` demonstrates universe-polymorphic `def`s and `axiom`s via monomorphization.
- `HoTTLeanTest/unitt` specifies UniTT (unit type + function extensionality) and proves its full soundness in `GroupoidModel.uHomSeq`.
- `HoTTLeanTest/hott0` defines HoTT0 (`isGrpd₀_all`, `funext₀₀`, `setUv₀₀`), proves `{isGrpd₀_all, funext₀₀}` soundness and `setUv₀₀` refutation in `GroupoidModel.uHomSeq`, and proves full joint soundness of `{isGrpd₀_all, funext₀₀, setUv₀₀}` in `GroupoidModel.SetModel.uHomSeq`.
- `HoTTLeanTest/magma` proves the Structure Identity Principle (SIP) for set-magmas in `hott0`.

### Can I contribute to HoTTLean?

Contributions are very welcome!
We use GitHub issues to organize the project and track formalization progress.
New contributors should pay attention to issues marked with `O-help` (help wanted)
and `D-low` (low difficulty).
You can also reach out to us on the [Lean Zulip](https://leanprover.zulipchat.com/).

### How does this differ from [GroundZero](https://github.com/rzrn/ground_zero/)?

GroundZero is a purely synthetic development of HoTT,
whereas HoTTLean focuses on showing that synthetic results in HoTT
can be interpreted as theorems about classical models that use definitions from Mathlib.
A target for HoTTLean is to eventually allow interpreting theorems of GroundZero
(as well as other HoTT libraries)
in such a way.
This is not quite feasible _yet_
because HoTTLean does not currently support (higher) inductive types,
and our model construction is not yet complete.
