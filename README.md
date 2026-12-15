# **HoTTLean**: Semantics of HoTT in Lean

[Built with Lean 4.36.0](lean-toolchain)

**HoTTLean** is a Lean 4 formalization of the groupoid model of homotopy type theory,
as well as of category-theoretic models of Martin-Löf type theories in general,
together with a proof mode for developing mathematics synthetically in those type theories.

It currently contains the following components (all `sorry`-free in `HoTTLean/`):
- A deep embedding of MLTT syntax with Π, Σ, Id, native `Empty`/`Unit`/`Bool`/`Nat` types (with large elimination), and base constants (`HoTTLean.Syntax`).
- **SynthLean**, a proof assistant for these deeply embedded theories (`HoTTLean.Frontend`),
  supporting universe-polymorphic `def`s and `axiom`s via on-demand monomorphization
  and backed by a certifying typechecker (`HoTTLean.Typechecker`) with syntactic fast-paths.
- Unstructured and natural model semantics of MLTT (`HoTTLean.Model`), including `InternalTheory`
  and a proof that this semantics is sound for the syntax (`ofType_ofTerm_sound`).
- A `sorry`-free multi-model stack over the same deep-embedded syntax and certifying NbE pipeline:
  - the **Groupoid model** (`GroupoidModel.uHomSeq`),
  - the **Set-Univalent Groupoid model** (`GroupoidModel.SetModel.uHomSeq`) with Π, Σ, Id, native inductives, `S¹` ($\pi_1(S^1) \simeq \mathbb{Z}$), propositional truncation, set quotients, and `Poly.{0}`-backed W-types (`HoTTLean.Groupoids`), and
  - the **CCHM Cubical Sets model** (`Cubical.cubicalUHomSeq`, **M4.1–M4.7**) — a complete, machine-checked, `sorry`-free CCHM-style cubical model of dependent type theory inside Lean with Kan fibrations, Glue types, computational cubical univalence, Andrew Swan's strict identity types, universe fibrancy, ω-compact Kan-fibrant replacement for cubical higher inductive types (`S¹`, `ΣA`, `S²`), and end-to-end `SynthLean` compilation with **untruncated univalence (`ua₀`), function extensionality (`funext₀₀`), and higher inductive types** into `cSet` (`HoTTLean.Cubical`).
- Pieces of general mathematics and category theory
  such as the Grothendieck construction for groupoids
  (`HoTTLean.ForMathlib`, `HoTTLean.Grothendieck`, `HoTTLean.Pointed`).
  These are being upstreamed to Mathlib.

## Milestone Highlight: HoTTLean M4 — A Machine-Checked CCHM Cubical Model in Lean

**M4 (`M4.1`–`M4.7`)** delivers a complete, `sorry`-free CCHM-style cubical model of dependent type theory formalized inside Lean (`HoTTLean/Cubical/`), with a constructive cubical core (`Kan`, `Fibrations`, `PiSigma`, `Glue`, `Univalence` depending only on `[propext, Quot.sound]`) and an end-to-end semantic stack interpreting `SynthLean` terms—including **untruncated Voevodsky univalence (`ua₀`, with no `isSet` hypothesis), dependent function extensionality (`funext₀₀`), and cubical higher inductive types (`S¹`, `ΣA`, `S²`)**—directly into cubical sets (`cSet`):

- **Quotient-free De Morgan cube category** (`CubeCat`) and CCHM face lattice (`Cof`) as the base category.
- **Hofmann–Streicher and fibrant universes** organized into a **cumulative 4-level `Cubical.cubicalUHomSeq : UHomSeq cSet.{4}`**.
- **Kan composition and filling** closed under `Path`, `Σ`, and `Π`.
- **CCHM Glue types, the Extension Theorem, and computational cubical univalence** (`uaPath`, `uaCoe`).
- **Andrew Swan's strict identity types** (`fibSwanIdFam`, `IdSeq`) with judgmental `J`-computation on `refl` for all fibrant motives.
- **ω-Compact Kan-fibrant replacement & cubical HITs** (`FaceCompact`, `FibrantReplacement`, `CubicalCircle`, `CubicalSuspension`): universal fibrant replacement `fibReplFam`, level-0 circle `cubicalS1` with strict non-dependent/dependent β-rules, suspension `cubicalSusp`, and the 2-sphere `cubicalS2 := cubicalSusp cubicalS1.fam` with generating 2-cell `cubicalS2Surface`.
- **End-to-end `SynthLean` interpretation into `cSet`** with joint soundness of `{funext₀₀, ua₀}` (`cubicalHottInterp_wf_all`) and **11-axiom joint soundness** (`cubicalHitsInterp_wf_all`) of `{funext₀₀, ua₀, S1, S1.base, S1.loop, S1.rec₀, S1.rec₁, S2, S2.north, S2.south, S2.merid}`, sitting alongside `GroupoidModel.uHomSeq` and `GroupoidModel.SetModel.uHomSeq` over the same deep-embedded syntax and certifying NbE pipeline.

### Why It Matters

Because Lean's native kernel enforces UIP and proof irrelevance, a native cubical mode is impossible; while Mathlib has cubical sets for ordinary homotopy-theoretic work, there has been no Lean formalization of a cubical model of dependent type theory with Kan structure, Glue types, strict identity types, and an end-to-end interpretation of deep-embedded syntax.

This work sits cleanly alongside existing cubical systems:
- **Native cubical proof assistants** (Cubical Agda, cubicaltt, redtt, Arend, cooltt) implement cubical type theory in their core rather than formalizing a cubical model inside an existing proof assistant.
- **Internal-language cubical model formalizations in Agda** (such as Orton–Pitts style developments and `gen-cart`) study cubical semantics internally, rather than pairing a cubical model with a deep embedding, certifying NbE, and a unified multi-model stack.

Cubical Agda remains the practical standard for working directly in higher synthetic homotopy theory; HoTTLean M4 provides the complementary artifact—a verified semantic foundation for cubical type theory inside Lean, enabling verified compilation with untruncated univalence and multi-model metatheory within a single machine-checked codebase.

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
  - **Native Inductives (`M2.1`–`M2.2`)** (`HoTTLean/Groupoids/{FiniteTypes,NatType,SetModelFiniteTypes,SetModelNatType}.lean`, `HoTTLeanTest/{finite,nat}.lean`): Native `Empty`, `Unit`, `Bool`, and `Nat` with large elimination wired end-to-end across syntax, NbE, frontend, `GroupoidModel.uHomSeq`, and `SetModel.uHomSeq`.
  - **Circle 1-HIT & $\pi_1(S^1) \simeq \mathbb{Z}$ (`M1`)** (`HoTTLean/Groupoids/Circle*.lean`, `HoTTLeanTest/{circle,circle_semantics}.lean`): Level-1 delooping groupoid $B\mathbb{Z}$ semantics for `S1` + `funext₀₁`, synthetic encode–decode proof of $\pi_1(S^1) \simeq \mathbb{Z}$, and 12-axiom joint soundness (`circleSetModelInterp_wf_all`) with end-to-end `SetModel.uHomSeq` compilation.
  - **Propositional Truncation & Set Quotients (`M1.5`)** (`HoTTLean/Groupoids/SetModel{TruncQuot,TruncBridge,QuotBridge*}.lean`, `HoTTLeanTest/{trunc_quot,trunc_quot_semantics}.lean`): Fiberwise `Trunc` and `SetQuot` at level 0, 23-axiom joint soundness (`hott0FullSetModelInterp_wf_all`), and compiled universal-property & quotient-descent theorems.
  - **`Poly.{0}`-Backed W-Types (`M2.3`)** (`HoTTLean/Groupoids/SetModelWType*.lean`, `HoTTLeanTest/{wtype,wtype_semantics}.lean`): `Poly.{0}` Lambek fixed-point semantics (`polyWLambek`) for `W`, `W.sup`, `W.rec₀`, `W.rec₀_sup`, synthetic encodings (`WNat` with full dependent `WNat ≃ Nat`, `WList`, `WBinTree`), and **27-axiom joint soundness** (`hott0WSetModelInterp_wf_all`) as the current joint-soundness invariant in `GroupoidModel.SetModel.uHomSeq`.
- **CCHM Cubical Sets Model (`M4.1`–`M4.7`, all `sorry`-free):**
  - **Cube Category, Kan Fibrations & Cubical Univalence (`M4.1`–`M4.4`)** (`HoTTLean/Cubical/{CubeCat,Basic,PresheafModel,Kan,Fibrations,PiSigma,Equiv,Glue,Univalence,Unstructured,UnstructuredId}.lean`, `HoTTLeanTest/cubical{,_kan,_univalence,_unstructured}.lean`): Quotient-free De Morgan cube category `CubeCat`, cubical sets `cSet`, CCHM face lattice `Cof`, Hofmann–Streicher presheaf & fibrant universes (`pshU`, `fibU`), Kan composition/filling closed under `Path`/`Σ`/`Π`, CCHM `Glue` types + Extension Theorem + computational cubical univalence (`uaPath`, `uaCoe`), and `Model.Unstructured` wiring.
  - **Swan Strict `Id`, Universe Fibrancy & `cubicalUHomSeq` (`M4.5`)** (`HoTTLean/Cubical/{SwanId,CoeEquiv,UniverseFib,UHomSeqModel,UHomSeqId}.lean`, `HoTTLeanTest/cubical_interpretation.lean`): Andrew Swan's strict cubical identity types (`fibSwanIdFam`), universe fibrancy (`univFibFam`), cumulative 4-level `cubicalUHomSeq : UHomSeq cSet.{4}` with `PiSeq`, `SigSeq`, strict `IdSeq` (judgmental `J` on `refl` for all fibrant motives), `FiniteSeq`, `NatSeq`, and end-to-end `SynthLean` compilation into `cSet`.
  - **Untruncated Univalence & Function Extensionality Soundness (`M4.6`)** (`HoTTLean/Cubical/{CubicalFunext,CubicalFunextBridge,StrictUnivalence,CubicalUnivalence,CubicalUnivalenceWitness,CubicalUnivalenceBridge}.lean`, `HoTTLeanTest/cubical_univalence_semantics.lean`): Closed semantic witnesses `cubicalFunextWitness` and `cubicalUaWitness` (lifting CCHM `uaPath` into Swan's strict `Id` on `univFibFam.{0}` with no `isSet` hypothesis), joint soundness `cubicalHottInterp_wf_all` of `{funext₀₀, ua₀}` in `Cubical.cubicalUHomSeq`, and end-to-end compiled univalent proofs (`cubical_bnot_bnot_funext`, `cubical_bool_ua_path`, `cubical_transport_bool_ua`, `cubical_joint_funext_ua`) into `cSet`.
  - **Cubical Higher Inductive Types (`M4.7`)** (`HoTTLean/Cubical/{FaceCompact,FibrantReplacement,CubicalCircle,CubicalSuspension,CubicalCircleBridge,CubicalHITsBridge}.lean`, `HoTTLeanTest/cubical_hits{,_semantics}.lean`): Finite-face compactness and ω-colimit CCHM Kan-fibrant replacement (`fibReplFam`), Kan-fibrant level-0 circle `cubicalS1` (universe-polymorphic `cubicalS1Rec` + dependent `cubicalS1Ind` with strict β-rules), suspension `cubicalSusp`, 2-sphere `cubicalS2 := cubicalSusp cubicalS1.fam` with generating 2-cell `cubicalS2Surface`, **11-axiom joint soundness** (`cubicalHitsInterp_wf_all`) of `{funext₀₀, ua₀, S1, S1.base, S1.loop, S1.rec₀, S1.rec₁, S2, S2.north, S2.south, S2.merid}` in `Cubical.cubicalUHomSeq`, and end-to-end compiled morphisms (`cubical_doubleCover`, `cubical_doubleLoop`, `cubical_s2Surface`, `cubical_joint_hits`).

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
- `HoTTLeanTest/finite` and `HoTTLeanTest/nat` exercise native `Empty`, `Unit`, `Bool`, and `Nat` with large elimination across both models.
- `HoTTLeanTest/circle` and `HoTTLeanTest/circle_semantics` prove $\pi_1(S^1) \simeq \mathbb{Z}$ synthetically and compile it into `SetModel.uHomSeq` under 12-axiom joint soundness (`circleSetModelInterp_wf_all`).
- `HoTTLeanTest/trunc_quot` and `HoTTLeanTest/trunc_quot_semantics` add propositional truncation and set quotients under 23-axiom joint soundness (`hott0FullSetModelInterp_wf_all`).
- `HoTTLeanTest/wtype` and `HoTTLeanTest/wtype_semantics` add `Poly.{0}`-backed W-types (`WNat ≃ Nat`, `WList`, `WBinTree`) under 27-axiom joint soundness (`hott0WSetModelInterp_wf_all`).
- `HoTTLeanTest/cubical{,_kan,_univalence,_unstructured,_interpretation,_univalence_semantics,_hits,_hits_semantics}` test the CCHM cubical sets model (`M4.1`–`M4.7`), including Kan composition, computational `uaCoe` univalence, `fibU` unstructured wiring, end-to-end `SynthLean` compilation into `Cubical.cubicalUHomSeq`, joint soundness `cubicalHottInterp_wf_all` of `{funext₀₀, ua₀}`, and 11-axiom joint soundness `cubicalHitsInterp_wf_all` with compiled cubical HITs (`S¹`, `ΣA`, `S²`).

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
