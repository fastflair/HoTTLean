import HoTTLean.Frontend.Commands
import HoTTLean.Cubical.UHomSeqId
import HoTTLean.Model.Unstructured.Interpretation

/-!
# End-to-End `SynthLean` Compilation into `Cubical.cubicalUHomSeq`

Compiles synthetic MLTT definitions written in the `SynthLean` DSL directly into the
cumulative 4-level cubical sets model `Cubical.cubicalUHomSeq : UHomSeq cSet.{4}`
(with universe fibrancy, Russell embeddings, `PiSeq`, `SigSeq`, Andrew Swan's strict
`IdSeq`, `FiniteSeq`, and `NatSeq`), exercising:
- Path symmetry (`id_symm`, `id_symm_u1`) and transitivity (`id_trans`) via strict
  Paulin–Mohring `J` on general (non-discrete) fibrant motives,
- `J`-computation on `refl` (`id_symm_refl`) and general fibrant `transport`,
- Dependent and large elimination on `Bool` (`bnot`, `bnot_bnot`, `true_ne_false` into `Empty`),
- Dependent `Nat` recursion (`nat_add`, `zero_add`),
- Cumulative universe polymorphism (`Type 0 : Type 1 : Type 2`, `poly_id_u2`),
- `Pi` and `Sigma` types with dependent projections (`prod_swap`).
-/

declare_theory cubical_mltt

noncomputable section

namespace CubicalInterpTest

/-! ## 1. Synthetic MLTT Definitions -/

-- Path symmetry via `Identity.rec` on a general fibrant type `A : Type 0`.
cubical_mltt def id_symm (A : Type) (x y : A) (p : @Identity A x y) : @Identity A y x :=
  @Identity.rec A x (fun z _ => @Identity A z x) (@Identity.refl A x) y p

-- Judgmental `J`-computation on `refl`: `id_symm A x x refl ≡ refl`.
cubical_mltt def id_symm_refl (A : Type) (x : A) :
    @Identity (@Identity A x x) (id_symm A x x (@Identity.refl A x)) (@Identity.refl A x) :=
  @Identity.refl (@Identity A x x) (@Identity.refl A x)

-- Path transitivity via `Identity.rec` on a general fibrant type `A : Type 0`.
cubical_mltt def id_trans (A : Type) (x y z : A)
    (p : @Identity A x y) (q : @Identity A y z) : @Identity A x z :=
  @Identity.rec A y (fun w _ => @Identity A x w) p z q

-- Large-universe path symmetry at `Type 1`.
cubical_mltt def id_symm_u1 (A : Type 1) (x y : A) (p : @Identity A x y) : @Identity A y x :=
  @Identity.rec A x (fun z _ => @Identity A z x) (@Identity.refl A x) y p

-- Transport along a path into a general type family `P : A → Type 0`.
cubical_mltt def transport (A : Type) (P : A → Type) (x y : A)
    (p : @Identity A x y) (u : P x) : P y :=
  @Identity.rec A x (fun z _ => P z) u y p

-- `Bool` negation, dependent `bnot_bnot`, and large-elimination proof of `true ≠ false`.
cubical_mltt def bnot (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) true false b

cubical_mltt def bnot_bnot (b : Bool) : @Identity Bool (bnot (bnot b)) b :=
  Bool.rec (motive := fun x => @Identity Bool (bnot (bnot x)) x)
    (@Identity.refl Bool false) (@Identity.refl Bool true) b

cubical_mltt def true_ne_false (h : @Identity Bool true false) : Empty :=
  @Identity.rec Bool true (fun b _ => Bool.rec (motive := fun _ => Type) Empty Unit b)
    Unit.unit false h

-- `Nat` addition via `Nat.rec` and proof of `0 + n = n`.
cubical_mltt def nat_add (m n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) m (fun _ acc => Nat.succ acc) n

cubical_mltt def zero_add (n : Nat) : @Identity Nat (nat_add 0 n) n :=
  Nat.rec (motive := fun k => @Identity Nat (nat_add 0 k) k)
    (@Identity.refl Nat 0)
    (fun k ih => @Identity.rec Nat (nat_add 0 k)
      (fun m _ => @Identity Nat (Nat.succ (nat_add 0 k)) (Nat.succ m))
      (@Identity.refl Nat (Nat.succ (nat_add 0 k))) k ih)
    n

-- Sigma swap exercising `SigSeq` + `PiSeq`.
cubical_mltt def prod_swap (A B : Type) (p : (_ : A) × B) : (_ : B) × A :=
  ⟨p.2, p.1⟩

-- Universe-lifting identity at `Type 2` (exercising cumulative `cubicalUHomSeq`).
cubical_mltt def poly_id_u2 (A : Type 2) (a : A) : A := a

/-! ## 2. End-to-End Semantic Compilation into `Cubical.cubicalUHomSeq` -/

section Semantics

open CategoryTheory MonoidalCategory Model.UnstructuredUniverse

/-- Empty-axiom interpretation into `Cubical.cubicalUHomSeq : UHomSeq cSet.{4}`. -/
noncomputable def cubicalInterp : Interpretation Lean.Name Cubical.cubicalUHomSeq :=
  Interpretation.empty Lean.Name Cubical.cubicalUHomSeq

theorem cubicalInterp_wf : cubicalInterp.Wf (SynthLean.Axioms.empty Lean.Name) where
  ax := nofun

local instance : Fact (cubicalInterp.Wf (SynthLean.Axioms.empty Lean.Name)) :=
  ⟨cubicalInterp_wf⟩

-- 1. Path symmetry & strict J-computation on refl (non-discrete fibrant motive!)
noncomputable def cubical_id_symm :=
  cubicalInterp.interpTm id_symm.wf_val

theorem cubical_id_symm_tp :
    cubical_id_symm ≫ Cubical.cubicalUHomSeq[1].tp = cubicalInterp.interpTy id_symm.wf_tp :=
  cubicalInterp.interpTm_tp id_symm.wf_val

noncomputable def cubical_id_symm_refl :=
  cubicalInterp.interpTm id_symm_refl.wf_val

theorem cubical_id_symm_refl_tp :
    cubical_id_symm_refl ≫ Cubical.cubicalUHomSeq[1].tp = cubicalInterp.interpTy id_symm_refl.wf_tp :=
  cubicalInterp.interpTm_tp id_symm_refl.wf_val

-- 2. Path transitivity & large-universe symmetry (Type 1)
noncomputable def cubical_id_trans :=
  cubicalInterp.interpTm id_trans.wf_val

theorem cubical_id_trans_tp :
    cubical_id_trans ≫ Cubical.cubicalUHomSeq[1].tp = cubicalInterp.interpTy id_trans.wf_tp :=
  cubicalInterp.interpTm_tp id_trans.wf_val

noncomputable def cubical_id_symm_u1 :=
  cubicalInterp.interpTm id_symm_u1.wf_val

theorem cubical_id_symm_u1_tp :
    cubical_id_symm_u1 ≫ Cubical.cubicalUHomSeq[2].tp = cubicalInterp.interpTy id_symm_u1.wf_tp :=
  cubicalInterp.interpTm_tp id_symm_u1.wf_val

-- 3. General fibrant transport
noncomputable def cubical_transport :=
  cubicalInterp.interpTm transport.wf_val

theorem cubical_transport_tp :
    cubical_transport ≫ Cubical.cubicalUHomSeq[1].tp = cubicalInterp.interpTy transport.wf_tp :=
  cubicalInterp.interpTm_tp transport.wf_val

-- 4. Dependent & large Bool elimination: `bnot_bnot` and `true ≠ false`
noncomputable def cubical_bnot_bnot :=
  cubicalInterp.interpTm bnot_bnot.wf_val

theorem cubical_bnot_bnot_tp :
    cubical_bnot_bnot ≫ Cubical.cubicalUHomSeq[0].tp = cubicalInterp.interpTy bnot_bnot.wf_tp :=
  cubicalInterp.interpTm_tp bnot_bnot.wf_val

noncomputable def cubical_true_ne_false :=
  cubicalInterp.interpTm true_ne_false.wf_val

theorem cubical_true_ne_false_tp :
    cubical_true_ne_false ≫ Cubical.cubicalUHomSeq[0].tp = cubicalInterp.interpTy true_ne_false.wf_tp :=
  cubicalInterp.interpTm_tp true_ne_false.wf_val

-- 5. Dependent Nat induction: `0 + n = n`
noncomputable def cubical_zero_add :=
  cubicalInterp.interpTm zero_add.wf_val

theorem cubical_zero_add_tp :
    cubical_zero_add ≫ Cubical.cubicalUHomSeq[0].tp = cubicalInterp.interpTy zero_add.wf_tp :=
  cubicalInterp.interpTm_tp zero_add.wf_val

-- 6. Sigma swap & Type 2 universe polymorphism
noncomputable def cubical_prod_swap :=
  cubicalInterp.interpTm prod_swap.wf_val

theorem cubical_prod_swap_tp :
    cubical_prod_swap ≫ Cubical.cubicalUHomSeq[1].tp = cubicalInterp.interpTy prod_swap.wf_tp :=
  cubicalInterp.interpTm_tp prod_swap.wf_val

noncomputable def cubical_poly_id_u2 :=
  cubicalInterp.interpTm poly_id_u2.wf_val

theorem cubical_poly_id_u2_tp :
    cubical_poly_id_u2 ≫ Cubical.cubicalUHomSeq[3].tp = cubicalInterp.interpTy poly_id_u2.wf_tp :=
  cubicalInterp.interpTm_tp poly_id_u2.wf_val

end Semantics

end CubicalInterpTest
