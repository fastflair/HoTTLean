import HoTTLean.Frontend.Commands
import HoTTLean.Groupoids.FiniteTypes
import HoTTLean.Groupoids.NatType
import HoTTLean.Groupoids.SetModelFiniteTypes
import HoTTLean.Groupoids.SetModelNatType
import HoTTLean.Model.Unstructured.Interpretation

/-!
# Native Finite Types (`Empty`, `Unit`, `Bool`) End-to-End Tests

Exercises `Empty`, `Unit`, and `Bool` through `SynthLean` syntax, NbE typechecking,
Lean frontend translation, and semantic interpretation in both `GroupoidModel.uHomSeq`
and `GroupoidModel.SetModel.uHomSeq`.
-/

declare_theory fin

noncomputable section

namespace FinTest

/-! ## `Empty` -/

fin def empty_tp : Type := Empty

fin def absurd (A : Type) (e : Empty) : A :=
  Empty.rec (fun _ => A) e

fin def absurd_large (e : Empty) : Type :=
  Empty.rec (fun _ => Type) e

fin def absurd_dep (P : Empty → Type) (e : Empty) : P e :=
  Empty.rec P e

fin def absurd_casesOn (P : Empty → Type) (e : Empty) : P e :=
  Empty.casesOn P e

/-! ## `Unit` -/

fin def unit_tp : Type := Unit

fin def unit_val : Unit := Unit.unit

fin def unit_elim (A : Type) (a : A) (u : Unit) : A :=
  PUnit.casesOn (motive := fun _ => A) u a

fin def unit_rec_dep (P : Unit → Type) (r : P Unit.unit) (u : Unit) : P u :=
  PUnit.rec (motive := P) r u

-- Judgmental β-reduction for `Unit`.
fin def unit_beta (A : Type) (a : A) : @Identity A (unit_elim A a Unit.unit) a :=
  @Identity.refl A a

-- Propositional η-law for `Unit`.
fin def unit_eta (u : Unit) : @Identity Unit u Unit.unit :=
  PUnit.casesOn (motive := fun x => @Identity Unit x Unit.unit) u (@Identity.refl Unit Unit.unit)

/-! ## `Bool` -/

fin def bool_tp : Type := Bool

fin def bnot (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) true false b

fin def bnot_casesOn (b : Bool) : Bool :=
  Bool.casesOn (motive := fun _ => Bool) b true false

fin def bnot_casesOn_eq (b : Bool) : @Identity Bool (bnot_casesOn b) (bnot b) :=
  Bool.casesOn (motive := fun x => @Identity Bool (bnot_casesOn x) (bnot x)) b
    (@Identity.refl Bool true) (@Identity.refl Bool false)

-- Judgmental β-reductions for `Bool`.
fin def bnot_true : @Identity Bool (bnot true) false :=
  @Identity.refl Bool false

fin def bnot_false : @Identity Bool (bnot false) true :=
  @Identity.refl Bool true

-- Propositional involution `bnot (bnot b) = b`.
fin def bnot_bnot (b : Bool) : @Identity Bool (bnot (bnot b)) b :=
  Bool.rec (motive := fun x => @Identity Bool (bnot (bnot x)) x)
    (@Identity.refl Bool false) (@Identity.refl Bool true) b

-- Large elimination `Bool → Type` proving `true ≠ false`.
fin def true_ne_false (h : @Identity Bool true false) : Empty :=
  @Identity.rec Bool true (fun b _ => Bool.rec (motive := fun _ => Type) Empty Unit b)
    Unit.unit false h

-- Coproduct `Coprod A B` via `Σ` and large `Bool.rec`.
fin def Coprod (A B : Type) : Type :=
  (b : Bool) × Bool.rec (motive := fun _ => Type) B A b

fin def inl (A B : Type) (a : A) : Coprod A B :=
  ⟨true, a⟩

fin def inr (A B : Type) (b : B) : Coprod A B :=
  ⟨false, b⟩

/-! ## Semantic Interpretation Witnesses (`GroupoidModel` and `SetModel`) -/

section Semantics

open CategoryTheory MonoidalCategory Model.UnstructuredUniverse

noncomputable def grpdInterp : Interpretation Lean.Name GroupoidModel.uHomSeq :=
  Interpretation.empty Lean.Name GroupoidModel.uHomSeq

theorem grpdInterp_wf : grpdInterp.Wf (SynthLean.Axioms.empty Lean.Name) where
  ax := nofun

local instance : Fact (grpdInterp.Wf (SynthLean.Axioms.empty Lean.Name)) :=
  ⟨grpdInterp_wf⟩

noncomputable def grpd_true_ne_false :=
  grpdInterp.interpTm true_ne_false.wf_val

theorem grpd_true_ne_false_tp :
    grpd_true_ne_false ≫ GroupoidModel.uHomSeq[0].tp = grpdInterp.interpTy true_ne_false.wf_tp :=
  grpdInterp.interpTm_tp true_ne_false.wf_val

noncomputable def grpd_bnot_bnot :=
  grpdInterp.interpTm bnot_bnot.wf_val

noncomputable def grpd_unit_eta :=
  grpdInterp.interpTm unit_eta.wf_val

noncomputable def setInterp : Interpretation Lean.Name GroupoidModel.SetModel.uHomSeq :=
  Interpretation.empty Lean.Name GroupoidModel.SetModel.uHomSeq

theorem setInterp_wf : setInterp.Wf (SynthLean.Axioms.empty Lean.Name) where
  ax := nofun

local instance : Fact (setInterp.Wf (SynthLean.Axioms.empty Lean.Name)) :=
  ⟨setInterp_wf⟩

noncomputable def set_true_ne_false :=
  setInterp.interpTm true_ne_false.wf_val

theorem set_true_ne_false_tp :
    set_true_ne_false ≫ GroupoidModel.SetModel.uHomSeq[0].tp =
      setInterp.interpTy true_ne_false.wf_tp :=
  setInterp.interpTm_tp true_ne_false.wf_val

noncomputable def set_bnot_bnot :=
  setInterp.interpTm bnot_bnot.wf_val

noncomputable def set_unit_eta :=
  setInterp.interpTm unit_eta.wf_val

end Semantics

end FinTest
