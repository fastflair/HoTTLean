import HoTTLean.Frontend.Commands
import HoTTLean.Groupoids.FiniteTypes
import HoTTLean.Groupoids.NatType
import HoTTLean.Groupoids.SetModelFiniteTypes
import HoTTLean.Groupoids.SetModelNatType
import HoTTLean.Model.Unstructured.Interpretation

/-!
# Native Natural Numbers (`Nat`, `zero`, `succ`, `natRec`) End-to-End Tests

Exercises `Nat`, literals, `Nat.succ`, `Nat.rec`, and `Nat.casesOn` through `SynthLean`
syntax, NbE typechecking, Lean frontend translation, and semantic interpretation in both
`GroupoidModel.uHomSeq` and `GroupoidModel.SetModel.uHomSeq`.
-/

declare_theory nat_thy

noncomputable section

namespace NatTest

/-! ## Basic constructors and numerals -/

nat_thy def nat_tp : Type := Nat

nat_thy def zero_val : Nat := Nat.zero

nat_thy def lit_two : Nat := 2

nat_thy def succ_fn (n : Nat) : Nat := Nat.succ n

/-! ## `Nat.casesOn` and non-lambda motives/steps -/

nat_thy def pred (n : Nat) : Nat :=
  Nat.casesOn (motive := fun _ => Nat) n 0 (fun k => k)

nat_thy def pred_zero : @Identity Nat (pred 0) 0 :=
  @Identity.refl Nat 0

nat_thy def pred_succ (n : Nat) : @Identity Nat (pred (Nat.succ n)) n :=
  @Identity.refl Nat n

nat_thy def nat_ind (P : Nat → Type) (z : P 0) (s : (k : Nat) → P k → P (Nat.succ k)) (n : Nat) : P n :=
  Nat.rec (motive := P) z s n

nat_thy def double_step (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun _ => fun ih => Nat.succ (Nat.succ ih)) n

nat_thy def double_two : @Identity Nat (double_step 2) 4 :=
  @Identity.refl Nat 4

/-! ## Addition: judgmental β and inductive laws -/

nat_thy def add (m n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) m (fun _ ih => Nat.succ ih) n

-- Judgmental β-reductions for `Nat.rec`.
nat_thy def add_zero (m : Nat) : @Identity Nat (add m 0) m :=
  @Identity.refl Nat m

nat_thy def add_succ (m n : Nat) : @Identity Nat (add m (Nat.succ n)) (Nat.succ (add m n)) :=
  @Identity.refl Nat (Nat.succ (add m n))

nat_thy def two_plus_two : @Identity Nat (add 2 2) 4 :=
  @Identity.refl Nat 4

-- Congruence helper for `Nat.succ`.
nat_thy def congr_succ (x y : Nat) (p : @Identity Nat x y) :
    @Identity Nat (Nat.succ x) (Nat.succ y) :=
  @Identity.rec Nat x (fun b _ => @Identity Nat (Nat.succ x) (Nat.succ b))
    (@Identity.refl Nat (Nat.succ x)) y p

-- Propositional induction: `0 + n = n`.
nat_thy def zero_add (n : Nat) : @Identity Nat (add 0 n) n :=
  Nat.rec (motive := fun k => @Identity Nat (add 0 k) k)
    (@Identity.refl Nat 0)
    (fun k ih => congr_succ (add 0 k) k ih)
    n

-- Propositional induction: `(a + b) + c = a + (b + c)`.
nat_thy def add_assoc (a b c : Nat) : @Identity Nat (add (add a b) c) (add a (add b c)) :=
  Nat.rec (motive := fun k => @Identity Nat (add (add a b) k) (add a (add b k)))
    (@Identity.refl Nat (add a b))
    (fun k ih => congr_succ (add (add a b) k) (add a (add b k)) ih)
    c

/-! ## Large elimination `Nat → Type` -/

nat_thy def isZeroTp (n : Nat) : Type :=
  Nat.rec (motive := fun _ => Type) Unit (fun _ _ => Empty) n

nat_thy def zero_ne_succ (n : Nat) (h : @Identity Nat 0 (Nat.succ n)) : Empty :=
  @Identity.rec Nat 0 (fun m _ => isZeroTp m) Unit.unit (Nat.succ n) h

/-! ## Semantic Interpretation Witnesses (`GroupoidModel` and `SetModel`) -/

section Semantics

open CategoryTheory MonoidalCategory Model.UnstructuredUniverse

noncomputable def grpdInterp : Interpretation Lean.Name GroupoidModel.uHomSeq :=
  Interpretation.empty Lean.Name GroupoidModel.uHomSeq

theorem grpdInterp_wf : grpdInterp.Wf (SynthLean.Axioms.empty Lean.Name) where
  ax := nofun

local instance : Fact (grpdInterp.Wf (SynthLean.Axioms.empty Lean.Name)) :=
  ⟨grpdInterp_wf⟩

noncomputable def grpd_zero_ne_succ :=
  grpdInterp.interpTm zero_ne_succ.wf_val

theorem grpd_zero_ne_succ_tp :
    grpd_zero_ne_succ ≫ GroupoidModel.uHomSeq[0].tp = grpdInterp.interpTy zero_ne_succ.wf_tp :=
  grpdInterp.interpTm_tp zero_ne_succ.wf_val

noncomputable def grpd_zero_add :=
  grpdInterp.interpTm zero_add.wf_val

theorem grpd_zero_add_tp :
    grpd_zero_add ≫ GroupoidModel.uHomSeq[0].tp = grpdInterp.interpTy zero_add.wf_tp :=
  grpdInterp.interpTm_tp zero_add.wf_val

noncomputable def grpd_add_assoc :=
  grpdInterp.interpTm add_assoc.wf_val

noncomputable def setInterp : Interpretation Lean.Name GroupoidModel.SetModel.uHomSeq :=
  Interpretation.empty Lean.Name GroupoidModel.SetModel.uHomSeq

theorem setInterp_wf : setInterp.Wf (SynthLean.Axioms.empty Lean.Name) where
  ax := nofun

local instance : Fact (setInterp.Wf (SynthLean.Axioms.empty Lean.Name)) :=
  ⟨setInterp_wf⟩

noncomputable def set_zero_ne_succ :=
  setInterp.interpTm zero_ne_succ.wf_val

theorem set_zero_ne_succ_tp :
    set_zero_ne_succ ≫ GroupoidModel.SetModel.uHomSeq[0].tp =
      setInterp.interpTy zero_ne_succ.wf_tp :=
  setInterp.interpTm_tp zero_ne_succ.wf_val

noncomputable def set_zero_add :=
  setInterp.interpTm zero_add.wf_val

theorem set_zero_add_tp :
    set_zero_add ≫ GroupoidModel.SetModel.uHomSeq[0].tp =
      setInterp.interpTy zero_add.wf_tp :=
  setInterp.interpTm_tp zero_add.wf_val

noncomputable def set_add_assoc :=
  setInterp.interpTm add_assoc.wf_val

end Semantics

end NatTest
