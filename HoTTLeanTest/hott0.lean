import HoTTLean.Frontend.Commands
import HoTTLean.Groupoids.Truncated

noncomputable section

declare_theory hott0

namespace HoTT0

hott0 def isSection₀₀ {A B : Type} (f : A → B) (g : B → A) : Type :=
  ∀ (a : A), Identity (g (f a)) a

hott0 def isEquiv₀₀ {A B : Type} (f : A → B) : Type :=
  Σ (g : B → A),
    Σ (h : B → A),
      Σ (_ : isSection₀₀ f g),
        isSection₀₀ h f

hott0 def happly {A : Type} {B : A → Type} {f g : (a : A) → B a} :
    Identity f g → (a : A) → Identity (f a) (g a) :=
  fun h _ => h.rec .rfl₀

hott0
  /-- HoTT book, Axiom 2.9.3. -/
  axiom funext₀₀ {A : Type} {B : A → Type} (f g : (a : A) → B a) :
    isEquiv₀₀ (@happly _ _ f g)

hott0 def isSection₁₀ {A : Type 1} {B : Type} (f : A → B) (g : B → A) : Type 1 :=
  ∀ (a : A), Identity (g (f a)) a

hott0 def isSection₀₁ {A : Type} {B : Type 1} (f : A → B) (g : B → A) : Type :=
  ∀ (a : A), Identity (g (f a)) a

hott0 def isEquiv₁₀ {A : Type 1} {B : Type} (f : A → B) : Type 1 :=
  Σ (g : B → A),
    Σ (h : B → A),
      Σ (_ : isSection₁₀ f g),
        isSection₀₁ h f

hott0 def isEquiv₁₀_grpd {A : Type 1} {B : Type} (f : A → B) : Type 1 :=
  Σ (g : B → A),
    Σ (_ : isSection₁₀ f g),
      isSection₀₁ g f

hott0 def transport₀ {A B : Type} (h : Identity A B) (a : A) : B :=
  h.rec a

hott0 def isEquiv₀₀_transport₀ {A B : Type} (h : Identity A B) : isEquiv₀₀ (transport₀ h) :=
  h.rec ⟨fun a => a, fun a => a, fun _ => .rfl₀, fun _ => .rfl₀⟩

hott0 def Identity.toEquiv₀₀ {A B : Type} : Identity A B → Σ (f : A → B), isEquiv₀₀ f :=
  fun h => ⟨transport₀ h, isEquiv₀₀_transport₀ h⟩

hott0
  /-- The type `A` is (-1)-truncated. -/
  def isProp₀ (A : Type) : Type :=
    ∀ (a a' : A), Identity a a'

hott0
  /-- The type `A` is 0-truncated. -/
  def isSet₀ (A : Type) : Type :=
    ∀ (a b : A), isProp₀ (Identity a b)

hott0
  /-- The univalence axiom for sets. See HoTT book, Axiom 2.10.3. -/
  axiom setUv₀₀ {A B : Type} (A_set : isSet₀ A) (B_set : isSet₀ B) :
    isEquiv₁₀ (@Identity.toEquiv₀₀ A B)

hott0
  /-- The type `A` is 1-truncated (a 1-groupoid). -/
  def isGrpd₀ (A : Type) : Type :=
    ∀ (a b : A), isSet₀ (Identity a b)

hott0
  /-- Every type in `Type` is a 1-groupoid. -/
  axiom isGrpd₀_all (A : Type) : isGrpd₀ A

/-! ## Groupoid Model Semantics of `isGrpd₀_all` -/

section GroupoidSemantics

open Lean Elab Term Qq SynthLean in
local elab "prove_isGrpd₀_all_tp_eq" : term => do
  let v1 : Q(Val Lean.Name) ← Meta.whnf q(HoTT0.isGrpd₀_all.nfTp)
  let e2nf : Q(Expr Lean.Name) ← Meta.whnf q(GroupoidModel.isGrpd₀AllExpr Lean.Name)
  let wf2 ← (checkTp (E := q(Axioms.empty Lean.Name)) q(Axioms.empty_wf Lean.Name) q([]) q(1) e2nf).run' {}
  let ⟨v2, t2⟩ ← (evalTp q([]) e2nf).run' {}
  let eq ← (equateTp q(0) v1 v2).run' {}
  let t1 : Q(ValEqTp (Axioms.empty Lean.Name) [] 1 $v1 HoTT0.isGrpd₀_all.tp) :=
    (q(HoTT0.isGrpd₀_all.wf_nfTp) : Lean.Expr)
  let t2' : Q(ValEqTp (Axioms.empty Lean.Name) [] 1 $v2 (Expr.subst Expr.bvar $e2nf)) :=
    q($t2 (E := Axioms.empty Lean.Name) (Γ := []) (l := 1)
      (EnvEqSb.nil (σ := Expr.bvar) WfCtx.nil) ($wf2 TpEnvEqCtx.nil))
  let res : Q(Axioms.empty Lean.Name ∣ [] ⊢[1] HoTT0.isGrpd₀_all.tp ≡ Expr.subst Expr.bvar $e2nf) :=
    q($eq (E := Axioms.empty Lean.Name) (Γ := []) (l := 1)
      (T := HoTT0.isGrpd₀_all.tp) (U := Expr.subst Expr.bvar $e2nf) rfl $t1 $t2')
  return q(congrFun (SynthLean.Expr.subst_bvar Lean.Name) $e2nf ▸ $res)

open SynthLean CategoryTheory MonoidalCategory ChosenTerminal
open Model UnstructuredUniverse Interpretation GroupoidModel

/-- Definitional equality between `HoTT0.isGrpd₀_all.tp` and its unfolded normal form
`GroupoidModel.isGrpd₀AllExpr`, kernel-checked via `equateTp`. -/
theorem isGrpd₀_all_tp_eq_nf :
    Axioms.empty Lean.Name ∣ [] ⊢[1] isGrpd₀_all.tp ≡ isGrpd₀AllExpr Lean.Name :=
  prove_isGrpd₀_all_tp_eq

def emptyInterp : Interpretation Lean.Name uHomSeq :=
  Interpretation.empty Lean.Name uHomSeq

theorem emptyInterp_wf : emptyInterp.Wf (.empty _) where
  ax := by simp [Axioms.empty]

instance : Fact (emptyInterp.Wf (.empty _)) := ⟨emptyInterp_wf⟩

abbrev isGrpd₀_all_tp : 𝟭_ Ctx.{4} ⟶ uHomSeq[1].Ty :=
  emptyInterp.interpTy isGrpd₀_all.wf_tp

theorem isGrpd₀_all_tp_eq_T₀ : isGrpd₀_all_tp = IsGrpdAllCtx.T₀ := by
  have h1 : isGrpd₀_all_tp = emptyInterp.interpTy isGrpd₀_all_tp_eq_nf.wf_right :=
    emptyInterp.interpTy_eq isGrpd₀_all_tp_eq_nf
  have h2 : emptyInterp.interpTy isGrpd₀_all_tp_eq_nf.wf_right = IsGrpdAllCtx.T₀ :=
    Part.mem_unique (emptyInterp.interpTy_mem isGrpd₀_all_tp_eq_nf.wf_right)
      (T₀_mem_ofType emptyInterp)
  exact h1.trans h2

/-- Closed semantic witness for `HoTT0.isGrpd₀_all` in `GroupoidModel.uHomSeq`. -/
def isGrpd₀_all_witness : 𝟭_ Ctx.{4} ⟶ uHomSeq[1].Tm :=
  isGrpd₀AllWitness

theorem isGrpd₀_all_witness_tp :
    isGrpd₀_all_witness ≫ uHomSeq[1].tp = isGrpd₀_all_tp :=
  isGrpd₀AllWitness_tp.trans isGrpd₀_all_tp_eq_T₀.symm

/-- Groupoid interpretation witnessing `HoTT0.isGrpd₀_all`. -/
def hott₀Interp : Interpretation Lean.Name uHomSeq where
  ax := fun
    | ``isGrpd₀_all, 1, _ => some isGrpd₀_all_witness
    | _, _, _ => none

theorem hott₀Interp_wf : hott₀Interp.Wf isGrpd₀_all.snocAxioms where
  ax := by
    intro c _ eq
    unfold CheckedAx.snocAxioms Axioms.snoc at eq
    split_ifs at eq with h
    · cases eq
      subst h
      refine ⟨isGrpd₀_all_witness, rfl, isGrpd₀_all_tp, ?_, isGrpd₀_all_witness_tp⟩
      exact emptyInterp.ofType_of_ax_le (fun _ _ _ _ h => by cases h)
        (emptyInterp.interpTy_mem isGrpd₀_all.wf_tp)
    · cases eq

instance : Fact (hott₀Interp.Wf isGrpd₀_all.snocAxioms) := ⟨hott₀Interp_wf⟩

example : hott₀Interp.interpTm isGrpd₀_all.wf_val = isGrpd₀_all_witness := by
  unfold Interpretation.interpTm Interpretation.ofTerm CheckedAx.val hott₀Interp isGrpd₀_all
  simp only [Part.pure_eq_some, Part.get_some]
  conv => rhs; rw [← Category.id_comp isGrpd₀_all_witness]
  congr 1

end GroupoidSemantics
