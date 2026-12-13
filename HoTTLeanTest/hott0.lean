import HoTTLean.Frontend.Commands
import HoTTLean.Groupoids.Truncated
import HoTTLean.Groupoids.FunextEquivBridge
import HoTTLean.Groupoids.SetUnivalenceRefutation
import HoTTLean.Groupoids.SetModelUnivalenceBridge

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

hott0
  /-- Inverse direction of `setUv₀₀`: equivalence of sets yields identity in `Type`. -/
  def setUv₀₀_inv {A B : Type} (A_set : isSet₀ A) (B_set : isSet₀ B) :
      (Σ (f : A → B), isEquiv₀₀ f) → Identity A B :=
    (setUv₀₀ A_set B_set).1

/-! ## Groupoid Model Semantics of `isGrpd₀_all` and `funext₀₀` -/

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

open Lean Elab Term Qq SynthLean in
local elab "prove_happly_tp_eq" : term => do
  let v1 : Q(Val Lean.Name) ← Meta.whnf q(HoTT0.happly.nfTp)
  let e2orig : Q(Expr Lean.Name) := q(GroupoidModel.FunextEquivBridge.happlyT₀Expr Lean.Name)
  let e2nf : Q(Expr Lean.Name) ← Meta.withTransparency .all <| Meta.reduce e2orig
  let wf2 ← (checkTp (E := q(Axioms.empty Lean.Name)) q(Axioms.empty_wf Lean.Name) q([]) q(1) e2nf).run' {}
  let ⟨v2, t2⟩ ← (evalTp q([]) e2nf).run' {}
  let eq ← (equateTp q(0) v1 v2).run' {}
  let t1 : Q(ValEqTp (Axioms.empty Lean.Name) [] 1 $v1 HoTT0.happly.tp) :=
    (q(HoTT0.happly.wf_nfTp) : Lean.Expr)
  let t2' : Q(ValEqTp (Axioms.empty Lean.Name) [] 1 $v2 (Expr.subst Expr.bvar $e2nf)) :=
    q($t2 (E := Axioms.empty Lean.Name) (Γ := []) (l := 1)
      (EnvEqSb.nil (σ := Expr.bvar) WfCtx.nil) ($wf2 TpEnvEqCtx.nil))
  let res : Q(Axioms.empty Lean.Name ∣ [] ⊢[1] HoTT0.happly.tp ≡ Expr.subst Expr.bvar $e2nf) :=
    q($eq (E := Axioms.empty Lean.Name) (Γ := []) (l := 1)
      (T := HoTT0.happly.tp) (U := Expr.subst Expr.bvar $e2nf) rfl $t1 $t2')
  let res' : Q(Axioms.empty Lean.Name ∣ [] ⊢[1] HoTT0.happly.tp ≡ $e2nf) :=
    q(Eq.mp (congrArg (fun U => Axioms.empty Lean.Name ∣ [] ⊢[1] HoTT0.happly.tp ≡ U)
      (congrFun (SynthLean.Expr.subst_bvar Lean.Name) $e2nf)) $res)
  let goal : Q(Prop) := q(Axioms.empty Lean.Name ∣ [] ⊢[1] HoTT0.happly.tp ≡ $e2orig)
  return mkApp2 (mkConst ``id [Level.zero]) goal res'

open Lean Elab Term Qq SynthLean in
local elab "prove_happly_refl_eq" : term => do
  let eTorig : Q(Expr Lean.Name) := q(GroupoidModel.FunextEquivBridge.H₃ClosedExpr Lean.Name)
  let et1orig : Q(Expr Lean.Name) := q(GroupoidModel.FunextEquivBridge.happlyReflClosedExpr HoTT0.happly.val)
  let et2orig : Q(Expr Lean.Name) := q(GroupoidModel.FunextEquivBridge.rflUf₃ClosedExpr Lean.Name)
  let eT : Q(Expr Lean.Name) ← Meta.withTransparency .all <| Meta.reduce eTorig
  let et1 : Q(Expr Lean.Name) ← Meta.withTransparency .all <| Meta.reduce et1orig
  let et2 : Q(Expr Lean.Name) ← Meta.withTransparency .all <| Meta.reduce et2orig
  let wfT ← (checkTp (E := q(Axioms.empty Lean.Name)) q(Axioms.empty_wf Lean.Name) q([]) q(1) eT).run' {}
  let ⟨vT, pfT⟩ ← (evalTp q([]) eT).run' {}
  let hvT' : Q(ValEqTp (Axioms.empty Lean.Name) [] 1 $vT (Expr.subst Expr.bvar $eT)) :=
    q($pfT (E := Axioms.empty Lean.Name) (Γ := []) (l := 1)
      (EnvEqSb.nil (σ := Expr.bvar) WfCtx.nil) ($wfT TpEnvEqCtx.nil))
  let hvT : Q(ValEqTp (Axioms.empty Lean.Name) [] 1 $vT $eT) :=
    q(Eq.mp (congrArg (ValEqTp (Axioms.empty Lean.Name) [] 1 $vT)
      (congrFun (SynthLean.Expr.subst_bvar Lean.Name) $eT)) $hvT')
  let wft1 ← (checkTm (E := q(Axioms.empty Lean.Name)) q(Axioms.empty_wf Lean.Name) q([]) q(1) vT et1).run' {}
  let wft2 ← (checkTm (E := q(Axioms.empty Lean.Name)) q(Axioms.empty_wf Lean.Name) q([]) q(1) vT et2).run' {}
  let ⟨vt1, pft1⟩ ← (evalTmId q([]) et1).run' {}
  let ⟨vt2, pft2⟩ ← (evalTmId q([]) et2).run' {}
  let eq ← (equateTm q(0) vT vt1 vt2).run' {}
  let res : Q(SynthLean.EqTm (Axioms.empty Lean.Name) [] 1 $eT $et1 $et2) :=
    q($eq (E := Axioms.empty Lean.Name) (Γ := []) (l := 1) (T := $eT) (t := $et1) (u := $et2) rfl
      $hvT ($pft1 TpEnvEqCtx.nil ($wft1 TpEnvEqCtx.nil $hvT))
      ($pft2 TpEnvEqCtx.nil ($wft2 TpEnvEqCtx.nil $hvT)))
  let goal : Q(Prop) := q(SynthLean.EqTm (Axioms.empty Lean.Name) [] 1 $eTorig $et1orig $et2orig)
  return mkApp2 (mkConst ``id [Level.zero]) goal res

open Lean Elab Term Qq SynthLean in
local elab "prove_funext₀₀_tp_eq" : term => do
  let v1 : Q(Val Lean.Name) ← Meta.whnf q(HoTT0.funext₀₀.nfTp)
  let e2orig : Q(Expr Lean.Name) :=
    q(GroupoidModel.FunextEquivBridge.funext₀₀Expr
      (GroupoidModel.FunextEquivBridge.happlyApp4Expr HoTT0.happly.val))
  let e2nf : Q(Expr Lean.Name) ← Meta.withTransparency .all <| Meta.reduce e2orig
  let wf2 ← (checkTp (E := q(Axioms.empty Lean.Name)) q(Axioms.empty_wf Lean.Name) q([]) q(1) e2nf).run' {}
  let ⟨v2, t2⟩ ← (evalTp q([]) e2nf).run' {}
  let eq ← (equateTp q(0) v1 v2).run' {}
  let t1 : Q(ValEqTp (Axioms.empty Lean.Name) [] 1 $v1 HoTT0.funext₀₀.tp) :=
    (q(HoTT0.funext₀₀.wf_nfTp) : Lean.Expr)
  let t2' : Q(ValEqTp (Axioms.empty Lean.Name) [] 1 $v2 (Expr.subst Expr.bvar $e2nf)) :=
    q($t2 (E := Axioms.empty Lean.Name) (Γ := []) (l := 1)
      (EnvEqSb.nil (σ := Expr.bvar) WfCtx.nil) ($wf2 TpEnvEqCtx.nil))
  let res : Q(Axioms.empty Lean.Name ∣ [] ⊢[1] HoTT0.funext₀₀.tp ≡ Expr.subst Expr.bvar $e2nf) :=
    q($eq (E := Axioms.empty Lean.Name) (Γ := []) (l := 1)
      (T := HoTT0.funext₀₀.tp) (U := Expr.subst Expr.bvar $e2nf) rfl $t1 $t2')
  let res' : Q(Axioms.empty Lean.Name ∣ [] ⊢[1] HoTT0.funext₀₀.tp ≡ $e2nf) :=
    q(Eq.mp (congrArg (fun U => Axioms.empty Lean.Name ∣ [] ⊢[1] HoTT0.funext₀₀.tp ≡ U)
      (congrFun (SynthLean.Expr.subst_bvar Lean.Name) $e2nf)) $res)
  let goal : Q(Prop) := q(Axioms.empty Lean.Name ∣ [] ⊢[1] HoTT0.funext₀₀.tp ≡ $e2orig)
  return mkApp2 (mkConst ``id [Level.zero]) goal res'

open SynthLean CategoryTheory MonoidalCategory ChosenTerminal
open Model UnstructuredUniverse Interpretation GroupoidModel FunextEquivBridge

/-- Definitional equality between `HoTT0.isGrpd₀_all.tp` and its unfolded normal form
`GroupoidModel.isGrpd₀AllExpr`, kernel-checked via `equateTp`. -/
theorem isGrpd₀_all_tp_eq_nf :
    Axioms.empty Lean.Name ∣ [] ⊢[1] isGrpd₀_all.tp ≡ isGrpd₀AllExpr Lean.Name :=
  prove_isGrpd₀_all_tp_eq

/-- Definitional equality between `HoTT0.happly.tp` and `FunextEquivBridge.happlyT₀Expr`,
kernel-checked via `equateTp`. -/
theorem happly_tp_eq_nf :
    Axioms.empty Lean.Name ∣ [] ⊢[1] happly.tp ≡ happlyT₀Expr Lean.Name :=
  prove_happly_tp_eq

/-- Definitional equality `fun A B f => happly A B f f (refl f) ≡ fun A B f a => refl (f a)`,
kernel-checked via `equateTm`. -/
theorem happly_refl_eq_nf :
    Axioms.empty Lean.Name ∣ [] ⊢[1]
      happlyReflClosedExpr happly.val ≡ rflUf₃ClosedExpr Lean.Name : H₃ClosedExpr Lean.Name :=
  prove_happly_refl_eq

/-- Definitional equality between `HoTT0.funext₀₀.tp` and its unfolded normal form
`FunextEquivBridge.funext₀₀Expr (happlyApp4Expr happly.val)`, kernel-checked via `equateTp`. -/
theorem funext₀₀_tp_eq_nf :
    Axioms.empty Lean.Name ∣ [] ⊢[1]
      funext₀₀.tp ≡ funext₀₀Expr (happlyApp4Expr happly.val) :=
  prove_funext₀₀_tp_eq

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

/-! ### Strong function extensionality (`HoTT0.funext₀₀`) -/

abbrev happly_sem : 𝟭_ Ctx.{4} ⟶ uHomSeq[1].Tm :=
  emptyInterp.interpTm happly.wf_val

theorem happly_sem_tp : happly_sem ≫ uHomSeq[1].tp = happlyT₀ := by
  have htp : happly_sem ≫ uHomSeq[1].tp = emptyInterp.interpTy happly.wf_tp :=
    emptyInterp.interpTm_tp happly.wf_val
  have h1 : emptyInterp.interpTy happly.wf_tp = emptyInterp.interpTy happly_tp_eq_nf.wf_right :=
    emptyInterp.interpTy_eq happly_tp_eq_nf
  have h2 : emptyInterp.interpTy happly_tp_eq_nf.wf_right = happlyT₀ :=
    Part.mem_unique (emptyInterp.interpTy_mem happly_tp_eq_nf.wf_right)
      (happlyT₀_mem_ofType emptyInterp)
  exact htp.trans (h1.trans h2)

theorem happly_sem_refl :
    FunextEquivCtx.reflF₃ ≫
      FunextEquivCtx.hpId (happly₄OfClosed happly_sem happly_sem_tp)
        (happly₄OfClosed_tp happly_sem happly_sem_tp) =
    FunextEquivCtx.rfl_uf₃ := by
  have hmem : happly_sem ∈ emptyInterp.ofTerm FunextCtx.Γ₀ 1 happly.val :=
    emptyInterp.interpTm_mem happly.wf_val
  have heq : emptyInterp.ofTerm FunextCtx.Γ₀ 1 (happlyReflClosedExpr happly.val) =
      emptyInterp.ofTerm FunextCtx.Γ₀ 1 (rflUf₃ClosedExpr Lean.Name) := by
    have hL := emptyInterp.interpTm_mem happly_refl_eq_nf.wf_left
    have hR := emptyInterp.interpTm_mem happly_refl_eq_nf.wf_right
    have hEq := emptyInterp.interpTm_eq happly_refl_eq_nf
    exact (Part.eq_some_iff.mpr hL).trans ((congrArg Part.some hEq).trans (Part.eq_some_iff.mpr hR).symm)
  exact reflF₃_comp_hpId_of_closed_eq emptyInterp happly_sem_tp hmem heq

abbrev funext₀₀_tp : 𝟭_ Ctx.{4} ⟶ uHomSeq[1].Ty :=
  emptyInterp.interpTy funext₀₀.wf_tp

theorem funext₀₀_tp_eq_T₀ :
    funext₀₀_tp =
      FunextEquivCtx.funext₀₀T₀ (happly₄OfClosed happly_sem happly_sem_tp)
        (happly₄OfClosed_tp happly_sem happly_sem_tp) := by
  have h1 : funext₀₀_tp = emptyInterp.interpTy funext₀₀_tp_eq_nf.wf_right :=
    emptyInterp.interpTy_eq funext₀₀_tp_eq_nf
  have hmem : happly₄OfClosed happly_sem happly_sem_tp ∈
      emptyInterp.ofTerm FunextCtx.Γ₄ 0 (happlyApp4Expr happly.val) :=
    happly₄OfClosed_mem emptyInterp happly_sem_tp (emptyInterp.interpTm_mem happly.wf_val)
  have h2 : emptyInterp.interpTy funext₀₀_tp_eq_nf.wf_right =
      FunextEquivCtx.funext₀₀T₀ (happly₄OfClosed happly_sem happly_sem_tp)
        (happly₄OfClosed_tp happly_sem happly_sem_tp) :=
    Part.mem_unique (emptyInterp.interpTy_mem funext₀₀_tp_eq_nf.wf_right)
      (funext₀₀T₀_mem_ofType emptyInterp (happly₄OfClosed_tp happly_sem happly_sem_tp) hmem)
  exact h1.trans h2

/-- Closed semantic witness for `HoTT0.funext₀₀` in `GroupoidModel.uHomSeq`. -/
def funext₀₀_witness : 𝟭_ Ctx.{4} ⟶ uHomSeq[1].Tm :=
  FunextEquivCtx.funext₀₀Witness (happly₄OfClosed happly_sem happly_sem_tp)
    (happly₄OfClosed_tp happly_sem happly_sem_tp) happly_sem_refl

theorem funext₀₀_witness_tp :
    funext₀₀_witness ≫ uHomSeq[1].tp = funext₀₀_tp :=
  (FunextEquivCtx.funext₀₀Witness_tp (happly₄OfClosed happly_sem happly_sem_tp)
    (happly₄OfClosed_tp happly_sem happly_sem_tp) happly_sem_refl).trans
    funext₀₀_tp_eq_T₀.symm

/-- Groupoid interpretation witnessing both `HoTT0.isGrpd₀_all` and `HoTT0.funext₀₀`. -/
def hott₀Interp : Interpretation Lean.Name uHomSeq where
  ax := fun
    | ``isGrpd₀_all, 1, _ => some isGrpd₀_all_witness
    | ``funext₀₀, 1, _ => some funext₀₀_witness
    | _, _, _ => none

theorem hott₀Interp_wf_of_mem {E : Axioms Lean.Name}
    (hE : ∀ c Al, E c = some Al →
      (c = ``isGrpd₀_all ∧ Al.1 = (isGrpd₀_all.tp, 1)) ∨
      (c = ``funext₀₀ ∧ Al.1 = (funext₀₀.tp, 1))) :
    hott₀Interp.Wf E where
  ax := by
    intro c Al eq
    rcases hE c Al eq with ⟨hc, hAl⟩ | ⟨hc, hAl⟩
    · subst hc
      obtain ⟨⟨T, l⟩, hcl⟩ := Al
      cases hAl
      refine ⟨isGrpd₀_all_witness, rfl, isGrpd₀_all_tp, ?_, isGrpd₀_all_witness_tp⟩
      exact emptyInterp.ofType_of_ax_le (fun _ _ _ _ h => by cases h)
        (emptyInterp.interpTy_mem isGrpd₀_all.wf_tp)
    · subst hc
      obtain ⟨⟨T, l⟩, hcl⟩ := Al
      cases hAl
      refine ⟨funext₀₀_witness, rfl, funext₀₀_tp, ?_, funext₀₀_witness_tp⟩
      exact emptyInterp.ofType_of_ax_le (fun _ _ _ _ h => by cases h)
        (emptyInterp.interpTy_mem funext₀₀.wf_tp)

theorem hott₀Interp_wf : hott₀Interp.Wf isGrpd₀_all.snocAxioms :=
  hott₀Interp_wf_of_mem fun c Al eq => by
    unfold CheckedAx.snocAxioms Axioms.snoc at eq
    split_ifs at eq with h
    · cases eq; exact Or.inl ⟨h, rfl⟩
    · cases eq

theorem hott₀Interp_wf_funext₀₀ : hott₀Interp.Wf funext₀₀.snocAxioms :=
  hott₀Interp_wf_of_mem fun c Al eq => by
    unfold CheckedAx.snocAxioms Axioms.snoc at eq
    split_ifs at eq with h
    · cases eq; exact Or.inr ⟨h, rfl⟩
    · cases eq

/-- Combined axiom environment containing both `HoTT0.funext₀₀` and `HoTT0.isGrpd₀_all`. -/
def hott₀BothAxioms : Axioms Lean.Name :=
  funext₀₀.snocAxioms.snoc isGrpd₀_all.l isGrpd₀_all.name isGrpd₀_all.tp
    isGrpd₀_all.wf_tp.le_univMax isGrpd₀_all.wf_tp.isClosed

/-- Joint soundness of `{HoTT0.funext₀₀, HoTT0.isGrpd₀_all}` in `GroupoidModel.uHomSeq`. -/
theorem hott₀Interp_wf_both : hott₀Interp.Wf hott₀BothAxioms :=
  hott₀Interp_wf_of_mem fun c Al eq => by
    unfold hott₀BothAxioms CheckedAx.snocAxioms Axioms.snoc at eq
    split_ifs at eq with h1 h2
    · cases eq; exact Or.inl ⟨h1, rfl⟩
    · cases eq; exact Or.inr ⟨h2, rfl⟩
    · cases eq

instance : Fact (hott₀Interp.Wf isGrpd₀_all.snocAxioms) := ⟨hott₀Interp_wf⟩
instance : Fact (hott₀Interp.Wf funext₀₀.snocAxioms) := ⟨hott₀Interp_wf_funext₀₀⟩
instance : Fact (hott₀Interp.Wf hott₀BothAxioms) := ⟨hott₀Interp_wf_both⟩

example : hott₀Interp.interpTm isGrpd₀_all.wf_val = isGrpd₀_all_witness := by
  unfold Interpretation.interpTm Interpretation.ofTerm CheckedAx.val hott₀Interp isGrpd₀_all
  simp only [Part.pure_eq_some, Part.get_some]
  conv => rhs; rw [← Category.id_comp isGrpd₀_all_witness]
  congr 1

example : hott₀Interp.interpTm funext₀₀.wf_val = funext₀₀_witness := by
  unfold Interpretation.interpTm Interpretation.ofTerm CheckedAx.val hott₀Interp funext₀₀
  simp only [Part.pure_eq_some, Part.get_some]
  conv => rhs; rw [← Category.id_comp funext₀₀_witness]
  congr 1

/-! ### Refutation of `HoTT0.setUv₀₀` in `GroupoidModel.uHomSeq` -/

open Lean Elab Term Qq SynthLean in
local elab "prove_setUv₀₀_inv_tp_eq" : term => do
  let v1 : Q(Val Lean.Name) ← Meta.whnf q(HoTT0.setUv₀₀_inv.nfTp)
  let e2orig : Q(Expr Lean.Name) := q(GroupoidModel.SetUvRefute.setUvInvExpr Lean.Name)
  let e2nf : Q(Expr Lean.Name) ← Meta.withTransparency .all <| Meta.reduce e2orig
  let wf2 ← (checkTp (E := q(HoTT0.setUv₀₀.snocAxioms))
    q(HoTT0.setUv₀₀.wf_snocAxioms (Axioms.empty_wf Lean.Name))
    q([]) q(1) e2nf).run' {}
  let ⟨v2, t2⟩ ← (evalTp q([]) e2nf).run' {}
  let eq ← (equateTp q(0) v1 v2).run' {}
  let t1 : Q(ValEqTp HoTT0.setUv₀₀.snocAxioms [] 1 $v1 HoTT0.setUv₀₀_inv.tp) :=
    (q(HoTT0.setUv₀₀_inv.wf_nfTp) : Lean.Expr)
  let t2' : Q(ValEqTp HoTT0.setUv₀₀.snocAxioms [] 1 $v2 (Expr.subst Expr.bvar $e2nf)) :=
    q($t2 (E := HoTT0.setUv₀₀.snocAxioms) (Γ := []) (l := 1)
      (EnvEqSb.nil (σ := Expr.bvar) WfCtx.nil) ($wf2 TpEnvEqCtx.nil))
  let res : Q(HoTT0.setUv₀₀.snocAxioms ∣ [] ⊢[1] HoTT0.setUv₀₀_inv.tp ≡ Expr.subst Expr.bvar $e2nf) :=
    q($eq (E := HoTT0.setUv₀₀.snocAxioms) (Γ := []) (l := 1)
      (T := HoTT0.setUv₀₀_inv.tp) (U := Expr.subst Expr.bvar $e2nf) rfl $t1 $t2')
  let res' : Q(HoTT0.setUv₀₀.snocAxioms ∣ [] ⊢[1] HoTT0.setUv₀₀_inv.tp ≡ $e2nf) :=
    q(Eq.mp (congrArg (fun U => HoTT0.setUv₀₀.snocAxioms ∣ [] ⊢[1] HoTT0.setUv₀₀_inv.tp ≡ U)
      (congrFun (SynthLean.Expr.subst_bvar Lean.Name) $e2nf)) $res)
  let goal : Q(Prop) := q(HoTT0.setUv₀₀.snocAxioms ∣ [] ⊢[1] HoTT0.setUv₀₀_inv.tp ≡ $e2orig)
  return mkApp2 (mkConst ``id [Level.zero]) goal res'

/-- Definitional equality between `HoTT0.setUv₀₀_inv.tp` and `SetUvRefute.setUvInvExpr`,
kernel-checked via `equateTp`. -/
theorem setUv₀₀_inv_tp_eq_nf :
    setUv₀₀.snocAxioms ∣ [] ⊢[1] setUv₀₀_inv.tp ≡ SetUvRefute.setUvInvExpr Lean.Name :=
  prove_setUv₀₀_inv_tp_eq

/-- `HoTT0.setUv₀₀` has no semantic witness in `GroupoidModel.uHomSeq`:
`Discrete Unit` and `Codiscrete Bool` are both thin (`isSet₀`) and homotopy equivalent
(`Equiv₀₀`), yet they are not isomorphic in `Core (AsSmall Grpd.{0,0})`. -/
theorem not_exists_setUv₀₀_witness :
    ¬ ∃ w : 𝟭_ Ctx.{4} ⟶ uHomSeq[1].Tm,
      w ≫ uHomSeq[1].tp = emptyInterp.interpTy setUv₀₀.wf_tp := by
  rintro ⟨w, hw⟩
  let I : Interpretation Lean.Name uHomSeq :=
    { ax := fun
        | ``setUv₀₀, 1, _ => some w
        | _, _, _ => none }
  have hI : I.Wf setUv₀₀.snocAxioms := by
    refine ⟨fun c Al hEq => ?_⟩
    unfold CheckedAx.snocAxioms Axioms.snoc at hEq
    split_ifs at hEq with hc
    · subst hc
      obtain ⟨⟨T, l⟩, hcl⟩ := Al
      cases hEq
      refine ⟨w, rfl, emptyInterp.interpTy setUv₀₀.wf_tp, ?_, hw⟩
      exact emptyInterp.ofType_of_ax_le (fun _ _ _ _ h => by cases h)
        (emptyInterp.interpTy_mem setUv₀₀.wf_tp)
    · cases hEq
  have : Fact (I.Wf setUv₀₀.snocAxioms) := ⟨hI⟩
  have : Fact (I.Wf ((Axioms.empty Lean.Name).snoc setUv₀₀.l setUv₀₀.name setUv₀₀.tp
      setUv₀₀.wf_tp.le_univMax setUv₀₀.wf_tp.isClosed)) := ⟨hI⟩
  let t : 𝟭_ Ctx.{4} ⟶ uHomSeq[1].Tm := I.interpTm setUv₀₀_inv.wf_val
  have ht_tp : t ≫ uHomSeq[1].tp = SetUvRefute.SetUvInvT₀ := by
    have h0 : t ≫ uHomSeq[1].tp = I.interpTy setUv₀₀_inv.wf_tp :=
      I.interpTm_tp setUv₀₀_inv.wf_val
    have h1 : I.interpTy setUv₀₀_inv.wf_tp = I.interpTy setUv₀₀_inv_tp_eq_nf.wf_right :=
      I.interpTy_eq setUv₀₀_inv_tp_eq_nf
    have h2 : I.interpTy setUv₀₀_inv_tp_eq_nf.wf_right = SetUvRefute.SetUvInvT₀ :=
      Part.mem_unique (I.interpTy_mem setUv₀₀_inv_tp_eq_nf.wf_right)
        (SetUvRefute.SetUvInvT₀_mem_ofType I)
    exact h0.trans (h1.trans h2)
  exact SetUvRefute.no_setUvInv_witness ⟨t, ht_tp⟩

end GroupoidSemantics

/-! ## Set-Univalent Groupoid Model Semantics of `{isGrpd₀_all, funext₀₀, setUv₀₀}` -/

section SetModelSemantics

open Lean Elab Term Qq SynthLean in
local elab "prove_toEquiv₀₀_tp_eq" : term => do
  let v1 : Q(Val Lean.Name) ← Meta.whnf q(HoTT0.Identity.toEquiv₀₀.nfTp)
  let e2orig : Q(Expr Lean.Name) := q(GroupoidModel.SetModel.SetUvCtx.toEquiv₀₀T₀Expr Lean.Name)
  let e2nf : Q(Expr Lean.Name) ← Meta.withTransparency .all <| Meta.reduce e2orig
  let wf2 ← (checkTp (E := q(Axioms.empty Lean.Name)) q(Axioms.empty_wf Lean.Name) q([]) q(1) e2nf).run' {}
  let ⟨v2, t2⟩ ← (evalTp q([]) e2nf).run' {}
  let eq ← (equateTp q(0) v1 v2).run' {}
  let t1 : Q(ValEqTp (Axioms.empty Lean.Name) [] 1 $v1 HoTT0.Identity.toEquiv₀₀.tp) :=
    (q(HoTT0.Identity.toEquiv₀₀.wf_nfTp) : Lean.Expr)
  let t2' : Q(ValEqTp (Axioms.empty Lean.Name) [] 1 $v2 (Expr.subst Expr.bvar $e2nf)) :=
    q($t2 (E := Axioms.empty Lean.Name) (Γ := []) (l := 1)
      (EnvEqSb.nil (σ := Expr.bvar) WfCtx.nil) ($wf2 TpEnvEqCtx.nil))
  let res : Q(Axioms.empty Lean.Name ∣ [] ⊢[1] HoTT0.Identity.toEquiv₀₀.tp ≡ Expr.subst Expr.bvar $e2nf) :=
    q($eq (E := Axioms.empty Lean.Name) (Γ := []) (l := 1)
      (T := HoTT0.Identity.toEquiv₀₀.tp) (U := Expr.subst Expr.bvar $e2nf) rfl $t1 $t2')
  let res' : Q(Axioms.empty Lean.Name ∣ [] ⊢[1] HoTT0.Identity.toEquiv₀₀.tp ≡ $e2nf) :=
    q(Eq.mp (congrArg (fun U => Axioms.empty Lean.Name ∣ [] ⊢[1] HoTT0.Identity.toEquiv₀₀.tp ≡ U)
      (congrFun (SynthLean.Expr.subst_bvar Lean.Name) $e2nf)) $res)
  let goal : Q(Prop) := q(Axioms.empty Lean.Name ∣ [] ⊢[1] HoTT0.Identity.toEquiv₀₀.tp ≡ $e2orig)
  return mkApp2 (mkConst ``id [Level.zero]) goal res'

open Lean Elab Term Qq SynthLean in
local elab "prove_toEquiv₀₀_refl_fst_eq" : term => do
  let eTorig : Q(Expr Lean.Name) := q(GroupoidModel.SetModel.SetUvCtx.funAA₁ClosedExpr Lean.Name)
  let et1orig : Q(Expr Lean.Name) :=
    q(GroupoidModel.SetModel.SetUvCtx.toEquivReflFstClosedExpr HoTT0.Identity.toEquiv₀₀.val)
  let et2orig : Q(Expr Lean.Name) := q(GroupoidModel.SetModel.SetUvCtx.idClosedExpr Lean.Name)
  let eT : Q(Expr Lean.Name) ← Meta.withTransparency .all <| Meta.reduce eTorig
  let et1 : Q(Expr Lean.Name) ← Meta.withTransparency .all <| Meta.reduce et1orig
  let et2 : Q(Expr Lean.Name) ← Meta.withTransparency .all <| Meta.reduce et2orig
  let wfT ← (checkTp (E := q(Axioms.empty Lean.Name)) q(Axioms.empty_wf Lean.Name) q([]) q(1) eT).run' {}
  let ⟨vT, pfT⟩ ← (evalTp q([]) eT).run' {}
  let hvT' : Q(ValEqTp (Axioms.empty Lean.Name) [] 1 $vT (Expr.subst Expr.bvar $eT)) :=
    q($pfT (E := Axioms.empty Lean.Name) (Γ := []) (l := 1)
      (EnvEqSb.nil (σ := Expr.bvar) WfCtx.nil) ($wfT TpEnvEqCtx.nil))
  let hvT : Q(ValEqTp (Axioms.empty Lean.Name) [] 1 $vT $eT) :=
    q(Eq.mp (congrArg (ValEqTp (Axioms.empty Lean.Name) [] 1 $vT)
      (congrFun (SynthLean.Expr.subst_bvar Lean.Name) $eT)) $hvT')
  let wft1 ← (checkTm (E := q(Axioms.empty Lean.Name)) q(Axioms.empty_wf Lean.Name) q([]) q(1) vT et1).run' {}
  let wft2 ← (checkTm (E := q(Axioms.empty Lean.Name)) q(Axioms.empty_wf Lean.Name) q([]) q(1) vT et2).run' {}
  let ⟨vt1, pft1⟩ ← (evalTmId q([]) et1).run' {}
  let ⟨vt2, pft2⟩ ← (evalTmId q([]) et2).run' {}
  let eq ← (equateTm q(0) vT vt1 vt2).run' {}
  let res : Q(SynthLean.EqTm (Axioms.empty Lean.Name) [] 1 $eT $et1 $et2) :=
    q($eq (E := Axioms.empty Lean.Name) (Γ := []) (l := 1) (T := $eT) (t := $et1) (u := $et2) rfl
      $hvT ($pft1 TpEnvEqCtx.nil ($wft1 TpEnvEqCtx.nil $hvT))
      ($pft2 TpEnvEqCtx.nil ($wft2 TpEnvEqCtx.nil $hvT)))
  let goal : Q(Prop) := q(SynthLean.EqTm (Axioms.empty Lean.Name) [] 1 $eTorig $et1orig $et2orig)
  return mkApp2 (mkConst ``id [Level.zero]) goal res

open Lean Elab Term Qq SynthLean in
local elab "prove_setUv₀₀_tp_eq" : term => do
  let v1 : Q(Val Lean.Name) ← Meta.whnf q(HoTT0.setUv₀₀.nfTp)
  let e2orig : Q(Expr Lean.Name) :=
    q(GroupoidModel.SetModel.SetUvCtx.setUv₀₀Expr
      (GroupoidModel.SetModel.SetUvCtx.toEquiv₀₀App2Expr HoTT0.Identity.toEquiv₀₀.val))
  let e2nf : Q(Expr Lean.Name) ← Meta.withTransparency .all <| Meta.reduce e2orig
  let wf2 ← (checkTp (E := q(Axioms.empty Lean.Name)) q(Axioms.empty_wf Lean.Name) q([]) q(1) e2nf).run' {}
  let ⟨v2, t2⟩ ← (evalTp q([]) e2nf).run' {}
  let eq ← (equateTp q(0) v1 v2).run' {}
  let t1 : Q(ValEqTp (Axioms.empty Lean.Name) [] 1 $v1 HoTT0.setUv₀₀.tp) :=
    (q(HoTT0.setUv₀₀.wf_nfTp) : Lean.Expr)
  let t2' : Q(ValEqTp (Axioms.empty Lean.Name) [] 1 $v2 (Expr.subst Expr.bvar $e2nf)) :=
    q($t2 (E := Axioms.empty Lean.Name) (Γ := []) (l := 1)
      (EnvEqSb.nil (σ := Expr.bvar) WfCtx.nil) ($wf2 TpEnvEqCtx.nil))
  let res : Q(Axioms.empty Lean.Name ∣ [] ⊢[1] HoTT0.setUv₀₀.tp ≡ Expr.subst Expr.bvar $e2nf) :=
    q($eq (E := Axioms.empty Lean.Name) (Γ := []) (l := 1)
      (T := HoTT0.setUv₀₀.tp) (U := Expr.subst Expr.bvar $e2nf) rfl $t1 $t2')
  let res' : Q(Axioms.empty Lean.Name ∣ [] ⊢[1] HoTT0.setUv₀₀.tp ≡ $e2nf) :=
    q(Eq.mp (congrArg (fun U => Axioms.empty Lean.Name ∣ [] ⊢[1] HoTT0.setUv₀₀.tp ≡ U)
      (congrFun (SynthLean.Expr.subst_bvar Lean.Name) $e2nf)) $res)
  let goal : Q(Prop) := q(Axioms.empty Lean.Name ∣ [] ⊢[1] HoTT0.setUv₀₀.tp ≡ $e2orig)
  return mkApp2 (mkConst ``id [Level.zero]) goal res'

open SynthLean CategoryTheory MonoidalCategory ChosenTerminal
open Model UnstructuredUniverse Interpretation GroupoidModel

/-- Definitional equality between `HoTT0.Identity.toEquiv₀₀.tp` and `SetUvCtx.toEquiv₀₀T₀Expr`,
kernel-checked via `equateTp`. -/
theorem toEquiv₀₀_tp_eq_nf :
    Axioms.empty Lean.Name ∣ [] ⊢[1]
      Identity.toEquiv₀₀.tp ≡ SetModel.SetUvCtx.toEquiv₀₀T₀Expr Lean.Name :=
  prove_toEquiv₀₀_tp_eq

/-- Definitional equality `fun A => (Identity.toEquiv₀₀ A A (refl A)).1 ≡ fun A (a : A) => a`,
kernel-checked via `equateTm`. -/
theorem toEquiv₀₀_refl_fst_eq_nf :
    Axioms.empty Lean.Name ∣ [] ⊢[1]
      SetModel.SetUvCtx.toEquivReflFstClosedExpr Identity.toEquiv₀₀.val ≡
      SetModel.SetUvCtx.idClosedExpr Lean.Name :
      SetModel.SetUvCtx.funAA₁ClosedExpr Lean.Name :=
  prove_toEquiv₀₀_refl_fst_eq

/-- Definitional equality between `HoTT0.setUv₀₀.tp` and its unfolded normal form
`SetUvCtx.setUv₀₀Expr (toEquiv₀₀App2Expr Identity.toEquiv₀₀.val)`, kernel-checked via `equateTp`. -/
theorem setUv₀₀_tp_eq_nf :
    Axioms.empty Lean.Name ∣ [] ⊢[1]
      setUv₀₀.tp ≡
        SetModel.SetUvCtx.setUv₀₀Expr (SetModel.SetUvCtx.toEquiv₀₀App2Expr Identity.toEquiv₀₀.val) :=
  prove_setUv₀₀_tp_eq

def setModelEmptyInterp : Interpretation Lean.Name SetModel.uHomSeq :=
  Interpretation.empty Lean.Name SetModel.uHomSeq

theorem setModelEmptyInterp_wf : setModelEmptyInterp.Wf (.empty _) where
  ax := by simp [Axioms.empty]

instance : Fact (setModelEmptyInterp.Wf (.empty _)) := ⟨setModelEmptyInterp_wf⟩

/-! ### `isGrpd₀_all` in `SetModel.uHomSeq` -/

abbrev setModel_isGrpd₀_all_tp : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[1].Ty :=
  setModelEmptyInterp.interpTy isGrpd₀_all.wf_tp

theorem setModel_isGrpd₀_all_tp_eq_T₀ :
    setModel_isGrpd₀_all_tp = SetModel.IsGrpdAllCtx.T₀ := by
  have h1 : setModel_isGrpd₀_all_tp = setModelEmptyInterp.interpTy isGrpd₀_all_tp_eq_nf.wf_right :=
    setModelEmptyInterp.interpTy_eq isGrpd₀_all_tp_eq_nf
  have h2 : setModelEmptyInterp.interpTy isGrpd₀_all_tp_eq_nf.wf_right = SetModel.IsGrpdAllCtx.T₀ :=
    Part.mem_unique (setModelEmptyInterp.interpTy_mem isGrpd₀_all_tp_eq_nf.wf_right)
      (SetModel.IsGrpdAllCtx.T₀_mem_ofType setModelEmptyInterp)
  exact h1.trans h2

def setModel_isGrpd₀_all_witness : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[1].Tm :=
  SetModel.IsGrpdAllCtx.isGrpd₀AllWitness

theorem setModel_isGrpd₀_all_witness_tp :
    setModel_isGrpd₀_all_witness ≫ SetModel.uHomSeq[1].tp = setModel_isGrpd₀_all_tp :=
  SetModel.IsGrpdAllCtx.isGrpd₀AllWitness_tp.trans setModel_isGrpd₀_all_tp_eq_T₀.symm

/-! ### `funext₀₀` in `SetModel.uHomSeq` -/

abbrev setModel_happly_sem : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[1].Tm :=
  setModelEmptyInterp.interpTm happly.wf_val

theorem setModel_happly_sem_tp :
    setModel_happly_sem ≫ SetModel.uHomSeq[1].tp = SetModel.FunextEquivCtx.happlyT₀ := by
  have htp : setModel_happly_sem ≫ SetModel.uHomSeq[1].tp = setModelEmptyInterp.interpTy happly.wf_tp :=
    setModelEmptyInterp.interpTm_tp happly.wf_val
  have h1 : setModelEmptyInterp.interpTy happly.wf_tp =
      setModelEmptyInterp.interpTy happly_tp_eq_nf.wf_right :=
    setModelEmptyInterp.interpTy_eq happly_tp_eq_nf
  have h2 : setModelEmptyInterp.interpTy happly_tp_eq_nf.wf_right = SetModel.FunextEquivCtx.happlyT₀ :=
    Part.mem_unique (setModelEmptyInterp.interpTy_mem happly_tp_eq_nf.wf_right)
      (SetModel.FunextEquivCtx.happlyT₀_mem_ofType setModelEmptyInterp)
  exact htp.trans (h1.trans h2)

abbrev setModel_funext₀₀_tp : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[1].Ty :=
  setModelEmptyInterp.interpTy funext₀₀.wf_tp

theorem setModel_funext₀₀_tp_eq_T₀ :
    setModel_funext₀₀_tp =
      SetModel.FunextEquivCtx.funext₀₀T₀
        (SetModel.FunextEquivCtx.happly₄OfClosed setModel_happly_sem setModel_happly_sem_tp)
        (SetModel.FunextEquivCtx.happly₄OfClosed_tp setModel_happly_sem setModel_happly_sem_tp) := by
  have h1 : setModel_funext₀₀_tp = setModelEmptyInterp.interpTy funext₀₀_tp_eq_nf.wf_right :=
    setModelEmptyInterp.interpTy_eq funext₀₀_tp_eq_nf
  have hmem := SetModel.FunextEquivCtx.happly₄OfClosed_mem setModelEmptyInterp setModel_happly_sem_tp
    (setModelEmptyInterp.interpTm_mem happly.wf_val)
  have h2 : setModelEmptyInterp.interpTy funext₀₀_tp_eq_nf.wf_right = _ :=
    Part.mem_unique (setModelEmptyInterp.interpTy_mem funext₀₀_tp_eq_nf.wf_right)
      (SetModel.FunextEquivCtx.funext₀₀T₀_mem_ofType setModelEmptyInterp
        (SetModel.FunextEquivCtx.happly₄OfClosed_tp setModel_happly_sem setModel_happly_sem_tp) hmem)
  exact h1.trans h2

def setModel_funext₀₀_witness : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[1].Tm :=
  SetModel.FunextEquivCtx.funext₀₀Witness
    (SetModel.FunextEquivCtx.happly₄OfClosed setModel_happly_sem setModel_happly_sem_tp)
    (SetModel.FunextEquivCtx.happly₄OfClosed_tp setModel_happly_sem setModel_happly_sem_tp)

theorem setModel_funext₀₀_witness_tp :
    setModel_funext₀₀_witness ≫ SetModel.uHomSeq[1].tp = setModel_funext₀₀_tp :=
  (SetModel.FunextEquivCtx.funext₀₀Witness_tp
    (SetModel.FunextEquivCtx.happly₄OfClosed setModel_happly_sem setModel_happly_sem_tp)
    (SetModel.FunextEquivCtx.happly₄OfClosed_tp setModel_happly_sem setModel_happly_sem_tp)).trans
    setModel_funext₀₀_tp_eq_T₀.symm

/-! ### `setUv₀₀` in `SetModel.uHomSeq` -/

abbrev setModel_toEquiv₀₀_sem : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[1].Tm :=
  setModelEmptyInterp.interpTm Identity.toEquiv₀₀.wf_val

theorem setModel_toEquiv₀₀_sem_tp :
    setModel_toEquiv₀₀_sem ≫ SetModel.uHomSeq[1].tp = SetModel.SetUvCtx.toEquiv₀₀T₀ := by
  have htp : setModel_toEquiv₀₀_sem ≫ SetModel.uHomSeq[1].tp =
      setModelEmptyInterp.interpTy Identity.toEquiv₀₀.wf_tp :=
    setModelEmptyInterp.interpTm_tp Identity.toEquiv₀₀.wf_val
  have h1 : setModelEmptyInterp.interpTy Identity.toEquiv₀₀.wf_tp =
      setModelEmptyInterp.interpTy toEquiv₀₀_tp_eq_nf.wf_right :=
    setModelEmptyInterp.interpTy_eq toEquiv₀₀_tp_eq_nf
  have h2 : setModelEmptyInterp.interpTy toEquiv₀₀_tp_eq_nf.wf_right = SetModel.SetUvCtx.toEquiv₀₀T₀ :=
    Part.mem_unique (setModelEmptyInterp.interpTy_mem toEquiv₀₀_tp_eq_nf.wf_right)
      (SetModel.SetUvCtx.toEquiv₀₀T₀_mem_ofType setModelEmptyInterp)
  exact htp.trans (h1.trans h2)

theorem setModel_toEquiv₀₀_refl :
    SetModel.SetUvCtx.SetUvReflHyp
      (SetModel.SetUvCtx.toEquiv₂OfClosed setModel_toEquiv₀₀_sem setModel_toEquiv₀₀_sem_tp)
      (SetModel.SetUvCtx.toEquiv₂OfClosed_tp setModel_toEquiv₀₀_sem setModel_toEquiv₀₀_sem_tp) := by
  have hmem : setModel_toEquiv₀₀_sem ∈
      setModelEmptyInterp.ofTerm SetModel.SetUvCtx.Γ₀ 1 Identity.toEquiv₀₀.val :=
    setModelEmptyInterp.interpTm_mem Identity.toEquiv₀₀.wf_val
  have heq : setModelEmptyInterp.ofTerm SetModel.SetUvCtx.Γ₀ 1
        (SetModel.SetUvCtx.toEquivReflFstClosedExpr Identity.toEquiv₀₀.val) =
      setModelEmptyInterp.ofTerm SetModel.SetUvCtx.Γ₀ 1
        (SetModel.SetUvCtx.idClosedExpr Lean.Name) := by
    have hL := setModelEmptyInterp.interpTm_mem toEquiv₀₀_refl_fst_eq_nf.wf_left
    have hR := setModelEmptyInterp.interpTm_mem toEquiv₀₀_refl_fst_eq_nf.wf_right
    have hEq := setModelEmptyInterp.interpTm_eq toEquiv₀₀_refl_fst_eq_nf
    exact (Part.eq_some_iff.mpr hL).trans ((congrArg Part.some hEq).trans (Part.eq_some_iff.mpr hR).symm)
  exact SetModel.SetUvCtx.toEquivReflFst_of_closed_eq setModelEmptyInterp setModel_toEquiv₀₀_sem_tp hmem heq

abbrev setModel_setUv₀₀_tp : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[1].Ty :=
  setModelEmptyInterp.interpTy setUv₀₀.wf_tp

theorem setModel_setUv₀₀_tp_eq_T₀ :
    setModel_setUv₀₀_tp =
      SetModel.SetUvCtx.setUv₀₀T₀
        (SetModel.SetUvCtx.toEquiv₂OfClosed setModel_toEquiv₀₀_sem setModel_toEquiv₀₀_sem_tp)
        (SetModel.SetUvCtx.toEquiv₂OfClosed_tp setModel_toEquiv₀₀_sem setModel_toEquiv₀₀_sem_tp) := by
  have h1 : setModel_setUv₀₀_tp = setModelEmptyInterp.interpTy setUv₀₀_tp_eq_nf.wf_right :=
    setModelEmptyInterp.interpTy_eq setUv₀₀_tp_eq_nf
  have hmem := SetModel.SetUvCtx.toEquiv₂OfClosed_mem setModelEmptyInterp setModel_toEquiv₀₀_sem_tp
    (setModelEmptyInterp.interpTm_mem Identity.toEquiv₀₀.wf_val)
  have h2 : setModelEmptyInterp.interpTy setUv₀₀_tp_eq_nf.wf_right = _ :=
    Part.mem_unique (setModelEmptyInterp.interpTy_mem setUv₀₀_tp_eq_nf.wf_right)
      (SetModel.SetUvCtx.setUv₀₀T₀_mem_ofType setModelEmptyInterp
        (SetModel.SetUvCtx.toEquiv₂OfClosed_tp setModel_toEquiv₀₀_sem setModel_toEquiv₀₀_sem_tp) hmem)
  exact h1.trans h2

/-- Closed semantic witness for `HoTT0.setUv₀₀` in `SetModel.uHomSeq`. -/
def setModel_setUv₀₀_witness : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[1].Tm :=
  SetModel.SetUvCtx.setUv₀₀Witness
    (SetModel.SetUvCtx.toEquiv₂OfClosed setModel_toEquiv₀₀_sem setModel_toEquiv₀₀_sem_tp)
    (SetModel.SetUvCtx.toEquiv₂OfClosed_tp setModel_toEquiv₀₀_sem setModel_toEquiv₀₀_sem_tp)
    setModel_toEquiv₀₀_refl

theorem setModel_setUv₀₀_witness_tp :
    setModel_setUv₀₀_witness ≫ SetModel.uHomSeq[1].tp = setModel_setUv₀₀_tp :=
  (SetModel.SetUvCtx.setUv₀₀Witness_tp
    (SetModel.SetUvCtx.toEquiv₂OfClosed setModel_toEquiv₀₀_sem setModel_toEquiv₀₀_sem_tp)
    (SetModel.SetUvCtx.toEquiv₂OfClosed_tp setModel_toEquiv₀₀_sem setModel_toEquiv₀₀_sem_tp)
    setModel_toEquiv₀₀_refl).trans setModel_setUv₀₀_tp_eq_T₀.symm

/-! ### Joint soundness of `{isGrpd₀_all, funext₀₀, setUv₀₀}` in `SetModel.uHomSeq` -/

/-- Set-univalent groupoid interpretation witnessing all three `HoTT0` axioms:
`HoTT0.isGrpd₀_all`, `HoTT0.funext₀₀`, and `HoTT0.setUv₀₀`. -/
def setModelHott₀Interp : Interpretation Lean.Name SetModel.uHomSeq where
  ax := fun
    | ``isGrpd₀_all, 1, _ => some setModel_isGrpd₀_all_witness
    | ``funext₀₀, 1, _ => some setModel_funext₀₀_witness
    | ``setUv₀₀, 1, _ => some setModel_setUv₀₀_witness
    | _, _, _ => none

/-- Combined axiom environment containing all three `HoTT0` axioms:
`HoTT0.funext₀₀`, `HoTT0.isGrpd₀_all`, and `HoTT0.setUv₀₀`. -/
def hott₀AllAxioms : Axioms Lean.Name :=
  hott₀BothAxioms.snoc setUv₀₀.l setUv₀₀.name setUv₀₀.tp
    setUv₀₀.wf_tp.le_univMax setUv₀₀.wf_tp.isClosed

theorem setModelHott₀Interp_wf_of_mem {E : Axioms Lean.Name}
    (hE : ∀ c Al, E c = some Al →
      (c = ``isGrpd₀_all ∧ Al.1 = (isGrpd₀_all.tp, 1)) ∨
      (c = ``funext₀₀ ∧ Al.1 = (funext₀₀.tp, 1)) ∨
      (c = ``setUv₀₀ ∧ Al.1 = (setUv₀₀.tp, 1))) :
    setModelHott₀Interp.Wf E where
  ax := by
    intro c Al eq
    rcases hE c Al eq with ⟨hc, hAl⟩ | ⟨hc, hAl⟩ | ⟨hc, hAl⟩
    · subst hc
      obtain ⟨⟨T, l⟩, hcl⟩ := Al
      cases hAl
      refine ⟨setModel_isGrpd₀_all_witness, rfl, setModel_isGrpd₀_all_tp, ?_,
        setModel_isGrpd₀_all_witness_tp⟩
      exact setModelEmptyInterp.ofType_of_ax_le (fun _ _ _ _ h => by cases h)
        (setModelEmptyInterp.interpTy_mem isGrpd₀_all.wf_tp)
    · subst hc
      obtain ⟨⟨T, l⟩, hcl⟩ := Al
      cases hAl
      refine ⟨setModel_funext₀₀_witness, rfl, setModel_funext₀₀_tp, ?_,
        setModel_funext₀₀_witness_tp⟩
      exact setModelEmptyInterp.ofType_of_ax_le (fun _ _ _ _ h => by cases h)
        (setModelEmptyInterp.interpTy_mem funext₀₀.wf_tp)
    · subst hc
      obtain ⟨⟨T, l⟩, hcl⟩ := Al
      cases hAl
      refine ⟨setModel_setUv₀₀_witness, rfl, setModel_setUv₀₀_tp, ?_,
        setModel_setUv₀₀_witness_tp⟩
      exact setModelEmptyInterp.ofType_of_ax_le (fun _ _ _ _ h => by cases h)
        (setModelEmptyInterp.interpTy_mem setUv₀₀.wf_tp)

/-- Joint soundness of `{HoTT0.isGrpd₀_all, HoTT0.funext₀₀, HoTT0.setUv₀₀}`
in `GroupoidModel.SetModel.uHomSeq`. -/
theorem setModelHott₀Interp_wf_all : setModelHott₀Interp.Wf hott₀AllAxioms :=
  setModelHott₀Interp_wf_of_mem fun c Al eq => by
    unfold hott₀AllAxioms hott₀BothAxioms CheckedAx.snocAxioms Axioms.snoc at eq
    split_ifs at eq with h1 h2 h3
    · cases eq; exact Or.inr (Or.inr ⟨h1, rfl⟩)
    · cases eq; exact Or.inl ⟨h2, rfl⟩
    · cases eq; exact Or.inr (Or.inl ⟨h3, rfl⟩)
    · cases eq

theorem setModelHott₀Interp_wf_isGrpd₀_all : setModelHott₀Interp.Wf isGrpd₀_all.snocAxioms :=
  setModelHott₀Interp_wf_of_mem fun c Al eq => by
    unfold CheckedAx.snocAxioms Axioms.snoc at eq
    split_ifs at eq with h1
    · cases eq; exact Or.inl ⟨h1, rfl⟩
    · cases eq

theorem setModelHott₀Interp_wf_funext₀₀ : setModelHott₀Interp.Wf funext₀₀.snocAxioms :=
  setModelHott₀Interp_wf_of_mem fun c Al eq => by
    unfold CheckedAx.snocAxioms Axioms.snoc at eq
    split_ifs at eq with h1
    · cases eq; exact Or.inr (Or.inl ⟨h1, rfl⟩)
    · cases eq

theorem setModelHott₀Interp_wf_setUv₀₀ : setModelHott₀Interp.Wf setUv₀₀.snocAxioms :=
  setModelHott₀Interp_wf_of_mem fun c Al eq => by
    unfold CheckedAx.snocAxioms Axioms.snoc at eq
    split_ifs at eq with h1
    · cases eq; exact Or.inr (Or.inr ⟨h1, rfl⟩)
    · cases eq

instance : Fact (setModelHott₀Interp.Wf hott₀AllAxioms) := ⟨setModelHott₀Interp_wf_all⟩
instance : Fact (setModelHott₀Interp.Wf isGrpd₀_all.snocAxioms) := ⟨setModelHott₀Interp_wf_isGrpd₀_all⟩
instance : Fact (setModelHott₀Interp.Wf funext₀₀.snocAxioms) := ⟨setModelHott₀Interp_wf_funext₀₀⟩
instance : Fact (setModelHott₀Interp.Wf setUv₀₀.snocAxioms) := ⟨setModelHott₀Interp_wf_setUv₀₀⟩

/-- Semantic readout witnesses for all three axioms in `SetModel.uHomSeq`. -/
example : setModelHott₀Interp.interpTm isGrpd₀_all.wf_val = setModel_isGrpd₀_all_witness := by
  unfold Interpretation.interpTm Interpretation.ofTerm CheckedAx.val setModelHott₀Interp isGrpd₀_all
  simp only [Part.pure_eq_some, Part.get_some]
  conv => rhs; rw [← Category.id_comp setModel_isGrpd₀_all_witness]
  congr 1

example : setModelHott₀Interp.interpTm funext₀₀.wf_val = setModel_funext₀₀_witness := by
  unfold Interpretation.interpTm Interpretation.ofTerm CheckedAx.val setModelHott₀Interp funext₀₀
  simp only [Part.pure_eq_some, Part.get_some]
  conv => rhs; rw [← Category.id_comp setModel_funext₀₀_witness]
  congr 1

example : setModelHott₀Interp.interpTm setUv₀₀.wf_val = setModel_setUv₀₀_witness := by
  unfold Interpretation.interpTm Interpretation.ofTerm CheckedAx.val setModelHott₀Interp setUv₀₀
  simp only [Part.pure_eq_some, Part.get_some]
  conv => rhs; rw [← Category.id_comp setModel_setUv₀₀_witness]
  congr 1

end SetModelSemantics
