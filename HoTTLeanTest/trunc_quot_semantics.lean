import HoTTLeanTest.circle_semantics
import HoTTLeanTest.trunc_quot
import HoTTLean.Groupoids.SetModelQuotBridgeInd

/-!
# End-to-End Compilation of Propositional Truncation & Set Quotients into `GroupoidModel.SetModel.uHomSeq`

Establishes joint soundness of all **23 axioms simultaneously** in `GroupoidModel.SetModel.uHomSeq`:
- the 3 core `HoTT0` axioms (`isGrpd₀_all`, `funext₀₀`, `setUv₀₀`),
- `funext₀₁` and the 8 circle axioms (`S1`, `S1.base`, `S1.loop`, `S1.rec₁`, `S1.rec₁_base`,
  `S1.rec₁_loop`, `S1.ind₁`, `S1.ind₁_base`),
- the 4 propositional truncation axioms (`Trunc`, `Trunc.mk`, `Trunc.isProp`, `Trunc.rec₀`), and
- the 7 set quotient axioms (`SetQuot`, `SetQuot.mk`, `SetQuot.sound`, `SetQuot.isSet`,
  `SetQuot.rec₀`, `SetQuot.rec₀_mk`, `SetQuot.indProp`),

while keeping `CircleSemantics.circleSetModelInterp_wf_all` and `setModelHott₀Interp_wf_all`
untouched as regression invariants.

Compiles the flagship synthetic theorems (`Trunc.univProp`, `SetQuot.univProp`,
`aligned_eq_in_quot`, `invariant_descends`, `invariant_descends_mk`, and
`isEquiv₀₀_quot_transport`) into verified semantic morphisms in
`GroupoidModel.SetModel.uHomSeq` via `interpTm` / `interpTm_tp`.
-/

noncomputable section

namespace HoTT0
namespace TruncQuotSemantics

open SynthLean CategoryTheory MonoidalCategory ChosenTerminal
open Model UnstructuredUniverse Interpretation
open GroupoidModel GroupoidModel.SetModel
open GroupoidModel.SetModel.CircleBridge
open GroupoidModel.SetModel.TruncBridge
open GroupoidModel.SetModel.QuotBridge
open HoTT0.CircleSemantics

private lemma axioms_snoc_eq_some {E : Axioms Lean.Name} {l : Nat} {c₀ : Lean.Name}
    {T : SynthLean.Expr Lean.Name} {hl : l ≤ univMax} {hcl : T.isClosed 0 = true}
    {c : Lean.Name} {Al} (h : E.snoc l c₀ T hl hcl c = some Al) :
    (c = c₀ ∧ Al.1 = (T, l)) ∨ E c = some Al := by
  simp only [Axioms.snoc] at h
  by_cases hc : c = c₀
  · simp only [hc, ↓reduceIte] at h; cases h; exact Or.inl ⟨hc, rfl⟩
  · simp only [hc, ↓reduceIte] at h; exact Or.inr h

/-! ## 1. Full 23-Axiom `SetModel` Interpretation -/

/-- Set-univalent groupoid interpretation witnessing all 23 axioms simultaneously
(3 `HoTT0` + 9 `S1`/`funext₀₁` + 4 `Trunc` + 7 `SetQuot`) in `GroupoidModel.SetModel.uHomSeq`. -/
def hott0FullSetModelInterp : Interpretation Lean.Name SetModel.uHomSeq where
  ax := fun c l hl =>
    match circleSetModelInterp.ax c l hl with
    | some w => some w
    | none =>
      match c, l with
      | ``Trunc, 1 => some truncWitness
      | ``Trunc.mk, 1 => some truncMkWitness
      | ``Trunc.isProp, 1 => some truncIsPropWitness
      | ``Trunc.rec₀, 1 => some truncRecWitness
      | ``SetQuot, 1 => some quotWitness
      | ``SetQuot.mk, 1 => some quotMkWitness
      | ``SetQuot.sound, 1 => some quotSoundWitness
      | ``SetQuot.isSet, 1 => some quotIsSetWitness
      | ``SetQuot.rec₀, 1 => some quotRecWitness
      | ``SetQuot.rec₀_mk, 1 => some quotRecMkWitness
      | ``SetQuot.indProp, 1 => some quotIndPropWitness
      | _, _ => none

private lemma circleInterp_ax_le :
    ∀ c l hl w, circleSetModelInterp.ax c l hl = some w →
      hott0FullSetModelInterp.ax c l hl = some w := by
  intro c l hl w h
  simp only [hott0FullSetModelInterp, h]

/-! ## 2. Syntactic Well-Formedness of Each New Axiom's Dependency Environment -/

private lemma wf_env_Trunc_mk : (axEnv HoTT0.Trunc.mk).Wf :=
  Trunc.wf_snocAxioms (Axioms.empty_wf Lean.Name)

private lemma wf_env_Trunc_isProp : (axEnv HoTT0.Trunc.isProp).Wf :=
  wf_env_Trunc_mk

private lemma wf_env_Trunc_rec₀ : (axEnv HoTT0.Trunc.rec₀).Wf :=
  wf_env_Trunc_mk

private lemma wf_env_SetQuot_mk : (axEnv HoTT0.SetQuot.mk).Wf :=
  SetQuot.wf_snocAxioms (Axioms.empty_wf Lean.Name)

private lemma wf_env_SetQuot_sound : (axEnv HoTT0.SetQuot.sound).Wf :=
  SetQuot.mk.wf_snocAxioms wf_env_SetQuot_mk

private lemma wf_env_SetQuot_isSet : (axEnv HoTT0.SetQuot.isSet).Wf :=
  wf_env_SetQuot_mk

private lemma wf_env_SetQuot_rec₀ : (axEnv HoTT0.SetQuot.rec₀).Wf :=
  wf_env_SetQuot_mk

private lemma wf_env_SetQuot_rec₀_mk : (axEnv HoTT0.SetQuot.rec₀_mk).Wf := by
  intro c Al eq
  obtain ⟨⟨T, l⟩, _⟩ := Al
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    exact SetQuot.mk.wf_tp.of_axioms_le fun d Al' hd => by
      obtain ⟨⟨T', l'⟩, _⟩ := Al'
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, SetQuot, SetQuot.mk, SetQuot.rec₀]
      · cases hd
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    exact SetQuot.rec₀.wf_tp.of_axioms_le fun d Al' hd => by
      obtain ⟨⟨T', l'⟩, _⟩ := Al'
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, SetQuot, SetQuot.mk, SetQuot.rec₀]
      · cases hd
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h; exact SetQuot.wf_tp.of_axioms_le (Axioms.empty_le _)
  · cases eq

private lemma wf_env_SetQuot_indProp : (axEnv HoTT0.SetQuot.indProp).Wf :=
  wf_env_SetQuot_sound

/-! ## 3. Kernel-Checked Definitional Equality of All 11 New Axiom Types -/

open Lean Elab Term Qq SynthLean in
local elab "prove_ax_tp_eq" axStx:term:max wfStx:term:max eTargetStx:term:max : term => do
  let ax ← elabTerm axStx none
  let axTy : Q(Type) ← Meta.whnf (← Meta.inferType ax)
  let ~q(@CheckedAx Lean.Name $E) := axTy | throwError "expected CheckedAx Lean.Name, got {axTy}"
  let wfE : Q(Axioms.Wf $E) ← elabTerm wfStx (some q(Axioms.Wf $E))
  let lExpr : Q(Nat) ← Meta.withTransparency .all <| Meta.reduce (← Meta.mkAppM ``CheckedAx.l #[ax])
  let tp : Q(Expr Lean.Name) ← Meta.mkAppM ``CheckedAx.tp #[ax]
  let v1 : Q(Val Lean.Name) ← Meta.whnf (← Meta.mkAppM ``CheckedAx.nfTp #[ax])
  let t1 : Q(ValEqTp $E [] $lExpr $v1 $tp) ← Meta.mkAppM ``CheckedAx.wf_nfTp #[ax]
  let e2orig : Q(Expr Lean.Name) ← elabTerm eTargetStx (some q(Expr Lean.Name))
  let e2nf : Q(Expr Lean.Name) ← Meta.withTransparency .all <| Meta.reduce e2orig
  let wf2 ← (checkTp (E := E) wfE q([]) lExpr e2nf).run' {}
  let ⟨v2, t2⟩ ← (evalTp q([]) e2nf).run' {}
  let eq ← (equateTp q(0) v1 v2).run' {}
  let t2' : Q(ValEqTp $E [] $lExpr $v2 (Expr.subst Expr.bvar $e2nf)) :=
    q($t2 (E := $E) (Γ := []) (l := $lExpr)
      (EnvEqSb.nil (σ := Expr.bvar) WfCtx.nil) ($wf2 TpEnvEqCtx.nil))
  let res : Q(EqTp $E [] $lExpr $tp (Expr.subst Expr.bvar $e2nf)) :=
    q($eq (E := $E) (Γ := []) (l := $lExpr)
      (T := $tp) (U := Expr.subst Expr.bvar $e2nf) rfl $t1 $t2')
  let res' : Q(EqTp $E [] $lExpr $tp $e2nf) :=
    q(Eq.mp (congrArg (fun U => EqTp $E [] $lExpr $tp U)
      (congrFun (SynthLean.Expr.subst_bvar Lean.Name) $e2nf)) $res)
  let goal : Q(Prop) := q(EqTp $E [] $lExpr $tp $e2orig)
  return mkApp2 (mkConst ``id [Level.zero]) goal res'

theorem Trunc_tp_eq_nf :
    axEnv HoTT0.Trunc ∣ [] ⊢[1] Trunc.tp ≡ truncExpr Lean.Name :=
  prove_ax_tp_eq HoTT0.Trunc (Axioms.empty_wf Lean.Name) (truncExpr Lean.Name)

theorem Trunc_mk_tp_eq_nf :
    axEnv HoTT0.Trunc.mk ∣ [] ⊢[1] Trunc.mk.tp ≡ truncMkExpr ``Trunc :=
  prove_ax_tp_eq HoTT0.Trunc.mk wf_env_Trunc_mk (truncMkExpr ``Trunc)

theorem Trunc_isProp_tp_eq_nf :
    axEnv HoTT0.Trunc.isProp ∣ [] ⊢[1] Trunc.isProp.tp ≡ truncIsPropExpr ``Trunc :=
  prove_ax_tp_eq HoTT0.Trunc.isProp wf_env_Trunc_isProp (truncIsPropExpr ``Trunc)

theorem Trunc_rec₀_tp_eq_nf :
    axEnv HoTT0.Trunc.rec₀ ∣ [] ⊢[1] Trunc.rec₀.tp ≡ truncRecExpr ``Trunc :=
  prove_ax_tp_eq HoTT0.Trunc.rec₀ wf_env_Trunc_rec₀ (truncRecExpr ``Trunc)

theorem SetQuot_tp_eq_nf :
    axEnv HoTT0.SetQuot ∣ [] ⊢[1] SetQuot.tp ≡ quotExpr Lean.Name :=
  prove_ax_tp_eq HoTT0.SetQuot (Axioms.empty_wf Lean.Name) (quotExpr Lean.Name)

theorem SetQuot_mk_tp_eq_nf :
    axEnv HoTT0.SetQuot.mk ∣ [] ⊢[1] SetQuot.mk.tp ≡ quotMkExpr ``SetQuot :=
  prove_ax_tp_eq HoTT0.SetQuot.mk wf_env_SetQuot_mk (quotMkExpr ``SetQuot)

theorem SetQuot_sound_tp_eq_nf :
    axEnv HoTT0.SetQuot.sound ∣ [] ⊢[1] SetQuot.sound.tp ≡ quotSoundExpr ``SetQuot ``SetQuot.mk :=
  prove_ax_tp_eq HoTT0.SetQuot.sound wf_env_SetQuot_sound (quotSoundExpr ``SetQuot ``SetQuot.mk)

theorem SetQuot_isSet_tp_eq_nf :
    axEnv HoTT0.SetQuot.isSet ∣ [] ⊢[1] SetQuot.isSet.tp ≡ quotIsSetExpr ``SetQuot :=
  prove_ax_tp_eq HoTT0.SetQuot.isSet wf_env_SetQuot_isSet (quotIsSetExpr ``SetQuot)

theorem SetQuot_rec₀_tp_eq_nf :
    axEnv HoTT0.SetQuot.rec₀ ∣ [] ⊢[1] SetQuot.rec₀.tp ≡ quotRecExpr ``SetQuot :=
  prove_ax_tp_eq HoTT0.SetQuot.rec₀ wf_env_SetQuot_rec₀ (quotRecExpr ``SetQuot)

theorem SetQuot_rec₀_mk_tp_eq_nf :
    axEnv HoTT0.SetQuot.rec₀_mk ∣ [] ⊢[1]
      SetQuot.rec₀_mk.tp ≡ quotRecMkExpr ``SetQuot ``SetQuot.mk ``SetQuot.rec₀ SetQuot.rec₀.tp :=
  prove_ax_tp_eq HoTT0.SetQuot.rec₀_mk wf_env_SetQuot_rec₀_mk
    (quotRecMkExpr ``SetQuot ``SetQuot.mk ``SetQuot.rec₀ SetQuot.rec₀.tp)

theorem SetQuot_indProp_tp_eq_nf :
    axEnv HoTT0.SetQuot.indProp ∣ [] ⊢[1] SetQuot.indProp.tp ≡ quotIndPropExpr ``SetQuot ``SetQuot.mk :=
  prove_ax_tp_eq HoTT0.SetQuot.indProp wf_env_SetQuot_indProp (quotIndPropExpr ``SetQuot ``SetQuot.mk)

/-! ## 4. Staged Well-Formedness & 23-Axiom Joint Soundness -/

private lemma fullInterp_mem_of_eqTp {E : Axioms Lean.Name}
    (hE : hott0FullSetModelInterp.Wf E)
    {l : Nat} {hl : l < SetModel.uHomSeq.length + 1}
    {T₁ T₂ : SynthLean.Expr Lean.Name} (heq : E ∣ [] ⊢[l] T₁ ≡ T₂)
    {sT : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[l].Ty}
    (hmem : sT ∈ hott0FullSetModelInterp.ofType SetModel.uHomSeq.nilCObj l T₂ hl) :
    sT ∈ hott0FullSetModelInterp.ofType SetModel.uHomSeq.nilCObj l T₁ hl := by
  have : Fact (hott0FullSetModelInterp.Wf E) := ⟨hE⟩
  have h1 : hott0FullSetModelInterp.interpTy heq.wf_left =
      hott0FullSetModelInterp.interpTy heq.wf_right :=
    hott0FullSetModelInterp.interpTy_eq heq
  have h2 : hott0FullSetModelInterp.interpTy heq.wf_right = sT :=
    Part.mem_unique (hott0FullSetModelInterp.interpTy_mem heq.wf_right) hmem
  exact (h1.trans h2) ▸ hott0FullSetModelInterp.interpTy_mem heq.wf_left

private lemma hott0FullSetModelInterp_wf_empty :
    hott0FullSetModelInterp.Wf (Axioms.empty Lean.Name) :=
  ⟨by simp [Axioms.empty]⟩

private lemma hott0FullSetModelInterp_wf_Trunc_mk :
    hott0FullSetModelInterp.Wf (axEnv HoTT0.Trunc.mk) := by
  constructor
  rintro c ⟨⟨A, l⟩, _⟩ eq
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    refine ⟨truncWitness, rfl, truncWitness ≫ SetModel.uHomSeq[1].tp,
      fullInterp_mem_of_eqTp hott0FullSetModelInterp_wf_empty Trunc_tp_eq_nf
        (truncWitness_mem_ofType hott0FullSetModelInterp), rfl⟩
  · cases eq

private lemma hott0FullSetModelInterp_wf_SetQuot_mk :
    hott0FullSetModelInterp.Wf (axEnv HoTT0.SetQuot.mk) := by
  constructor
  rintro c ⟨⟨A, l⟩, _⟩ eq
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    refine ⟨quotWitness, rfl, quotWitness ≫ SetModel.uHomSeq[1].tp,
      fullInterp_mem_of_eqTp hott0FullSetModelInterp_wf_empty SetQuot_tp_eq_nf
        (quotWitness_mem_ofType hott0FullSetModelInterp), rfl⟩
  · cases eq

private lemma hott0FullSetModelInterp_wf_SetQuot_sound :
    hott0FullSetModelInterp.Wf (axEnv HoTT0.SetQuot.sound) := by
  constructor
  rintro c ⟨⟨A, l⟩, _⟩ eq
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    refine ⟨quotMkWitness, rfl, quotMkWitness ≫ SetModel.uHomSeq[1].tp,
      fullInterp_mem_of_eqTp hott0FullSetModelInterp_wf_SetQuot_mk SetQuot_mk_tp_eq_nf
        (quotMkWitness_mem_ofType hott0FullSetModelInterp rfl), rfl⟩
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    refine ⟨quotWitness, rfl, quotWitness ≫ SetModel.uHomSeq[1].tp,
      fullInterp_mem_of_eqTp hott0FullSetModelInterp_wf_empty SetQuot_tp_eq_nf
        (quotWitness_mem_ofType hott0FullSetModelInterp), rfl⟩
  · cases eq

private lemma hott0FullSetModelInterp_wf_SetQuot_rec₀_mk :
    hott0FullSetModelInterp.Wf (axEnv HoTT0.SetQuot.rec₀_mk) := by
  constructor
  rintro c ⟨⟨A, l⟩, _⟩ eq
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    refine ⟨quotMkWitness, rfl, quotMkWitness ≫ SetModel.uHomSeq[1].tp,
      fullInterp_mem_of_eqTp hott0FullSetModelInterp_wf_SetQuot_mk SetQuot_mk_tp_eq_nf
        (quotMkWitness_mem_ofType hott0FullSetModelInterp rfl), rfl⟩
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    refine ⟨quotRecWitness, rfl, quotRecWitness ≫ SetModel.uHomSeq[1].tp,
      fullInterp_mem_of_eqTp hott0FullSetModelInterp_wf_SetQuot_mk SetQuot_rec₀_tp_eq_nf
        (quotRecWitness_mem_ofType hott0FullSetModelInterp rfl), rfl⟩
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    refine ⟨quotWitness, rfl, quotWitness ≫ SetModel.uHomSeq[1].tp,
      fullInterp_mem_of_eqTp hott0FullSetModelInterp_wf_empty SetQuot_tp_eq_nf
        (quotWitness_mem_ofType hott0FullSetModelInterp), rfl⟩
  · cases eq

private lemma hott0Full_rec₀_mk_mem :
    quotRecMkWitness ≫ SetModel.uHomSeq[1].tp ∈
      hott0FullSetModelInterp.ofType SetModel.uHomSeq.nilCObj 1 SetQuot.rec₀_mk.tp h1len :=
  fullInterp_mem_of_eqTp hott0FullSetModelInterp_wf_SetQuot_rec₀_mk SetQuot_rec₀_mk_tp_eq_nf
    (quotRecMkWitness_mem_ofType hott0FullSetModelInterp SetQuot.rec₀.wf_tp.isClosed rfl rfl rfl)

set_option maxHeartbeats 600000 in
/-- Unified soundness for any axiom environment over all **23 axioms** in `SetModel.uHomSeq`. -/
theorem hott0FullSetModelInterp_wf_of_mem {E : Axioms Lean.Name}
    (hE : ∀ c Al, E c = some Al →
      (c = isGrpd₀_all.name ∧ Al.1 = (isGrpd₀_all.tp, isGrpd₀_all.l)) ∨
      (c = funext₀₀.name ∧ Al.1 = (funext₀₀.tp, funext₀₀.l)) ∨
      (c = setUv₀₀.name ∧ Al.1 = (setUv₀₀.tp, setUv₀₀.l)) ∨
      (c = funext₀₁.name ∧ Al.1 = (funext₀₁.tp, funext₀₁.l)) ∨
      (c = S1.name ∧ Al.1 = (S1.tp, S1.l)) ∨
      (c = S1.base.name ∧ Al.1 = (S1.base.tp, S1.base.l)) ∨
      (c = S1.loop.name ∧ Al.1 = (S1.loop.tp, S1.loop.l)) ∨
      (c = S1.rec₁.name ∧ Al.1 = (S1.rec₁.tp, S1.rec₁.l)) ∨
      (c = S1.rec₁_base.name ∧ Al.1 = (S1.rec₁_base.tp, S1.rec₁_base.l)) ∨
      (c = S1.rec₁_loop.name ∧ Al.1 = (S1.rec₁_loop.tp, S1.rec₁_loop.l)) ∨
      (c = S1.ind₁.name ∧ Al.1 = (S1.ind₁.tp, S1.ind₁.l)) ∨
      (c = S1.ind₁_base.name ∧ Al.1 = (S1.ind₁_base.tp, S1.ind₁_base.l)) ∨
      (c = Trunc.name ∧ Al.1 = (Trunc.tp, Trunc.l)) ∨
      (c = Trunc.mk.name ∧ Al.1 = (Trunc.mk.tp, Trunc.mk.l)) ∨
      (c = Trunc.isProp.name ∧ Al.1 = (Trunc.isProp.tp, Trunc.isProp.l)) ∨
      (c = Trunc.rec₀.name ∧ Al.1 = (Trunc.rec₀.tp, Trunc.rec₀.l)) ∨
      (c = SetQuot.name ∧ Al.1 = (SetQuot.tp, SetQuot.l)) ∨
      (c = SetQuot.mk.name ∧ Al.1 = (SetQuot.mk.tp, SetQuot.mk.l)) ∨
      (c = SetQuot.sound.name ∧ Al.1 = (SetQuot.sound.tp, SetQuot.sound.l)) ∨
      (c = SetQuot.isSet.name ∧ Al.1 = (SetQuot.isSet.tp, SetQuot.isSet.l)) ∨
      (c = SetQuot.rec₀.name ∧ Al.1 = (SetQuot.rec₀.tp, SetQuot.rec₀.l)) ∨
      (c = SetQuot.rec₀_mk.name ∧ Al.1 = (SetQuot.rec₀_mk.tp, SetQuot.rec₀_mk.l)) ∨
      (c = SetQuot.indProp.name ∧ Al.1 = (SetQuot.indProp.tp, SetQuot.indProp.l))) :
    hott0FullSetModelInterp.Wf E := by
  have liftCircle : ∀ {c A l hl},
      (∃ sc, circleSetModelInterp.ax c l hl = some sc ∧
        ∃ sA ∈ circleSetModelInterp.ofType SetModel.uHomSeq.nilCObj l A hl,
          sc ≫ SetModel.uHomSeq[l].tp = sA) →
      ∃ sc, hott0FullSetModelInterp.ax c l hl = some sc ∧
        ∃ sA ∈ hott0FullSetModelInterp.ofType SetModel.uHomSeq.nilCObj l A hl,
          sc ≫ SetModel.uHomSeq[l].tp = sA := by
    rintro c A l hl ⟨w, hax, sA, hmem, htp⟩
    exact ⟨w, circleInterp_ax_le c l hl w hax, sA,
      circleSetModelInterp.ofType_of_ax_le circleInterp_ax_le hmem, htp⟩
  have liftCircleAx : ∀ (c : Lean.Name) (A : Expr Lean.Name) (l : Nat)
      {hcl : A.isClosed 0 = true} {hl : l ≤ univMax} {hl' : l < SetModel.uHomSeq.length + 1},
      ((c = isGrpd₀_all.name ∧ (A, l) = (isGrpd₀_all.tp, isGrpd₀_all.l)) ∨
       (c = funext₀₀.name ∧ (A, l) = (funext₀₀.tp, funext₀₀.l)) ∨
       (c = setUv₀₀.name ∧ (A, l) = (setUv₀₀.tp, setUv₀₀.l)) ∨
       (c = funext₀₁.name ∧ (A, l) = (funext₀₁.tp, funext₀₁.l)) ∨
       (c = S1.name ∧ (A, l) = (S1.tp, S1.l)) ∨
       (c = S1.base.name ∧ (A, l) = (S1.base.tp, S1.base.l)) ∨
       (c = S1.loop.name ∧ (A, l) = (S1.loop.tp, S1.loop.l)) ∨
       (c = S1.rec₁.name ∧ (A, l) = (S1.rec₁.tp, S1.rec₁.l)) ∨
       (c = S1.rec₁_base.name ∧ (A, l) = (S1.rec₁_base.tp, S1.rec₁_base.l)) ∨
       (c = S1.rec₁_loop.name ∧ (A, l) = (S1.rec₁_loop.tp, S1.rec₁_loop.l)) ∨
       (c = S1.ind₁.name ∧ (A, l) = (S1.ind₁.tp, S1.ind₁.l)) ∨
       (c = S1.ind₁_base.name ∧ (A, l) = (S1.ind₁_base.tp, S1.ind₁_base.l))) →
      ∃ sc, hott0FullSetModelInterp.ax c l hl' = some sc ∧
        ∃ sA ∈ hott0FullSetModelInterp.ofType SetModel.uHomSeq.nilCObj l A hl',
          sc ≫ SetModel.uHomSeq[l].tp = sA := by
    intro c A l hcl hl hl' hmem
    let E₁ := (Axioms.empty Lean.Name).snoc l c A hl hcl
    have hwf₁ : circleSetModelInterp.Wf E₁ := circleSetModelInterp_wf_of_mem fun c' Al' eq' => by
      rcases axioms_snoc_eq_some eq' with ⟨rfl, h'⟩ | eq'
      · rw [h']; exact hmem
      · cases eq'
    have hE₁ : E₁ c = some ⟨(A, l), hcl, hl⟩ := by simp [E₁]
    exact liftCircle (hwf₁.ax hE₁)
  constructor
  rintro c ⟨⟨A, l⟩, hcl, hl⟩ eq
  rcases hE c ⟨(A, l), hcl, hl⟩ eq with
    h | h | h | h | h | h | h | h | h | h | h | h |
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact liftCircleAx c A l (hcl := hcl) (hl := hl) (Or.inl h)
  · exact liftCircleAx c A l (hcl := hcl) (hl := hl) (Or.inr (Or.inl h))
  · exact liftCircleAx c A l (hcl := hcl) (hl := hl) (Or.inr (Or.inr (Or.inl h)))
  · exact liftCircleAx c A l (hcl := hcl) (hl := hl) (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact liftCircleAx c A l (hcl := hcl) (hl := hl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact liftCircleAx c A l (hcl := hcl) (hl := hl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact liftCircleAx c A l (hcl := hcl) (hl := hl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact liftCircleAx c A l (hcl := hcl) (hl := hl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact liftCircleAx c A l (hcl := hcl) (hl := hl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact liftCircleAx c A l (hcl := hcl) (hl := hl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
  · exact liftCircleAx c A l (hcl := hcl) (hl := hl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
  · exact liftCircleAx c A l (hcl := hcl) (hl := hl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))
  · cases h
    refine ⟨truncWitness, rfl, truncWitness ≫ SetModel.uHomSeq[1].tp,
      fullInterp_mem_of_eqTp hott0FullSetModelInterp_wf_empty Trunc_tp_eq_nf
        (truncWitness_mem_ofType hott0FullSetModelInterp), rfl⟩
  · cases h
    refine ⟨truncMkWitness, rfl, truncMkWitness ≫ SetModel.uHomSeq[1].tp,
      fullInterp_mem_of_eqTp hott0FullSetModelInterp_wf_Trunc_mk Trunc_mk_tp_eq_nf
        (truncMkWitness_mem_ofType hott0FullSetModelInterp rfl), rfl⟩
  · cases h
    refine ⟨truncIsPropWitness, rfl, truncIsPropWitness ≫ SetModel.uHomSeq[1].tp,
      fullInterp_mem_of_eqTp hott0FullSetModelInterp_wf_Trunc_mk Trunc_isProp_tp_eq_nf
        (truncIsPropWitness_mem_ofType hott0FullSetModelInterp rfl), rfl⟩
  · cases h
    refine ⟨truncRecWitness, rfl, truncRecWitness ≫ SetModel.uHomSeq[1].tp,
      fullInterp_mem_of_eqTp hott0FullSetModelInterp_wf_Trunc_mk Trunc_rec₀_tp_eq_nf
        (truncRecWitness_mem_ofType hott0FullSetModelInterp rfl), rfl⟩
  · cases h
    refine ⟨quotWitness, rfl, quotWitness ≫ SetModel.uHomSeq[1].tp,
      fullInterp_mem_of_eqTp hott0FullSetModelInterp_wf_empty SetQuot_tp_eq_nf
        (quotWitness_mem_ofType hott0FullSetModelInterp), rfl⟩
  · cases h
    refine ⟨quotMkWitness, rfl, quotMkWitness ≫ SetModel.uHomSeq[1].tp,
      fullInterp_mem_of_eqTp hott0FullSetModelInterp_wf_SetQuot_mk SetQuot_mk_tp_eq_nf
        (quotMkWitness_mem_ofType hott0FullSetModelInterp rfl), rfl⟩
  · cases h
    refine ⟨quotSoundWitness, rfl, quotSoundWitness ≫ SetModel.uHomSeq[1].tp,
      fullInterp_mem_of_eqTp hott0FullSetModelInterp_wf_SetQuot_sound SetQuot_sound_tp_eq_nf
        (quotSoundWitness_mem_ofType hott0FullSetModelInterp rfl rfl), rfl⟩
  · cases h
    refine ⟨quotIsSetWitness, rfl, quotIsSetWitness ≫ SetModel.uHomSeq[1].tp,
      fullInterp_mem_of_eqTp hott0FullSetModelInterp_wf_SetQuot_mk SetQuot_isSet_tp_eq_nf
        (quotIsSetWitness_mem_ofType hott0FullSetModelInterp rfl), rfl⟩
  · cases h
    refine ⟨quotRecWitness, rfl, quotRecWitness ≫ SetModel.uHomSeq[1].tp,
      fullInterp_mem_of_eqTp hott0FullSetModelInterp_wf_SetQuot_mk SetQuot_rec₀_tp_eq_nf
        (quotRecWitness_mem_ofType hott0FullSetModelInterp rfl), rfl⟩
  · cases h
    exact ⟨quotRecMkWitness, rfl, quotRecMkWitness ≫ SetModel.uHomSeq[1].tp, hott0Full_rec₀_mk_mem, rfl⟩
  · cases h
    refine ⟨quotIndPropWitness, rfl, quotIndPropWitness ≫ SetModel.uHomSeq[1].tp,
      fullInterp_mem_of_eqTp hott0FullSetModelInterp_wf_SetQuot_sound SetQuot_indProp_tp_eq_nf
        (quotIndPropWitness_mem_ofType hott0FullSetModelInterp rfl rfl), rfl⟩

/-- Combined axiom environment containing all **23 axioms** simultaneously. -/
def hott0FullAxioms : Axioms Lean.Name :=
  (((((((((((circleAllAxioms.snoc
    Trunc.l Trunc.name Trunc.tp Trunc.wf_tp.le_univMax Trunc.wf_tp.isClosed).snoc
    Trunc.mk.l Trunc.mk.name Trunc.mk.tp Trunc.mk.wf_tp.le_univMax Trunc.mk.wf_tp.isClosed).snoc
    Trunc.isProp.l Trunc.isProp.name Trunc.isProp.tp Trunc.isProp.wf_tp.le_univMax Trunc.isProp.wf_tp.isClosed).snoc
    Trunc.rec₀.l Trunc.rec₀.name Trunc.rec₀.tp Trunc.rec₀.wf_tp.le_univMax Trunc.rec₀.wf_tp.isClosed).snoc
    SetQuot.l SetQuot.name SetQuot.tp SetQuot.wf_tp.le_univMax SetQuot.wf_tp.isClosed).snoc
    SetQuot.mk.l SetQuot.mk.name SetQuot.mk.tp SetQuot.mk.wf_tp.le_univMax SetQuot.mk.wf_tp.isClosed).snoc
    SetQuot.sound.l SetQuot.sound.name SetQuot.sound.tp SetQuot.sound.wf_tp.le_univMax SetQuot.sound.wf_tp.isClosed).snoc
    SetQuot.isSet.l SetQuot.isSet.name SetQuot.isSet.tp SetQuot.isSet.wf_tp.le_univMax SetQuot.isSet.wf_tp.isClosed).snoc
    SetQuot.rec₀.l SetQuot.rec₀.name SetQuot.rec₀.tp SetQuot.rec₀.wf_tp.le_univMax SetQuot.rec₀.wf_tp.isClosed).snoc
    SetQuot.rec₀_mk.l SetQuot.rec₀_mk.name SetQuot.rec₀_mk.tp SetQuot.rec₀_mk.wf_tp.le_univMax SetQuot.rec₀_mk.wf_tp.isClosed).snoc
    SetQuot.indProp.l SetQuot.indProp.name SetQuot.indProp.tp SetQuot.indProp.wf_tp.le_univMax SetQuot.indProp.wf_tp.isClosed)

/-- Joint soundness of all **23 axioms** simultaneously in `GroupoidModel.SetModel.uHomSeq`. -/
theorem hott0FullSetModelInterp_wf_all : hott0FullSetModelInterp.Wf hott0FullAxioms :=
  hott0FullSetModelInterp_wf_of_mem fun c Al eq => by
    unfold hott0FullAxioms circleAllAxioms hott₀AllAxioms hott₀BothAxioms CheckedAx.snocAxioms at eq
    repeat (rcases axioms_snoc_eq_some eq with h | eq; · simp [h])
    cases eq

instance : Fact (hott0FullSetModelInterp.Wf hott0FullAxioms) := ⟨hott0FullSetModelInterp_wf_all⟩

/-! ## 5. Compiled Classical Theorems in `GroupoidModel.SetModel.uHomSeq` -/

private theorem hott0FullSetModelInterp_wf_trunc_univProp :
    hott0FullSetModelInterp.Wf (defEnv HoTT0.Trunc.univProp) :=
  hott0FullSetModelInterp_wf_of_mem fun c Al eq => by
    repeat (rcases axioms_snoc_eq_some eq with h | eq; · simp [h])
    cases eq

private theorem hott0FullSetModelInterp_wf_setQuot_univProp :
    hott0FullSetModelInterp.Wf (defEnv HoTT0.SetQuot.univProp) :=
  hott0FullSetModelInterp_wf_of_mem fun c Al eq => by
    repeat (rcases axioms_snoc_eq_some eq with h | eq; · simp [h])
    cases eq

private theorem hott0FullSetModelInterp_wf_aligned_eq_in_quot :
    hott0FullSetModelInterp.Wf (defEnv HoTT0.aligned_eq_in_quot) :=
  hott0FullSetModelInterp_wf_of_mem fun c Al eq => by
    repeat (rcases axioms_snoc_eq_some eq with h | eq; · simp [h])
    cases eq

private theorem hott0FullSetModelInterp_wf_invariant_descends :
    hott0FullSetModelInterp.Wf (defEnv HoTT0.invariant_descends) :=
  hott0FullSetModelInterp_wf_of_mem fun c Al eq => by
    repeat (rcases axioms_snoc_eq_some eq with h | eq; · simp [h])
    cases eq

private theorem hott0FullSetModelInterp_wf_invariant_descends_mk :
    hott0FullSetModelInterp.Wf (defEnv HoTT0.invariant_descends_mk) :=
  hott0FullSetModelInterp_wf_of_mem fun c Al eq => by
    repeat (rcases axioms_snoc_eq_some eq with h | eq; · simp [h])
    cases eq

private theorem hott0FullSetModelInterp_wf_isEquiv_quot_transport :
    hott0FullSetModelInterp.Wf (defEnv HoTT0.isEquiv₀₀_quot_transport) :=
  hott0FullSetModelInterp_wf_of_mem fun c Al eq => by
    repeat (rcases axioms_snoc_eq_some eq with h | eq; · simp [h])
    cases eq

instance : Fact (hott0FullSetModelInterp.Wf (defEnv HoTT0.Trunc.univProp)) :=
  ⟨hott0FullSetModelInterp_wf_trunc_univProp⟩
instance : Fact (hott0FullSetModelInterp.Wf (defEnv HoTT0.SetQuot.univProp)) :=
  ⟨hott0FullSetModelInterp_wf_setQuot_univProp⟩
instance : Fact (hott0FullSetModelInterp.Wf (defEnv HoTT0.aligned_eq_in_quot)) :=
  ⟨hott0FullSetModelInterp_wf_aligned_eq_in_quot⟩
instance : Fact (hott0FullSetModelInterp.Wf (defEnv HoTT0.invariant_descends)) :=
  ⟨hott0FullSetModelInterp_wf_invariant_descends⟩
instance : Fact (hott0FullSetModelInterp.Wf (defEnv HoTT0.invariant_descends_mk)) :=
  ⟨hott0FullSetModelInterp_wf_invariant_descends_mk⟩
instance : Fact (hott0FullSetModelInterp.Wf (defEnv HoTT0.isEquiv₀₀_quot_transport)) :=
  ⟨hott0FullSetModelInterp_wf_isEquiv_quot_transport⟩

/-- Compiled universal property of propositional truncation `(‖A‖ → B) ≃ (A → B)` in `SetModel.uHomSeq`. -/
def setModel_trunc_univProp : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[1].Tm :=
  hott0FullSetModelInterp.interpTm Trunc.univProp.wf_val

theorem setModel_trunc_univProp_tp :
    setModel_trunc_univProp ≫ SetModel.uHomSeq[1].tp =
      hott0FullSetModelInterp.interpTy Trunc.univProp.wf_tp :=
  hott0FullSetModelInterp.interpTm_tp Trunc.univProp.wf_val

/-- Compiled universal property of set quotients `(A / R → B) ≃ RespMap A R B` in `SetModel.uHomSeq`. -/
def setModel_setQuot_univProp : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[1].Tm :=
  hott0FullSetModelInterp.interpTm SetQuot.univProp.wf_val

theorem setModel_setQuot_univProp_tp :
    setModel_setQuot_univProp ≫ SetModel.uHomSeq[1].tp =
      hott0FullSetModelInterp.interpTy SetQuot.univProp.wf_tp :=
  hott0FullSetModelInterp.interpTm_tp SetQuot.univProp.wf_val

/-- Compiled PlatonicHoTT alignment-to-path theorem `aligned_eq_in_quot` in `SetModel.uHomSeq`. -/
def setModel_aligned_eq_in_quot : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[1].Tm :=
  hott0FullSetModelInterp.interpTm aligned_eq_in_quot.wf_val

theorem setModel_aligned_eq_in_quot_tp :
    setModel_aligned_eq_in_quot ≫ SetModel.uHomSeq[1].tp =
      hott0FullSetModelInterp.interpTy aligned_eq_in_quot.wf_tp :=
  hott0FullSetModelInterp.interpTm_tp aligned_eq_in_quot.wf_val

/-- Compiled symmetry-invariant descent theorem `invariant_descends` in `SetModel.uHomSeq`. -/
def setModel_invariant_descends : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[1].Tm :=
  hott0FullSetModelInterp.interpTm invariant_descends.wf_val

theorem setModel_invariant_descends_tp :
    setModel_invariant_descends ≫ SetModel.uHomSeq[1].tp =
      hott0FullSetModelInterp.interpTy invariant_descends.wf_tp :=
  hott0FullSetModelInterp.interpTm_tp invariant_descends.wf_val

/-- Compiled symmetry-invariant descent computation rule `invariant_descends_mk` in `SetModel.uHomSeq`. -/
def setModel_invariant_descends_mk : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[1].Tm :=
  hott0FullSetModelInterp.interpTm invariant_descends_mk.wf_val

theorem setModel_invariant_descends_mk_tp :
    setModel_invariant_descends_mk ≫ SetModel.uHomSeq[1].tp =
      hott0FullSetModelInterp.interpTy invariant_descends_mk.wf_tp :=
  hott0FullSetModelInterp.interpTm_tp invariant_descends_mk.wf_val

/-- Compiled quotient-transport equivalence `isEquiv₀₀_quot_transport` in `SetModel.uHomSeq`. -/
def setModel_isEquiv_quot_transport : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[1].Tm :=
  hott0FullSetModelInterp.interpTm isEquiv₀₀_quot_transport.wf_val

theorem setModel_isEquiv_quot_transport_tp :
    setModel_isEquiv_quot_transport ≫ SetModel.uHomSeq[1].tp =
      hott0FullSetModelInterp.interpTy isEquiv₀₀_quot_transport.wf_tp :=
  hott0FullSetModelInterp.interpTm_tp isEquiv₀₀_quot_transport.wf_val

end TruncQuotSemantics
end HoTT0

end
