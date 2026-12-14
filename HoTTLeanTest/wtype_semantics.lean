import HoTTLeanTest.trunc_quot_semantics
import HoTTLeanTest.wtype
import HoTTLean.Groupoids.SetModelWTypeBridgeBeta

/-!
# End-to-End Compilation of `Poly`-Backed W-Types into `GroupoidModel.SetModel.uHomSeq`

Establishes joint soundness of all **27 axioms simultaneously** in `GroupoidModel.SetModel.uHomSeq`:
- the 3 core `HoTT0` axioms (`isGrpd₀_all`, `funext₀₀`, `setUv₀₀`),
- `funext₀₁` and the 8 circle axioms (`S1`, `S1.base`, `S1.loop`, `S1.rec₁`, `S1.rec₁_base`,
  `S1.rec₁_loop`, `S1.ind₁`, `S1.ind₁_base`),
- the 4 propositional truncation axioms (`Trunc`, `Trunc.mk`, `Trunc.isProp`, `Trunc.rec₀`),
- the 7 set quotient axioms (`SetQuot`, `SetQuot.mk`, `SetQuot.sound`, `SetQuot.isSet`,
  `SetQuot.rec₀`, `SetQuot.rec₀_mk`, `SetQuot.indProp`), and
- the 4 `Poly.{0}`-backed W-type axioms (`W`, `W.sup`, `W.rec₀`, `W.rec₀_sup`),

while keeping `CircleSemantics.circleSetModelInterp_wf_all` (12 axioms) and
`TruncQuotSemantics.hott0FullSetModelInterp_wf_all` (23 axioms) untouched as regression invariants.

Compiles the synthetic β-computation theorems for all three W-type encodings (`WNat`, `WList`,
`WBinTree`) into verified semantic morphisms in `GroupoidModel.SetModel.uHomSeq` via
`interpTm` / `interpTm_tp`.
-/

noncomputable section

namespace HoTT0
namespace WTypeSemantics

open SynthLean CategoryTheory MonoidalCategory ChosenTerminal
open Model UnstructuredUniverse Interpretation
open GroupoidModel GroupoidModel.SetModel
open GroupoidModel.SetModel.WTypeBridge
open HoTT0.CircleSemantics HoTT0.TruncQuotSemantics

private lemma axioms_snoc_eq_some {E : Axioms Lean.Name} {l : Nat} {c₀ : Lean.Name}
    {T : SynthLean.Expr Lean.Name} {hl : l ≤ univMax} {hcl : T.isClosed 0 = true}
    {c : Lean.Name} {Al} (h : E.snoc l c₀ T hl hcl c = some Al) :
    (c = c₀ ∧ Al.1 = (T, l)) ∨ E c = some Al := by
  simp only [Axioms.snoc] at h
  by_cases hc : c = c₀
  · simp only [hc, ↓reduceIte] at h; cases h; exact Or.inl ⟨hc, rfl⟩
  · simp only [hc, ↓reduceIte] at h; exact Or.inr h

/-! ## 1. Full 27-Axiom `SetModel` Interpretation -/

/-- Set-univalent groupoid interpretation witnessing all 27 axioms simultaneously
(23 `hott0FullSetModelInterp` axioms + 4 `Poly.{0}`-backed W-type axioms) in
`GroupoidModel.SetModel.uHomSeq`. -/
def hott0WSetModelInterp : Interpretation Lean.Name SetModel.uHomSeq where
  ax := fun c l hl =>
    match hott0FullSetModelInterp.ax c l hl with
    | some w => some w
    | none =>
      match c, l with
      | ``W, 1 => some wWitness
      | ``W.sup, 1 => some wSupWitness
      | ``W.rec₀, 1 => some wRecWitness
      | ``W.rec₀_sup, 1 => some wRecSupWitness
      | _, _ => none

private lemma fullInterp_ax_le :
    ∀ c l hl w, hott0FullSetModelInterp.ax c l hl = some w →
      hott0WSetModelInterp.ax c l hl = some w := by
  intro c l hl w h
  simp only [hott0WSetModelInterp, h]

/-! ## 2. Syntactic Well-Formedness of Each New Axiom's Dependency Environment -/

private lemma wf_env_W_sup : (axEnv HoTT0.W.sup).Wf :=
  W.wf_snocAxioms (Axioms.empty_wf Lean.Name)

private lemma wf_env_W_rec₀ : (axEnv HoTT0.W.rec₀).Wf :=
  W.sup.wf_snocAxioms wf_env_W_sup

private lemma wf_env_W_rec₀_sup : (axEnv HoTT0.W.rec₀_sup).Wf :=
  W.rec₀.wf_snocAxioms wf_env_W_rec₀

/-! ## 3. Kernel-Checked Definitional Equality of All 4 W-Type Axiom Types -/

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

theorem W_tp_eq_nf :
    axEnv HoTT0.W ∣ [] ⊢[1] W.tp ≡ wExpr Lean.Name :=
  prove_ax_tp_eq HoTT0.W (Axioms.empty_wf Lean.Name) (wExpr Lean.Name)

theorem W_sup_tp_eq_nf :
    axEnv HoTT0.W.sup ∣ [] ⊢[1] W.sup.tp ≡ wSupExpr ``W :=
  prove_ax_tp_eq HoTT0.W.sup wf_env_W_sup (wSupExpr ``W)

theorem W_rec₀_tp_eq_nf :
    axEnv HoTT0.W.rec₀ ∣ [] ⊢[1] W.rec₀.tp ≡ wRecExpr ``W ``W.sup :=
  prove_ax_tp_eq HoTT0.W.rec₀ wf_env_W_rec₀ (wRecExpr ``W ``W.sup)

set_option maxHeartbeats 800000 in
theorem W_rec₀_sup_tp_eq_nf :
    axEnv HoTT0.W.rec₀_sup ∣ [] ⊢[1] W.rec₀_sup.tp ≡ wRecSupExpr ``W ``W.sup ``W.rec₀ :=
  prove_ax_tp_eq HoTT0.W.rec₀_sup wf_env_W_rec₀_sup (wRecSupExpr ``W ``W.sup ``W.rec₀)

/-! ## 4. Staged Well-Formedness & 27-Axiom Joint Soundness -/

private lemma wInterp_mem_of_eqTp {E : Axioms Lean.Name}
    (hE : hott0WSetModelInterp.Wf E)
    {l : Nat} {hl : l < SetModel.uHomSeq.length + 1}
    {T₁ T₂ : SynthLean.Expr Lean.Name} (heq : E ∣ [] ⊢[l] T₁ ≡ T₂)
    {sT : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[l].Ty}
    (hmem : sT ∈ hott0WSetModelInterp.ofType SetModel.uHomSeq.nilCObj l T₂ hl) :
    sT ∈ hott0WSetModelInterp.ofType SetModel.uHomSeq.nilCObj l T₁ hl := by
  have : Fact (hott0WSetModelInterp.Wf E) := ⟨hE⟩
  have h1 : hott0WSetModelInterp.interpTy heq.wf_left =
      hott0WSetModelInterp.interpTy heq.wf_right :=
    hott0WSetModelInterp.interpTy_eq heq
  have h2 : hott0WSetModelInterp.interpTy heq.wf_right = sT :=
    Part.mem_unique (hott0WSetModelInterp.interpTy_mem heq.wf_right) hmem
  exact (h1.trans h2) ▸ hott0WSetModelInterp.interpTy_mem heq.wf_left

private lemma hott0WSetModelInterp_wf_empty :
    hott0WSetModelInterp.Wf (Axioms.empty Lean.Name) :=
  ⟨by simp [Axioms.empty]⟩

private lemma hott0WSetModelInterp_wf_W_sup :
    hott0WSetModelInterp.Wf (axEnv HoTT0.W.sup) := by
  constructor
  rintro c ⟨⟨A, l⟩, _⟩ eq
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    refine ⟨wWitness, rfl, wWitness ≫ SetModel.uHomSeq[1].tp,
      wInterp_mem_of_eqTp hott0WSetModelInterp_wf_empty W_tp_eq_nf
        (wWitness_mem_ofType hott0WSetModelInterp), rfl⟩
  · cases eq

private lemma hott0WSetModelInterp_wf_W_rec₀ :
    hott0WSetModelInterp.Wf (axEnv HoTT0.W.rec₀) := by
  constructor
  rintro c ⟨⟨A, l⟩, _⟩ eq
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    refine ⟨wSupWitness, rfl, wSupWitness ≫ SetModel.uHomSeq[1].tp,
      wInterp_mem_of_eqTp hott0WSetModelInterp_wf_W_sup W_sup_tp_eq_nf
        (wSupWitness_mem_ofType hott0WSetModelInterp rfl), rfl⟩
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    refine ⟨wWitness, rfl, wWitness ≫ SetModel.uHomSeq[1].tp,
      wInterp_mem_of_eqTp hott0WSetModelInterp_wf_empty W_tp_eq_nf
        (wWitness_mem_ofType hott0WSetModelInterp), rfl⟩
  · cases eq

private lemma hott0WSetModelInterp_wf_W_rec₀_sup :
    hott0WSetModelInterp.Wf (axEnv HoTT0.W.rec₀_sup) := by
  constructor
  rintro c ⟨⟨A, l⟩, _⟩ eq
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    refine ⟨wRecWitness, rfl, wRecWitness ≫ SetModel.uHomSeq[1].tp,
      wInterp_mem_of_eqTp hott0WSetModelInterp_wf_W_rec₀ W_rec₀_tp_eq_nf
        (wRecWitness_mem_ofType hott0WSetModelInterp rfl rfl), rfl⟩
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    refine ⟨wSupWitness, rfl, wSupWitness ≫ SetModel.uHomSeq[1].tp,
      wInterp_mem_of_eqTp hott0WSetModelInterp_wf_W_sup W_sup_tp_eq_nf
        (wSupWitness_mem_ofType hott0WSetModelInterp rfl), rfl⟩
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    refine ⟨wWitness, rfl, wWitness ≫ SetModel.uHomSeq[1].tp,
      wInterp_mem_of_eqTp hott0WSetModelInterp_wf_empty W_tp_eq_nf
        (wWitness_mem_ofType hott0WSetModelInterp), rfl⟩
  · cases eq

private lemma hott0W_rec₀_sup_mem :
    wRecSupWitness ≫ SetModel.uHomSeq[1].tp ∈
      hott0WSetModelInterp.ofType SetModel.uHomSeq.nilCObj 1 W.rec₀_sup.tp
        (by decide : 1 < SetModel.uHomSeq.length + 1) :=
  wInterp_mem_of_eqTp hott0WSetModelInterp_wf_W_rec₀_sup W_rec₀_sup_tp_eq_nf
    (wRecSupWitness_mem_ofType hott0WSetModelInterp rfl rfl rfl)

set_option maxHeartbeats 600000 in
/-- Unified soundness for any axiom environment over all **27 axioms** in `SetModel.uHomSeq`. -/
theorem hott0WSetModelInterp_wf_of_mem {E : Axioms Lean.Name}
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
      (c = SetQuot.indProp.name ∧ Al.1 = (SetQuot.indProp.tp, SetQuot.indProp.l)) ∨
      (c = W.name ∧ Al.1 = (W.tp, W.l)) ∨
      (c = W.sup.name ∧ Al.1 = (W.sup.tp, W.sup.l)) ∨
      (c = W.rec₀.name ∧ Al.1 = (W.rec₀.tp, W.rec₀.l)) ∨
      (c = W.rec₀_sup.name ∧ Al.1 = (W.rec₀_sup.tp, W.rec₀_sup.l))) :
    hott0WSetModelInterp.Wf E := by
  have liftFull : ∀ {c A l hl},
      (∃ sc, hott0FullSetModelInterp.ax c l hl = some sc ∧
        ∃ sA ∈ hott0FullSetModelInterp.ofType SetModel.uHomSeq.nilCObj l A hl,
          sc ≫ SetModel.uHomSeq[l].tp = sA) →
      ∃ sc, hott0WSetModelInterp.ax c l hl = some sc ∧
        ∃ sA ∈ hott0WSetModelInterp.ofType SetModel.uHomSeq.nilCObj l A hl,
          sc ≫ SetModel.uHomSeq[l].tp = sA := by
    rintro c A l hl ⟨w, hax, sA, hmem, htp⟩
    exact ⟨w, fullInterp_ax_le c l hl w hax, sA,
      hott0FullSetModelInterp.ofType_of_ax_le fullInterp_ax_le hmem, htp⟩
  have liftFullAx : ∀ (c : Lean.Name) (A : Expr Lean.Name) (l : Nat)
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
       (c = S1.ind₁_base.name ∧ (A, l) = (S1.ind₁_base.tp, S1.ind₁_base.l)) ∨
       (c = Trunc.name ∧ (A, l) = (Trunc.tp, Trunc.l)) ∨
       (c = Trunc.mk.name ∧ (A, l) = (Trunc.mk.tp, Trunc.mk.l)) ∨
       (c = Trunc.isProp.name ∧ (A, l) = (Trunc.isProp.tp, Trunc.isProp.l)) ∨
       (c = Trunc.rec₀.name ∧ (A, l) = (Trunc.rec₀.tp, Trunc.rec₀.l)) ∨
       (c = SetQuot.name ∧ (A, l) = (SetQuot.tp, SetQuot.l)) ∨
       (c = SetQuot.mk.name ∧ (A, l) = (SetQuot.mk.tp, SetQuot.mk.l)) ∨
       (c = SetQuot.sound.name ∧ (A, l) = (SetQuot.sound.tp, SetQuot.sound.l)) ∨
       (c = SetQuot.isSet.name ∧ (A, l) = (SetQuot.isSet.tp, SetQuot.isSet.l)) ∨
       (c = SetQuot.rec₀.name ∧ (A, l) = (SetQuot.rec₀.tp, SetQuot.rec₀.l)) ∨
       (c = SetQuot.rec₀_mk.name ∧ (A, l) = (SetQuot.rec₀_mk.tp, SetQuot.rec₀_mk.l)) ∨
       (c = SetQuot.indProp.name ∧ (A, l) = (SetQuot.indProp.tp, SetQuot.indProp.l))) →
      ∃ sc, hott0WSetModelInterp.ax c l hl' = some sc ∧
        ∃ sA ∈ hott0WSetModelInterp.ofType SetModel.uHomSeq.nilCObj l A hl',
          sc ≫ SetModel.uHomSeq[l].tp = sA := by
    intro c A l hcl hl hl' hmem
    let E₁ := (Axioms.empty Lean.Name).snoc l c A hl hcl
    have hwf₁ : hott0FullSetModelInterp.Wf E₁ := hott0FullSetModelInterp_wf_of_mem fun c' Al' eq' => by
      rcases axioms_snoc_eq_some eq' with ⟨rfl, h'⟩ | eq'
      · rw [h']; exact hmem
      · cases eq'
    have hE₁ : E₁ c = some ⟨(A, l), hcl, hl⟩ := by simp [E₁]
    exact liftFull (hwf₁.ax hE₁)
  constructor
  rintro c ⟨⟨A, l⟩, hcl, hl⟩ eq
  rcases hE c ⟨(A, l), hcl, hl⟩ eq with
    h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h |
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact liftFullAx c A l (hcl := hcl) (hl := hl) (Or.inl h)
  · exact liftFullAx c A l (hcl := hcl) (hl := hl) (by repeat (first | exact Or.inl h | apply Or.inr))
  · exact liftFullAx c A l (hcl := hcl) (hl := hl) (by repeat (first | exact Or.inl h | apply Or.inr))
  · exact liftFullAx c A l (hcl := hcl) (hl := hl) (by repeat (first | exact Or.inl h | apply Or.inr))
  · exact liftFullAx c A l (hcl := hcl) (hl := hl) (by repeat (first | exact Or.inl h | apply Or.inr))
  · exact liftFullAx c A l (hcl := hcl) (hl := hl) (by repeat (first | exact Or.inl h | apply Or.inr))
  · exact liftFullAx c A l (hcl := hcl) (hl := hl) (by repeat (first | exact Or.inl h | apply Or.inr))
  · exact liftFullAx c A l (hcl := hcl) (hl := hl) (by repeat (first | exact Or.inl h | apply Or.inr))
  · exact liftFullAx c A l (hcl := hcl) (hl := hl) (by repeat (first | exact Or.inl h | apply Or.inr))
  · exact liftFullAx c A l (hcl := hcl) (hl := hl) (by repeat (first | exact Or.inl h | apply Or.inr))
  · exact liftFullAx c A l (hcl := hcl) (hl := hl) (by repeat (first | exact Or.inl h | apply Or.inr))
  · exact liftFullAx c A l (hcl := hcl) (hl := hl) (by repeat (first | exact Or.inl h | apply Or.inr))
  · exact liftFullAx c A l (hcl := hcl) (hl := hl) (by repeat (first | exact Or.inl h | apply Or.inr))
  · exact liftFullAx c A l (hcl := hcl) (hl := hl) (by repeat (first | exact Or.inl h | apply Or.inr))
  · exact liftFullAx c A l (hcl := hcl) (hl := hl) (by repeat (first | exact Or.inl h | apply Or.inr))
  · exact liftFullAx c A l (hcl := hcl) (hl := hl) (by repeat (first | exact Or.inl h | apply Or.inr))
  · exact liftFullAx c A l (hcl := hcl) (hl := hl) (by repeat (first | exact Or.inl h | apply Or.inr))
  · exact liftFullAx c A l (hcl := hcl) (hl := hl) (by repeat (first | exact Or.inl h | apply Or.inr))
  · exact liftFullAx c A l (hcl := hcl) (hl := hl) (by repeat (first | exact Or.inl h | apply Or.inr))
  · exact liftFullAx c A l (hcl := hcl) (hl := hl) (by repeat (first | exact Or.inl h | apply Or.inr))
  · exact liftFullAx c A l (hcl := hcl) (hl := hl) (by repeat (first | exact Or.inl h | apply Or.inr))
  · exact liftFullAx c A l (hcl := hcl) (hl := hl) (by repeat (first | exact Or.inl h | apply Or.inr))
  · exact liftFullAx c A l (hcl := hcl) (hl := hl) (by repeat (first | exact h | apply Or.inr))
  · cases h
    refine ⟨wWitness, rfl, wWitness ≫ SetModel.uHomSeq[1].tp,
      wInterp_mem_of_eqTp hott0WSetModelInterp_wf_empty W_tp_eq_nf
        (wWitness_mem_ofType hott0WSetModelInterp), rfl⟩
  · cases h
    refine ⟨wSupWitness, rfl, wSupWitness ≫ SetModel.uHomSeq[1].tp,
      wInterp_mem_of_eqTp hott0WSetModelInterp_wf_W_sup W_sup_tp_eq_nf
        (wSupWitness_mem_ofType hott0WSetModelInterp rfl), rfl⟩
  · cases h
    refine ⟨wRecWitness, rfl, wRecWitness ≫ SetModel.uHomSeq[1].tp,
      wInterp_mem_of_eqTp hott0WSetModelInterp_wf_W_rec₀ W_rec₀_tp_eq_nf
        (wRecWitness_mem_ofType hott0WSetModelInterp rfl rfl), rfl⟩
  · cases h
    exact ⟨wRecSupWitness, rfl, wRecSupWitness ≫ SetModel.uHomSeq[1].tp, hott0W_rec₀_sup_mem, rfl⟩

/-- Combined axiom environment containing all **27 axioms** simultaneously. -/
def hott0WAxioms : Axioms Lean.Name :=
  ((((hott0FullAxioms.snoc
    W.l W.name W.tp W.wf_tp.le_univMax W.wf_tp.isClosed).snoc
    W.sup.l W.sup.name W.sup.tp W.sup.wf_tp.le_univMax W.sup.wf_tp.isClosed).snoc
    W.rec₀.l W.rec₀.name W.rec₀.tp W.rec₀.wf_tp.le_univMax W.rec₀.wf_tp.isClosed).snoc
    W.rec₀_sup.l W.rec₀_sup.name W.rec₀_sup.tp W.rec₀_sup.wf_tp.le_univMax W.rec₀_sup.wf_tp.isClosed)

/-- Joint soundness of all **27 axioms** simultaneously in `GroupoidModel.SetModel.uHomSeq`. -/
theorem hott0WSetModelInterp_wf_all : hott0WSetModelInterp.Wf hott0WAxioms :=
  hott0WSetModelInterp_wf_of_mem fun c Al eq => by
    unfold hott0WAxioms hott0FullAxioms circleAllAxioms hott₀AllAxioms hott₀BothAxioms CheckedAx.snocAxioms at eq
    repeat (rcases axioms_snoc_eq_some eq with h | eq; · simp [h])
    cases eq

instance : Fact (hott0WSetModelInterp.Wf hott0WAxioms) := ⟨hott0WSetModelInterp_wf_all⟩

/-! ## 5. Regression Invariants (12-Axiom Circle & 23-Axiom Trunc/SetQuot) -/

/-- Regression witness: 12-axiom circle joint soundness remains intact. -/
theorem regression_circle_12 : circleSetModelInterp.Wf circleAllAxioms :=
  circleSetModelInterp_wf_all

/-- Regression witness: 23-axiom Trunc/SetQuot joint soundness remains intact. -/
theorem regression_trunc_quot_23 : hott0FullSetModelInterp.Wf hott0FullAxioms :=
  hott0FullSetModelInterp_wf_all

/-! ## 6. Compiled Classical Theorems (`WNat`, `WList`, `WBinTree`) in `SetModel.uHomSeq` -/

private theorem hott0WSetModelInterp_wf_wnatToNat_zero :
    hott0WSetModelInterp.Wf (defEnv HoTT0.wnatToNat_zero) :=
  hott0WSetModelInterp_wf_of_mem fun c Al eq => by
    repeat (rcases axioms_snoc_eq_some eq with h | eq; · simp [h])
    cases eq

private theorem hott0WSetModelInterp_wf_wnatToNat_succ :
    hott0WSetModelInterp.Wf (defEnv HoTT0.wnatToNat_succ) :=
  hott0WSetModelInterp_wf_of_mem fun c Al eq => by
    repeat (rcases axioms_snoc_eq_some eq with h | eq; · simp [h])
    cases eq

private theorem hott0WSetModelInterp_wf_wnatToNat_isEquiv :
    hott0WSetModelInterp.Wf (defEnv HoTT0.wnatToNat_isEquiv) :=
  hott0WSetModelInterp_wf_of_mem fun c Al eq => by
    repeat (rcases axioms_snoc_eq_some eq with h | eq; · simp [h])
    cases eq

private theorem hott0WSetModelInterp_wf_wlistLength_nil :
    hott0WSetModelInterp.Wf (defEnv HoTT0.wlistLength_nil) :=
  hott0WSetModelInterp_wf_of_mem fun c Al eq => by
    repeat (rcases axioms_snoc_eq_some eq with h | eq; · simp [h])
    cases eq

private theorem hott0WSetModelInterp_wf_wlistLength_cons :
    hott0WSetModelInterp.Wf (defEnv HoTT0.wlistLength_cons) :=
  hott0WSetModelInterp_wf_of_mem fun c Al eq => by
    repeat (rcases axioms_snoc_eq_some eq with h | eq; · simp [h])
    cases eq

private theorem hott0WSetModelInterp_wf_wtreeSize_leaf :
    hott0WSetModelInterp.Wf (defEnv HoTT0.wtreeSize_leaf) :=
  hott0WSetModelInterp_wf_of_mem fun c Al eq => by
    repeat (rcases axioms_snoc_eq_some eq with h | eq; · simp [h])
    cases eq

private theorem hott0WSetModelInterp_wf_wtreeSize_node :
    hott0WSetModelInterp.Wf (defEnv HoTT0.wtreeSize_node) :=
  hott0WSetModelInterp_wf_of_mem fun c Al eq => by
    repeat (rcases axioms_snoc_eq_some eq with h | eq; · simp [h])
    cases eq

instance : Fact (hott0WSetModelInterp.Wf (defEnv HoTT0.wnatToNat_zero)) :=
  ⟨hott0WSetModelInterp_wf_wnatToNat_zero⟩
instance : Fact (hott0WSetModelInterp.Wf (defEnv HoTT0.wnatToNat_succ)) :=
  ⟨hott0WSetModelInterp_wf_wnatToNat_succ⟩
instance : Fact (hott0WSetModelInterp.Wf (defEnv HoTT0.wnatToNat_isEquiv)) :=
  ⟨hott0WSetModelInterp_wf_wnatToNat_isEquiv⟩
instance : Fact (hott0WSetModelInterp.Wf (defEnv HoTT0.wlistLength_nil)) :=
  ⟨hott0WSetModelInterp_wf_wlistLength_nil⟩
instance : Fact (hott0WSetModelInterp.Wf (defEnv HoTT0.wlistLength_cons)) :=
  ⟨hott0WSetModelInterp_wf_wlistLength_cons⟩
instance : Fact (hott0WSetModelInterp.Wf (defEnv HoTT0.wtreeSize_leaf)) :=
  ⟨hott0WSetModelInterp_wf_wtreeSize_leaf⟩
instance : Fact (hott0WSetModelInterp.Wf (defEnv HoTT0.wtreeSize_node)) :=
  ⟨hott0WSetModelInterp_wf_wtreeSize_node⟩

/-- Compiled `wnatToNat wnatZero = 0` in `SetModel.uHomSeq`. -/
def setModel_wnatToNat_zero : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[0].Tm :=
  hott0WSetModelInterp.interpTm wnatToNat_zero.wf_val

theorem setModel_wnatToNat_zero_tp :
    setModel_wnatToNat_zero ≫ SetModel.uHomSeq[0].tp =
      hott0WSetModelInterp.interpTy wnatToNat_zero.wf_tp :=
  hott0WSetModelInterp.interpTm_tp wnatToNat_zero.wf_val

/-- Compiled `wnatToNat (wnatSucc n) = Nat.succ (wnatToNat n)` in `SetModel.uHomSeq`. -/
def setModel_wnatToNat_succ : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[0].Tm :=
  hott0WSetModelInterp.interpTm wnatToNat_succ.wf_val

theorem setModel_wnatToNat_succ_tp :
    setModel_wnatToNat_succ ≫ SetModel.uHomSeq[0].tp =
      hott0WSetModelInterp.interpTy wnatToNat_succ.wf_tp :=
  hott0WSetModelInterp.interpTm_tp wnatToNat_succ.wf_val

/-- Compiled equivalence `WNat ≃ Nat` (`wnatToNat_isEquiv`, exercising dependent `W.rec₀`,
    `W.rec₀_sup`, and `funext₀₀`) in `SetModel.uHomSeq`. -/
def setModel_wnatToNat_isEquiv : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[0].Tm :=
  hott0WSetModelInterp.interpTm wnatToNat_isEquiv.wf_val

theorem setModel_wnatToNat_isEquiv_tp :
    setModel_wnatToNat_isEquiv ≫ SetModel.uHomSeq[0].tp =
      hott0WSetModelInterp.interpTy wnatToNat_isEquiv.wf_tp :=
  hott0WSetModelInterp.interpTm_tp wnatToNat_isEquiv.wf_val

/-- Compiled `wlistLength wlistNil = 0` in `SetModel.uHomSeq`. -/
def setModel_wlistLength_nil : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[1].Tm :=
  hott0WSetModelInterp.interpTm wlistLength_nil.wf_val

theorem setModel_wlistLength_nil_tp :
    setModel_wlistLength_nil ≫ SetModel.uHomSeq[1].tp =
      hott0WSetModelInterp.interpTy wlistLength_nil.wf_tp :=
  hott0WSetModelInterp.interpTm_tp wlistLength_nil.wf_val

/-- Compiled `wlistLength (wlistCons a xs) = Nat.succ (wlistLength xs)` in `SetModel.uHomSeq`. -/
def setModel_wlistLength_cons : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[1].Tm :=
  hott0WSetModelInterp.interpTm wlistLength_cons.wf_val

theorem setModel_wlistLength_cons_tp :
    setModel_wlistLength_cons ≫ SetModel.uHomSeq[1].tp =
      hott0WSetModelInterp.interpTy wlistLength_cons.wf_tp :=
  hott0WSetModelInterp.interpTm_tp wlistLength_cons.wf_val

/-- Compiled `wtreeSize wtreeLeaf = 0` in `SetModel.uHomSeq`. -/
def setModel_wtreeSize_leaf : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[1].Tm :=
  hott0WSetModelInterp.interpTm wtreeSize_leaf.wf_val

theorem setModel_wtreeSize_leaf_tp :
    setModel_wtreeSize_leaf ≫ SetModel.uHomSeq[1].tp =
      hott0WSetModelInterp.interpTy wtreeSize_leaf.wf_tp :=
  hott0WSetModelInterp.interpTm_tp wtreeSize_leaf.wf_val

/-- Compiled `wtreeSize (wtreeNode a l r) = Nat.succ (wAddNat (wtreeSize l) (wtreeSize r))` in `SetModel.uHomSeq`. -/
def setModel_wtreeSize_node : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[1].Tm :=
  hott0WSetModelInterp.interpTm wtreeSize_node.wf_val

theorem setModel_wtreeSize_node_tp :
    setModel_wtreeSize_node ≫ SetModel.uHomSeq[1].tp =
      hott0WSetModelInterp.interpTy wtreeSize_node.wf_tp :=
  hott0WSetModelInterp.interpTm_tp wtreeSize_node.wf_val

end WTypeSemantics
end HoTT0

end
