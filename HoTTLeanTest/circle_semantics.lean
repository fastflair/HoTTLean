import HoTTLeanTest.circle
import HoTTLean.Groupoids.CircleBridgeElim

/-!
# End-to-End Compilation of `π₁(S¹) ≃ ℤ` into `GroupoidModel.SetModel.uHomSeq`

Establishes joint soundness of all 12 axioms (`isGrpd₀_all`, `funext₀₀`, `setUv₀₀`, `funext₀₁`,
`S1`, `S1.base`, `S1.loop`, `S1.rec₁`, `S1.rec₁_base`, `S1.rec₁_loop`, `S1.ind₁`, `S1.ind₁_base`)
simultaneously in `GroupoidModel.SetModel.uHomSeq` and compiles the synthetic encode–decode proof
`HoTT0.pi1_S1_equiv_ZInt : isEquiv₁₀ winding` into a verified semantic morphism
`setModel_pi1_S1_equiv_ZInt : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[1].Tm` with machine-checked typing
`setModel_pi1_S1_equiv_ZInt_tp`.
-/

noncomputable section

namespace HoTT0
namespace CircleSemantics

open SynthLean CategoryTheory MonoidalCategory ChosenTerminal
open Model UnstructuredUniverse Interpretation
open GroupoidModel GroupoidModel.SetModel GroupoidModel.SetModel.CircleBridge

/-- Extract the axiom environment parameter `E` of a `CheckedAx E`. -/
abbrev axEnv {E : Axioms Lean.Name} (_ : CheckedAx E) : Axioms Lean.Name := E

/-- Extract the axiom environment parameter `E` of a `CheckedDef E`. -/
abbrev defEnv {E : Axioms Lean.Name} (_ : CheckedDef E) : Axioms Lean.Name := E

private lemma axioms_snoc_eq_some {E : Axioms Lean.Name} {l : Nat} {c₀ : Lean.Name}
    {T : SynthLean.Expr Lean.Name} {hl : l ≤ univMax} {hcl : T.isClosed 0 = true}
    {c : Lean.Name} {Al} (h : E.snoc l c₀ T hl hcl c = some Al) :
    (c = c₀ ∧ Al.1 = (T, l)) ∨ E c = some Al := by
  simp only [Axioms.snoc] at h
  by_cases hc : c = c₀
  · simp only [hc, ↓reduceIte] at h; cases h; exact Or.inl ⟨hc, rfl⟩
  · simp only [hc, ↓reduceIte] at h; exact Or.inr h

/-! ## 1. Extended `SetModel` Interpretation for all 12 Axioms -/

/-- Set-univalent groupoid interpretation witnessing all 3 `HoTT0` axioms
(`isGrpd₀_all`, `funext₀₀`, `setUv₀₀`) together with `funext₀₁` and the 8 circle axioms
(`S1`, `S1.base`, `S1.loop`, `S1.rec₁`, `S1.rec₁_base`, `S1.rec₁_loop`, `S1.ind₁`, `S1.ind₁_base`)
in `GroupoidModel.SetModel.uHomSeq`. -/
def circleSetModelInterp : Interpretation Lean.Name SetModel.uHomSeq where
  ax := fun
    | ``isGrpd₀_all, 1, _ => some setModel_isGrpd₀_all_witness
    | ``funext₀₀, 1, _ => some setModel_funext₀₀_witness
    | ``setUv₀₀, 1, _ => some setModel_setUv₀₀_witness
    | ``funext₀₁, 2, _ => some funext₀₁Witness
    | ``S1, 2, _ => some s1Witness
    | ``S1.base, 1, _ => some s1BaseWitness
    | ``S1.loop, 1, _ => some s1LoopWitness
    | ``S1.rec₁, 2, _ => some s1Rec₁Witness
    | ``S1.rec₁_base, 2, _ => some s1Rec₁BaseWitness
    | ``S1.rec₁_loop, 2, _ => some s1Rec₁LoopWitness
    | ``S1.ind₁, 2, _ => some s1Ind₁Witness
    | ``S1.ind₁_base, 2, _ => some s1Ind₁BaseWitness
    | _, _, _ => none

/-! ## 2. Syntactic Well-Formedness of Each Axiom's Dependency Environment -/

private lemma wf_env_S1_base : (axEnv HoTT0.S1.base).Wf :=
  S1.wf_snocAxioms (Axioms.empty_wf Lean.Name)

private lemma wf_env_S1_loop : (axEnv HoTT0.S1.loop).Wf :=
  S1.base.wf_snocAxioms wf_env_S1_base

private lemma wf_env_S1_rec₁ : (axEnv HoTT0.S1.rec₁).Wf :=
  wf_env_S1_base

private lemma wf_env_S1_rec₁_base : (axEnv HoTT0.S1.rec₁_base).Wf := by
  intro c Al eq
  obtain ⟨⟨T, l⟩, _⟩ := Al
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    exact S1.base.wf_tp.of_axioms_le fun d Al' hd => by
      obtain ⟨⟨T', l'⟩, _⟩ := Al'
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, S1, S1.base, S1.rec₁]
      · cases hd
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    exact S1.rec₁.wf_tp.of_axioms_le fun d Al' hd => by
      obtain ⟨⟨T', l'⟩, _⟩ := Al'
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, S1, S1.base, S1.rec₁]
      · cases hd
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h; exact S1.wf_tp.of_axioms_le (Axioms.empty_le _)
  · cases eq

private lemma wf_env_S1_rec₁_loop : (axEnv HoTT0.S1.rec₁_loop).Wf := by
  intro c Al eq
  obtain ⟨⟨T, l⟩, _⟩ := Al
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    exact S1.loop.wf_tp.of_axioms_le fun d Al' hd => by
      obtain ⟨⟨T', l'⟩, _⟩ := Al'
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, S1, S1.base, S1.loop, S1.rec₁, S1.rec₁_base]
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, S1, S1.base, S1.loop, S1.rec₁, S1.rec₁_base]
      · cases hd
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    exact S1.rec₁_base.wf_tp.of_axioms_le fun d Al' hd => by
      obtain ⟨⟨T', l'⟩, _⟩ := Al'
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, S1, S1.base, S1.loop, S1.rec₁, S1.rec₁_base]
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, S1, S1.base, S1.loop, S1.rec₁, S1.rec₁_base]
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, S1, S1.base, S1.loop, S1.rec₁, S1.rec₁_base]
      · cases hd
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    exact S1.base.wf_tp.of_axioms_le fun d Al' hd => by
      obtain ⟨⟨T', l'⟩, _⟩ := Al'
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, S1, S1.base, S1.loop, S1.rec₁, S1.rec₁_base]
      · cases hd
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    exact S1.rec₁.wf_tp.of_axioms_le fun d Al' hd => by
      obtain ⟨⟨T', l'⟩, _⟩ := Al'
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, S1, S1.base, S1.loop, S1.rec₁, S1.rec₁_base]
      · cases hd
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h; exact S1.wf_tp.of_axioms_le (Axioms.empty_le _)
  · cases eq

private lemma wf_env_S1_ind₁ : (axEnv HoTT0.S1.ind₁).Wf :=
  S1.loop.wf_snocAxioms wf_env_S1_loop

private lemma wf_env_S1_ind₁_base : (axEnv HoTT0.S1.ind₁_base).Wf :=
  S1.ind₁.wf_snocAxioms wf_env_S1_ind₁

/-! ## 3. Kernel-Checked Definitional Equality of All 9 New Axiom Types -/

open Lean Elab Term Qq SynthLean in
/-- Generic elaborator proving `axEnv ax ∣ [] ⊢[ax.l] ax.tp ≡ eTarget` via `checkTp`, `evalTp`,
and `equateTp` on the closed axiom type. -/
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

theorem funext₀₁_tp_eq_nf :
    axEnv HoTT0.funext₀₁ ∣ [] ⊢[2] funext₀₁.tp ≡ funext₀₁Expr Lean.Name :=
  prove_ax_tp_eq HoTT0.funext₀₁ (Axioms.empty_wf Lean.Name) (funext₀₁Expr Lean.Name)

theorem S1_tp_eq_nf :
    axEnv HoTT0.S1 ∣ [] ⊢[2] S1.tp ≡ .univ 1 :=
  prove_ax_tp_eq HoTT0.S1 (Axioms.empty_wf Lean.Name) (.univ 1)

theorem S1_base_tp_eq_nf :
    axEnv HoTT0.S1.base ∣ [] ⊢[1] S1.base.tp ≡ .el (.ax ``S1 S1.tp) :=
  prove_ax_tp_eq HoTT0.S1.base wf_env_S1_base (.el (.ax ``S1 S1.tp))

theorem S1_loop_tp_eq_nf :
    axEnv HoTT0.S1.loop ∣ [] ⊢[1]
      S1.loop.tp ≡ .Id (.el (.ax ``S1 S1.tp)) (.ax ``S1.base S1.base.tp) (.ax ``S1.base S1.base.tp) :=
  prove_ax_tp_eq HoTT0.S1.loop wf_env_S1_loop
    (.Id (.el (.ax ``S1 S1.tp)) (.ax ``S1.base S1.base.tp) (.ax ``S1.base S1.base.tp))

theorem S1_rec₁_tp_eq_nf :
    axEnv HoTT0.S1.rec₁ ∣ [] ⊢[2] S1.rec₁.tp ≡ s1Rec₁Expr ``S1 S1.tp :=
  prove_ax_tp_eq HoTT0.S1.rec₁ wf_env_S1_rec₁ (s1Rec₁Expr ``S1 S1.tp)

theorem S1_rec₁_base_tp_eq_nf :
    axEnv HoTT0.S1.rec₁_base ∣ [] ⊢[2]
      S1.rec₁_base.tp ≡ s1Rec₁BaseExpr ``S1 ``S1.base ``S1.rec₁ S1.tp S1.base.tp S1.rec₁.tp :=
  prove_ax_tp_eq HoTT0.S1.rec₁_base wf_env_S1_rec₁_base
    (s1Rec₁BaseExpr ``S1 ``S1.base ``S1.rec₁ S1.tp S1.base.tp S1.rec₁.tp)

theorem S1_rec₁_loop_tp_eq_nf :
    axEnv HoTT0.S1.rec₁_loop ∣ [] ⊢[2]
      S1.rec₁_loop.tp ≡
        s1Rec₁LoopExpr ``S1 ``S1.base ``S1.loop ``S1.rec₁ ``S1.rec₁_base
          S1.tp S1.base.tp S1.loop.tp S1.rec₁.tp S1.rec₁_base.tp :=
  prove_ax_tp_eq HoTT0.S1.rec₁_loop wf_env_S1_rec₁_loop
    (s1Rec₁LoopExpr ``S1 ``S1.base ``S1.loop ``S1.rec₁ ``S1.rec₁_base
      S1.tp S1.base.tp S1.loop.tp S1.rec₁.tp S1.rec₁_base.tp)

theorem S1_ind₁_tp_eq_nf :
    axEnv HoTT0.S1.ind₁ ∣ [] ⊢[2]
      S1.ind₁.tp ≡ s1Ind₁Expr ``S1 ``S1.base ``S1.loop S1.tp S1.base.tp S1.loop.tp :=
  prove_ax_tp_eq HoTT0.S1.ind₁ wf_env_S1_ind₁
    (s1Ind₁Expr ``S1 ``S1.base ``S1.loop S1.tp S1.base.tp S1.loop.tp)

theorem S1_ind₁_base_tp_eq_nf :
    axEnv HoTT0.S1.ind₁_base ∣ [] ⊢[2]
      S1.ind₁_base.tp ≡
        s1Ind₁BaseExpr ``S1 ``S1.base ``S1.loop ``S1.ind₁
          S1.tp S1.base.tp S1.loop.tp S1.ind₁.tp :=
  prove_ax_tp_eq HoTT0.S1.ind₁_base wf_env_S1_ind₁_base
    (s1Ind₁BaseExpr ``S1 ``S1.base ``S1.loop ``S1.ind₁
      S1.tp S1.base.tp S1.loop.tp S1.ind₁.tp)

/-! ## 4. Staged Well-Formedness & Joint Soundness in `SetModel.uHomSeq` -/

private lemma circleInterp_ofType_of_empty {T : SynthLean.Expr Lean.Name} {l : Nat}
    {hl : l < SetModel.uHomSeq.length + 1} {sT : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[l].Ty}
    (h : sT ∈ setModelEmptyInterp.ofType SetModel.uHomSeq.nilCObj l T hl) :
    sT ∈ circleSetModelInterp.ofType SetModel.uHomSeq.nilCObj l T hl :=
  setModelEmptyInterp.ofType_of_ax_le (fun _ _ _ _ h' => by cases h') h

private lemma circleInterp_mem_of_eqTp {E : Axioms Lean.Name}
    (hE : circleSetModelInterp.Wf E)
    {l : Nat} {hl : l < SetModel.uHomSeq.length + 1}
    {T₁ T₂ : SynthLean.Expr Lean.Name} (heq : E ∣ [] ⊢[l] T₁ ≡ T₂)
    {sT : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[l].Ty}
    (hmem : sT ∈ circleSetModelInterp.ofType SetModel.uHomSeq.nilCObj l T₂ hl) :
    sT ∈ circleSetModelInterp.ofType SetModel.uHomSeq.nilCObj l T₁ hl := by
  have : Fact (circleSetModelInterp.Wf E) := ⟨hE⟩
  have h1 : circleSetModelInterp.interpTy heq.wf_left =
      circleSetModelInterp.interpTy heq.wf_right :=
    circleSetModelInterp.interpTy_eq heq
  have h2 : circleSetModelInterp.interpTy heq.wf_right = sT :=
    Part.mem_unique (circleSetModelInterp.interpTy_mem heq.wf_right) hmem
  exact (h1.trans h2) ▸ circleSetModelInterp.interpTy_mem heq.wf_left

private lemma circleSetModelInterp_wf_empty :
    circleSetModelInterp.Wf (Axioms.empty Lean.Name) :=
  ⟨by simp [Axioms.empty]⟩

/-- Helper: build `circleSetModelInterp.Wf E` from per-axiom semantic validity proofs. -/
private lemma circleSetModelInterp_wf_of_cases {E : Axioms Lean.Name}
    (hS1_base_wf : ∀ c Al, E c = some Al → c = S1.base.name → circleSetModelInterp.Wf (axEnv HoTT0.S1.base))
    (hS1_loop_wf : ∀ c Al, E c = some Al → c = S1.loop.name → circleSetModelInterp.Wf (axEnv HoTT0.S1.loop))
    (hS1_rec₁_wf : ∀ c Al, E c = some Al → c = S1.rec₁.name → circleSetModelInterp.Wf (axEnv HoTT0.S1.rec₁))
    (hS1_rec₁_base_wf : ∀ c Al, E c = some Al → c = S1.rec₁_base.name → circleSetModelInterp.Wf (axEnv HoTT0.S1.rec₁_base))
    (hS1_rec₁_loop_wf : ∀ c Al, E c = some Al → c = S1.rec₁_loop.name → circleSetModelInterp.Wf (axEnv HoTT0.S1.rec₁_loop))
    (hS1_ind₁_wf : ∀ c Al, E c = some Al → c = S1.ind₁.name → circleSetModelInterp.Wf (axEnv HoTT0.S1.ind₁))
    (hS1_ind₁_base_wf : ∀ c Al, E c = some Al → c = S1.ind₁_base.name → circleSetModelInterp.Wf (axEnv HoTT0.S1.ind₁_base))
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
      (c = S1.ind₁_base.name ∧ Al.1 = (S1.ind₁_base.tp, S1.ind₁_base.l))) :
    circleSetModelInterp.Wf E where
  ax := by
    intro c Al eq
    rcases hE c Al eq with
      ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ |
      ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩
    · obtain ⟨⟨T, l⟩, _⟩ := Al; cases hAl
      exact ⟨setModel_isGrpd₀_all_witness, rfl, setModel_isGrpd₀_all_tp,
        circleInterp_ofType_of_empty (setModelEmptyInterp.interpTy_mem isGrpd₀_all.wf_tp),
        setModel_isGrpd₀_all_witness_tp⟩
    · obtain ⟨⟨T, l⟩, _⟩ := Al; cases hAl
      exact ⟨setModel_funext₀₀_witness, rfl, setModel_funext₀₀_tp,
        circleInterp_ofType_of_empty (setModelEmptyInterp.interpTy_mem funext₀₀.wf_tp),
        setModel_funext₀₀_witness_tp⟩
    · obtain ⟨⟨T, l⟩, _⟩ := Al; cases hAl
      exact ⟨setModel_setUv₀₀_witness, rfl, setModel_setUv₀₀_tp,
        circleInterp_ofType_of_empty (setModelEmptyInterp.interpTy_mem setUv₀₀.wf_tp),
        setModel_setUv₀₀_witness_tp⟩
    · obtain ⟨⟨T, l⟩, _⟩ := Al; cases hAl
      exact ⟨funext₀₁Witness, rfl, funext₀₁Type,
        circleInterp_mem_of_eqTp circleSetModelInterp_wf_empty funext₀₁_tp_eq_nf
          (funext₀₁Type_mem_ofType circleSetModelInterp),
        funext₀₁Witness_tp⟩
    · obtain ⟨⟨T, l⟩, _⟩ := Al; cases hAl
      exact ⟨s1Witness, rfl, (S.homSucc 1 (by decide)).wkU ChosenTerminal.terminal,
        circleInterp_mem_of_eqTp circleSetModelInterp_wf_empty S1_tp_eq_nf
          (s1T₀_mem_ofType circleSetModelInterp),
        s1Witness_tp⟩
    · obtain ⟨⟨T, l⟩, _⟩ := Al; cases hAl
      exact ⟨s1BaseWitness, rfl, Circle.circleTy (Γ := ChosenTerminal.terminal),
        circleInterp_mem_of_eqTp (hS1_base_wf _ _ eq rfl) S1_base_tp_eq_nf
          (s1BaseT₀_mem_ofType circleSetModelInterp (cS1 := ``S1) rfl),
        s1BaseWitness_tp⟩
    · obtain ⟨⟨T, l⟩, _⟩ := Al; cases hAl
      exact ⟨s1LoopWitness, rfl,
        I1.Id s1BaseWitness s1BaseWitness s1BaseWitness_tp s1BaseWitness_tp,
        circleInterp_mem_of_eqTp (hS1_loop_wf _ _ eq rfl) S1_loop_tp_eq_nf
          (s1LoopT₀_mem_ofType circleSetModelInterp (cS1 := ``S1) (cBase := ``S1.base) rfl rfl),
        s1LoopWitness_tp⟩
    · obtain ⟨⟨T, l⟩, _⟩ := Al; cases hAl
      exact ⟨s1Rec₁Witness, rfl, s1Rec₁Type,
        circleInterp_mem_of_eqTp (hS1_rec₁_wf _ _ eq rfl) S1_rec₁_tp_eq_nf
          (s1Rec₁Type_mem_ofType circleSetModelInterp (cS1 := ``S1) rfl),
        s1Rec₁Witness_tp⟩
    · obtain ⟨⟨T, l⟩, _⟩ := Al; cases hAl
      exact ⟨s1Rec₁BaseWitness, rfl, s1Rec₁BaseType,
        circleInterp_mem_of_eqTp (hS1_rec₁_base_wf _ _ eq rfl) S1_rec₁_base_tp_eq_nf
          (s1Rec₁BaseType_mem_ofType circleSetModelInterp
            (cS1 := ``S1) (cBase := ``S1.base) (cRec := ``S1.rec₁) rfl rfl rfl),
        s1Rec₁BaseWitness_tp⟩
    · obtain ⟨⟨T, l⟩, _⟩ := Al; cases hAl
      exact ⟨s1Rec₁LoopWitness, rfl, s1Rec₁LoopType,
        circleInterp_mem_of_eqTp (hS1_rec₁_loop_wf _ _ eq rfl) S1_rec₁_loop_tp_eq_nf
          (s1Rec₁LoopType_mem_ofType circleSetModelInterp
            (cS1 := ``S1) (cBase := ``S1.base) (cLoop := ``S1.loop)
            (cRec := ``S1.rec₁) (cRecBase := ``S1.rec₁_base) rfl rfl rfl rfl rfl),
        s1Rec₁LoopWitness_tp⟩
    · obtain ⟨⟨T, l⟩, _⟩ := Al; cases hAl
      exact ⟨s1Ind₁Witness, rfl, s1Ind₁Type,
        circleInterp_mem_of_eqTp (hS1_ind₁_wf _ _ eq rfl) S1_ind₁_tp_eq_nf
          (s1Ind₁Type_mem_ofType circleSetModelInterp
            (cS1 := ``S1) (cBase := ``S1.base) (cLoop := ``S1.loop) rfl rfl rfl),
        s1Ind₁Witness_tp⟩
    · obtain ⟨⟨T, l⟩, _⟩ := Al; cases hAl
      exact ⟨s1Ind₁BaseWitness, rfl, s1Ind₁BaseType,
        circleInterp_mem_of_eqTp (hS1_ind₁_base_wf _ _ eq rfl) S1_ind₁_base_tp_eq_nf
          (s1Ind₁BaseType_mem_ofType circleSetModelInterp
            (cS1 := ``S1) (cBase := ``S1.base) (cLoop := ``S1.loop) (cInd := ``S1.ind₁)
            rfl rfl rfl rfl),
        s1Ind₁BaseWitness_tp⟩

private lemma circleSetModelInterp_wf_S1_base :
    circleSetModelInterp.Wf (axEnv HoTT0.S1.base) :=
  circleSetModelInterp_wf_of_cases
    (fun _ _ eq hc => by subst hc; simp [axEnv, Axioms.snoc, Axioms.empty, S1, S1.base] at eq)
    (fun _ _ eq hc => by subst hc; simp [axEnv, Axioms.snoc, Axioms.empty, S1, S1.loop] at eq)
    (fun _ _ eq hc => by subst hc; simp [axEnv, Axioms.snoc, Axioms.empty, S1, S1.rec₁] at eq)
    (fun _ _ eq hc => by subst hc; simp [axEnv, Axioms.snoc, Axioms.empty, S1, S1.rec₁_base] at eq)
    (fun _ _ eq hc => by subst hc; simp [axEnv, Axioms.snoc, Axioms.empty, S1, S1.rec₁_loop] at eq)
    (fun _ _ eq hc => by subst hc; simp [axEnv, Axioms.snoc, Axioms.empty, S1, S1.ind₁] at eq)
    (fun _ _ eq hc => by subst hc; simp [axEnv, Axioms.snoc, Axioms.empty, S1, S1.ind₁_base] at eq)
    (fun c Al eq => by
      rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
      cases eq)

private lemma circleSetModelInterp_wf_S1_loop :
    circleSetModelInterp.Wf (axEnv HoTT0.S1.loop) :=
  circleSetModelInterp_wf_of_cases
    (fun _ _ _ _ => circleSetModelInterp_wf_S1_base)
    (fun _ _ eq hc => by subst hc; simp [axEnv, Axioms.snoc, Axioms.empty, S1, S1.base, S1.loop] at eq)
    (fun _ _ eq hc => by subst hc; simp [axEnv, Axioms.snoc, Axioms.empty, S1, S1.base, S1.rec₁] at eq)
    (fun _ _ eq hc => by subst hc; simp [axEnv, Axioms.snoc, Axioms.empty, S1, S1.base, S1.rec₁_base] at eq)
    (fun _ _ eq hc => by subst hc; simp [axEnv, Axioms.snoc, Axioms.empty, S1, S1.base, S1.rec₁_loop] at eq)
    (fun _ _ eq hc => by subst hc; simp [axEnv, Axioms.snoc, Axioms.empty, S1, S1.base, S1.ind₁] at eq)
    (fun _ _ eq hc => by subst hc; simp [axEnv, Axioms.snoc, Axioms.empty, S1, S1.base, S1.ind₁_base] at eq)
    (fun c Al eq => by
      rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
      rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
      cases eq)

private lemma circleSetModelInterp_wf_S1_rec₁ :
    circleSetModelInterp.Wf (axEnv HoTT0.S1.rec₁) :=
  circleSetModelInterp_wf_S1_base

private lemma circleSetModelInterp_wf_S1_rec₁_base :
    circleSetModelInterp.Wf (axEnv HoTT0.S1.rec₁_base) :=
  circleSetModelInterp_wf_of_cases
    (fun _ _ _ _ => circleSetModelInterp_wf_S1_base)
    (fun _ _ _ _ => circleSetModelInterp_wf_S1_loop)
    (fun _ _ _ _ => circleSetModelInterp_wf_S1_rec₁)
    (fun _ _ eq hc => by subst hc; simp [axEnv, Axioms.snoc, Axioms.empty, S1, S1.base, S1.rec₁, S1.rec₁_base] at eq)
    (fun _ _ eq hc => by subst hc; simp [axEnv, Axioms.snoc, Axioms.empty, S1, S1.base, S1.rec₁, S1.rec₁_loop] at eq)
    (fun _ _ eq hc => by subst hc; simp [axEnv, Axioms.snoc, Axioms.empty, S1, S1.base, S1.rec₁, S1.ind₁] at eq)
    (fun _ _ eq hc => by subst hc; simp [axEnv, Axioms.snoc, Axioms.empty, S1, S1.base, S1.rec₁, S1.ind₁_base] at eq)
    (fun c Al eq => by
      rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
      rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
      rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
      cases eq)

private lemma circleSetModelInterp_wf_S1_rec₁_loop :
    circleSetModelInterp.Wf (axEnv HoTT0.S1.rec₁_loop) :=
  circleSetModelInterp_wf_of_cases
    (fun _ _ _ _ => circleSetModelInterp_wf_S1_base)
    (fun _ _ _ _ => circleSetModelInterp_wf_S1_loop)
    (fun _ _ _ _ => circleSetModelInterp_wf_S1_rec₁)
    (fun _ _ _ _ => circleSetModelInterp_wf_S1_rec₁_base)
    (fun _ _ eq hc => by subst hc; simp [axEnv, Axioms.snoc, Axioms.empty, S1, S1.base, S1.loop, S1.rec₁, S1.rec₁_base, S1.rec₁_loop] at eq)
    (fun _ _ eq hc => by subst hc; simp [axEnv, Axioms.snoc, Axioms.empty, S1, S1.base, S1.loop, S1.rec₁, S1.rec₁_base, S1.ind₁] at eq)
    (fun _ _ eq hc => by subst hc; simp [axEnv, Axioms.snoc, Axioms.empty, S1, S1.base, S1.loop, S1.rec₁, S1.rec₁_base, S1.ind₁_base] at eq)
    (fun c Al eq => by
      rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
      rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
      rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
      rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
      rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
      cases eq)

private lemma circleSetModelInterp_wf_S1_ind₁ :
    circleSetModelInterp.Wf (axEnv HoTT0.S1.ind₁) :=
  circleSetModelInterp_wf_of_cases
    (fun _ _ _ _ => circleSetModelInterp_wf_S1_base)
    (fun _ _ _ _ => circleSetModelInterp_wf_S1_loop)
    (fun _ _ _ _ => circleSetModelInterp_wf_S1_rec₁)
    (fun _ _ _ _ => circleSetModelInterp_wf_S1_rec₁_base)
    (fun _ _ _ _ => circleSetModelInterp_wf_S1_rec₁_loop)
    (fun _ _ eq hc => by subst hc; simp [axEnv, Axioms.snoc, Axioms.empty, S1, S1.base, S1.loop, S1.ind₁] at eq)
    (fun _ _ eq hc => by subst hc; simp [axEnv, Axioms.snoc, Axioms.empty, S1, S1.base, S1.loop, S1.ind₁_base] at eq)
    (fun c Al eq => by
      rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
      rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
      rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
      cases eq)

private lemma circleSetModelInterp_wf_S1_ind₁_base :
    circleSetModelInterp.Wf (axEnv HoTT0.S1.ind₁_base) :=
  circleSetModelInterp_wf_of_cases
    (fun _ _ _ _ => circleSetModelInterp_wf_S1_base)
    (fun _ _ _ _ => circleSetModelInterp_wf_S1_loop)
    (fun _ _ _ _ => circleSetModelInterp_wf_S1_rec₁)
    (fun _ _ _ _ => circleSetModelInterp_wf_S1_rec₁_base)
    (fun _ _ _ _ => circleSetModelInterp_wf_S1_rec₁_loop)
    (fun _ _ _ _ => circleSetModelInterp_wf_S1_ind₁)
    (fun _ _ eq hc => by subst hc; simp [axEnv, Axioms.snoc, Axioms.empty, S1, S1.base, S1.loop, S1.ind₁, S1.ind₁_base] at eq)
    (fun c Al eq => by
      rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
      rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
      rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
      rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
      cases eq)

/-- Unified soundness for any axiom environment over our 12 axioms in `SetModel.uHomSeq`. -/
theorem circleSetModelInterp_wf_of_mem {E : Axioms Lean.Name}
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
      (c = S1.ind₁_base.name ∧ Al.1 = (S1.ind₁_base.tp, S1.ind₁_base.l))) :
    circleSetModelInterp.Wf E :=
  circleSetModelInterp_wf_of_cases
    (fun _ _ _ _ => circleSetModelInterp_wf_S1_base)
    (fun _ _ _ _ => circleSetModelInterp_wf_S1_loop)
    (fun _ _ _ _ => circleSetModelInterp_wf_S1_rec₁)
    (fun _ _ _ _ => circleSetModelInterp_wf_S1_rec₁_base)
    (fun _ _ _ _ => circleSetModelInterp_wf_S1_rec₁_loop)
    (fun _ _ _ _ => circleSetModelInterp_wf_S1_ind₁)
    (fun _ _ _ _ => circleSetModelInterp_wf_S1_ind₁_base)
    hE

/-- Combined axiom environment containing all 12 axioms simultaneously:
`{isGrpd₀_all, funext₀₀, setUv₀₀, funext₀₁, S1, S1.base, S1.loop, S1.rec₁, S1.rec₁_base, S1.rec₁_loop, S1.ind₁, S1.ind₁_base}`. -/
def circleAllAxioms : Axioms Lean.Name :=
  (((((((((hott₀AllAxioms.snoc
    funext₀₁.l funext₀₁.name funext₀₁.tp funext₀₁.wf_tp.le_univMax funext₀₁.wf_tp.isClosed).snoc
    S1.l S1.name S1.tp S1.wf_tp.le_univMax S1.wf_tp.isClosed).snoc
    S1.base.l S1.base.name S1.base.tp S1.base.wf_tp.le_univMax S1.base.wf_tp.isClosed).snoc
    S1.loop.l S1.loop.name S1.loop.tp S1.loop.wf_tp.le_univMax S1.loop.wf_tp.isClosed).snoc
    S1.rec₁.l S1.rec₁.name S1.rec₁.tp S1.rec₁.wf_tp.le_univMax S1.rec₁.wf_tp.isClosed).snoc
    S1.rec₁_base.l S1.rec₁_base.name S1.rec₁_base.tp S1.rec₁_base.wf_tp.le_univMax S1.rec₁_base.wf_tp.isClosed).snoc
    S1.rec₁_loop.l S1.rec₁_loop.name S1.rec₁_loop.tp S1.rec₁_loop.wf_tp.le_univMax S1.rec₁_loop.wf_tp.isClosed).snoc
    S1.ind₁.l S1.ind₁.name S1.ind₁.tp S1.ind₁.wf_tp.le_univMax S1.ind₁.wf_tp.isClosed).snoc
    S1.ind₁_base.l S1.ind₁_base.name S1.ind₁_base.tp S1.ind₁_base.wf_tp.le_univMax S1.ind₁_base.wf_tp.isClosed)

/-- Joint soundness of all 12 axioms simultaneously in `GroupoidModel.SetModel.uHomSeq`. -/
theorem circleSetModelInterp_wf_all : circleSetModelInterp.Wf circleAllAxioms :=
  circleSetModelInterp_wf_of_mem fun c Al eq => by
    unfold circleAllAxioms hott₀AllAxioms hott₀BothAxioms CheckedAx.snocAxioms at eq
    rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
    rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
    rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
    rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
    rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
    rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
    rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
    rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
    rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
    rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
    rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
    rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
    cases eq

/-- Soundness of the exact axiom environment of `HoTT0.pi1_S1_equiv_ZInt` in `SetModel.uHomSeq`. -/
theorem circleSetModelInterp_wf_pi1 : circleSetModelInterp.Wf (defEnv HoTT0.pi1_S1_equiv_ZInt) :=
  circleSetModelInterp_wf_of_mem fun c Al eq => by
    rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
    rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
    rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
    rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
    rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
    rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
    rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
    rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
    rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
    rcases axioms_snoc_eq_some eq with h | eq; · simp [h]
    cases eq

instance : Fact (circleSetModelInterp.Wf circleAllAxioms) := ⟨circleSetModelInterp_wf_all⟩
instance : Fact (circleSetModelInterp.Wf (defEnv HoTT0.pi1_S1_equiv_ZInt)) := ⟨circleSetModelInterp_wf_pi1⟩

/-! ## 5. Compiled Classical Theorem `π₁(S¹) ≃ ℤ` in `GroupoidModel.SetModel.uHomSeq` -/

/-- The synthetic encode–decode proof `HoTT0.pi1_S1_equiv_ZInt : isEquiv₁₀ winding`
compiled down to a morphism `𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[1].Tm` in the set-univalent
groupoid model `GroupoidModel.SetModel.uHomSeq`. -/
def setModel_pi1_S1_equiv_ZInt : 𝟭_ Ctx.{4} ⟶ SetModel.uHomSeq[1].Tm :=
  circleSetModelInterp.interpTm pi1_S1_equiv_ZInt.wf_val

/-- Machine-checked typing of the compiled `π₁(S¹) ≃ ℤ` equivalence in `SetModel.uHomSeq`:
`setModel_pi1_S1_equiv_ZInt` inhabits the interpreted type `⟦isEquiv₁₀ winding⟧` in `SetModel.uHomSeq`. -/
theorem setModel_pi1_S1_equiv_ZInt_tp :
    setModel_pi1_S1_equiv_ZInt ≫ SetModel.uHomSeq[1].tp =
      circleSetModelInterp.interpTy pi1_S1_equiv_ZInt.wf_tp :=
  circleSetModelInterp.interpTm_tp pi1_S1_equiv_ZInt.wf_val

end CircleSemantics
end HoTT0

end
