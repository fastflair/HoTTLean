module

public import HoTTLean.Groupoids.SetModelWTypeBridgeRec

/-!
# Semantic Witness & Bridge for `W.rec₀_sup`

Constructs the closed semantic witness `wRecSupWitness` in `GroupoidModel.SetModel.uHomSeq`
for the propositional β-computation rule `HoTT0.W.rec₀_sup`, and proves
`wRecSupWitness_mem_ofType` matching the syntactic normal-form type `wRecSupExpr`.

Uses `Interpretation.CSb` (`CSb.up`, `CSb.snoc`, `mem_ofType_ofTerm_subst`) to pull back
the `WRecCtx` codomains directly without re-proving codomain memberships.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory ChosenTerminal
open Model.UnstructuredUniverse Interpretation
open GroupoidModel GroupoidModel.SetModel GroupoidModel.SetModel.WType GroupoidModel.SetModel.TruncQuot
open GroupoidModel.SetModel.CircleBridge GroupoidModel.SetModel.TruncBridge
open GroupoidModel.SetModel.QuotBridge GroupoidModel.SetModel.WTypeBridge

namespace GroupoidModel.SetModel.WTypeBridge

@[expose] public section

/-! ## `CSb` Helpers -/

/-- Transport an `I.CSb` along an equality of underlying morphisms. -/
def csbCast {χ : Type*} {I : Interpretation χ S} {Δ Γ : S.CObj} {σ₁ σ₂ : Δ.1 ⟶ Γ.1}
    (h : σ₁ = σ₂) (c : I.CSb Δ Γ σ₁) : I.CSb Δ Γ σ₂ :=
  h ▸ c

lemma csbCast_toSb {χ : Type*} {I : Interpretation χ S} {Δ Γ : S.CObj} {σ₁ σ₂ : Δ.1 ⟶ Γ.1}
    (h : σ₁ = σ₂) (c : I.CSb Δ Γ σ₁) : (csbCast h c).toSb = c.toSb := by
  subst h; rfl

/-- Depth of an `ExtSeq` context extension chain. -/
def extLen : ∀ {Δ Γ : Ctx}, S.ExtSeq Δ Γ → Nat
  | _, _, .nil => 0
  | _, _, .snoc ext _ _ => extLen ext + 1

/-- Purely syntactic de Bruijn shift substitution `k ↦ bvar (k + n)`. -/
def shiftSb {χ : Type*} (n : Nat) : Nat → SynthLean.Expr χ :=
  fun k => .bvar (k + n)

/-- Terminal substitution `Γ ⟶ W0` (`nilCObj`) bundled with its syntactic `shiftSb` equality. -/
def csbTerminalWithSb {χ : Type*} (I : Interpretation χ S) :
    ∀ {Γ : Ctx} (ext : S.ExtSeq ChosenTerminal.terminal Γ),
      { c : I.CSb ⟨Γ, ext⟩ W0 (isTerminal.from Γ) // c.toSb = shiftSb (extLen ext) } := by
  intro Γ ext
  induction ext with
  | nil =>
    refine ⟨csbCast (isTerminal.hom_ext ..) (CSb.id S.nilCObj), ?_⟩
    exact (csbCast_toSb ..).trans (by funext k; simp [CSb.toSb, extLen, shiftSb])
  | @snoc Γ' l ext' hl X ih =>
    refine ⟨csbCast (isTerminal.hom_ext ..) ((CSb.wk (Γ := ⟨Γ', ext'⟩) hl X false).comp ih.1), ?_⟩
    refine (csbCast_toSb ..).trans ?_
    funext k
    simp only [CSb.toSb, SynthLean.Expr.comp, ih.2, shiftSb, SynthLean.Expr.wk, extLen]
    congr 1

/-- Terminal substitution `Γ ⟶ W0` (`nilCObj`) for any `Γ : S.CObj`. -/
def csbTerminal {χ : Type*} (I : Interpretation χ S) (Γ : S.CObj) :
    I.CSb Γ W0 (isTerminal.from Γ.1) :=
  (csbTerminalWithSb I Γ.2).1

lemma csbTerminal_toSb {χ : Type*} (I : Interpretation χ S) (Γ : S.CObj) :
    (csbTerminal I Γ).toSb = shiftSb (extLen Γ.2) :=
  (csbTerminalWithSb I Γ.2).2

set_option backward.isDefEq.respectTransparency false in
/-- One-step `CSb` application of a `lam`-backed term: pulls codomain along `csb.up`,
    applies `app_mem_ofTerm`, and β-reduces `app (lam body) a = substCons σ A a ≫ body`. -/
lemma csb_app_lam_mem {χ : Type*} (I : Interpretation χ S)
    {l₁ l₂ : Nat} (hl₁ : l₁ < S.length + 1) (hl₂ : l₂ < S.length + 1)
    {Δ Γ : S.CObj} {σ : Δ.1 ⟶ Γ.1} (csb : I.CSb Δ Γ σ)
    {A : Γ.1 ⟶ S[l₁].Ty} {B : (Γ.snoc hl₁ A).1 ⟶ S[l₂].Ty}
    {eB ef ea : SynthLean.Expr χ}
    (hB : B ∈ I.ofType (Γ.snoc hl₁ A) l₂ eB hl₂)
    {body : (Γ.snoc hl₁ A).1 ⟶ S[l₂].Tm} (hbody_tp : body ≫ S[l₂].tp = B)
    (hmf : σ ≫ (S.polyPi l₁ l₂ hl₁ hl₂).lam B body hbody_tp ∈
      I.ofTerm Δ (max l₁ l₂) ef (Nat.max_lt.mpr ⟨hl₁, hl₂⟩))
    {a : Δ.1 ⟶ S[l₁].Tm} (ha : a ≫ S[l₁].tp = σ ≫ A)
    (hma : a ∈ I.ofTerm Δ l₁ ea hl₁) :
    S[l₁].substCons σ A a ha ≫ body ∈
      I.ofTerm Δ l₂ (.app l₁ (eB.subst (SynthLean.Expr.up csb.toSb)) ef ea) hl₂ := by
  let P := S.polyPi l₁ l₂ hl₁ hl₂
  let wkσ : (Δ.snoc hl₁ (σ ≫ A)).1 ⟶ (Γ.snoc hl₁ A).1 := S[l₁].substWk σ A (σ ≫ A) rfl
  have hB_pull : wkσ ≫ B ∈ I.ofType (Δ.snoc hl₁ (σ ≫ A)) l₂ (eB.subst (SynthLean.Expr.up csb.toSb)) hl₂ :=
    (I.mem_ofType_ofTerm_subst hl₂ (csb.up hl₁ A (σ ≫ A) rfl) (by simp)).1 hB
  have hf_tp : (σ ≫ P.lam B body hbody_tp) ≫ S[max l₁ l₂].tp = P.Pi (wkσ ≫ B) := by
    rw [Category.assoc, P.lam_tp, ← P.Pi_comp σ (σA := σ ≫ A) (eq := rfl)]
  have happ_mem := app_mem_ofTerm I hl₁ hl₂ hf_tp ha hB_pull hmf hma
  have happ_eq : P.app (wkσ ≫ B) (σ ≫ P.lam B body hbody_tp) hf_tp a ha =
      S[l₁].substCons σ A a ha ≫ body := by
    have hlam : σ ≫ P.lam B body hbody_tp =
        P.lam (wkσ ≫ B) (wkσ ≫ body) (by rw [Category.assoc, hbody_tp]) :=
      (P.lam_comp σ B body hbody_tp (σA := σ ≫ A) (eq := rfl)).symm
    have hβ : P.app (wkσ ≫ B) (σ ≫ P.lam B body hbody_tp) hf_tp a ha =
        S[l₁].sec (σ ≫ A) a ha ≫ wkσ ≫ body := by
      have haux : ∀ (f : Δ.1 ⟶ S[max l₁ l₂].Tm) (hf : f ≫ S[max l₁ l₂].tp = P.Pi (wkσ ≫ B))
          (heq : f = P.lam (wkσ ≫ B) (wkσ ≫ body) (by rw [Category.assoc, hbody_tp])),
          P.app (wkσ ≫ B) f hf a ha = S[l₁].sec (σ ≫ A) a ha ≫ wkσ ≫ body := by
        rintro _ hf rfl; exact P.app_lam ..
      exact haux _ hf_tp hlam
    refine hβ.trans ?_
    rw [← Category.assoc]
    congr 1
    apply (S[l₁].disp_pullback A).hom_ext
    · rw [Category.assoc, substWk_var, sec_var, substCons_var]
    · rw [Category.assoc, substWk_disp, ← Category.assoc, sec_disp, Category.id_comp, substCons_disp]
  exact happ_eq ▸ happ_mem

/-- One-step `CSb` application of an arbitrary term `f` whose type is `σ ≫ P.Pi B` (e.g. `s` in `W.rec₀_sup`). -/
lemma csb_app_unLam_mem {χ : Type*} (I : Interpretation χ S)
    {l₁ l₂ : Nat} (hl₁ : l₁ < S.length + 1) (hl₂ : l₂ < S.length + 1)
    {Δ Γ : S.CObj} {σ : Δ.1 ⟶ Γ.1} (csb : I.CSb Δ Γ σ)
    {A : Γ.1 ⟶ S[l₁].Ty} {B : (Γ.snoc hl₁ A).1 ⟶ S[l₂].Ty}
    {eB ef ea : SynthLean.Expr χ}
    (hB : B ∈ I.ofType (Γ.snoc hl₁ A) l₂ eB hl₂)
    {f : Γ.1 ⟶ S[max l₁ l₂].Tm} (hf : f ≫ S[max l₁ l₂].tp = (S.polyPi l₁ l₂ hl₁ hl₂).Pi B)
    (hmf : σ ≫ f ∈ I.ofTerm Δ (max l₁ l₂) ef (Nat.max_lt.mpr ⟨hl₁, hl₂⟩))
    {a : Δ.1 ⟶ S[l₁].Tm} (ha : a ≫ S[l₁].tp = σ ≫ A)
    (hma : a ∈ I.ofTerm Δ l₁ ea hl₁) :
    S[l₁].substCons σ A a ha ≫ (S.polyPi l₁ l₂ hl₁ hl₂).unLam B f hf ∈
      I.ofTerm Δ l₂ (.app l₁ (eB.subst (SynthLean.Expr.up csb.toSb)) ef ea) hl₂ := by
  let P := S.polyPi l₁ l₂ hl₁ hl₂
  have hlam : f = P.lam B (P.unLam B f hf) (P.unLam_tp ..) := (P.lam_unLam B f hf).symm
  have hmf' : σ ≫ P.lam B (P.unLam B f hf) (P.unLam_tp ..) ∈
      I.ofTerm Δ (max l₁ l₂) ef (Nat.max_lt.mpr ⟨hl₁, hl₂⟩) := hlam ▸ hmf
  exact csb_app_lam_mem I hl₁ hl₂ csb hB (P.unLam_tp ..) hmf' ha hma

/-! ## 4. `W.rec₀_sup` Witness -/

namespace WRecBetaCtx

open WRecCtx

abbrev W5A : S.CObj := W4S.snoc h0len WA4S
abbrev WSub5A : W5A.1 ⟶ U0.Ty := s0WSubPiTy WA4S WB4S
abbrev W6F : S.CObj := W5A.snoc h0len WSub5A
abbrev WBa6F : W6F.1 ⟶ U0.Ty := U0.disp WSub5A ≫ WB4S
abbrev W7B : S.CObj := W6F.snoc h0len WBa6F

abbrev supSec : W6F.1 ⟶ (W4S.snoc h0len WTy4S).1 :=
  U0.substCons (U0.disp WSub5A ≫ U0.disp WA4S) WTy4S (s0WSup WA4S WB4S) (s0WSup_tp WA4S WB4S)

abbrev recLhs : W6F.1 ⟶ U0.Tm :=
  supSec ≫ wRec WA4S WB4S WP4S sUncurry sUncurry_tp

lemma recLhs_tp : recLhs ≫ U0.tp = supSec ≫ WP4S :=
  (Category.assoc ..).trans (congrArg (supSec ≫ ·) (wRec_tp ..))

abbrev recIh : W6F.1 ⟶ U0.Tm :=
  wRecIhTm WA4S WB4S WP4S sUncurry sUncurry_tp

lemma recIh_tp : recIh ≫ U0.tp = s0WIhPiTy WA4S WB4S WP4S :=
  wRecIhTm_tp WA4S WB4S WP4S sUncurry sUncurry_tp

abbrev recRhs : W6F.1 ⟶ U0.Tm :=
  U0.sec (s0WIhPiTy WA4S WB4S WP4S) recIh recIh_tp ≫ sUncurry

set_option backward.isDefEq.respectTransparency false in
lemma recRhs_tp : recRhs ≫ U0.tp = supSec ≫ WP4S := by
  rw [Category.assoc, sUncurry_tp]
  dsimp only [s0WStepTargetTy, s0WSupSubst, supSec]
  rw [← Category.assoc]
  congr 1
  apply (U0.disp_pullback WTy4S).hom_ext
  · rw [Category.assoc, substCons_var, ← Category.assoc, sec_disp, Category.id_comp, substCons_var]
  · rw [Category.assoc, substCons_disp, ← Category.assoc, ← Category.assoc, sec_disp,
      Category.id_comp, substCons_disp]

abbrev idBeta6F : W6F.1 ⟶ U0.Ty :=
  I0.Id recLhs recRhs recLhs_tp recRhs_tp

def betaTm : W6F.1 ⟶ U0.Tm :=
  wRecSup WA4S WB4S WP4S sUncurry sUncurry_tp

lemma betaTm_tp : betaTm ≫ U0.tp = idBeta6F :=
  wRecSup_tp WA4S WB4S WP4S sUncurry sUncurry_tp

end WRecBetaCtx

/-- Closed semantic witness for `HoTT0.W.rec₀_sup` in `SetModel.uHomSeq`. -/
def wRecSupWitness : W0.1 ⟶ U1.Tm :=
  P11.lam (P11.Pi (P10.Pi (P00.Pi (P00.Pi (P00.Pi WRecBetaCtx.idBeta6F)))))
    (P11.lam (P10.Pi (P00.Pi (P00.Pi (P00.Pi WRecBetaCtx.idBeta6F))))
      (P10.lam (P00.Pi (P00.Pi (P00.Pi WRecBetaCtx.idBeta6F)))
        (P00.lam (P00.Pi (P00.Pi WRecBetaCtx.idBeta6F))
          (P00.lam (P00.Pi WRecBetaCtx.idBeta6F)
            (P00.lam WRecBetaCtx.idBeta6F WRecBetaCtx.betaTm WRecBetaCtx.betaTm_tp)
            (P00.lam_tp ..))
          (P00.lam_tp ..))
        (P00.lam_tp ..))
      (P10.lam_tp ..))
    (P11.lam_tp ..)

lemma wRecSupWitness_tp :
    wRecSupWitness ≫ U1.tp =
      P11.Pi (P11.Pi (P10.Pi (P00.Pi (P00.Pi (P00.Pi WRecBetaCtx.idBeta6F))))) :=
  P11.lam_tp ..

/-! ## `W.rec₀` Codomain Bundle & 5-Step Application Lemma via `CSb` -/

/-- Canonical variables of `W4S`. -/
abbrev w4SA : WRecCtx.W4S.1 ⟶ U1.Tm :=
  U0.disp WRecCtx.WStep3P ≫ U1.disp (famPiTy WTy2) ≫ U1.disp WFam1 ≫ U1.var (wkU0 W0.1)
abbrev w4SB : WRecCtx.W4S.1 ⟶ U1.Tm :=
  U0.disp WRecCtx.WStep3P ≫ U1.disp (famPiTy WTy2) ≫ U1.var WFam1
abbrev w4SP : WRecCtx.W4S.1 ⟶ U1.Tm :=
  U0.disp WRecCtx.WStep3P ≫ U1.var (famPiTy WTy2)
abbrev w4SS : WRecCtx.W4S.1 ⟶ U0.Tm :=
  U0.var WRecCtx.WStep3P

lemma w4SA_tp : w4SA ≫ U1.tp = wkU0 WRecCtx.W4S.1 :=
  (Category.assoc ..).trans <|
    (congrArg (U0.disp WRecCtx.WStep3P ≫ ·)
      ((Category.assoc ..).trans <|
        (congrArg (U1.disp (famPiTy WTy2) ≫ ·)
          ((Category.assoc ..).trans <|
            (congrArg (U1.disp WFam1 ≫ ·) ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))).trans
              ((S.homSucc 0 h0lt).comp_wkU _))).trans
          ((S.homSucc 0 h0lt).comp_wkU _))).trans
      ((S.homSucc 0 h0lt).comp_wkU _)

set_option backward.isDefEq.respectTransparency false in
lemma w4SB_tp : w4SB ≫ U1.tp = famPiTy WRecCtx.WA4S := by
  rw [Category.assoc, Category.assoc, U1.var_tp, comp_famPiTy (U1.disp WFam1) WA1 WA2 rfl,
    comp_famPiTy (U1.disp (famPiTy WTy2)) WA2 WRecCtx.WA3P rfl,
    comp_famPiTy (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P WRecCtx.WA4S rfl]

set_option backward.isDefEq.respectTransparency false in
lemma w4SP_tp : w4SP ≫ U1.tp = famPiTy WRecCtx.WTy4S := by
  rw [Category.assoc, U1.var_tp,
    comp_famPiTy (U1.disp (famPiTy WTy2)) WTy2 WRecCtx.WTy3P WRecCtx.disp_WTy2_eq,
    comp_famPiTy (U0.disp WRecCtx.WStep3P) WRecCtx.WTy3P WRecCtx.WTy4S WRecCtx.disp_WTy3P_eq]

/-- Syntactic helper for `W.rec₀ eA eB eP es ew` generated via `Expr.subst` from `wRecExpr`'s codomains. -/
def eWRecViaSb {χ : Type*} (cW cSup cRec : χ)
    (sb0 : Nat → SynthLean.Expr χ) (eA eB eP es ew : SynthLean.Expr χ) : SynthLean.Expr χ :=
  let eSubPi : SynthLean.Expr χ :=
    .pi 0 0 (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0))) (eWApp cW 4 3)
  let eIhPi : SynthLean.Expr χ :=
    .pi 0 0 (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 1)))
      (.el (.app 0 (.univ 0) (.bvar 3) (.app 0 (eWApp cW 6 5) (.bvar 1) (.bvar 0))))
  let eStepTarget : SynthLean.Expr χ :=
    .el (.app 0 (.univ 0) (.bvar 3) (eWSup cW cSup (.bvar 5) (.bvar 4) (.bvar 2) (.bvar 1)))
  let eStep : SynthLean.Expr χ :=
    .pi 0 0 (.el (.bvar 2)) (.pi 0 0 eSubPi (.pi 0 0 eIhPi eStepTarget))
  let eC1 : SynthLean.Expr χ :=
    .pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0))
      (.pi 1 0 (.pi 0 1 (eWApp cW 1 0) (.univ 0))
        (.pi 0 0 eStep
          (.pi 0 0 (eWApp cW 3 2) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0))))))
  let eC2 : SynthLean.Expr χ :=
    .pi 1 0 (.pi 0 1 (eWApp cW 1 0) (.univ 0))
      (.pi 0 0 eStep
        (.pi 0 0 (eWApp cW 3 2) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0)))))
  let eC3 : SynthLean.Expr χ :=
    .pi 0 0 eStep
      (.pi 0 0 (eWApp cW 3 2) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0))))
  let eC4 : SynthLean.Expr χ :=
    .pi 0 0 (eWApp cW 3 2) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0)))
  let eC5 : SynthLean.Expr χ :=
    .el (.app 0 (.univ 0) (.bvar 2) (.bvar 0))
  let sb1 := SynthLean.Expr.snoc sb0 eA
  let sb2 := SynthLean.Expr.snoc sb1 eB
  let sb3 := SynthLean.Expr.snoc sb2 eP
  let sb4 := SynthLean.Expr.snoc sb3 es
  .app 0 (eC5.subst (SynthLean.Expr.up sb4))
    (.app 0 (eC4.subst (SynthLean.Expr.up sb3))
      (.app 1 (eC3.subst (SynthLean.Expr.up sb2))
        (.app 1 (eC2.subst (SynthLean.Expr.up sb1))
          (.app 1 (eC1.subst (SynthLean.Expr.up sb0)) (.ax cRec (wRecExpr cW cSup)) eA)
          eB) eP) es) ew

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating `W.rec₀` over any context `Γ` with `τ : Γ.1 ⟶ W4S.1` produces `substCons τ WTy4S wTm ≫ wRec`. -/
lemma wRecApp_over_W4S_mem {χ : Type*} (I : Interpretation χ S) {Γ : S.CObj}
    {cW cSup cRec : χ}
    (hW : I.ax cW 1 h1len = some wWitness)
    (hSup : I.ax cSup 1 h1len = some wSupWitness)
    (hRec : I.ax cRec 1 h1len = some wRecWitness)
    (τ : Γ.1 ⟶ WRecCtx.W4S.1)
    {eA eB eP es ew : SynthLean.Expr χ}
    (hmA : τ ≫ w4SA ∈ I.ofTerm Γ 1 eA h1len)
    (hmB : τ ≫ w4SB ∈ I.ofTerm Γ 1 eB h1len)
    (hmP : τ ≫ w4SP ∈ I.ofTerm Γ 1 eP h1len)
    (hmS : τ ≫ w4SS ∈ I.ofTerm Γ 0 es h0len)
    {wTm : Γ.1 ⟶ U0.Tm} (hwTm : wTm ≫ U0.tp = τ ≫ WRecCtx.WTy4S)
    (hmW : wTm ∈ I.ofTerm Γ 0 ew h0len) :
    U0.substCons τ WRecCtx.WTy4S wTm hwTm ≫
        wRec WRecCtx.WA4S WRecCtx.WB4S WRecCtx.WP4S WRecCtx.sUncurry WRecCtx.sUncurry_tp ∈
      I.ofTerm Γ 0 (eWRecViaSb cW cSup cRec (csbTerminal I Γ).toSb eA eB eP es ew) h0len := by
  -- Extract the 5 codomain memberships from `WRecCtx`
  have hA1 : WA1 ∈ I.ofType W1 0 (.el (.bvar 0)) h0len :=
    el_mem_ofType I ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))
      (bvar_zero_mem I h1len (wkU0 W0.1))
  have hFam1 : WFam1 ∈ I.ofType W1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) h1len :=
    famPiTy_mem_ofType I WA1 hA1
  have hvA2 : U1.disp WFam1 ≫ U1.var (wkU0 W0.1) ∈ I.ofTerm W2 1 (.bvar 1) h1len :=
    bvar_succ_mem I h1len h1len WFam1 (bvar_zero_mem I h1len (wkU0 W0.1))
  have hvA2_tp : (U1.disp WFam1 ≫ U1.var (wkU0 W0.1)) ≫ U1.tp = wkU0 W2.1 :=
    (Category.assoc ..).trans <|
      (congrArg (U1.disp WFam1 ≫ ·) ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))).trans
        ((S.homSucc 0 h0lt).comp_wkU _)
  have hWA2_el : S.el h0lt (U1.disp WFam1 ≫ U1.var (wkU0 W0.1)) hvA2_tp = WA2 :=
    (S.comp_el h0lt (U1.disp WFam1) (U1.var (wkU0 W0.1)) _).symm
  have hWTy2 : WTy2 ∈ I.ofType W2 0 (eWApp cW 1 0) h0len := by
    have haux : ∀ (A' : W2.1 ⟶ U0.Ty) (hA' : A' = WA2)
        (hb' : U1.var WFam1 ≫ U1.tp = famPiTy A'),
        s0WTy A' (famTyOfTm A' (U1.var WFam1) hb') = WTy2 := by rintro _ rfl _; rfl
    rw [← haux _ hWA2_el (by rw [hWA2_el, U1.var_tp, comp_famPiTy (U1.disp WFam1) WA1 WA2 rfl])]
    exact wTy_mem_ofType I hW hvA2_tp hvA2 _ (bvar_zero_mem I h1len WFam1)
  have hFamW2 : famPiTy WTy2 ∈ I.ofType W2 1 (.pi 0 1 (eWApp cW 1 0) (.univ 0)) h1len :=
    famPiTy_mem_ofType I WTy2 hWTy2
  have hStep3P := wStep3P_mem_ofType I hW hSup
  have hW3 : WRecCtx.WTy3P ∈ I.ofType WRecCtx.W3P 0 (eWApp cW 2 1) h0len :=
    WRecCtx.disp_WTy2_eq ▸ mem_ofType_wk_eq I h1len h0len (famPiTy WTy2) hWTy2 (eWApp_subst_wk cW 1 0)
  have hW4 : WRecCtx.WTy4S ∈ I.ofType WRecCtx.W4S 0 (eWApp cW 3 2) h0len :=
    WRecCtx.disp_WTy3P_eq ▸ mem_ofType_wk_eq I h0len h0len WRecCtx.WStep3P hW3 (eWApp_subst_wk cW 2 1)
  let W5W : S.CObj := WRecCtx.W4S.snoc h0len WRecCtx.WTy4S
  have hvP5 : U0.disp WRecCtx.WTy4S ≫ U0.disp WRecCtx.WStep3P ≫ U1.var (famPiTy WTy2) ∈
      I.ofTerm W5W 1 (.bvar 2) h1len :=
    mem_ofTerm_wk I h0len (X := WRecCtx.WTy4S)
      (mem_ofTerm_wk I h0len (X := WRecCtx.WStep3P) (bvar_zero_mem I h1len (famPiTy WTy2)))
  have hvP5_tp : (U0.disp WRecCtx.WTy4S ≫ U0.disp WRecCtx.WStep3P ≫ U1.var (famPiTy WTy2)) ≫ U1.tp =
      famPiTy (U0.disp WRecCtx.WTy4S ≫ WRecCtx.WTy4S) := by
    rw [Category.assoc, Category.assoc, U1.var_tp,
      comp_famPiTy (U1.disp (famPiTy WTy2)) WTy2 WRecCtx.WTy3P WRecCtx.disp_WTy2_eq,
      comp_famPiTy (U0.disp WRecCtx.WStep3P) WRecCtx.WTy3P WRecCtx.WTy4S WRecCtx.disp_WTy3P_eq,
      comp_famPiTy (U0.disp WRecCtx.WTy4S) WRecCtx.WTy4S _ rfl]
  have hWP4S_eq : U0.sec (U0.disp WRecCtx.WTy4S ≫ WRecCtx.WTy4S) (U0.var WRecCtx.WTy4S) (U0.var_tp WRecCtx.WTy4S) ≫
      famTyOfTm (U0.disp WRecCtx.WTy4S ≫ WRecCtx.WTy4S)
        (U0.disp WRecCtx.WTy4S ≫ U0.disp WRecCtx.WStep3P ≫ U1.var (famPiTy WTy2)) hvP5_tp = WRecCtx.WP4S := by
    let π : W5W.1 ⟶ WRecCtx.W3P.1 := U0.disp WRecCtx.WTy4S ≫ U0.disp WRecCtx.WStep3P
    have hcomp := comp_famTyOfTm π WRecCtx.WTy3P (U0.disp WRecCtx.WTy4S ≫ WRecCtx.WTy4S)
      (by dsimp only [π]; rw [Category.assoc, WRecCtx.disp_WTy3P_eq])
      (U1.var (famPiTy WTy2))
      ((U1.var_tp _).trans (comp_famPiTy (U1.disp (famPiTy WTy2)) WTy2 WRecCtx.WTy3P WRecCtx.disp_WTy2_eq))
    have haux : ∀ (t₁ t₂ : W5W.1 ⟶ U1.Tm) (ht : t₁ = t₂)
        (ht₁ : t₁ ≫ U1.tp = famPiTy (U0.disp WRecCtx.WTy4S ≫ WRecCtx.WTy4S))
        (ht₂ : t₂ ≫ U1.tp = famPiTy (U0.disp WRecCtx.WTy4S ≫ WRecCtx.WTy4S)),
        famTyOfTm (U0.disp WRecCtx.WTy4S ≫ WRecCtx.WTy4S) t₁ ht₁ =
          famTyOfTm (U0.disp WRecCtx.WTy4S ≫ WRecCtx.WTy4S) t₂ ht₂ := by rintro _ _ rfl _ _; rfl
    have hf_eq : famTyOfTm (U0.disp WRecCtx.WTy4S ≫ WRecCtx.WTy4S)
          (U0.disp WRecCtx.WTy4S ≫ U0.disp WRecCtx.WStep3P ≫ U1.var (famPiTy WTy2)) hvP5_tp =
        U0.substWk π WRecCtx.WTy3P (U0.disp WRecCtx.WTy4S ≫ WRecCtx.WTy4S)
          (by dsimp only [π]; rw [Category.assoc, WRecCtx.disp_WTy3P_eq]) ≫ WRecCtx.WP3P :=
      (haux _ _ (by dsimp only [π]; rw [Category.assoc]) _ _).trans hcomp.symm
    rw [hf_eq, ← Category.assoc]
    dsimp only [WRecCtx.WP4S]
    congr 1
    apply (U0.disp_pullback WRecCtx.WTy3P).hom_ext
    · rw [Category.assoc, substWk_var, sec_var, substWk_var]
    · rw [Category.assoc, substWk_disp, ← Category.assoc, sec_disp, Category.id_comp, substWk_disp]
  have hC5 : WRecCtx.WP4S ∈ I.ofType W5W 0 (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0))) h0len :=
    hWP4S_eq ▸ famApp_mem_ofType I (Γ := W5W) (U0.disp WRecCtx.WTy4S ≫ WRecCtx.WTy4S)
      hvP5_tp hvP5 (U0.var_tp WRecCtx.WTy4S) (bvar_zero_mem I h0len WRecCtx.WTy4S)
  have hC4 := pi_mem_ofType I h0len h0len WRecCtx.WTy4S WRecCtx.WP4S hW4 hC5
  have hC3 := pi_mem_ofType I h0len h0len WRecCtx.WStep3P (P00.Pi WRecCtx.WP4S) hStep3P hC4
  have hC2 := pi_mem_ofType I h1len h0len (famPiTy WTy2) (P00.Pi (P00.Pi WRecCtx.WP4S)) hFamW2 hC3
  have hC1 := pi_mem_ofType I h1len h1len WFam1 (P10.Pi (P00.Pi (P00.Pi WRecCtx.WP4S))) hFam1 hC2
  -- Build the 5 `CSb` steps from `W0` to `W4S`
  let csb0 : I.CSb Γ W0 (isTerminal.from Γ.1) := csbTerminal I Γ
  have ha_tp : (τ ≫ w4SA) ≫ U1.tp = isTerminal.from Γ.1 ≫ wkU0 W0.1 :=
    (Category.assoc ..).trans <|
      (congrArg (τ ≫ ·) w4SA_tp).trans ((S.homSucc 0 h0lt).comp_wkU _).symm
  have hstep1 := csb_app_lam_mem I h1len h1len csb0 hC1 (P11.lam_tp ..)
    (ax_mem_ofTerm I h1len (eT := wRecExpr cW cSup) hRec) ha_tp hmA
  let σ1 : Γ.1 ⟶ W1.1 := U1.substCons (isTerminal.from Γ.1) (wkU0 W0.1) (τ ≫ w4SA) ha_tp
  let csb1 : I.CSb Γ W1 σ1 := csb0.snoc h1len (wkU0 W0.1) eA ha_tp hmA
  have hσ1_eq : σ1 = τ ≫ U0.disp WRecCtx.WStep3P ≫ U1.disp (famPiTy WTy2) ≫ U1.disp WFam1 := by
    apply (U1.disp_pullback (wkU0 W0.1)).hom_ext
    · rw [substCons_var]; dsimp only [w4SA]; rw [Category.assoc, Category.assoc, Category.assoc]
    · exact isTerminal.hom_ext ..
  have hb_tp : (τ ≫ w4SB) ≫ U1.tp = σ1 ≫ WFam1 := by
    rw [hσ1_eq, Category.assoc, w4SB_tp, Category.assoc, Category.assoc, Category.assoc]
    rw [comp_famPiTy (U1.disp WFam1) WA1 WA2 rfl,
      comp_famPiTy (U1.disp (famPiTy WTy2)) WA2 WRecCtx.WA3P rfl,
      comp_famPiTy (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P WRecCtx.WA4S rfl,
      comp_famPiTy τ WRecCtx.WA4S (τ ≫ WRecCtx.WA4S) rfl]
  have hstep2 := csb_app_lam_mem I h1len h1len csb1 hC2 (P10.lam_tp ..) hstep1 hb_tp hmB
  let σ2 : Γ.1 ⟶ W2.1 := U1.substCons σ1 WFam1 (τ ≫ w4SB) hb_tp
  let csb2 : I.CSb Γ W2 σ2 := csb1.snoc h1len WFam1 eB hb_tp hmB
  have hσ2_eq : σ2 = τ ≫ U0.disp WRecCtx.WStep3P ≫ U1.disp (famPiTy WTy2) := by
    apply (U1.disp_pullback WFam1).hom_ext
    · rw [substCons_var]; dsimp only [w4SB]; rw [Category.assoc, Category.assoc]
    · rw [substCons_disp, hσ1_eq, Category.assoc, Category.assoc]
  have hp_tp : (τ ≫ w4SP) ≫ U1.tp = σ2 ≫ famPiTy WTy2 := by
    rw [hσ2_eq, Category.assoc, w4SP_tp, Category.assoc, Category.assoc]
    rw [comp_famPiTy (U1.disp (famPiTy WTy2)) WTy2 WRecCtx.WTy3P WRecCtx.disp_WTy2_eq,
      comp_famPiTy (U0.disp WRecCtx.WStep3P) WRecCtx.WTy3P WRecCtx.WTy4S WRecCtx.disp_WTy3P_eq,
      comp_famPiTy τ WRecCtx.WTy4S (τ ≫ WRecCtx.WTy4S) rfl]
  have hstep3 := csb_app_lam_mem I h1len h0len csb2 hC3 (P00.lam_tp ..) hstep2 hp_tp hmP
  let σ3 : Γ.1 ⟶ WRecCtx.W3P.1 := U1.substCons σ2 (famPiTy WTy2) (τ ≫ w4SP) hp_tp
  let csb3 : I.CSb Γ WRecCtx.W3P σ3 := csb2.snoc h1len (famPiTy WTy2) eP hp_tp hmP
  have hσ3_eq : σ3 = τ ≫ U0.disp WRecCtx.WStep3P := by
    apply (U1.disp_pullback (famPiTy WTy2)).hom_ext
    · rw [substCons_var]; dsimp only [w4SP]; rw [Category.assoc]
    · rw [substCons_disp, hσ2_eq, Category.assoc]
  have hs_tp : (τ ≫ w4SS) ≫ U0.tp = σ3 ≫ WRecCtx.WStep3P := by
    rw [hσ3_eq, Category.assoc, U0.var_tp, Category.assoc]
  have hstep4 := csb_app_lam_mem I h0len h0len csb3 hC4 (P00.lam_tp ..) hstep3 hs_tp hmS
  let σ4 : Γ.1 ⟶ WRecCtx.W4S.1 := U0.substCons σ3 WRecCtx.WStep3P (τ ≫ w4SS) hs_tp
  let csb4 : I.CSb Γ WRecCtx.W4S σ4 := csb3.snoc h0len WRecCtx.WStep3P es hs_tp hmS
  have hσ4_eq : σ4 = τ := by
    apply (U0.disp_pullback WRecCtx.WStep3P).hom_ext
    · rw [substCons_var]
    · rw [substCons_disp, hσ3_eq]
  have hw_tp' : wTm ≫ U0.tp = σ4 ≫ WRecCtx.WTy4S := by rw [hσ4_eq]; exact hwTm
  have hstep5 := csb_app_lam_mem I h0len h0len csb4 hC5 (wRec_tp ..) hstep4 hw_tp' hmW
  have hfinal_eq : U0.substCons σ4 WRecCtx.WTy4S wTm hw_tp' = U0.substCons τ WRecCtx.WTy4S wTm hwTm := by
    have haux : ∀ (σ' : Γ.1 ⟶ WRecCtx.W4S.1) (h : σ' = τ) (hw' : wTm ≫ U0.tp = σ' ≫ WRecCtx.WTy4S),
        U0.substCons σ' WRecCtx.WTy4S wTm hw' = U0.substCons τ WRecCtx.WTy4S wTm hwTm := by
      rintro _ rfl _; rfl
    exact haux σ4 hσ4_eq hw_tp'
  exact hfinal_eq ▸ hstep5

/-! ## `wRecSupExpr` & `wRecSupWitness_mem_ofType` -/

/-- Syntactic normal-form type of `HoTT0.W.rec₀_sup` (purely syntactic, independent of `I`). -/
def wRecSupExpr {χ : Type*} (cW cSup cRec : χ) : SynthLean.Expr χ :=
  let eSubPi3 : SynthLean.Expr χ :=
    .pi 0 0 (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0))) (eWApp cW 4 3)
  let eIhPi3 : SynthLean.Expr χ :=
    .pi 0 0 (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 1)))
      (.el (.app 0 (.univ 0) (.bvar 3) (.app 0 (eWApp cW 6 5) (.bvar 1) (.bvar 0))))
  let eStepTarget3 : SynthLean.Expr χ :=
    .el (.app 0 (.univ 0) (.bvar 3) (eWSup cW cSup (.bvar 5) (.bvar 4) (.bvar 2) (.bvar 1)))
  let eStep3 : SynthLean.Expr χ :=
    .pi 0 0 (.el (.bvar 2)) (.pi 0 0 eSubPi3 (.pi 0 0 eIhPi3 eStepTarget3))
  let eSubPi5 : SynthLean.Expr χ :=
    .pi 0 0 (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0))) (eWApp cW 5 4)
  let eSup6 : SynthLean.Expr χ := eWSup cW cSup (.bvar 5) (.bvar 4) (.bvar 1) (.bvar 0)
  let eTy6 : SynthLean.Expr χ := .el (.app 0 (.univ 0) (.bvar 3) eSup6)
  let eLhs6 : SynthLean.Expr χ :=
    eWRecViaSb cW cSup cRec (shiftSb 6)
      (.bvar 5) (.bvar 4) (.bvar 3) (.bvar 2) eSup6
  let eIhLam6 : SynthLean.Expr χ :=
    .lam 0 0 (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 1)))
      (eWRecViaSb cW cSup cRec (shiftSb 7)
        (.bvar 6) (.bvar 5) (.bvar 4) (.bvar 3)
        (.app 0 (eWApp cW 7 6) (.bvar 1) (.bvar 0)))
  -- `s a f ih` via `csb_app_unLam_mem` from `W3P`:
  let sbS0 : Nat → SynthLean.Expr χ :=
    SynthLean.Expr.snoc
      (SynthLean.Expr.snoc
        (SynthLean.Expr.snoc (shiftSb 6) (.bvar 5))
        (.bvar 4))
      (.bvar 3)
  let sbS1 := SynthLean.Expr.snoc sbS0 (.bvar 1)
  let sbS2 := SynthLean.Expr.snoc sbS1 (.bvar 0)
  let eSC1 : SynthLean.Expr χ := .pi 0 0 eSubPi3 (.pi 0 0 eIhPi3 eStepTarget3)
  let eSC2 : SynthLean.Expr χ := .pi 0 0 eIhPi3 eStepTarget3
  let eSC3 : SynthLean.Expr χ := eStepTarget3
  let eRhs6 : SynthLean.Expr χ :=
    .app 0 (eSC3.subst (SynthLean.Expr.up sbS2))
      (.app 0 (eSC2.subst (SynthLean.Expr.up sbS1))
        (.app 0 (eSC1.subst (SynthLean.Expr.up sbS0)) (.bvar 2) (.bvar 1))
        (.bvar 0))
      eIhLam6
  .pi 1 1 (.univ 0)
    (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0))
      (.pi 1 0 (.pi 0 1 (eWApp cW 1 0) (.univ 0))
        (.pi 0 0 eStep3
          (.pi 0 0 (.el (.bvar 3))
            (.pi 0 0 eSubPi5
              (.Id eTy6 eLhs6 eRhs6))))))

set_option backward.isDefEq.respectTransparency false in
lemma wRecSupWitness_mem_ofType {χ : Type*} (I : Interpretation χ S)
    {cW cSup cRec : χ}
    (hW : I.ax cW 1 h1len = some wWitness)
    (hSup : I.ax cSup 1 h1len = some wSupWitness)
    (hRec : I.ax cRec 1 h1len = some wRecWitness) :
    wRecSupWitness ≫ U1.tp ∈ I.ofType S.nilCObj 1 (wRecSupExpr cW cSup cRec) h1len := by
  rw [wRecSupWitness_tp]
  -- Prefix W0 → W1 → W2 → W3P → W4S
  have hA1 : WA1 ∈ I.ofType W1 0 (.el (.bvar 0)) h0len :=
    el_mem_ofType I ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))
      (bvar_zero_mem I h1len (wkU0 W0.1))
  have hFam1 : WFam1 ∈ I.ofType W1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) h1len :=
    famPiTy_mem_ofType I WA1 hA1
  have hvA2 : U1.disp WFam1 ≫ U1.var (wkU0 W0.1) ∈ I.ofTerm W2 1 (.bvar 1) h1len :=
    bvar_succ_mem I h1len h1len WFam1 (bvar_zero_mem I h1len (wkU0 W0.1))
  have hvA2_tp : (U1.disp WFam1 ≫ U1.var (wkU0 W0.1)) ≫ U1.tp = wkU0 W2.1 :=
    (Category.assoc ..).trans <|
      (congrArg (U1.disp WFam1 ≫ ·) ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))).trans
        ((S.homSucc 0 h0lt).comp_wkU _)
  have hWA2_el : S.el h0lt (U1.disp WFam1 ≫ U1.var (wkU0 W0.1)) hvA2_tp = WA2 :=
    (S.comp_el h0lt (U1.disp WFam1) (U1.var (wkU0 W0.1)) _).symm
  have hWTy2 : WTy2 ∈ I.ofType W2 0 (eWApp cW 1 0) h0len := by
    have haux : ∀ (A' : W2.1 ⟶ U0.Ty) (hA' : A' = WA2)
        (hb' : U1.var WFam1 ≫ U1.tp = famPiTy A'),
        s0WTy A' (famTyOfTm A' (U1.var WFam1) hb') = WTy2 := by rintro _ rfl _; rfl
    rw [← haux _ hWA2_el (by rw [hWA2_el, U1.var_tp, comp_famPiTy (U1.disp WFam1) WA1 WA2 rfl])]
    exact wTy_mem_ofType I hW hvA2_tp hvA2 _ (bvar_zero_mem I h1len WFam1)
  have hFamW2 : famPiTy WTy2 ∈ I.ofType W2 1 (.pi 0 1 (eWApp cW 1 0) (.univ 0)) h1len :=
    famPiTy_mem_ofType I WTy2 hWTy2
  have hStep3P := wStep3P_mem_ofType I hW hSup
  -- W4S variables (A=3, B=2, P=1, s=0)
  have hvA4 : w4SA ∈ I.ofTerm WRecCtx.W4S 1 (.bvar 3) h1len :=
    bvar_succ_mem I h0len h1len WRecCtx.WStep3P
      (bvar_succ_mem I h1len h1len (famPiTy WTy2) hvA2)
  have hvB4 : w4SB ∈ I.ofTerm WRecCtx.W4S 1 (.bvar 2) h1len :=
    bvar_succ_mem I h0len h1len WRecCtx.WStep3P
      (bvar_succ_mem I h1len h1len (famPiTy WTy2) (bvar_zero_mem I h1len WFam1))
  have hvP4 : w4SP ∈ I.ofTerm WRecCtx.W4S 1 (.bvar 1) h1len :=
    bvar_succ_mem I h0len h1len WRecCtx.WStep3P (bvar_zero_mem I h1len (famPiTy WTy2))
  have hvS4 : w4SS ∈ I.ofTerm WRecCtx.W4S 0 (.bvar 0) h0len :=
    bvar_zero_mem I h0len WRecCtx.WStep3P
  have hvA3_tp : (U1.disp (famPiTy WTy2) ≫ U1.disp WFam1 ≫ U1.var (wkU0 W0.1)) ≫ U1.tp = wkU0 WRecCtx.W3P.1 :=
    (Category.assoc ..).trans <|
      (congrArg (U1.disp (famPiTy WTy2) ≫ ·) hvA2_tp).trans ((S.homSucc 0 h0lt).comp_wkU _)
  have hWA4S_el : S.el h0lt w4SA w4SA_tp = WRecCtx.WA4S := by
    have h1 := (S.comp_el h0lt (U0.disp WRecCtx.WStep3P)
      (U1.disp (famPiTy WTy2) ≫ U1.disp WFam1 ≫ U1.var (wkU0 W0.1)) hvA3_tp).symm
    have h2 := (S.comp_el h0lt (U1.disp (famPiTy WTy2))
      (U1.disp WFam1 ≫ U1.var (wkU0 W0.1)) hvA2_tp).symm
    exact h1.trans (congrArg (U0.disp WRecCtx.WStep3P ≫ ·) (h2.trans (congrArg (U1.disp (famPiTy WTy2) ≫ ·) hWA2_el)))
  have hA4_mem : WRecCtx.WA4S ∈ I.ofType WRecCtx.W4S 0 (.el (.bvar 3)) h0len :=
    hWA4S_el ▸ el_mem_ofType I w4SA_tp hvA4
  have hWB4S_eq : famTyOfTm WRecCtx.WA4S w4SB w4SB_tp = WRecCtx.WB4S := by
    dsimp only [WRecCtx.WB4S, WRecCtx.WB3P, w4SB]
    rw [← comp_famTyOfTm (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P WRecCtx.WA4S rfl
      (U1.disp (famPiTy WTy2) ≫ U1.var WFam1)
      (by rw [Category.assoc, U1.var_tp, comp_famPiTy (U1.disp WFam1) WA1 WA2 rfl,
            comp_famPiTy (U1.disp (famPiTy WTy2)) WA2 WRecCtx.WA3P rfl])]
    congr 1
    exact (comp_famTyOfTm (U1.disp (famPiTy WTy2)) WA2 WRecCtx.WA3P rfl (U1.var WFam1) _).symm
  -- W5A (A=4, B=3, P=2, s=1, a=0): membership of `WSub5A`
  have hSub5A_mem : WRecBetaCtx.WSub5A ∈ I.ofType WRecBetaCtx.W5A 0
      (.pi 0 0 (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0))) (eWApp cW 5 4)) h0len := by
    have haux : ∀ (A' : WRecCtx.W4S.1 ⟶ U0.Ty) (hA' : A' = WRecCtx.WA4S)
        (hb' : w4SB ≫ U1.tp = famPiTy A')
        (hB' : famTyOfTm A' w4SB hb' =
          U0.substWk (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P A' (by rw [hA']) ≫ WRecCtx.WB3P),
        (s0WSubPiTy A' (famTyOfTm A' w4SB hb') ∈
          I.ofType (WRecCtx.W4S.snoc h0len A') 0
            (.pi 0 0 (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0))) (eWApp cW 5 4)) h0len) →
        (WRecBetaCtx.WSub5A ∈ I.ofType WRecBetaCtx.W5A 0
          (.pi 0 0 (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0))) (eWApp cW 5 4)) h0len) := by
      rintro _ rfl _ hB' h; dsimp only [WRecBetaCtx.WSub5A, WRecCtx.WB4S]; rwa [← hB']
    refine haux _ hWA4S_el (by rw [hWA4S_el]; exact w4SB_tp)
      (by
        have h : ∀ (A' : WRecCtx.W4S.1 ⟶ U0.Ty) (hA' : A' = WRecCtx.WA4S) (hb' : w4SB ≫ U1.tp = famPiTy A'),
            famTyOfTm A' w4SB hb' =
              U0.substWk (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P A' (by rw [hA']) ≫ WRecCtx.WB3P := by
          rintro _ rfl _; exact hWB4S_eq
        exact h _ hWA4S_el _) ?_
    exact wSubPiTy_mem_ofType I hW w4SA_tp hvA4 _ hvB4 rfl rfl rfl rfl
  -- W6F (A=5, B=4, P=3, s=2, a=1, f=0)
  let π6 : WRecBetaCtx.W6F.1 ⟶ WRecCtx.W4S.1 := U0.disp WRecBetaCtx.WSub5A ≫ U0.disp WRecCtx.WA4S
  have hvA6 : π6 ≫ w4SA ∈ I.ofTerm WRecBetaCtx.W6F 1 (.bvar 5) h1len :=
    (Category.assoc (obj := Ctx) (U0.disp WRecBetaCtx.WSub5A) (U0.disp WRecCtx.WA4S) w4SA).symm ▸
      bvar_succ_mem I h0len h1len WRecBetaCtx.WSub5A
        (bvar_succ_mem I h0len h1len WRecCtx.WA4S hvA4)
  have hvB6 : π6 ≫ w4SB ∈ I.ofTerm WRecBetaCtx.W6F 1 (.bvar 4) h1len :=
    (Category.assoc (obj := Ctx) (U0.disp WRecBetaCtx.WSub5A) (U0.disp WRecCtx.WA4S) w4SB).symm ▸
      bvar_succ_mem I h0len h1len WRecBetaCtx.WSub5A
        (bvar_succ_mem I h0len h1len WRecCtx.WA4S hvB4)
  have hvP6 : π6 ≫ w4SP ∈ I.ofTerm WRecBetaCtx.W6F 1 (.bvar 3) h1len :=
    (Category.assoc (obj := Ctx) (U0.disp WRecBetaCtx.WSub5A) (U0.disp WRecCtx.WA4S) w4SP).symm ▸
      bvar_succ_mem I h0len h1len WRecBetaCtx.WSub5A
        (bvar_succ_mem I h0len h1len WRecCtx.WA4S hvP4)
  have hvS6 : π6 ≫ w4SS ∈ I.ofTerm WRecBetaCtx.W6F 0 (.bvar 2) h0len :=
    (Category.assoc (obj := Ctx) (U0.disp WRecBetaCtx.WSub5A) (U0.disp WRecCtx.WA4S) w4SS).symm ▸
      bvar_succ_mem I h0len h0len WRecBetaCtx.WSub5A
        (bvar_succ_mem I h0len h0len WRecCtx.WA4S hvS4)
  have hva6 : U0.disp WRecBetaCtx.WSub5A ≫ U0.var WRecCtx.WA4S ∈ I.ofTerm WRecBetaCtx.W6F 0 (.bvar 1) h0len :=
    bvar_succ_mem I h0len h0len WRecBetaCtx.WSub5A (bvar_zero_mem I h0len WRecCtx.WA4S)
  have hvf6 : U0.var WRecBetaCtx.WSub5A ∈ I.ofTerm WRecBetaCtx.W6F 0 (.bvar 0) h0len :=
    bvar_zero_mem I h0len WRecBetaCtx.WSub5A
  -- 1. `s0WSup WA4S WB4S ∈ I.ofTerm W6F 0 eSup6 h0len`
  have hvA6_tp : (π6 ≫ w4SA) ≫ U1.tp = wkU0 WRecBetaCtx.W6F.1 := by
    rw [Category.assoc, w4SA_tp, (S.homSucc 0 h0lt).comp_wkU]
  have hA6_el : S.el h0lt (π6 ≫ w4SA) hvA6_tp = π6 ≫ WRecCtx.WA4S := by
    rw [← S.comp_el h0lt π6 w4SA w4SA_tp, hWA4S_el]
  let A6 : WRecBetaCtx.W6F.1 ⟶ U0.Ty := S.el h0lt (π6 ≫ w4SA) hvA6_tp
  have hvB6_tp : (π6 ≫ w4SB) ≫ U1.tp = famPiTy A6 := by
    rw [Category.assoc, w4SB_tp, comp_famPiTy π6 WRecCtx.WA4S A6 hA6_el.symm]
  let B6 : (WRecBetaCtx.W6F.snoc h0len A6).1 ⟶ U0.Ty := famTyOfTm A6 (π6 ≫ w4SB) hvB6_tp
  have hB6_eq : U0.substWk π6 WRecCtx.WA4S A6 hA6_el.symm ≫ WRecCtx.WB4S = B6 := by
    rw [← hWB4S_eq]; exact comp_famTyOfTm π6 WRecCtx.WA4S A6 hA6_el.symm w4SB w4SB_tp
  have hva6_tp : (U0.disp WRecBetaCtx.WSub5A ≫ U0.var WRecCtx.WA4S) ≫ U0.tp = A6 := by
    rw [Category.assoc, U0.var_tp]
    exact (Category.assoc ..).symm.trans hA6_el.symm
  have hsec_a6 : U0.sec A6 (U0.disp WRecBetaCtx.WSub5A ≫ U0.var WRecCtx.WA4S) hva6_tp ≫
      U0.substWk π6 WRecCtx.WA4S A6 hA6_el.symm = U0.disp WRecBetaCtx.WSub5A := by
    apply (U0.disp_pullback WRecCtx.WA4S).hom_ext
    · rw [Category.assoc, substWk_var, sec_var]
    · rw [Category.assoc, substWk_disp, ← Category.assoc, sec_disp, Category.id_comp]
  have hvf6_tp : U0.var WRecBetaCtx.WSub5A ≫ U0.tp =
      U0.sec A6 (U0.disp WRecBetaCtx.WSub5A ≫ U0.var WRecCtx.WA4S) hva6_tp ≫ s0WSubPiTy A6 B6 := by
    rw [U0.var_tp, ← s0Comp_wSubPiTy π6 WRecCtx.WA4S WRecCtx.WB4S A6 hA6_el.symm B6 hB6_eq,
      ← Category.assoc, hsec_a6]
  have hsup6_raw := wSupApp_mem_ofTerm I hW hSup hvA6_tp hvA6 hvB6_tp hvB6 hva6_tp hva6 hvf6_tp hvf6
  have hsup6_eq :
      U0.sec (U0.sec A6 (U0.disp WRecBetaCtx.WSub5A ≫ U0.var WRecCtx.WA4S) hva6_tp ≫ s0WSubPiTy A6 B6)
          (U0.var WRecBetaCtx.WSub5A) hvf6_tp ≫
        U0.substWk (U0.sec A6 (U0.disp WRecBetaCtx.WSub5A ≫ U0.var WRecCtx.WA4S) hva6_tp)
          (s0WSubPiTy A6 B6) _ rfl ≫ s0WSup A6 B6 =
      s0WSup WRecCtx.WA4S WRecCtx.WB4S := by
    rw [← s0Comp_wSup π6 WRecCtx.WA4S WRecCtx.WB4S A6 hA6_el.symm B6 hB6_eq,
      ← Category.assoc, ← Category.assoc]
    have hid : U0.sec _ (U0.var WRecBetaCtx.WSub5A) hvf6_tp ≫
        U0.substWk (U0.sec A6 (U0.disp WRecBetaCtx.WSub5A ≫ U0.var WRecCtx.WA4S) hva6_tp)
          (s0WSubPiTy A6 B6) _ rfl ≫
        U0.substWk (U0.substWk π6 WRecCtx.WA4S A6 hA6_el.symm) WRecBetaCtx.WSub5A (s0WSubPiTy A6 B6)
          (s0Comp_wSubPiTy π6 WRecCtx.WA4S WRecCtx.WB4S A6 hA6_el.symm B6 hB6_eq) = 𝟙 WRecBetaCtx.W6F.1 := by
      apply (U0.disp_pullback WRecBetaCtx.WSub5A).hom_ext
      · rw [Category.assoc, Category.assoc, substWk_var, substWk_var, sec_var]
        exact (Category.id_comp _).symm
      · rw [Category.assoc, Category.assoc, substWk_disp]
        have h1 : U0.substWk (U0.sec A6 (U0.disp WRecBetaCtx.WSub5A ≫ U0.var WRecCtx.WA4S) hva6_tp)
              (s0WSubPiTy A6 B6) _ rfl ≫ U0.disp (s0WSubPiTy A6 B6) =
            U0.disp _ ≫ U0.sec A6 (U0.disp WRecBetaCtx.WSub5A ≫ U0.var WRecCtx.WA4S) hva6_tp := substWk_disp ..
        have h2 : U0.sec _ (U0.var WRecBetaCtx.WSub5A) hvf6_tp ≫ U0.disp _ = 𝟙 WRecBetaCtx.W6F.1 := sec_disp ..
        refine (congrArg (_ ≫ ·) ((Category.assoc ..).symm.trans (congrArg (· ≫ _) h1))).trans ?_
        refine (congrArg (_ ≫ ·) (Category.assoc ..)).trans ?_
        refine (Category.assoc ..).symm.trans ?_
        exact (congrArg (· ≫ _) h2).trans ((Category.id_comp _).trans (hsec_a6.trans (Category.id_comp _).symm))
    exact (congrArg (· ≫ s0WSup _ _) ((Category.assoc ..).trans hid)).trans (Category.id_comp _)
  have hsup6_mem : s0WSup WRecCtx.WA4S WRecCtx.WB4S ∈
      I.ofTerm WRecBetaCtx.W6F 0 (eWSup cW cSup (.bvar 5) (.bvar 4) (.bvar 1) (.bvar 0)) h0len :=
    hsup6_eq ▸ hsup6_raw
  -- 2. `supSec ≫ WP4S ∈ I.ofType W6F 0 eTy6 h0len`
  let W6 : WRecBetaCtx.W6F.1 ⟶ U0.Ty := π6 ≫ WRecCtx.WTy4S
  have hvP6_tp : (π6 ≫ w4SP) ≫ U1.tp = famPiTy W6 := by
    rw [Category.assoc, w4SP_tp, comp_famPiTy π6 WRecCtx.WTy4S W6 rfl]
  have hsup6_tp_W6 : s0WSup WRecCtx.WA4S WRecCtx.WB4S ≫ U0.tp = W6 := by
    rw [s0WSup_tp]; dsimp only [W6, π6]; rw [Category.assoc]
  have hTy6_eq : U0.sec W6 (s0WSup WRecCtx.WA4S WRecCtx.WB4S) hsup6_tp_W6 ≫
      famTyOfTm W6 (π6 ≫ w4SP) hvP6_tp = WRecBetaCtx.supSec ≫ WRecCtx.WP4S := by
    let π6_3 : WRecBetaCtx.W6F.1 ⟶ WRecCtx.W3P.1 := π6 ≫ U0.disp WRecCtx.WStep3P
    have hcomp := comp_famTyOfTm π6_3 WRecCtx.WTy3P W6
      (by dsimp only [π6_3, W6]; rw [Category.assoc, WRecCtx.disp_WTy3P_eq])
      (U1.var (famPiTy WTy2))
      ((U1.var_tp _).trans (comp_famPiTy (U1.disp (famPiTy WTy2)) WTy2 WRecCtx.WTy3P WRecCtx.disp_WTy2_eq))
    have haux : ∀ (t₁ t₂ : WRecBetaCtx.W6F.1 ⟶ U1.Tm) (ht : t₁ = t₂)
        (ht₁ : t₁ ≫ U1.tp = famPiTy W6) (ht₂ : t₂ ≫ U1.tp = famPiTy W6),
        famTyOfTm W6 t₁ ht₁ = famTyOfTm W6 t₂ ht₂ := by rintro _ _ rfl _ _; rfl
    have hf_eq : famTyOfTm W6 (π6 ≫ w4SP) hvP6_tp =
        U0.substWk π6_3 WRecCtx.WTy3P W6
          (by dsimp only [π6_3, W6]; rw [Category.assoc, WRecCtx.disp_WTy3P_eq]) ≫ WRecCtx.WP3P :=
      (haux _ _ (by dsimp only [π6_3, w4SP]; exact (Category.assoc ..).symm) _ _).trans hcomp.symm
    rw [hf_eq]
    dsimp only [WRecCtx.WP4S, WRecBetaCtx.supSec]
    refine (Category.assoc ..).symm.trans ((congrArg (· ≫ WRecCtx.WP3P) ?_).trans (Category.assoc ..))
    apply (U0.disp_pullback WRecCtx.WTy3P).hom_ext
    · rw [Category.assoc, substWk_var, sec_var, Category.assoc, substWk_var, substCons_var]
    · rw [Category.assoc, substWk_disp, ← Category.assoc, sec_disp, Category.id_comp,
        Category.assoc, substWk_disp, ← Category.assoc, substCons_disp]
  have hTy6_mem : WRecBetaCtx.supSec ≫ WRecCtx.WP4S ∈
      I.ofType WRecBetaCtx.W6F 0
        (.el (.app 0 (.univ 0) (.bvar 3) (eWSup cW cSup (.bvar 5) (.bvar 4) (.bvar 1) (.bvar 0)))) h0len :=
    hTy6_eq ▸ famApp_mem_ofType I (Γ := WRecBetaCtx.W6F) W6 hvP6_tp hvP6 hsup6_tp_W6 hsup6_mem
  -- 3. `recLhs ∈ I.ofTerm W6F 0 eLhs6 h0len` (directly via `wRecApp_over_W4S_mem`!)
  have hcsbT6_sb : (csbTerminal I WRecBetaCtx.W6F).toSb = shiftSb 6 := by
    rw [csbTerminal_toSb]
    simp only [WRecBetaCtx.W6F, WRecBetaCtx.W5A, WRecCtx.W4S, WRecCtx.W3P, W2, W1, W0,
      UHomSeq.CObj.snoc, UHomSeq.nilCObj, extLen]
  have hLhs6_mem : WRecBetaCtx.recLhs ∈
      I.ofTerm WRecBetaCtx.W6F 0
        (eWRecViaSb cW cSup cRec (shiftSb 6)
          (.bvar 5) (.bvar 4) (.bvar 3) (.bvar 2)
          (eWSup cW cSup (.bvar 5) (.bvar 4) (.bvar 1) (.bvar 0))) h0len :=
    hcsbT6_sb ▸ wRecApp_over_W4S_mem I hW hSup hRec π6 hvA6 hvB6 hvP6 hvS6 hsup6_tp_W6 hsup6_mem
  -- 4. `recIh ∈ I.ofTerm W6F 0 eIhLam6 h0len` (using `wRecApp_over_W4S_mem` in `W7B` + `mem_ofTerm_lam`!)
  let π7 : WRecBetaCtx.W7B.1 ⟶ WRecCtx.W4S.1 := U0.disp WRecBetaCtx.WBa6F ≫ π6
  have hvA7 : π7 ≫ w4SA ∈ I.ofTerm WRecBetaCtx.W7B 1 (.bvar 6) h1len :=
    (Category.assoc (obj := Ctx) (U0.disp WRecBetaCtx.WBa6F) π6 w4SA).symm ▸
      bvar_succ_mem I h0len h1len WRecBetaCtx.WBa6F hvA6
  have hvB7 : π7 ≫ w4SB ∈ I.ofTerm WRecBetaCtx.W7B 1 (.bvar 5) h1len :=
    (Category.assoc (obj := Ctx) (U0.disp WRecBetaCtx.WBa6F) π6 w4SB).symm ▸
      bvar_succ_mem I h0len h1len WRecBetaCtx.WBa6F hvB6
  have hvP7 : π7 ≫ w4SP ∈ I.ofTerm WRecBetaCtx.W7B 1 (.bvar 4) h1len :=
    (Category.assoc (obj := Ctx) (U0.disp WRecBetaCtx.WBa6F) π6 w4SP).symm ▸
      bvar_succ_mem I h0len h1len WRecBetaCtx.WBa6F hvP6
  have hvS7 : π7 ≫ w4SS ∈ I.ofTerm WRecBetaCtx.W7B 0 (.bvar 3) h0len :=
    (Category.assoc (obj := Ctx) (U0.disp WRecBetaCtx.WBa6F) π6 w4SS).symm ▸
      bvar_succ_mem I h0len h0len WRecBetaCtx.WBa6F hvS6
  -- Membership of `WBa6F` in `W6F`
  have hB4_mem : WRecCtx.WB4S ∈ I.ofType WRecBetaCtx.W5A 0 (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0))) h0len := by
    have hmb1 : U0.disp WRecCtx.WA4S ≫ w4SB ∈ I.ofTerm WRecBetaCtx.W5A 1 (.bvar 3) h1len :=
      bvar_succ_mem I h0len h1len WRecCtx.WA4S hvB4
    have hb1_tp : (U0.disp WRecCtx.WA4S ≫ w4SB) ≫ U1.tp = famPiTy (U0.disp WRecCtx.WA4S ≫ WRecCtx.WA4S) :=
      (Category.assoc ..).trans ((congrArg (U0.disp WRecCtx.WA4S ≫ ·) w4SB_tp).trans
        (comp_famPiTy (U0.disp WRecCtx.WA4S) WRecCtx.WA4S _ rfl))
    have hB_eq : U0.sec (U0.disp WRecCtx.WA4S ≫ WRecCtx.WA4S) (U0.var WRecCtx.WA4S) (U0.var_tp WRecCtx.WA4S) ≫
        famTyOfTm (U0.disp WRecCtx.WA4S ≫ WRecCtx.WA4S) (U0.disp WRecCtx.WA4S ≫ w4SB) hb1_tp = WRecCtx.WB4S := by
      have hcomp := comp_famTyOfTm (U0.disp WRecCtx.WA4S) WRecCtx.WA4S (U0.disp WRecCtx.WA4S ≫ WRecCtx.WA4S) rfl
        w4SB w4SB_tp
      have hsec_wk : U0.sec (U0.disp WRecCtx.WA4S ≫ WRecCtx.WA4S) (U0.var WRecCtx.WA4S) (U0.var_tp WRecCtx.WA4S) ≫
          U0.substWk (U0.disp WRecCtx.WA4S) WRecCtx.WA4S (U0.disp WRecCtx.WA4S ≫ WRecCtx.WA4S) rfl =
          𝟙 WRecBetaCtx.W5A.1 := by
        apply (U0.disp_pullback WRecCtx.WA4S).hom_ext
        · rw [Category.assoc, substWk_var, sec_var]; exact (Category.id_comp _).symm
        · rw [Category.assoc, substWk_disp, ← Category.assoc, sec_disp]; rfl
      rw [← hcomp, ← Category.assoc, hsec_wk]
      exact (Category.id_comp _).trans hWB4S_eq
    exact hB_eq ▸ famApp_mem_ofType I (Γ := WRecBetaCtx.W5A) (U0.disp WRecCtx.WA4S ≫ WRecCtx.WA4S)
      hb1_tp hmb1 (U0.var_tp WRecCtx.WA4S) (bvar_zero_mem I h0len WRecCtx.WA4S)
  have hWBa6F_mem : WRecBetaCtx.WBa6F ∈
      I.ofType WRecBetaCtx.W6F 0 (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 1))) h0len :=
    mem_ofType_wk_eq I h0len h0len WRecBetaCtx.WSub5A hB4_mem rfl
  -- Membership of `s0WSubApp WA4S WB4S` (`f b`) in `W7B`
  have hW3 : WRecCtx.WTy3P ∈ I.ofType WRecCtx.W3P 0 (eWApp cW 2 1) h0len :=
    WRecCtx.disp_WTy2_eq ▸ mem_ofType_wk_eq I h1len h0len (famPiTy WTy2) hWTy2 (eWApp_subst_wk cW 1 0)
  have hW4 : WRecCtx.WTy4S ∈ I.ofType WRecCtx.W4S 0 (eWApp cW 3 2) h0len :=
    WRecCtx.disp_WTy3P_eq ▸ mem_ofType_wk_eq I h0len h0len WRecCtx.WStep3P hW3 (eWApp_subst_wk cW 2 1)
  have hW5 : U0.disp WRecCtx.WA4S ≫ WRecCtx.WTy4S ∈ I.ofType WRecBetaCtx.W5A 0 (eWApp cW 4 3) h0len :=
    mem_ofType_wk_eq I h0len h0len WRecCtx.WA4S hW4 (eWApp_subst_wk cW 3 2)
  have hW6_mem : U0.disp WRecBetaCtx.WSub5A ≫ U0.disp WRecCtx.WA4S ≫ WRecCtx.WTy4S ∈
      I.ofType WRecBetaCtx.W6F 0 (eWApp cW 5 4) h0len :=
    mem_ofType_wk_eq I h0len h0len WRecBetaCtx.WSub5A hW5 (eWApp_subst_wk cW 4 3)
  have hW7_mem : U0.disp WRecBetaCtx.WBa6F ≫ U0.disp WRecBetaCtx.WSub5A ≫ U0.disp WRecCtx.WA4S ≫ WRecCtx.WTy4S ∈
      I.ofType WRecBetaCtx.W7B 0 (eWApp cW 6 5) h0len :=
    mem_ofType_wk_eq I h0len h0len WRecBetaCtx.WBa6F hW6_mem (eWApp_subst_wk cW 5 4)
  have hfb7_mem : WRecCtx.s0WSubApp WRecCtx.WA4S WRecCtx.WB4S ∈
      I.ofTerm WRecBetaCtx.W7B 0 (.app 0 (eWApp cW 7 6) (.bvar 1) (.bvar 0)) h0len := by
    have hf7 : U0.disp WRecBetaCtx.WBa6F ≫ U0.var WRecBetaCtx.WSub5A ∈ I.ofTerm WRecBetaCtx.W7B 0 (.bvar 1) h0len :=
      bvar_succ_mem I h0len h0len WRecBetaCtx.WBa6F hvf6
    have hb7 : U0.var WRecBetaCtx.WBa6F ∈ I.ofTerm WRecBetaCtx.W7B 0 (.bvar 0) h0len :=
      bvar_zero_mem I h0len WRecBetaCtx.WBa6F
    let WBa7 : WRecBetaCtx.W7B.1 ⟶ U0.Ty := U0.disp WRecBetaCtx.WBa6F ≫ WRecBetaCtx.WBa6F
    have hcod7_mem : U0.disp WBa7 ≫ U0.disp WRecBetaCtx.WBa6F ≫ U0.disp WRecBetaCtx.WSub5A ≫
        U0.disp WRecCtx.WA4S ≫ WRecCtx.WTy4S ∈
        I.ofType (WRecBetaCtx.W7B.snoc h0len WBa7) 0 (eWApp cW 7 6) h0len :=
      mem_ofType_wk_eq I h0len h0len WBa7 hW7_mem (eWApp_subst_wk cW 6 5)
    have hfb7_tp : (U0.disp WRecBetaCtx.WBa6F ≫ U0.var WRecBetaCtx.WSub5A) ≫ U0.tp =
        P00.Pi (U0.disp WBa7 ≫ U0.disp WRecBetaCtx.WBa6F ≫ U0.disp WRecBetaCtx.WSub5A ≫
          U0.disp WRecCtx.WA4S ≫ WRecCtx.WTy4S) := by
      rw [Category.assoc, U0.var_tp, ← Category.assoc]
      have hpi := (P00.Pi_comp (U0.disp WRecBetaCtx.WBa6F ≫ U0.disp WRecBetaCtx.WSub5A)
        (A := WRecCtx.WB4S) (σA := WBa7)
        (B := U0.disp WRecCtx.WB4S ≫ U0.disp WRecCtx.WA4S ≫ WRecCtx.WTy4S)
        (eq := by dsimp only [WBa7, WRecBetaCtx.WBa6F]; rw [Category.assoc])).symm
      refine hpi.trans (congrArg P00.Pi ?_)
      rw [← Category.assoc, substWk_disp, Category.assoc, Category.assoc]
    have happ_eq : P00.app
        (U0.disp WBa7 ≫ U0.disp WRecBetaCtx.WBa6F ≫ U0.disp WRecBetaCtx.WSub5A ≫
          U0.disp WRecCtx.WA4S ≫ WRecCtx.WTy4S)
        (U0.disp WRecBetaCtx.WBa6F ≫ U0.var WRecBetaCtx.WSub5A) hfb7_tp
        (U0.var WRecBetaCtx.WBa6F) (U0.var_tp WRecBetaCtx.WBa6F) =
        WRecCtx.s0WSubApp WRecCtx.WA4S WRecCtx.WB4S := by
      dsimp only [WRecCtx.s0WSubApp, PolymorphicPi.app]
      have hu := P00.unLam_comp (σ := U0.disp WRecBetaCtx.WBa6F)
        (B := U0.disp WRecBetaCtx.WBa6F ≫ U0.disp WRecBetaCtx.WSub5A ≫ U0.disp WRecCtx.WA4S ≫ WRecCtx.WTy4S)
        (f := U0.var WRecBetaCtx.WSub5A)
        (f_tp := (U0.var_tp WRecBetaCtx.WSub5A).trans (by
          have hpi := (P00.Pi_comp (U0.disp WRecBetaCtx.WSub5A) (A := WRecCtx.WB4S)
            (σA := WRecBetaCtx.WBa6F)
            (B := U0.disp WRecCtx.WB4S ≫ U0.disp WRecCtx.WA4S ≫ WRecCtx.WTy4S) (eq := rfl)).symm
          refine hpi.trans (congrArg P00.Pi ?_)
          rw [← Category.assoc, substWk_disp, Category.assoc]))
        (σA := WBa7) (eq := rfl)
      have hsec_wk : U0.sec WBa7 (U0.var WRecBetaCtx.WBa6F) (U0.var_tp WRecBetaCtx.WBa6F) ≫
          U0.substWk (U0.disp WRecBetaCtx.WBa6F) WRecBetaCtx.WBa6F WBa7 rfl = 𝟙 WRecBetaCtx.W7B.1 := by
        apply (U0.disp_pullback WRecBetaCtx.WBa6F).hom_ext
        · rw [Category.assoc, substWk_var, sec_var]; exact (Category.id_comp _).symm
        · rw [Category.assoc, substWk_disp, ← Category.assoc, sec_disp]
      have haux : ∀ (C₁ C₂ : (WRecBetaCtx.W7B.snoc h0len WBa7).1 ⟶ U0.Ty) (hC : C₁ = C₂)
          (f : WRecBetaCtx.W7B.1 ⟶ U0.Tm) (hf₁ : f ≫ U0.tp = P00.Pi C₁) (hf₂ : f ≫ U0.tp = P00.Pi C₂),
          P00.unLam C₁ f hf₁ = P00.unLam C₂ f hf₂ := by rintro _ _ rfl _ _ _; rfl
      have hC_eq : U0.substWk (U0.disp WRecBetaCtx.WBa6F) WRecBetaCtx.WBa6F WBa7 rfl ≫
          U0.disp WRecBetaCtx.WBa6F ≫ U0.disp WRecBetaCtx.WSub5A ≫ U0.disp WRecCtx.WA4S ≫ WRecCtx.WTy4S =
          U0.disp WBa7 ≫ U0.disp WRecBetaCtx.WBa6F ≫ U0.disp WRecBetaCtx.WSub5A ≫
            U0.disp WRecCtx.WA4S ≫ WRecCtx.WTy4S := by
        rw [← Category.assoc, substWk_disp, Category.assoc]
      have hun := (haux _ _ hC_eq.symm (U0.disp WRecBetaCtx.WBa6F ≫ U0.var WRecBetaCtx.WSub5A) hfb7_tp _).trans hu
      rw [hun, ← Category.assoc, hsec_wk, Category.id_comp]
    rw [← happ_eq]
    exact app_mem_ofTerm I h0len h0len hfb7_tp (U0.var_tp WRecBetaCtx.WBa6F) hcod7_mem hf7 hb7
  have hfb7_tp : WRecCtx.s0WSubApp WRecCtx.WA4S WRecCtx.WB4S ≫ U0.tp = π7 ≫ WRecCtx.WTy4S := by
    rw [WRecCtx.s0WSubApp_tp]; dsimp only [π7, π6]; rw [Category.assoc, Category.assoc]
  have hcsbT7_sb : (csbTerminal I WRecBetaCtx.W7B).toSb = shiftSb 7 := by
    rw [csbTerminal_toSb]
    simp only [WRecBetaCtx.W7B, WRecBetaCtx.W6F, WRecBetaCtx.W5A, WRecCtx.W4S, WRecCtx.W3P, W2, W1, W0,
      UHomSeq.CObj.snoc, UHomSeq.nilCObj, extLen]
  have hrec7_mem : U0.substCons π7 WRecCtx.WTy4S (WRecCtx.s0WSubApp WRecCtx.WA4S WRecCtx.WB4S) hfb7_tp ≫
      wRec WRecCtx.WA4S WRecCtx.WB4S WRecCtx.WP4S WRecCtx.sUncurry WRecCtx.sUncurry_tp ∈
      I.ofTerm WRecBetaCtx.W7B 0
        (eWRecViaSb cW cSup cRec (shiftSb 7)
          (.bvar 6) (.bvar 5) (.bvar 4) (.bvar 3)
          (.app 0 (eWApp cW 7 6) (.bvar 1) (.bvar 0))) h0len :=
    hcsbT7_sb ▸ wRecApp_over_W4S_mem I hW hSup hRec π7 hvA7 hvB7 hvP7 hvS7 hfb7_tp hfb7_mem
  have hrecIh_mem : WRecBetaCtx.recIh ∈
      I.ofTerm WRecBetaCtx.W6F 0
        (.lam 0 0 (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 1)))
          (eWRecViaSb cW cSup cRec (shiftSb 7)
            (.bvar 6) (.bvar 5) (.bvar 4) (.bvar 3)
            (.app 0 (eWApp cW 7 6) (.bvar 1) (.bvar 0)))) h0len := by
    refine I.mem_ofTerm_lam.2 ⟨rfl, WRecBetaCtx.WBa6F, hWBa6F_mem,
      (U0.substCons π7 WRecCtx.WTy4S (WRecCtx.s0WSubApp WRecCtx.WA4S WRecCtx.WB4S) hfb7_tp ≫
        wRec WRecCtx.WA4S WRecCtx.WB4S WRecCtx.WP4S WRecCtx.sUncurry WRecCtx.sUncurry_tp : WRecBetaCtx.W7B.1 ⟶ U0.Tm),
      hrec7_mem, ?_⟩
    -- Show `P00.lam _ (substCons π7 _ s0WSubApp ≫ wRec ...) _ = recIh`
    dsimp only [WRecBetaCtx.recIh, wRecIhTm]
    have hsub_eq : U0.substCons π7 WRecCtx.WTy4S (WRecCtx.s0WSubApp WRecCtx.WA4S WRecCtx.WB4S) hfb7_tp =
        wSubAppSubst WRecCtx.WA4S WRecCtx.WB4S := by
      apply (U0.disp_pullback WRecCtx.WTy4S).hom_ext
      · exact (substCons_var ..).trans (substCons_var ..).symm
      · exact (substCons_disp ..).trans ((Category.assoc ..).symm.trans (substCons_disp ..).symm)
    have htp7 : (U0.substCons π7 WRecCtx.WTy4S (WRecCtx.s0WSubApp WRecCtx.WA4S WRecCtx.WB4S) hfb7_tp ≫
          wRec WRecCtx.WA4S WRecCtx.WB4S WRecCtx.WP4S WRecCtx.sUncurry WRecCtx.sUncurry_tp) ≫ U0.tp =
        wIhCodTy WRecCtx.WA4S WRecCtx.WB4S WRecCtx.WP4S :=
      (Category.assoc ..).trans ((congrArg _ (wRec_tp ..)).trans (congrArg (· ≫ WRecCtx.WP4S) hsub_eq))
    have haux : ∀ (B₁ B₂ : WRecBetaCtx.W7B.1 ⟶ U0.Ty) (hB : B₁ = B₂)
        (t₁ t₂ : WRecBetaCtx.W7B.1 ⟶ U0.Tm) (ht : t₁ = t₂)
        (ht₁ : t₁ ≫ U0.tp = B₁) (ht₂ : t₂ ≫ U0.tp = B₂),
        P00.lam B₁ t₁ ht₁ = P00.lam B₂ t₂ ht₂ := by rintro _ _ rfl _ _ rfl _ _; rfl
    exact (haux _ _ htp7 _ _ (congrArg (· ≫ _) hsub_eq) rfl
      ((Category.assoc ..).trans (congrArg _ (wRec_tp ..)))).symm
  -- 5. `recRhs ∈ I.ofTerm W6F 0 eRhs6 h0len` (3-step `csb_app_unLam_mem` of `s` from `W3P`!)
  let csbT6 := csbTerminal I WRecBetaCtx.W6F
  have ha6_tp' : (π6 ≫ w4SA) ≫ U1.tp = isTerminal.from WRecBetaCtx.W6F.1 ≫ wkU0 W0.1 :=
    hvA6_tp.trans ((S.homSucc 0 h0lt).comp_wkU _).symm
  let csbS1_0 := csbT6.snoc h1len (wkU0 W0.1) (.bvar 5) ha6_tp' hvA6
  have hσS1 : U1.substCons (isTerminal.from WRecBetaCtx.W6F.1) (wkU0 W0.1) (π6 ≫ w4SA) ha6_tp' =
      π6 ≫ U0.disp WRecCtx.WStep3P ≫ U1.disp (famPiTy WTy2) ≫ U1.disp WFam1 := by
    apply (U1.disp_pullback (wkU0 W0.1)).hom_ext
    · rw [substCons_var]; dsimp only [w4SA]; simp only [Category.assoc]
    · exact isTerminal.hom_ext ..
  have hb6_tp' : (π6 ≫ w4SB) ≫ U1.tp =
      U1.substCons (isTerminal.from WRecBetaCtx.W6F.1) (wkU0 W0.1) (π6 ≫ w4SA) ha6_tp' ≫ WFam1 := by
    rw [hσS1, Category.assoc, w4SB_tp]
    simp only [Category.assoc]
    rw [comp_famPiTy (U1.disp WFam1) WA1 WA2 rfl,
      comp_famPiTy (U1.disp (famPiTy WTy2)) WA2 WRecCtx.WA3P rfl,
      comp_famPiTy (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P WRecCtx.WA4S rfl]
  let csbS2_0 := csbS1_0.snoc h1len WFam1 (.bvar 4) hb6_tp' hvB6
  have hσS2 : U1.substCons _ WFam1 (π6 ≫ w4SB) hb6_tp' =
      π6 ≫ U0.disp WRecCtx.WStep3P ≫ U1.disp (famPiTy WTy2) := by
    apply (U1.disp_pullback WFam1).hom_ext
    · rw [substCons_var]; dsimp only [w4SB]; simp only [Category.assoc]
    · rw [substCons_disp, hσS1]; simp only [Category.assoc]
  have hp6_tp' : (π6 ≫ w4SP) ≫ U1.tp = U1.substCons _ WFam1 (π6 ≫ w4SB) hb6_tp' ≫ famPiTy WTy2 := by
    rw [hσS2, Category.assoc, w4SP_tp]
    simp only [Category.assoc]
    rw [comp_famPiTy (U1.disp (famPiTy WTy2)) WTy2 WRecCtx.WTy3P WRecCtx.disp_WTy2_eq,
      comp_famPiTy (U0.disp WRecCtx.WStep3P) WRecCtx.WTy3P WRecCtx.WTy4S WRecCtx.disp_WTy3P_eq]
  let csbS3_raw := csbS2_0.snoc h1len (famPiTy WTy2) (.bvar 3) hp6_tp' hvP6
  have hσS3 : U1.substCons _ (famPiTy WTy2) (π6 ≫ w4SP) hp6_tp' = π6 ≫ U0.disp WRecCtx.WStep3P := by
    apply (U1.disp_pullback (famPiTy WTy2)).hom_ext
    · rw [substCons_var]; dsimp only [w4SP]; simp only [Category.assoc]
    · rw [substCons_disp, hσS2]; simp only [Category.assoc]
  let csbS0 : I.CSb WRecBetaCtx.W6F WRecCtx.W3P (π6 ≫ U0.disp WRecCtx.WStep3P) :=
    csbCast hσS3 csbS3_raw
  have hcsbS0_sb : csbS0.toSb =
      SynthLean.Expr.snoc (SynthLean.Expr.snoc (SynthLean.Expr.snoc (shiftSb 6) (.bvar 5)) (.bvar 4)) (.bvar 3) :=
    (csbCast_toSb hσS3 csbS3_raw).trans (by dsimp only [csbS3_raw, csbS2_0, csbS1_0, csbT6]; simp [hcsbT6_sb])
  -- Pull the 3 step codomains from `W3P` into `W6F` using `csb_app_unLam_mem` directly in `W6F`!
  obtain ⟨_, hSC1_3P, hSC2_3P, hSC3_3P⟩ := wStep3P_codomains_mem I hW hSup
  -- Step s1: apply `π6 ≫ w4SS` to `a` (`U0.disp WSub5A ≫ U0.var WA4S`)
  let σ_s0 : WRecBetaCtx.W6F.1 ⟶ WRecCtx.W3P.1 := π6 ≫ U0.disp WRecCtx.WStep3P
  have hs0_tp : (π6 ≫ w4SS) ≫ U0.tp = σ_s0 ≫ WRecCtx.WStep3P := by
    dsimp only [w4SS, σ_s0]; rw [Category.assoc, U0.var_tp, ← Category.assoc]
  -- Pull `WStep3P`'s 3 codomains along `csbS0`, `csbS1`, `csbS2`:
  have hSC1_pull_raw := (I.mem_ofType_ofTerm_subst h0len
    (csbS0.up h0len WRecCtx.WA3P (σ_s0 ≫ WRecCtx.WA3P) rfl) rfl).1 hSC1_3P
  have hSC1_pull := by simp only [CSb.up_toSb, hcsbS0_sb] at hSC1_pull_raw; exact hSC1_pull_raw
  have hva6_tp_s0 : (U0.disp WRecBetaCtx.WSub5A ≫ U0.var WRecCtx.WA4S) ≫ U0.tp = σ_s0 ≫ WRecCtx.WA3P := by
    rw [Category.assoc, U0.var_tp]; dsimp only [σ_s0, π6, WRecCtx.WA4S]
    rw [Category.assoc, Category.assoc]
  have hs0_tp_pi : (π6 ≫ w4SS) ≫ U0.tp =
      P00.Pi (U0.substWk σ_s0 WRecCtx.WA3P (σ_s0 ≫ WRecCtx.WA3P) rfl ≫
        P00.Pi (P00.Pi (WRecCtx.s0WStepTargetTy WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P))) := by
    rw [hs0_tp, ← P00.Pi_comp σ_s0 (σA := σ_s0 ≫ WRecCtx.WA3P) (eq := rfl)]
  let s1_tm := P00.app _ (π6 ≫ w4SS) hs0_tp_pi (U0.disp WRecBetaCtx.WSub5A ≫ U0.var WRecCtx.WA4S) hva6_tp_s0
  have hs1_mem := app_mem_ofTerm I h0len h0len hs0_tp_pi hva6_tp_s0 hSC1_pull hvS6 hva6
  let σ_s1 : WRecBetaCtx.W6F.1 ⟶ (WRecCtx.W3P.snoc h0len WRecCtx.WA3P).1 :=
    U0.substCons σ_s0 WRecCtx.WA3P (U0.disp WRecBetaCtx.WSub5A ≫ U0.var WRecCtx.WA4S) hva6_tp_s0
  let csbS1 : I.CSb WRecBetaCtx.W6F (WRecCtx.W3P.snoc h0len WRecCtx.WA3P) σ_s1 :=
    csbS0.snoc h0len WRecCtx.WA3P (.bvar 1) hva6_tp_s0 hva6
  have hcsbS1_sb : csbS1.toSb = SynthLean.Expr.snoc
      (SynthLean.Expr.snoc (SynthLean.Expr.snoc (SynthLean.Expr.snoc (shiftSb 6) (.bvar 5)) (.bvar 4)) (.bvar 3))
      (.bvar 1) := by dsimp only [csbS1]; simp [hcsbS0_sb]
  have hσ_s1_eq : σ_s1 = U0.disp WRecBetaCtx.WSub5A ≫ U0.substWk (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P WRecCtx.WA4S rfl := by
    apply (U0.disp_pullback WRecCtx.WA3P).hom_ext
    · rw [substCons_var, Category.assoc, substWk_var]
    · rw [substCons_disp, Category.assoc, substWk_disp]; dsimp only [σ_s0, π6]; rw [Category.assoc]
  -- Step s2: apply `s1_tm` to `f` (`U0.var WSub5A`)
  let WSub3P_0 : (WRecCtx.W3P.snoc h0len WRecCtx.WA3P).1 ⟶ U0.Ty := s0WSubPiTy WRecCtx.WA3P WRecCtx.WB3P
  have hSC2_pull_raw := (I.mem_ofType_ofTerm_subst h0len
    (csbS1.up h0len WSub3P_0 (σ_s1 ≫ WSub3P_0) rfl) rfl).1 hSC2_3P
  have hSC2_pull := by simp only [CSb.up_toSb, hcsbS1_sb] at hSC2_pull_raw; exact hSC2_pull_raw
  have hvf6_tp_s1 : U0.var WRecBetaCtx.WSub5A ≫ U0.tp = σ_s1 ≫ WSub3P_0 := by
    rw [U0.var_tp, hσ_s1_eq, Category.assoc]
    congr 1
    exact (s0Comp_wSubPiTy (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WA4S rfl WRecCtx.WB4S rfl).symm
  have hs1_tp_pi : s1_tm ≫ U0.tp =
      P00.Pi (U0.substWk σ_s1 WSub3P_0 (σ_s1 ≫ WSub3P_0) rfl ≫
        P00.Pi (WRecCtx.s0WStepTargetTy WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P)) := by
    rw [P00.app_tp, ← Category.assoc]
    have hsec_sub : U0.sec (σ_s0 ≫ WRecCtx.WA3P) (U0.disp WRecBetaCtx.WSub5A ≫ U0.var WRecCtx.WA4S) hva6_tp_s0 ≫
        U0.substWk σ_s0 WRecCtx.WA3P (σ_s0 ≫ WRecCtx.WA3P) rfl = σ_s1 := by
      apply (U0.disp_pullback WRecCtx.WA3P).hom_ext
      · rw [Category.assoc, substWk_var, sec_var, substCons_var]
      · rw [Category.assoc, substWk_disp, ← Category.assoc, sec_disp, Category.id_comp, substCons_disp]
    rw [hsec_sub, ← P00.Pi_comp σ_s1 (σA := σ_s1 ≫ WSub3P_0) (eq := rfl)]
  let s2_tm := P00.app _ s1_tm hs1_tp_pi (U0.var WRecBetaCtx.WSub5A) hvf6_tp_s1
  have hs2_mem := app_mem_ofTerm I h0len h0len hs1_tp_pi hvf6_tp_s1 hSC2_pull hs1_mem hvf6
  let σ_s2 : WRecBetaCtx.W6F.1 ⟶ ((WRecCtx.W3P.snoc h0len WRecCtx.WA3P).snoc h0len WSub3P_0).1 :=
    U0.substCons σ_s1 WSub3P_0 (U0.var WRecBetaCtx.WSub5A) hvf6_tp_s1
  let csbS2 : I.CSb WRecBetaCtx.W6F ((WRecCtx.W3P.snoc h0len WRecCtx.WA3P).snoc h0len WSub3P_0) σ_s2 :=
    csbS1.snoc h0len WSub3P_0 (.bvar 0) hvf6_tp_s1 hvf6
  have hcsbS2_sb : csbS2.toSb = SynthLean.Expr.snoc
      (SynthLean.Expr.snoc
        (SynthLean.Expr.snoc (SynthLean.Expr.snoc (SynthLean.Expr.snoc (shiftSb 6) (.bvar 5)) (.bvar 4)) (.bvar 3))
        (.bvar 1))
      (.bvar 0) := by dsimp only [csbS2]; simp [hcsbS1_sb]
  have hσ_s2_eq : σ_s2 =
      U0.substWk (U0.substWk (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P WRecCtx.WA4S rfl)
        WSub3P_0 WRecBetaCtx.WSub5A
        (s0Comp_wSubPiTy (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WA4S rfl WRecCtx.WB4S rfl) := by
    apply (U0.disp_pullback WSub3P_0).hom_ext
    · rw [substCons_var, substWk_var]
    · rw [substCons_disp, substWk_disp, hσ_s1_eq]
  -- Step s3: apply `s2_tm` to `recIh`
  let WIh3P_0 : ((WRecCtx.W3P.snoc h0len WRecCtx.WA3P).snoc h0len WSub3P_0).1 ⟶ U0.Ty :=
    WRecCtx.s0WIhPiTy WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P
  have hSC3_pull_raw := (I.mem_ofType_ofTerm_subst h0len
    (csbS2.up h0len WIh3P_0 (σ_s2 ≫ WIh3P_0) rfl) rfl).1 hSC3_3P
  have hSC3_pull := by simp only [CSb.up_toSb, hcsbS2_sb] at hSC3_pull_raw; exact hSC3_pull_raw
  have hih_tp_s2 : WRecBetaCtx.recIh ≫ U0.tp = σ_s2 ≫ WIh3P_0 := by
    rw [WRecBetaCtx.recIh_tp, hσ_s2_eq]
    exact (WRecCtx.s0Comp_wIhPiTy (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P
      WRecCtx.WA4S rfl WRecCtx.WB4S rfl WRecCtx.WP4S rfl).symm
  have hs2_tp_pi : s2_tm ≫ U0.tp =
      P00.Pi (U0.substWk σ_s2 WIh3P_0 (σ_s2 ≫ WIh3P_0) rfl ≫
        WRecCtx.s0WStepTargetTy WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P) := by
    rw [P00.app_tp, ← Category.assoc]
    have hsec_sub : U0.sec (σ_s1 ≫ WSub3P_0) (U0.var WRecBetaCtx.WSub5A) hvf6_tp_s1 ≫
        U0.substWk σ_s1 WSub3P_0 (σ_s1 ≫ WSub3P_0) rfl = σ_s2 := by
      apply (U0.disp_pullback WSub3P_0).hom_ext
      · rw [Category.assoc, substWk_var, sec_var, substCons_var]
      · rw [Category.assoc, substWk_disp, ← Category.assoc, sec_disp, Category.id_comp, substCons_disp]
    rw [hsec_sub, ← P00.Pi_comp σ_s2 (σA := σ_s2 ≫ WIh3P_0) (eq := rfl)]
  let s3_tm := P00.app _ s2_tm hs2_tp_pi WRecBetaCtx.recIh hih_tp_s2
  have hs3_mem := app_mem_ofTerm I h0len h0len hs2_tp_pi hih_tp_s2 hSC3_pull hs2_mem hrecIh_mem
  -- Show `s3_tm = WRecBetaCtx.recRhs`!
  have hs3_eq : s3_tm = WRecBetaCtx.recRhs := by
    -- Unfold `sUncurry` = `unLam (unLam (unLam (U0.var WStep3P)))`:
    -- `s1_tm = U0.disp WSub5A ≫ s1`, `s2_tm = s2`, `s3_tm = sec _ recIh _ ≫ sUncurry = recRhs`!
    let s1_4S := P00.unLam (P00.Pi (P00.Pi (WRecCtx.s0WStepTargetTy WRecCtx.WA4S WRecCtx.WB4S WRecCtx.WP4S)))
      (U0.var WRecCtx.WStep3P) ((U0.var_tp WRecCtx.WStep3P).trans WRecCtx.disp_WStep3P_eq)
    let s2_4S := P00.unLam (P00.Pi (WRecCtx.s0WStepTargetTy WRecCtx.WA4S WRecCtx.WB4S WRecCtx.WP4S))
      s1_4S (P00.unLam_tp ..)
    have hs1_eq : s1_tm = U0.disp WRecBetaCtx.WSub5A ≫ s1_4S := by
      dsimp only [s1_tm, PolymorphicPi.app]
      have hπ6A : π6 ≫ WRecCtx.WA4S = σ_s0 ≫ WRecCtx.WA3P := (Category.assoc ..).symm
      have hu := P00.unLam_comp (σ := π6)
        (B := P00.Pi (P00.Pi (WRecCtx.s0WStepTargetTy WRecCtx.WA4S WRecCtx.WB4S WRecCtx.WP4S)))
        (f := U0.var WRecCtx.WStep3P) (f_tp := (U0.var_tp WRecCtx.WStep3P).trans WRecCtx.disp_WStep3P_eq)
        (σA := σ_s0 ≫ WRecCtx.WA3P) (eq := hπ6A)
      have hC : U0.substWk π6 WRecCtx.WA4S (σ_s0 ≫ WRecCtx.WA3P) hπ6A ≫
          P00.Pi (P00.Pi (WRecCtx.s0WStepTargetTy WRecCtx.WA4S WRecCtx.WB4S WRecCtx.WP4S)) =
          U0.substWk σ_s0 WRecCtx.WA3P (σ_s0 ≫ WRecCtx.WA3P) rfl ≫
            P00.Pi (P00.Pi (WRecCtx.s0WStepTargetTy WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P)) := by
        have hw_eq : U0.substWk π6 WRecCtx.WA4S (σ_s0 ≫ WRecCtx.WA3P) hπ6A ≫
            U0.substWk (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P WRecCtx.WA4S rfl =
            U0.substWk σ_s0 WRecCtx.WA3P (σ_s0 ≫ WRecCtx.WA3P) rfl := by
          apply (U0.disp_pullback WRecCtx.WA3P).hom_ext
          · exact (Category.assoc ..).trans <|
              (congrArg _ (substWk_var ..)).trans <|
                (substWk_var ..).trans (substWk_var ..).symm
          · exact (Category.assoc ..).trans <|
              (congrArg _ (substWk_disp ..)).trans <|
                (Category.assoc ..).symm.trans <|
                  (congrArg (· ≫ _) (substWk_disp ..)).trans <|
                    (Category.assoc ..).trans (substWk_disp ..).symm
        have hC_step : U0.substWk (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P WRecCtx.WA4S rfl ≫
            P00.Pi (P00.Pi (WRecCtx.s0WStepTargetTy WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P)) =
            P00.Pi (P00.Pi (WRecCtx.s0WStepTargetTy WRecCtx.WA4S WRecCtx.WB4S WRecCtx.WP4S)) := by
          rw [← P00.Pi_comp (U0.substWk (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P WRecCtx.WA4S rfl)
            (σA := WRecBetaCtx.WSub5A)
            (eq := s0Comp_wSubPiTy (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WA4S rfl WRecCtx.WB4S rfl)]
          congr 1
          rw [← P00.Pi_comp _ (σA := WRecCtx.s0WIhPiTy WRecCtx.WA4S WRecCtx.WB4S WRecCtx.WP4S)
            (eq := WRecCtx.s0Comp_wIhPiTy (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P
              WRecCtx.WA4S rfl WRecCtx.WB4S rfl WRecCtx.WP4S rfl)]
          congr 1
          exact WRecCtx.s0Comp_wStepTargetTy (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P
            WRecCtx.WA4S rfl WRecCtx.WB4S rfl WRecCtx.WP4S rfl
        exact (congrArg _ hC_step.symm).trans ((Category.assoc ..).symm.trans (congrArg (· ≫ _) hw_eq))
      have haux : ∀ (C₁ C₂ : (WRecBetaCtx.W6F.snoc h0len (σ_s0 ≫ WRecCtx.WA3P)).1 ⟶ U0.Ty) (hC : C₁ = C₂)
          (f : WRecBetaCtx.W6F.1 ⟶ U0.Tm) (hf₁ : f ≫ U0.tp = P00.Pi C₁) (hf₂ : f ≫ U0.tp = P00.Pi C₂),
          P00.unLam C₁ f hf₁ = P00.unLam C₂ f hf₂ := by rintro _ _ rfl _ _ _; rfl
      have hs0_tp_pi' : (π6 ≫ w4SS) ≫ U0.tp =
          P00.Pi (U0.substWk π6 WRecCtx.WA4S (σ_s0 ≫ WRecCtx.WA3P) hπ6A ≫
            P00.Pi (P00.Pi (WRecCtx.s0WStepTargetTy WRecCtx.WA4S WRecCtx.WB4S WRecCtx.WP4S))) :=
        hs0_tp_pi.trans (congrArg P00.Pi hC.symm)
      rw [haux _ _ hC.symm (π6 ≫ w4SS) hs0_tp_pi hs0_tp_pi', hu, ← Category.assoc]
      congr 1
      apply (U0.disp_pullback WRecCtx.WA4S).hom_ext
      · rw [Category.assoc, substWk_var, sec_var]
      · rw [Category.assoc, substWk_disp, ← Category.assoc, sec_disp, Category.id_comp]
    have hs2_eq : s2_tm = s2_4S := by
      dsimp only [s2_tm, PolymorphicPi.app]
      have hSub5_eq : U0.disp WRecBetaCtx.WSub5A ≫ WRecBetaCtx.WSub5A = σ_s1 ≫ WSub3P_0 := by
        rw [hσ_s1_eq, Category.assoc]; congr 1
        exact (s0Comp_wSubPiTy (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WA4S rfl WRecCtx.WB4S rfl).symm
      have hsec_sub : U0.sec (σ_s1 ≫ WSub3P_0) (U0.var WRecBetaCtx.WSub5A) hvf6_tp_s1 ≫
          U0.substWk (U0.disp WRecBetaCtx.WSub5A) WRecBetaCtx.WSub5A (σ_s1 ≫ WSub3P_0) hSub5_eq =
          𝟙 WRecBetaCtx.W6F.1 := by
        apply (U0.disp_pullback WRecBetaCtx.WSub5A).hom_ext
        · rw [Category.assoc, substWk_var, sec_var, Category.id_comp]
        · rw [Category.assoc, substWk_disp, ← Category.assoc, sec_disp, Category.id_comp]
      have hu := P00.unLam_comp (σ := U0.disp WRecBetaCtx.WSub5A)
        (B := P00.Pi (WRecCtx.s0WStepTargetTy WRecCtx.WA4S WRecCtx.WB4S WRecCtx.WP4S))
        (f := s1_4S) (f_tp := P00.unLam_tp ..)
        (σA := σ_s1 ≫ WSub3P_0) (eq := hSub5_eq)
      have hC : U0.substWk (U0.disp WRecBetaCtx.WSub5A) WRecBetaCtx.WSub5A (σ_s1 ≫ WSub3P_0) hSub5_eq ≫
          P00.Pi (WRecCtx.s0WStepTargetTy WRecCtx.WA4S WRecCtx.WB4S WRecCtx.WP4S) =
          U0.substWk σ_s1 WSub3P_0 (σ_s1 ≫ WSub3P_0) rfl ≫
            P00.Pi (WRecCtx.s0WStepTargetTy WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P) := by
        have hw_eq : U0.substWk (U0.disp WRecBetaCtx.WSub5A) WRecBetaCtx.WSub5A (σ_s1 ≫ WSub3P_0) hSub5_eq ≫
            U0.substWk (U0.substWk (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P WRecCtx.WA4S rfl)
              WSub3P_0 WRecBetaCtx.WSub5A
              (s0Comp_wSubPiTy (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WA4S rfl WRecCtx.WB4S rfl) =
            U0.substWk σ_s1 WSub3P_0 (σ_s1 ≫ WSub3P_0) rfl := by
          apply (U0.disp_pullback WSub3P_0).hom_ext
          · rw [Category.assoc, substWk_var, substWk_var, substWk_var]
          · rw [Category.assoc, substWk_disp, ← Category.assoc, substWk_disp, Category.assoc, substWk_disp, hσ_s1_eq]
        have hC_step : U0.substWk (U0.substWk (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P WRecCtx.WA4S rfl)
              WSub3P_0 WRecBetaCtx.WSub5A
              (s0Comp_wSubPiTy (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WA4S rfl WRecCtx.WB4S rfl) ≫
            P00.Pi (WRecCtx.s0WStepTargetTy WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P) =
            P00.Pi (WRecCtx.s0WStepTargetTy WRecCtx.WA4S WRecCtx.WB4S WRecCtx.WP4S) := by
          rw [← P00.Pi_comp _ (σA := WRecCtx.s0WIhPiTy WRecCtx.WA4S WRecCtx.WB4S WRecCtx.WP4S)
            (eq := WRecCtx.s0Comp_wIhPiTy (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P
              WRecCtx.WA4S rfl WRecCtx.WB4S rfl WRecCtx.WP4S rfl)]
          congr 1
          exact WRecCtx.s0Comp_wStepTargetTy (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P
            WRecCtx.WA4S rfl WRecCtx.WB4S rfl WRecCtx.WP4S rfl
        rw [← hC_step, ← Category.assoc, hw_eq]
      have haux : ∀ (C₁ C₂ : (WRecBetaCtx.W6F.snoc h0len (σ_s1 ≫ WSub3P_0)).1 ⟶ U0.Ty) (hC : C₁ = C₂)
          (f₁ f₂ : WRecBetaCtx.W6F.1 ⟶ U0.Tm) (hf : f₁ = f₂)
          (hf₁ : f₁ ≫ U0.tp = P00.Pi C₁) (hf₂ : f₂ ≫ U0.tp = P00.Pi C₂),
          P00.unLam C₁ f₁ hf₁ = P00.unLam C₂ f₂ hf₂ := by rintro _ _ rfl _ _ rfl _ _; rfl
      have hs1_tp_pi' : (U0.disp WRecBetaCtx.WSub5A ≫ s1_4S) ≫ U0.tp =
          P00.Pi (U0.substWk (U0.disp WRecBetaCtx.WSub5A) WRecBetaCtx.WSub5A (σ_s1 ≫ WSub3P_0) hSub5_eq ≫
            P00.Pi (WRecCtx.s0WStepTargetTy WRecCtx.WA4S WRecCtx.WB4S WRecCtx.WP4S)) :=
        hs1_eq ▸ hs1_tp_pi.trans (congrArg P00.Pi hC.symm)
      rw [haux _ _ hC.symm s1_tm (U0.disp WRecBetaCtx.WSub5A ≫ s1_4S) hs1_eq hs1_tp_pi hs1_tp_pi', hu,
        ← Category.assoc, hsec_sub, Category.id_comp]
    dsimp only [s3_tm, PolymorphicPi.app, WRecBetaCtx.recRhs, WRecCtx.sUncurry]
    have hIh_eq : σ_s2 ≫ WIh3P_0 = WRecCtx.s0WIhPiTy WRecCtx.WA4S WRecCtx.WB4S WRecCtx.WP4S := by
      rw [hσ_s2_eq]
      exact WRecCtx.s0Comp_wIhPiTy (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P
        WRecCtx.WA4S rfl WRecCtx.WB4S rfl WRecCtx.WP4S rfl
    have hC3_eq : U0.substWk σ_s2 WIh3P_0 (σ_s2 ≫ WIh3P_0) rfl ≫
        WRecCtx.s0WStepTargetTy WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P =
        eqToHom (congrArg U0.ext hIh_eq) ≫
          WRecCtx.s0WStepTargetTy WRecCtx.WA4S WRecCtx.WB4S WRecCtx.WP4S := by
      have haux : ∀ (σ' : WRecBetaCtx.W6F.1 ⟶ ((WRecCtx.W3P.snoc h0len WRecCtx.WA3P).snoc h0len WSub3P_0).1)
          (hσ' : σ' = U0.substWk (U0.substWk (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P WRecCtx.WA4S rfl)
            WSub3P_0 WRecBetaCtx.WSub5A
            (s0Comp_wSubPiTy (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WA4S rfl WRecCtx.WB4S rfl))
          (X : WRecBetaCtx.W6F.1 ⟶ U0.Ty) (hX : X = WRecCtx.s0WIhPiTy WRecCtx.WA4S WRecCtx.WB4S WRecCtx.WP4S)
          (hσ : σ' ≫ WIh3P_0 = X),
          U0.substWk σ' WIh3P_0 X hσ ≫ WRecCtx.s0WStepTargetTy WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P =
            eqToHom (congrArg U0.ext hX) ≫ WRecCtx.s0WStepTargetTy WRecCtx.WA4S WRecCtx.WB4S WRecCtx.WP4S := by
        rintro _ rfl _ rfl hσ
        rw [eqToHom_refl, Category.id_comp]
        exact WRecCtx.s0Comp_wStepTargetTy (U0.disp WRecCtx.WStep3P) WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P
          WRecCtx.WA4S rfl WRecCtx.WB4S rfl WRecCtx.WP4S rfl
      exact haux σ_s2 hσ_s2_eq _ hIh_eq rfl
    have haux_final : ∀ (X₁ X₂ : WRecBetaCtx.W6F.1 ⟶ U0.Ty) (hX : X₁ = X₂)
        (B₁ : U0.ext X₁ ⟶ U0.Ty) (B₂ : U0.ext X₂ ⟶ U0.Ty)
        (hB : B₁ = eqToHom (congrArg U0.ext hX) ≫ B₂)
        (f₁ f₂ : WRecBetaCtx.W6F.1 ⟶ U0.Tm) (hf : f₁ = f₂)
        (hf₁ : f₁ ≫ U0.tp = P00.Pi B₁) (hf₂ : f₂ ≫ U0.tp = P00.Pi B₂)
        (a : WRecBetaCtx.W6F.1 ⟶ U0.Tm) (ha₁ : a ≫ U0.tp = X₁) (ha₂ : a ≫ U0.tp = X₂),
        U0.sec X₁ a ha₁ ≫ P00.unLam B₁ f₁ hf₁ = U0.sec X₂ a ha₂ ≫ P00.unLam B₂ f₂ hf₂ := by
      rintro _ _ rfl _ _ hB _ _ rfl _ _ _ _ _
      rw [eqToHom_refl, Category.id_comp] at hB
      subst hB; rfl
    exact haux_final _ _ hIh_eq _ _ hC3_eq s2_tm s2_4S hs2_eq hs2_tp_pi (P00.unLam_tp ..)
      WRecBetaCtx.recIh hih_tp_s2 WRecBetaCtx.recIh_tp
  have hs3_mem' : s3_tm ∈ I.ofTerm WRecBetaCtx.W6F 0 _ h0len := hs3_mem
  have hRhs6_mem := hs3_eq ▸ hs3_mem'
  -- 6. Combine into `idBeta6F` and wrap 6 nested `pi_mem_ofType`s!
  have hId6_mem := id_mem_ofType0 I WRecBetaCtx.recLhs_tp WRecBetaCtx.recRhs_tp hTy6_mem hLhs6_mem hRhs6_mem
  exact pi_mem_ofType I h1len h1len (wkU0 W0.1)
    (P11.Pi (P10.Pi (P00.Pi (P00.Pi (P00.Pi WRecBetaCtx.idBeta6F))))) (wkU0_mem_ofType I)
    (pi_mem_ofType I h1len h1len WFam1
      (P10.Pi (P00.Pi (P00.Pi (P00.Pi WRecBetaCtx.idBeta6F)))) hFam1
      (pi_mem_ofType I h1len h0len (famPiTy WTy2)
        (P00.Pi (P00.Pi (P00.Pi WRecBetaCtx.idBeta6F))) hFamW2
        (pi_mem_ofType I h0len h0len WRecCtx.WStep3P
          (P00.Pi (P00.Pi WRecBetaCtx.idBeta6F)) hStep3P
          (pi_mem_ofType I h0len h0len WRecCtx.WA4S
            (P00.Pi WRecBetaCtx.idBeta6F) hA4_mem
            (pi_mem_ofType I h0len h0len WRecBetaCtx.WSub5A
              WRecBetaCtx.idBeta6F hSub5A_mem hId6_mem)))))

end

end GroupoidModel.SetModel.WTypeBridge

end
