module

public import HoTTLean.Groupoids.SetModelTruncQuot
public import HoTTLean.Groupoids.CircleBridge

/-!
# Semantic Witnesses & Syntactic-to-Semantic Bridges for `Trunc` in `SetModel.uHomSeq`

Constructs closed semantic witnesses in `GroupoidModel.SetModel.uHomSeq` for all 4
propositional truncation axioms (`Trunc`, `Trunc.mk`, `Trunc.isProp`, `Trunc.rec₀`)
and proves `Interpretation.ofType` membership lemmas connecting each witness to its
syntactic normal-form type.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory ChosenTerminal
open Model.UnstructuredUniverse Interpretation
open GroupoidModel GroupoidModel.SetModel GroupoidModel.SetModel.TruncQuot
open GroupoidModel.SetModel.CircleBridge

namespace GroupoidModel.SetModel.TruncBridge

@[expose] public section

abbrev h0lt : 0 < S.length := by decide
abbrev h0len : 0 < S.length + 1 := by decide
abbrev h1len : 1 < S.length + 1 := by decide

abbrev P00 := S.polyPi 0 0 h0len h0len
abbrev P10 := S.polyPi 1 0 h1len h0len
abbrev I0 := S.idIntro 0 h0len

abbrev wkU0 (Γ : Ctx.{4}) : Γ ⟶ U1.Ty := (S.homSucc 0 h0lt).wkU Γ

/-! ## Shared `Interpretation` Fast-Path Helpers -/

lemma mem_ofType_wk_eq {χ : Type*} (I : Interpretation χ S)
    {l l' : Nat} (hl : l < S.length + 1) (hl' : l' < S.length + 1)
    {Γ : S.CObj} (X : Γ.1 ⟶ S[l].Ty) {A : Γ.1 ⟶ S[l'].Ty} {e : SynthLean.Expr χ}
    (hA : A ∈ I.ofType Γ l' e hl') {e' : SynthLean.Expr χ}
    (he : e.subst SynthLean.Expr.wk = e') :
    S[l].disp X ≫ A ∈ I.ofType (Γ.snoc hl X) l' e' hl' := by
  subst he; exact I.mem_ofType_wk hl (X := X) hA

lemma mem_ofTerm_wk_eq {χ : Type*} (I : Interpretation χ S)
    {l l' : Nat} (hl : l < S.length + 1) (hl' : l' < S.length + 1)
    {Γ : S.CObj} (X : Γ.1 ⟶ S[l].Ty) {t : Γ.1 ⟶ S[l'].Tm} {e : SynthLean.Expr χ}
    (ht : t ∈ I.ofTerm Γ l' e hl') {e' : SynthLean.Expr χ}
    (he : e.subst SynthLean.Expr.wk = e') :
    S[l].disp X ≫ t ∈ I.ofTerm (Γ.snoc hl X) l' e' hl' := by
  subst he; exact I.mem_ofTerm_wk hl (X := X) ht

lemma wkU0_mem_ofType {χ : Type*} (I : Interpretation χ S) {Γ : S.CObj} :
    wkU0 Γ.1 ∈ I.ofType Γ 1 (.univ 0) h1len :=
  I.mem_ofType_univ.2 ⟨rfl, rfl⟩

lemma el_mem_ofType {χ : Type*} (I : Interpretation χ S) {Γ : S.CObj}
    {e : SynthLean.Expr χ} {a : Γ.1 ⟶ U1.Tm} (ha : a ≫ U1.tp = wkU0 Γ.1)
    (hmem : a ∈ I.ofTerm Γ 1 e h1len) :
    S.el h0lt a ha ∈ I.ofType Γ 0 (.el e) h0len :=
  I.mem_ofType_el.2 ⟨h0lt, a, hmem, ha, rfl⟩

lemma pi_mem_ofType {χ : Type*} (I : Interpretation χ S)
    {l₁ l₂ : Nat} (hl₁ : l₁ < S.length + 1) (hl₂ : l₂ < S.length + 1)
    {Γ : S.CObj} (A : Γ.1 ⟶ S[l₁].Ty) (B : (Γ.snoc hl₁ A).1 ⟶ S[l₂].Ty)
    {eA eB : SynthLean.Expr χ}
    (hA : A ∈ I.ofType Γ l₁ eA hl₁)
    (hB : B ∈ I.ofType (Γ.snoc hl₁ A) l₂ eB hl₂) :
    (S.polyPi l₁ l₂ hl₁ hl₂).Pi B ∈ I.ofType Γ (max l₁ l₂) (.pi l₁ l₂ eA eB) (Nat.max_lt.mpr ⟨hl₁, hl₂⟩) :=
  I.mem_ofType_pi.2 ⟨rfl, A, hA, B, hB, rfl⟩

lemma id_mem_ofType0 {χ : Type*} (I : Interpretation χ S) {Γ : S.CObj}
    {A : Γ.1 ⟶ U0.Ty} {a b : Γ.1 ⟶ U0.Tm}
    (ha : a ≫ U0.tp = A) (hb : b ≫ U0.tp = A)
    {eA ea eb : SynthLean.Expr χ}
    (hA : A ∈ I.ofType Γ 0 eA h0len)
    (hma : a ∈ I.ofTerm Γ 0 ea h0len)
    (hmb : b ∈ I.ofTerm Γ 0 eb h0len) :
    I0.Id a b ha hb ∈ I.ofType Γ 0 (.Id eA ea eb) h0len :=
  I.mem_ofType_Id.2 ⟨A, hA, a, hma, b, hmb, ha, hb, rfl⟩

lemma app_mem_ofTerm {χ : Type*} (I : Interpretation χ S)
    {l₁ l₂ : Nat} (hl₁ : l₁ < S.length + 1) (hl₂ : l₂ < S.length + 1)
    {Γ : S.CObj} {A : Γ.1 ⟶ S[l₁].Ty} {B : (Γ.snoc hl₁ A).1 ⟶ S[l₂].Ty}
    {f : Γ.1 ⟶ S[max l₁ l₂].Tm} {a : Γ.1 ⟶ S[l₁].Tm}
    (hf : f ≫ S[max l₁ l₂].tp = (S.polyPi l₁ l₂ hl₁ hl₂).Pi B)
    (ha : a ≫ S[l₁].tp = A)
    {eB ef ea : SynthLean.Expr χ}
    (hB : B ∈ I.ofType (Γ.snoc hl₁ A) l₂ eB hl₂)
    (hmf : f ∈ I.ofTerm Γ (max l₁ l₂) ef (Nat.max_lt.mpr ⟨hl₁, hl₂⟩))
    (hma : a ∈ I.ofTerm Γ l₁ ea hl₁) :
    (S.polyPi l₁ l₂ hl₁ hl₂).app B f hf a ha ∈
      I.ofTerm Γ l₂ (.app l₁ eB ef ea) hl₂ :=
  I.mem_ofTerm_app.2 ⟨hl₁, f, hmf, a, hma, A, ha, B, hB, hf, rfl⟩

lemma ax_mem_ofTerm {χ : Type*} (I : Interpretation χ S) {Γ : S.CObj}
    {l : Nat} (hl : l < S.length + 1) {c : χ} {eT : SynthLean.Expr χ}
    {w : S.nilCObj.1 ⟶ S[l].Tm} (hax : I.ax c l hl = some w) :
    isTerminal.from Γ.1 ≫ w ∈ I.ofTerm Γ l (.ax c eT) hl :=
  I.mem_ofTerm_ax.2 ⟨w, hax, rfl⟩

lemma id0_congr {Γ : Ctx.{4}} {A₁ A₂ : Γ ⟶ U0.Ty} (hA : A₁ = A₂)
    {u₁ v₁ u₂ v₂ : Γ ⟶ U0.Tm} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (hu₁ : u₁ ≫ U0.tp = A₁) (hv₁ : v₁ ≫ U0.tp = A₁)
    (hu₂ : u₂ ≫ U0.tp = A₂) (hv₂ : v₂ ≫ U0.tp = A₂) :
    I0.Id u₁ v₁ hu₁ hv₁ = I0.Id u₂ v₂ hu₂ hv₂ := by
  subst hA; subst hu; subst hv; rfl

/-! ## `S[0]`-typed aliases for `TruncQuot` (preventing `SetModel.uHomSeq` unfolding) -/

def s0TruncTy {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty) : Γ ⟶ U0.Ty := truncTy A
def s0TruncMk {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty) : U0.ext A ⟶ U0.Tm := truncMk A
def s0TruncIsProp {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty) : U0.ext (U0.disp (s0TruncTy A) ≫ s0TruncTy A) ⟶ U0.Tm :=
  truncIsProp A

lemma s0Comp_truncTy {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (A : Γ ⟶ U0.Ty) :
    σ ≫ s0TruncTy A = s0TruncTy (σ ≫ A) := comp_truncTy σ A

lemma s0TruncMk_tp {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty) :
    s0TruncMk A ≫ U0.tp = U0.disp A ≫ s0TruncTy A := truncMk_tp A

lemma s0TruncIsProp_tp {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty) :
    s0TruncIsProp A ≫ U0.tp =
      I0.Id (U0.disp (U0.disp (s0TruncTy A) ≫ s0TruncTy A) ≫ U0.var (s0TruncTy A))
            (U0.var (U0.disp (s0TruncTy A) ≫ s0TruncTy A))
            (by rw [Category.assoc, U0.var_tp])
            (U0.var_tp (U0.disp (s0TruncTy A) ≫ s0TruncTy A)) :=
  truncIsProp_tp A

def s0TruncRec {Γ : Ctx.{4}} (A B : Γ ⟶ U0.Ty)
    (hB : U0.ext (U0.disp B ≫ B) ⟶ U0.Tm)
    (hhB : hB ≫ U0.tp =
      I0.Id (U0.disp (U0.disp B ≫ B) ≫ U0.var B) (U0.var (U0.disp B ≫ B))
        (by rw [Category.assoc, U0.var_tp]) (U0.var_tp (U0.disp B ≫ B)))
    (f : U0.ext A ⟶ U0.Tm) (hf : f ≫ U0.tp = U0.disp A ≫ B) :
    U0.ext (s0TruncTy A) ⟶ U0.Tm :=
  truncRec A B hB hhB f hf

lemma s0TruncRec_tp {Γ : Ctx.{4}} (A B : Γ ⟶ U0.Ty)
    (hB : U0.ext (U0.disp B ≫ B) ⟶ U0.Tm)
    (hhB : hB ≫ U0.tp =
      I0.Id (U0.disp (U0.disp B ≫ B) ≫ U0.var B) (U0.var (U0.disp B ≫ B))
        (by rw [Category.assoc, U0.var_tp]) (U0.var_tp (U0.disp B ≫ B)))
    (f : U0.ext A ⟶ U0.Tm) (hf : f ≫ U0.tp = U0.disp A ≫ B) :
    s0TruncRec A B hB hhB f hf ≫ U0.tp = U0.disp (s0TruncTy A) ≫ B :=
  truncRec_tp A B hB hhB f hf

/-! ## 1. `Trunc : Type → Type` (level 1) -/

abbrev truncC0 : S.CObj := S.nilCObj
abbrev truncC1 : S.CObj := truncC0.snoc h1len (wkU0 truncC0.1)
abbrev truncA1 : truncC1.1 ⟶ U0.Ty :=
  S.el h0lt (U1.var (wkU0 truncC0.1)) ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))

def truncBody : truncC1.1 ⟶ U1.Tm := S.code h0lt (s0TruncTy truncA1)

lemma truncBody_tp : truncBody ≫ U1.tp = wkU0 truncC1.1 := S.code_tp h0lt (s0TruncTy truncA1)

/-- Closed semantic witness for `HoTT0.Trunc : Type → Type` in `SetModel.uHomSeq`. -/
def truncWitness : truncC0.1 ⟶ U1.Tm :=
  P11.lam (wkU0 truncC1.1) truncBody truncBody_tp

lemma truncWitness_tp : truncWitness ≫ U1.tp = P11.Pi (wkU0 truncC1.1) :=
  P11.lam_tp ..

/-- Syntactic normal-form type of `HoTT0.Trunc`. -/
def truncExpr (χ : Type*) : SynthLean.Expr χ :=
  .pi 1 1 (.univ 0) (.univ 0)

lemma truncExpr_mem_ofType {χ : Type*} (I : Interpretation χ S) :
    P11.Pi (wkU0 truncC1.1) ∈ I.ofType S.nilCObj 1 (truncExpr χ) h1len :=
  pi_mem_ofType I h1len h1len (wkU0 truncC0.1) (wkU0 truncC1.1) (wkU0_mem_ofType I) (wkU0_mem_ofType I)

lemma truncWitness_mem_ofType {χ : Type*} (I : Interpretation χ S) :
    truncWitness ≫ U1.tp ∈ I.ofType S.nilCObj 1 (truncExpr χ) h1len := by
  rw [truncWitness_tp]; exact truncExpr_mem_ofType I

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating `.el (.app 1 (.univ 0) (.ax cTrunc _) eA)` produces `s0TruncTy A`. -/
lemma truncTy_mem_ofType {χ : Type*} (I : Interpretation χ S) {Γ : S.CObj}
    {cTrunc : χ} (hTrunc : I.ax cTrunc 1 h1len = some truncWitness)
    {eTrunc eA : SynthLean.Expr χ} {a : Γ.1 ⟶ U1.Tm} (ha : a ≫ U1.tp = wkU0 Γ.1)
    (hma : a ∈ I.ofTerm Γ 1 eA h1len) :
    s0TruncTy (S.el h0lt a ha) ∈
      I.ofType Γ 0 (.el (.app 1 (.univ 0) (.ax cTrunc eTrunc) eA)) h0len := by
  let Δ : Ctx.{4} := Γ.1
  let σ : Δ ⟶ truncC0.1 := isTerminal.from Δ
  let wkσ : U1.ext (wkU0 Δ) ⟶ truncC1.1 :=
    U1.substWk σ (wkU0 truncC0.1) (wkU0 Δ) ((S.homSucc 0 h0lt).comp_wkU σ)
  have hwf : (σ ≫ truncWitness) ≫ U1.tp = P11.Pi (wkU0 (U1.ext (wkU0 Δ))) :=
    (Category.assoc σ truncWitness U1.tp).trans <|
      (congrArg (σ ≫ ·) truncWitness_tp).trans <|
        (P11.Pi_comp σ (A := wkU0 truncC0.1) (σA := wkU0 Δ) (B := wkU0 truncC1.1)
          (eq := (S.homSucc 0 h0lt).comp_wkU σ)).symm.trans <|
          congrArg P11.Pi ((S.homSucc 0 h0lt).comp_wkU wkσ)
  have happ_mem := app_mem_ofTerm I h1len h1len hwf ha
    (wkU0_mem_ofType I)
    (ax_mem_ofTerm I h1len (eT := eTrunc) hTrunc) hma
  have hcode : P11.app (wkU0 (U1.ext (wkU0 Δ))) (σ ≫ truncWitness) hwf a ha =
      S.code h0lt (s0TruncTy (S.el h0lt a ha)) := by
    have hbody_tp : (wkσ ≫ truncBody) ≫ U1.tp = wkU0 (U1.ext (wkU0 Δ)) :=
      (Category.assoc wkσ truncBody U1.tp).trans
        ((congrArg (wkσ ≫ ·) truncBody_tp).trans ((S.homSucc 0 h0lt).comp_wkU wkσ))
    have hcomp : σ ≫ truncWitness = P11.lam (wkU0 (U1.ext (wkU0 Δ))) (wkσ ≫ truncBody) hbody_tp := by
      unfold truncWitness
      have h1 := P11.lam_comp σ (wkU0 truncC1.1) truncBody truncBody_tp
        (σA := wkU0 Δ) (eq := (S.homSucc 0 h0lt).comp_wkU σ)
      refine h1.symm.trans ?_
      have haux : ∀ (B₁ B₂ : U1.ext (wkU0 Δ) ⟶ U1.Ty) (hB : B₁ = B₂)
          (t : U1.ext (wkU0 Δ) ⟶ U1.Tm) (ht₁ : t ≫ U1.tp = B₁) (ht₂ : t ≫ U1.tp = B₂),
          P11.lam B₁ t ht₁ = P11.lam B₂ t ht₂ := by
        rintro _ _ rfl _ _ _; rfl
      exact haux _ _ ((S.homSucc 0 h0lt).comp_wkU wkσ) _ _ _
    have hβ : P11.app (wkU0 (U1.ext (wkU0 Δ))) (σ ≫ truncWitness) hwf a ha =
        U1.sec (wkU0 Δ) a ha ≫ wkσ ≫ truncBody := by
      dsimp only [PolymorphicPi.app]
      have hun := P11.unLam_lam (wkU0 (U1.ext (wkU0 Δ))) (wkσ ≫ truncBody) hbody_tp
      have haux : ∀ (f : Δ ⟶ U1.Tm) (hf : f ≫ U1.tp = P11.Pi (wkU0 (U1.ext (wkU0 Δ))))
          (heq : f = P11.lam (wkU0 (U1.ext (wkU0 Δ))) (wkσ ≫ truncBody) hbody_tp),
          P11.unLam (wkU0 (U1.ext (wkU0 Δ))) f hf = wkσ ≫ truncBody := by
        rintro _ hf rfl; exact hun
      exact congrArg (U1.sec (wkU0 Δ) a ha ≫ ·) (haux (σ ≫ truncWitness) hwf hcomp)
    refine hβ.trans ?_
    change U1.sec (wkU0 Δ) a ha ≫ wkσ ≫ S.code h0lt (s0TruncTy truncA1) = _
    rw [← Category.assoc (U1.sec (wkU0 Δ) a ha) wkσ (S.code h0lt (s0TruncTy truncA1)), S.comp_code]
    congr 1
    rw [s0Comp_truncTy]
    congr 1
    refine (S.comp_el h0lt (U1.sec (wkU0 Δ) a ha ≫ wkσ) (U1.var (wkU0 truncC0.1))
      ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))).trans ?_
    have hvar : (U1.sec (wkU0 Δ) a ha ≫ wkσ) ≫ U1.var (wkU0 truncC0.1) = a := by
      rw [Category.assoc, substWk_var, sec_var]
    have haux : ∀ (t : Δ ⟶ U1.Tm) (ht : t ≫ U1.tp = wkU0 Δ) (heq : t = a),
        S.el h0lt t ht = S.el h0lt a ha := by
      rintro _ _ rfl; rfl
    exact haux _ _ hvar
  have hel : S.el h0lt (P11.app (wkU0 (U1.ext (wkU0 Δ))) (σ ≫ truncWitness) hwf a ha)
      (by rw [P11.app_tp, (S.homSucc 0 h0lt).comp_wkU]) = s0TruncTy (S.el h0lt a ha) := by
    have haux : ∀ (t : Δ ⟶ U1.Tm) (ht : t ≫ U1.tp = wkU0 Δ)
        (heq : t = S.code h0lt (s0TruncTy (S.el h0lt a ha))),
        S.el h0lt t ht = s0TruncTy (S.el h0lt a ha) := by
      rintro _ ht rfl; exact S.el_code h0lt _
    exact haux _ _ hcode
  rw [← hel]
  exact el_mem_ofType I _ happ_mem

/-! ## 2. `Trunc.mk : (A : Type) → A → Trunc A` (level 1) -/

/-- Closed semantic witness for `HoTT0.Trunc.mk` in `SetModel.uHomSeq`. -/
def truncMkWitness : truncC0.1 ⟶ U1.Tm :=
  P10.lam (P00.Pi (U0.disp truncA1 ≫ s0TruncTy truncA1))
    (P00.lam (U0.disp truncA1 ≫ s0TruncTy truncA1) (s0TruncMk truncA1) (s0TruncMk_tp truncA1))
    (P00.lam_tp ..)

lemma truncMkWitness_tp :
    truncMkWitness ≫ U1.tp = P10.Pi (P00.Pi (U0.disp truncA1 ≫ s0TruncTy truncA1)) :=
  P10.lam_tp ..

/-- Syntactic normal-form type of `HoTT0.Trunc.mk`. -/
def truncMkExpr {χ : Type*} (cTrunc : χ) : SynthLean.Expr χ :=
  .pi 1 0 (.univ 0)
    (.pi 0 0 (.el (.bvar 0))
      (.el (.app 1 (.univ 0) (.ax cTrunc (truncExpr χ)) (.bvar 1))))

lemma truncMkWitness_mem_ofType {χ : Type*} (I : Interpretation χ S)
    {cTrunc : χ} (hTrunc : I.ax cTrunc 1 h1len = some truncWitness) :
    truncMkWitness ≫ U1.tp ∈ I.ofType S.nilCObj 1 (truncMkExpr cTrunc) h1len := by
  rw [truncMkWitness_tp]
  have hA1 : truncA1 ∈ I.ofType truncC1 0 (.el (.bvar 0)) h0len :=
    el_mem_ofType I ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))
      (bvar_zero_mem I h1len (wkU0 truncC0.1))
  have hTr1 : s0TruncTy truncA1 ∈
      I.ofType truncC1 0 (.el (.app 1 (.univ 0) (.ax cTrunc (truncExpr χ)) (.bvar 0))) h0len :=
    truncTy_mem_ofType I hTrunc ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))
      (bvar_zero_mem I h1len (wkU0 truncC0.1))
  have hTr2 : U0.disp truncA1 ≫ s0TruncTy truncA1 ∈
      I.ofType (truncC1.snoc h0len truncA1) 0
        (.el (.app 1 (.univ 0) (.ax cTrunc (truncExpr χ)) (.bvar 1))) h0len :=
    mem_ofType_wk_eq I h0len h0len truncA1 hTr1 rfl
  exact pi_mem_ofType I h1len h0len (wkU0 truncC0.1) (P00.Pi (U0.disp truncA1 ≫ s0TruncTy truncA1))
    (wkU0_mem_ofType I)
    (pi_mem_ofType I h0len h0len truncA1 (U0.disp truncA1 ≫ s0TruncTy truncA1) hA1 hTr2)

/-! ## 3. `Trunc.isProp : (A : Type) → ∀ x y : Trunc A, Identity x y` (level 1) -/

abbrev truncT1 : truncC1.1 ⟶ U0.Ty := s0TruncTy truncA1
abbrev truncC2 : S.CObj := truncC1.snoc h0len truncT1
abbrev truncT2 : truncC2.1 ⟶ U0.Ty := U0.disp truncT1 ≫ truncT1
abbrev truncC3 : S.CObj := truncC2.snoc h0len truncT2
abbrev truncIdT : truncC3.1 ⟶ U0.Ty :=
  I0.Id (U0.disp truncT2 ≫ U0.var truncT1) (U0.var truncT2)
    ((Category.assoc ..).trans (congrArg (U0.disp truncT2 ≫ ·) (U0.var_tp truncT1)))
    (U0.var_tp truncT2)

/-- Closed semantic witness for `HoTT0.Trunc.isProp` in `SetModel.uHomSeq`. -/
def truncIsPropWitness : truncC0.1 ⟶ U1.Tm :=
  P10.lam (P00.Pi (P00.Pi truncIdT))
    (P00.lam (P00.Pi truncIdT)
      (P00.lam truncIdT (s0TruncIsProp truncA1) (s0TruncIsProp_tp truncA1))
      (P00.lam_tp ..))
    (P00.lam_tp ..)

lemma truncIsPropWitness_tp :
    truncIsPropWitness ≫ U1.tp = P10.Pi (P00.Pi (P00.Pi truncIdT)) :=
  P10.lam_tp ..

/-- Syntactic normal-form type of `HoTT0.Trunc.isProp`. -/
def truncIsPropExpr {χ : Type*} (cTrunc : χ) : SynthLean.Expr χ :=
  let eTr (k : Nat) : SynthLean.Expr χ :=
    .el (.app 1 (.univ 0) (.ax cTrunc (truncExpr χ)) (.bvar k))
  .pi 1 0 (.univ 0)
    (.pi 0 0 (eTr 0)
      (.pi 0 0 (eTr 1)
        (.Id (eTr 2) (.bvar 1) (.bvar 0))))

lemma truncIsPropWitness_mem_ofType {χ : Type*} (I : Interpretation χ S)
    {cTrunc : χ} (hTrunc : I.ax cTrunc 1 h1len = some truncWitness) :
    truncIsPropWitness ≫ U1.tp ∈ I.ofType S.nilCObj 1 (truncIsPropExpr cTrunc) h1len := by
  rw [truncIsPropWitness_tp]
  have hT1 : truncT1 ∈
      I.ofType truncC1 0 (.el (.app 1 (.univ 0) (.ax cTrunc (truncExpr χ)) (.bvar 0))) h0len :=
    truncTy_mem_ofType I hTrunc ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))
      (bvar_zero_mem I h1len (wkU0 truncC0.1))
  have hT2 : truncT2 ∈
      I.ofType truncC2 0 (.el (.app 1 (.univ 0) (.ax cTrunc (truncExpr χ)) (.bvar 1))) h0len :=
    mem_ofType_wk_eq I h0len h0len truncT1 hT1 rfl
  have hT3 : U0.disp truncT2 ≫ truncT2 ∈
      I.ofType truncC3 0 (.el (.app 1 (.univ 0) (.ax cTrunc (truncExpr χ)) (.bvar 2))) h0len :=
    mem_ofType_wk_eq I h0len h0len truncT2 hT2 rfl
  have hv1 : U0.disp truncT2 ≫ U0.var truncT1 ∈ I.ofTerm truncC3 0 (.bvar 1) h0len :=
    bvar_succ_mem I h0len h0len truncT2 (bvar_zero_mem I h0len truncT1)
  have hv0 : U0.var truncT2 ∈ I.ofTerm truncC3 0 (.bvar 0) h0len :=
    bvar_zero_mem I h0len truncT2
  have hId : truncIdT ∈
      I.ofType truncC3 0
        (.Id (.el (.app 1 (.univ 0) (.ax cTrunc (truncExpr χ)) (.bvar 2))) (.bvar 1) (.bvar 0))
        h0len :=
    id_mem_ofType0 I _ _ hT3 hv1 hv0
  exact pi_mem_ofType I h1len h0len (wkU0 truncC0.1) (P00.Pi (P00.Pi truncIdT)) (wkU0_mem_ofType I)
    (pi_mem_ofType I h0len h0len truncT1 (P00.Pi truncIdT) hT1
      (pi_mem_ofType I h0len h0len truncT2 truncIdT hT2 hId))

/-! ## 4. `Trunc.rec₀ : (A B : Type) → isProp₀ B → (A → B) → Trunc A → B` (level 1) -/

namespace TruncRecCtx

abbrev C0 : S.CObj := S.nilCObj
abbrev C1 : S.CObj := C0.snoc h1len (wkU0 C0.1)
abbrev C2 : S.CObj := C1.snoc h1len (wkU0 C1.1)

abbrev A2 : C2.1 ⟶ U0.Ty := U1.disp (wkU0 C1.1) ≫ truncA1
abbrev B2 : C2.1 ⟶ U0.Ty :=
  S.el h0lt (U1.var (wkU0 C1.1)) ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))

abbrev C2b1 : S.CObj := C2.snoc h0len B2
abbrev B2_1 : C2b1.1 ⟶ U0.Ty := U0.disp B2 ≫ B2
abbrev C2b2 : S.CObj := C2b1.snoc h0len B2_1
abbrev idB2 : C2b2.1 ⟶ U0.Ty :=
  I0.Id (U0.disp B2_1 ≫ U0.var B2) (U0.var B2_1)
    ((Category.assoc ..).trans (congrArg (U0.disp B2_1 ≫ ·) (U0.var_tp B2)))
    (U0.var_tp B2_1)
abbrev isPropB2 : C2.1 ⟶ U0.Ty := P00.Pi (P00.Pi idB2)

abbrev C3 : S.CObj := C2.snoc h0len isPropB2
abbrev A3 : C3.1 ⟶ U0.Ty := U0.disp isPropB2 ≫ A2
abbrev B3 : C3.1 ⟶ U0.Ty := U0.disp isPropB2 ≫ B2
abbrev fnAB3 : C3.1 ⟶ U0.Ty := P00.Pi (U0.disp A3 ≫ B3)

abbrev C4 : S.CObj := C3.snoc h0len fnAB3
abbrev A4 : C4.1 ⟶ U0.Ty := U0.disp fnAB3 ≫ A3
abbrev B4 : C4.1 ⟶ U0.Ty := U0.disp fnAB3 ≫ B3
abbrev TrA4 : C4.1 ⟶ U0.Ty := s0TruncTy A4

set_option backward.isDefEq.respectTransparency false in
/-- Uncurried `hB` in context `C4.B4.B4`. -/
def hB4 : U0.ext (U0.disp B4 ≫ B4) ⟶ U0.Tm :=
  let σ : C4.1 ⟶ C2.1 := U0.disp fnAB3 ≫ U0.disp isPropB2
  have hσB : σ ≫ B2 = B4 := Category.assoc ..
  have hσB1 : U0.substWk σ B2 B4 hσB ≫ B2_1 = U0.disp B4 ≫ B4 := by
    rw [← Category.assoc, substWk_disp, Category.assoc, hσB]
  let wk2 : U0.ext (U0.disp B4 ≫ B4) ⟶ C2b2.1 :=
    U0.substWk (U0.substWk σ B2 B4 hσB) B2_1 (U0.disp B4 ≫ B4) hσB1
  have h1 : (U0.disp fnAB3 ≫ U0.var isPropB2) ≫ U0.tp = P00.Pi (P00.Pi (wk2 ≫ idB2)) := by
    rw [Category.assoc, U0.var_tp, ← Category.assoc, ← P00.Pi_comp, ← P00.Pi_comp]
  P00.unLam (wk2 ≫ idB2) (P00.unLam (P00.Pi (wk2 ≫ idB2)) (U0.disp fnAB3 ≫ U0.var isPropB2) h1)
    (P00.unLam_tp ..)

set_option backward.isDefEq.respectTransparency false in
lemma hB4_tp : hB4 ≫ U0.tp =
    I0.Id (U0.disp (U0.disp B4 ≫ B4) ≫ U0.var B4) (U0.var (U0.disp B4 ≫ B4))
      (by rw [Category.assoc, U0.var_tp]) (U0.var_tp (U0.disp B4 ≫ B4)) := by
  refine (P00.unLam_tp ..).trans ?_
  dsimp only [idB2]
  rw [← I0.Id_comp]
  exact id0_congr
    (by
      rw [← Category.assoc _ (U0.disp B2_1) B2_1, substWk_disp, Category.assoc,
        ← Category.assoc _ (U0.disp B2) B2, substWk_disp, Category.assoc, Category.assoc])
    (by
      rw [← Category.assoc _ (U0.disp B2_1) (U0.var B2), substWk_disp, Category.assoc, substWk_var])
    (by rw [substWk_var]) _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Uncurried `f` in context `C4.A4`. -/
def f4 : U0.ext A4 ⟶ U0.Tm :=
  have hf : U0.var fnAB3 ≫ U0.tp = P00.Pi (U0.disp A4 ≫ B4) := by
    refine (U0.var_tp fnAB3).trans ?_
    change U0.disp fnAB3 ≫ P00.Pi (U0.disp A3 ≫ B3) = _
    rw [← P00.Pi_comp (σA := A4) (eq := rfl)]
    congr 1
    rw [← Category.assoc, substWk_disp, Category.assoc]
  P00.unLam (U0.disp A4 ≫ B4) (U0.var fnAB3) hf

lemma f4_tp : f4 ≫ U0.tp = U0.disp A4 ≫ B4 := P00.unLam_tp ..

def body : U0.ext TrA4 ⟶ U0.Tm := s0TruncRec A4 B4 hB4 hB4_tp f4 f4_tp

lemma body_tp : body ≫ U0.tp = U0.disp TrA4 ≫ B4 := s0TruncRec_tp A4 B4 hB4 hB4_tp f4 f4_tp

abbrev resTy4 : C4.1 ⟶ U0.Ty := P00.Pi (U0.disp TrA4 ≫ B4)
abbrev resTy3 : C3.1 ⟶ U0.Ty := P00.Pi resTy4
abbrev resTy2 : C2.1 ⟶ U0.Ty := P00.Pi resTy3
abbrev resTy1 : C1.1 ⟶ U1.Ty := P10.Pi resTy2
abbrev resTy0 : C0.1 ⟶ U1.Ty := P11.Pi resTy1

end TruncRecCtx

/-- Closed semantic witness for `HoTT0.Trunc.rec₀` in `SetModel.uHomSeq`. -/
def truncRecWitness : TruncRecCtx.C0.1 ⟶ U1.Tm :=
  P11.lam TruncRecCtx.resTy1
    (P10.lam TruncRecCtx.resTy2
      (P00.lam TruncRecCtx.resTy3
        (P00.lam TruncRecCtx.resTy4
          (P00.lam (U0.disp TruncRecCtx.TrA4 ≫ TruncRecCtx.B4) TruncRecCtx.body TruncRecCtx.body_tp)
          (P00.lam_tp ..))
        (P00.lam_tp ..))
      (P00.lam_tp ..))
    (P10.lam_tp ..)

lemma truncRecWitness_tp : truncRecWitness ≫ U1.tp = TruncRecCtx.resTy0 :=
  P11.lam_tp ..

/-- Syntactic normal-form type of `HoTT0.Trunc.rec₀`. -/
def truncRecExpr {χ : Type*} (cTrunc : χ) : SynthLean.Expr χ :=
  .pi 1 1 (.univ 0)
    (.pi 1 0 (.univ 0)
      (.pi 0 0 (.pi 0 0 (.el (.bvar 0)) (.pi 0 0 (.el (.bvar 1)) (.Id (.el (.bvar 2)) (.bvar 1) (.bvar 0))))
        (.pi 0 0 (.pi 0 0 (.el (.bvar 2)) (.el (.bvar 2)))
          (.pi 0 0 (.el (.app 1 (.univ 0) (.ax cTrunc (truncExpr χ)) (.bvar 3)))
            (.el (.bvar 3))))))

lemma truncRecWitness_mem_ofType {χ : Type*} (I : Interpretation χ S)
    {cTrunc : χ} (hTrunc : I.ax cTrunc 1 h1len = some truncWitness) :
    truncRecWitness ≫ U1.tp ∈ I.ofType S.nilCObj 1 (truncRecExpr cTrunc) h1len := by
  rw [truncRecWitness_tp]
  have hA2 : TruncRecCtx.A2 ∈ I.ofType TruncRecCtx.C2 0 (.el (.bvar 1)) h0len :=
    mem_ofType_wk_eq I h1len h0len (wkU0 TruncRecCtx.C1.1)
      (el_mem_ofType I ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))
        (bvar_zero_mem I h1len (wkU0 TruncRecCtx.C0.1))) rfl
  have hB2 : TruncRecCtx.B2 ∈ I.ofType TruncRecCtx.C2 0 (.el (.bvar 0)) h0len :=
    el_mem_ofType I ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))
      (bvar_zero_mem I h1len (wkU0 TruncRecCtx.C1.1))
  have hB2_1 : TruncRecCtx.B2_1 ∈ I.ofType TruncRecCtx.C2b1 0 (.el (.bvar 1)) h0len :=
    mem_ofType_wk_eq I h0len h0len TruncRecCtx.B2 hB2 rfl
  have hB2_2 : U0.disp TruncRecCtx.B2_1 ≫ TruncRecCtx.B2_1 ∈ I.ofType TruncRecCtx.C2b2 0 (.el (.bvar 2)) h0len :=
    mem_ofType_wk_eq I h0len h0len TruncRecCtx.B2_1 hB2_1 rfl
  have hIdB2 : TruncRecCtx.idB2 ∈ I.ofType TruncRecCtx.C2b2 0 (.Id (.el (.bvar 2)) (.bvar 1) (.bvar 0)) h0len :=
    id_mem_ofType0 I _ _ hB2_2
      (bvar_succ_mem I h0len h0len TruncRecCtx.B2_1 (bvar_zero_mem I h0len TruncRecCtx.B2))
      (bvar_zero_mem I h0len TruncRecCtx.B2_1)
  have hisPropB2 : TruncRecCtx.isPropB2 ∈
      I.ofType TruncRecCtx.C2 0 (.pi 0 0 (.el (.bvar 0)) (.pi 0 0 (.el (.bvar 1)) (.Id (.el (.bvar 2)) (.bvar 1) (.bvar 0)))) h0len :=
    pi_mem_ofType I h0len h0len TruncRecCtx.B2 (P00.Pi TruncRecCtx.idB2) hB2
      (pi_mem_ofType I h0len h0len TruncRecCtx.B2_1 TruncRecCtx.idB2 hB2_1 hIdB2)
  have hA3 : TruncRecCtx.A3 ∈ I.ofType TruncRecCtx.C3 0 (.el (.bvar 2)) h0len :=
    mem_ofType_wk_eq I h0len h0len TruncRecCtx.isPropB2 hA2 rfl
  have hB3 : TruncRecCtx.B3 ∈ I.ofType TruncRecCtx.C3 0 (.el (.bvar 1)) h0len :=
    mem_ofType_wk_eq I h0len h0len TruncRecCtx.isPropB2 hB2 rfl
  have hfnAB3 : TruncRecCtx.fnAB3 ∈ I.ofType TruncRecCtx.C3 0 (.pi 0 0 (.el (.bvar 2)) (.el (.bvar 2))) h0len :=
    pi_mem_ofType I h0len h0len TruncRecCtx.A3 (U0.disp TruncRecCtx.A3 ≫ TruncRecCtx.B3) hA3
      (mem_ofType_wk_eq I h0len h0len TruncRecCtx.A3 hB3 rfl)
  have hB4 : TruncRecCtx.B4 ∈ I.ofType TruncRecCtx.C4 0 (.el (.bvar 2)) h0len :=
    mem_ofType_wk_eq I h0len h0len TruncRecCtx.fnAB3 hB3 rfl
  have hvA4 : U0.disp TruncRecCtx.fnAB3 ≫ U0.disp TruncRecCtx.isPropB2 ≫ U1.disp (wkU0 TruncRecCtx.C1.1) ≫
      U1.var (wkU0 TruncRecCtx.C0.1) ∈ I.ofTerm TruncRecCtx.C4 1 (.bvar 3) h1len :=
    bvar_succ_mem I h0len h1len TruncRecCtx.fnAB3
      (bvar_succ_mem I h0len h1len TruncRecCtx.isPropB2
        (bvar_succ_mem I h1len h1len (wkU0 TruncRecCtx.C1.1)
          (bvar_zero_mem I h1len (wkU0 TruncRecCtx.C0.1))))
  have hA4_tp : (U0.disp TruncRecCtx.fnAB3 ≫ U0.disp TruncRecCtx.isPropB2 ≫ U1.disp (wkU0 TruncRecCtx.C1.1) ≫
      U1.var (wkU0 TruncRecCtx.C0.1)) ≫ U1.tp = wkU0 TruncRecCtx.C4.1 := by
    refine (Category.assoc ..).trans (congrArg (U0.disp TruncRecCtx.fnAB3 ≫ ·) ?_ |>.trans ((S.homSucc 0 h0lt).comp_wkU _))
    refine (Category.assoc ..).trans (congrArg (U0.disp TruncRecCtx.isPropB2 ≫ ·) ?_ |>.trans ((S.homSucc 0 h0lt).comp_wkU _))
    refine (Category.assoc ..).trans (congrArg (U1.disp (wkU0 TruncRecCtx.C1.1) ≫ ·) ?_ |>.trans ((S.homSucc 0 h0lt).comp_wkU _))
    exact (U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _)
  have hA4_el : S.el h0lt
      (U0.disp TruncRecCtx.fnAB3 ≫ U0.disp TruncRecCtx.isPropB2 ≫ U1.disp (wkU0 TruncRecCtx.C1.1) ≫
        U1.var (wkU0 TruncRecCtx.C0.1)) hA4_tp = TruncRecCtx.A4 := by
    have h1 := S.comp_el h0lt (U1.disp (wkU0 TruncRecCtx.C1.1)) (U1.var (wkU0 TruncRecCtx.C0.1))
      ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))
    have h2 := S.comp_el h0lt (U0.disp TruncRecCtx.isPropB2)
      (U1.disp (wkU0 TruncRecCtx.C1.1) ≫ U1.var (wkU0 TruncRecCtx.C0.1))
      ((Category.assoc ..).trans ((congrArg (U1.disp (wkU0 TruncRecCtx.C1.1) ≫ ·)
        ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))).trans ((S.homSucc 0 h0lt).comp_wkU _)))
    have h3 := S.comp_el h0lt (U0.disp TruncRecCtx.fnAB3)
      (U0.disp TruncRecCtx.isPropB2 ≫ U1.disp (wkU0 TruncRecCtx.C1.1) ≫ U1.var (wkU0 TruncRecCtx.C0.1))
      ((Category.assoc ..).trans ((congrArg (U0.disp TruncRecCtx.isPropB2 ≫ ·)
        ((Category.assoc ..).trans ((congrArg (U1.disp (wkU0 TruncRecCtx.C1.1) ≫ ·)
          ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))).trans ((S.homSucc 0 h0lt).comp_wkU _)))).trans
          ((S.homSucc 0 h0lt).comp_wkU _)))
    exact h3.symm.trans (congrArg (U0.disp TruncRecCtx.fnAB3 ≫ ·)
      (h2.symm.trans (congrArg (U0.disp TruncRecCtx.isPropB2 ≫ ·) h1.symm)))
  have hTrA4 : TruncRecCtx.TrA4 ∈
      I.ofType TruncRecCtx.C4 0 (.el (.app 1 (.univ 0) (.ax cTrunc (truncExpr χ)) (.bvar 3))) h0len := by
    rw [TruncRecCtx.TrA4, ← hA4_el]
    exact truncTy_mem_ofType I hTrunc hA4_tp hvA4
  have hres4 : TruncRecCtx.resTy4 ∈
      I.ofType TruncRecCtx.C4 0 (.pi 0 0 (.el (.app 1 (.univ 0) (.ax cTrunc (truncExpr χ)) (.bvar 3))) (.el (.bvar 3))) h0len :=
    pi_mem_ofType I h0len h0len TruncRecCtx.TrA4 (U0.disp TruncRecCtx.TrA4 ≫ TruncRecCtx.B4) hTrA4
      (mem_ofType_wk_eq I h0len h0len TruncRecCtx.TrA4 hB4 rfl)
  exact pi_mem_ofType I h1len h1len (wkU0 TruncRecCtx.C0.1) TruncRecCtx.resTy1 (wkU0_mem_ofType I)
    (pi_mem_ofType I h1len h0len (wkU0 TruncRecCtx.C1.1) TruncRecCtx.resTy2 (wkU0_mem_ofType I)
      (pi_mem_ofType I h0len h0len TruncRecCtx.isPropB2 TruncRecCtx.resTy3 hisPropB2
        (pi_mem_ofType I h0len h0len TruncRecCtx.fnAB3 TruncRecCtx.resTy4 hfnAB3 hres4)))

end

end GroupoidModel.SetModel.TruncBridge
