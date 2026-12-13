module

public import HoTTLean.Groupoids.SetModelTruncBridge

/-!
# Semantic Witnesses & Bridges for `SetQuot`, `SetQuot.mk`, `SetQuot.sound`, `SetQuot.isSet`

Constructs closed semantic witnesses in `GroupoidModel.SetModel.uHomSeq` for the first 4
set-quotient axioms (`SetQuot`, `SetQuot.mk`, `SetQuot.sound`, `SetQuot.isSet`) and proves
`Interpretation.ofType` / `Interpretation.ofTerm` membership lemmas connecting each witness
to its syntactic normal-form type.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory ChosenTerminal
open Model.UnstructuredUniverse Interpretation
open GroupoidModel GroupoidModel.SetModel GroupoidModel.SetModel.TruncQuot
open GroupoidModel.SetModel.CircleBridge GroupoidModel.SetModel.TruncBridge

namespace GroupoidModel.SetModel.QuotBridge

@[expose] public section

/-! ## `S[0]`-typed aliases for `SetQuot` operations -/

def s0QuotTy {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty) (R : U0.ext (U0.disp A ≫ A) ⟶ U0.Ty) : Γ ⟶ U0.Ty :=
  quotTy A R

def s0QuotMk {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty) (R : U0.ext (U0.disp A ≫ A) ⟶ U0.Ty) :
    U0.ext A ⟶ U0.Tm :=
  quotMk A R

def s0QuotSound {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty) (R : U0.ext (U0.disp A ≫ A) ⟶ U0.Ty) :
    U0.ext R ⟶ U0.Tm :=
  quotSound A R

def s0DiscreteIsSet {Γ : Ctx.{4}} (Q : Γ ⟶ U0.Ty) :
    let Q1 := U0.disp Q ≫ Q
    let d1 := U0.disp Q1
    let idQ := I0.Id (d1 ≫ U0.var Q) (U0.var Q1)
      (by rw [Category.assoc, U0.var_tp]) (U0.var_tp Q1)
    let idQ1 := U0.disp idQ ≫ idQ
    U0.ext idQ1 ⟶ U0.Tm :=
  discreteIsSet Q

lemma s0QuotMk_tp {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty) (R : U0.ext (U0.disp A ≫ A) ⟶ U0.Ty) :
    s0QuotMk A R ≫ U0.tp = U0.disp A ≫ s0QuotTy A R :=
  quotMk_tp A R

lemma s0Comp_quotTy {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (A : Γ ⟶ U0.Ty)
    (R : U0.ext (U0.disp A ≫ A) ⟶ U0.Ty)
    (A' : Δ ⟶ U0.Ty) (hA : σ ≫ A = A')
    (R' : U0.ext (U0.disp A' ≫ A') ⟶ U0.Ty)
    (hR : U0.substWk (U0.substWk σ A A' hA) (U0.disp A ≫ A)
      (U0.disp A' ≫ A') (by rw [← Category.assoc, substWk_disp, Category.assoc, hA]) ≫ R = R') :
    σ ≫ s0QuotTy A R = s0QuotTy A' R' :=
  comp_quotTy σ A R A' hA R' hR

lemma s0Comp_quotMk {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (A : Γ ⟶ U0.Ty)
    (R : U0.ext (U0.disp A ≫ A) ⟶ U0.Ty)
    (A' : Δ ⟶ U0.Ty) (hA : σ ≫ A = A')
    (R' : U0.ext (U0.disp A' ≫ A') ⟶ U0.Ty)
    (hR : U0.substWk (U0.substWk σ A A' hA) (U0.disp A ≫ A)
      (U0.disp A' ≫ A') (by rw [← Category.assoc, substWk_disp, Category.assoc, hA]) ≫ R = R') :
    U0.substWk σ A A' hA ≫ s0QuotMk A R = s0QuotMk A' R' :=
  comp_quotMk σ A R A' hA R' hR

lemma s0QuotSound_tp {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty) (R : U0.ext (U0.disp A ≫ A) ⟶ U0.Ty) :
    s0QuotSound A R ≫ U0.tp =
      I0.Id
        (U0.disp R ≫ U0.disp (U0.disp A ≫ A) ≫ s0QuotMk A R)
        (U0.disp R ≫ U0.substWk (U0.disp A) A (U0.disp A ≫ A) rfl ≫ s0QuotMk A R)
        (quot_mkA_tp A R (s0QuotTy A R) (s0QuotMk A R) (s0QuotMk_tp A R))
        (quot_mkB_tp A R (s0QuotTy A R) (s0QuotMk A R) (s0QuotMk_tp A R)) :=
  quotSound_tp A R

/-! ## Relation Uncurrying Helper `relTyOfTm` -/

/-- The level-1 type `A → A → Type` over a context `Γ` with `A : Γ ⟶ U0.Ty`. -/
abbrev relPiTy {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty) : Γ ⟶ U1.Ty :=
  P01.Pi (P01.Pi (wkU0 (U0.ext (U0.disp A ≫ A))))

lemma comp_relPiTy {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (A : Γ ⟶ U0.Ty) (A' : Δ ⟶ U0.Ty) (hA : σ ≫ A = A') :
    σ ≫ relPiTy A = relPiTy A' := by
  subst hA
  dsimp only [relPiTy]
  rw [← P01.Pi_comp (σA := σ ≫ A) (eq := rfl)]
  congr 1
  rw [← P01.Pi_comp (σA := U0.disp (σ ≫ A) ≫ σ ≫ A)
    (eq := by rw [← Category.assoc, substWk_disp, Category.assoc]), (S.homSucc 0 h0lt).comp_wkU]

/-- Uncurry a level-1 term `r : Γ ⟶ U1.Tm` of type `A → A → Type` into a `U0.Ty` over `Γ.A.A`. -/
def relTyOfTm {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty) (r : Γ ⟶ U1.Tm) (hr : r ≫ U1.tp = relPiTy A) :
    U0.ext (U0.disp A ≫ A) ⟶ U0.Ty :=
  let r1 := P01.unLam (P01.Pi (wkU0 (U0.ext (U0.disp A ≫ A)))) r hr
  let r2 := P01.unLam (wkU0 (U0.ext (U0.disp A ≫ A))) r1 (P01.unLam_tp ..)
  S.el h0lt r2 (P01.unLam_tp ..)

lemma comp_relTyOfTm {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (A : Γ ⟶ U0.Ty) (A' : Δ ⟶ U0.Ty) (hA : σ ≫ A = A')
    (r : Γ ⟶ U1.Tm) (hr : r ≫ U1.tp = relPiTy A) :
    U0.substWk (U0.substWk σ A A' hA) (U0.disp A ≫ A) (U0.disp A' ≫ A')
        (by rw [← Category.assoc, substWk_disp, Category.assoc, hA]) ≫ relTyOfTm A r hr =
      relTyOfTm A' (σ ≫ r) ((Category.assoc ..).trans ((congrArg (σ ≫ ·) hr).trans (comp_relPiTy σ A A' hA))) := by
  subst hA
  unfold relTyOfTm
  rw [S.comp_el]
  have h1 : U0.substWk σ A (σ ≫ A) rfl ≫ P01.unLam (P01.Pi (wkU0 (U0.ext (U0.disp A ≫ A)))) r hr =
      P01.unLam (P01.Pi (wkU0 (U0.ext (U0.disp (σ ≫ A) ≫ σ ≫ A)))) (σ ≫ r)
        ((Category.assoc ..).trans ((congrArg (σ ≫ ·) hr).trans (comp_relPiTy σ A (σ ≫ A) rfl))) := by
    have hu := P01.unLam_comp (B := P01.Pi (wkU0 (U0.ext (U0.disp A ≫ A)))) (σ := σ) (f := r) (f_tp := hr)
      (σA := σ ≫ A) (eq := rfl)
    refine hu.symm.trans ?_
    have haux : ∀ (B₁ B₂ : U0.ext (σ ≫ A) ⟶ U1.Ty) (hB : B₁ = B₂)
        (f : Δ ⟶ U1.Tm) (hf₁ : f ≫ U1.tp = P01.Pi B₁) (hf₂ : f ≫ U1.tp = P01.Pi B₂),
        P01.unLam B₁ f hf₁ = P01.unLam B₂ f hf₂ := by
      rintro _ _ rfl _ _ _; rfl
    exact haux _ _ (by
      rw [← P01.Pi_comp (σA := U0.disp (σ ≫ A) ≫ σ ≫ A)
        (eq := by rw [← Category.assoc, substWk_disp, Category.assoc]), (S.homSucc 0 h0lt).comp_wkU]) _ _ _
  have h2 : U0.substWk (U0.substWk σ A (σ ≫ A) rfl) (U0.disp A ≫ A) (U0.disp (σ ≫ A) ≫ σ ≫ A)
        (by rw [← Category.assoc, substWk_disp, Category.assoc]) ≫
        P01.unLam (wkU0 (U0.ext (U0.disp A ≫ A)))
          (P01.unLam (P01.Pi (wkU0 (U0.ext (U0.disp A ≫ A)))) r hr) (P01.unLam_tp ..) =
      P01.unLam (wkU0 (U0.ext (U0.disp (σ ≫ A) ≫ σ ≫ A)))
        (P01.unLam (P01.Pi (wkU0 (U0.ext (U0.disp (σ ≫ A) ≫ σ ≫ A)))) (σ ≫ r)
          ((Category.assoc ..).trans ((congrArg (σ ≫ ·) hr).trans (comp_relPiTy σ A (σ ≫ A) rfl))))
        (P01.unLam_tp ..) := by
    have hu := P01.unLam_comp (B := wkU0 (U0.ext (U0.disp A ≫ A)))
      (σ := U0.substWk σ A (σ ≫ A) rfl)
      (f := P01.unLam (P01.Pi (wkU0 (U0.ext (U0.disp A ≫ A)))) r hr) (f_tp := P01.unLam_tp ..)
      (σA := U0.disp (σ ≫ A) ≫ σ ≫ A)
      (eq := by rw [← Category.assoc, substWk_disp, Category.assoc])
    refine hu.symm.trans ?_
    have haux : ∀ (B₁ B₂ : U0.ext (U0.disp (σ ≫ A) ≫ σ ≫ A) ⟶ U1.Ty) (hB : B₁ = B₂)
        (f₁ f₂ : U0.ext (σ ≫ A) ⟶ U1.Tm) (hf : f₁ = f₂)
        (hf₁ : f₁ ≫ U1.tp = P01.Pi B₁) (hf₂ : f₂ ≫ U1.tp = P01.Pi B₂),
        P01.unLam B₁ f₁ hf₁ = P01.unLam B₂ f₂ hf₂ := by
      rintro _ _ rfl _ _ rfl _ _; rfl
    exact haux _ _ ((S.homSucc 0 h0lt).comp_wkU _) _ _ h1 _ _
  have haux : ∀ (t₁ t₂ : U0.ext (U0.disp (σ ≫ A) ≫ σ ≫ A) ⟶ U1.Tm) (ht : t₁ = t₂)
      (ht₁ : t₁ ≫ U1.tp = wkU0 _) (ht₂ : t₂ ≫ U1.tp = wkU0 _),
      S.el h0lt t₁ ht₁ = S.el h0lt t₂ ht₂ := by
    rintro _ _ rfl _ _; rfl
  exact haux _ _ h2 _ _

/-- Base context `C0 → A : Type (C1) → R : A → A → Type (C2)` shared across all `SetQuot` axioms. -/
abbrev Q0 : S.CObj := S.nilCObj
abbrev Q1 : S.CObj := Q0.snoc h1len (wkU0 Q0.1)
abbrev QA1 : Q1.1 ⟶ U0.Ty :=
  S.el h0lt (U1.var (wkU0 Q0.1)) ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))
abbrev QRel1 : Q1.1 ⟶ U1.Ty := relPiTy QA1
abbrev Q2 : S.CObj := Q1.snoc h1len QRel1
abbrev QA2 : Q2.1 ⟶ U0.Ty := U1.disp QRel1 ≫ QA1
abbrev QR2 : U0.ext (U0.disp QA2 ≫ QA2) ⟶ U0.Ty :=
  relTyOfTm QA2 (U1.var QRel1) ((U1.var_tp QRel1).trans (comp_relPiTy (U1.disp QRel1) QA1 QA2 rfl))
abbrev QTy2 : Q2.1 ⟶ U0.Ty := s0QuotTy QA2 QR2

/-! ## 1. `SetQuot : (A : Type) → (R : A → A → Type) → Type` (level 1) -/

def quotBody : Q2.1 ⟶ U1.Tm := S.code h0lt QTy2

lemma quotBody_tp : quotBody ≫ U1.tp = wkU0 Q2.1 := S.code_tp h0lt QTy2

/-- Closed semantic witness for `HoTT0.SetQuot` in `SetModel.uHomSeq`. -/
def quotWitness : Q0.1 ⟶ U1.Tm :=
  P11.lam (P11.Pi (wkU0 Q2.1))
    (P11.lam (wkU0 Q2.1) quotBody quotBody_tp)
    (P11.lam_tp ..)

lemma quotWitness_tp : quotWitness ≫ U1.tp = P11.Pi (P11.Pi (wkU0 Q2.1)) :=
  P11.lam_tp ..

/-- Syntactic normal-form type of `HoTT0.SetQuot`. -/
def quotExpr (χ : Type*) : SynthLean.Expr χ :=
  .pi 1 1 (.univ 0)
    (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0)))
      (.univ 0))

lemma relPiTy_mem_ofType {χ : Type*} (I : Interpretation χ S) {Γ : S.CObj}
    (A : Γ.1 ⟶ U0.Ty) {eA eA1 : SynthLean.Expr χ}
    (hA : A ∈ I.ofType Γ 0 eA h0len) (heA1 : eA.subst SynthLean.Expr.wk = eA1) :
    relPiTy A ∈ I.ofType Γ 1 (.pi 0 1 eA (.pi 0 1 eA1 (.univ 0))) h1len := by
  have hA1 : U0.disp A ≫ A ∈ I.ofType (Γ.snoc h0len A) 0 eA1 h0len :=
    mem_ofType_wk_eq I h0len h0len A hA heA1
  have hInner : P01.Pi (wkU0 (U0.ext (U0.disp A ≫ A))) ∈
      I.ofType (Γ.snoc h0len A) 1 (.pi 0 1 eA1 (.univ 0)) h1len :=
    I.mem_ofType_pi.2 ⟨rfl, U0.disp A ≫ A, hA1, wkU0 (U0.ext (U0.disp A ≫ A)), wkU0_mem_ofType I, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, A, hA, P01.Pi (wkU0 (U0.ext (U0.disp A ≫ A))), hInner, rfl⟩

lemma quotWitness_mem_ofType {χ : Type*} (I : Interpretation χ S) :
    quotWitness ≫ U1.tp ∈ I.ofType S.nilCObj 1 (quotExpr χ) h1len := by
  rw [quotWitness_tp]
  have hA1 : QA1 ∈ I.ofType Q1 0 (.el (.bvar 0)) h0len :=
    el_mem_ofType I ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))
      (bvar_zero_mem I h1len (wkU0 Q0.1))
  have hRel1 : QRel1 ∈ I.ofType Q1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) h1len :=
    relPiTy_mem_ofType I QA1 hA1 rfl
  exact pi_mem_ofType I h1len h1len (wkU0 Q0.1) (P11.Pi (wkU0 Q2.1)) (wkU0_mem_ofType I)
    (pi_mem_ofType I h1len h1len QRel1 (wkU0 Q2.1) hRel1 (wkU0_mem_ofType I))

/-- Evaluating `.el (.app 1 (.univ 0) (.app 1 _ (.ax cQuot _) eA) eR)` produces `s0QuotTy A R`. -/
lemma quotTy_mem_ofType {χ : Type*} (I : Interpretation χ S) {Γ : S.CObj}
    {cQuot : χ} (hQuot : I.ax cQuot 1 h1len = some quotWitness)
    {eA eR : SynthLean.Expr χ}
    {a : Γ.1 ⟶ U1.Tm} (ha : a ≫ U1.tp = wkU0 Γ.1) (hma : a ∈ I.ofTerm Γ 1 eA h1len)
    {r : Γ.1 ⟶ U1.Tm} (hr : r ≫ U1.tp = relPiTy (S.el h0lt a ha)) (hmr : r ∈ I.ofTerm Γ 1 eR h1len) :
    s0QuotTy (S.el h0lt a ha) (relTyOfTm (S.el h0lt a ha) r hr) ∈
      I.ofType Γ 0
        (.el (.app 1 (.univ 0)
          (.app 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.univ 0))
            (.ax cQuot (quotExpr χ)) eA) eR)) h0len := by
  let Γ1 : S.CObj := Γ.snoc h1len (wkU0 Γ.1)
  let A : Γ.1 ⟶ U0.Ty := S.el h0lt a ha
  let σ : Γ.1 ⟶ Q0.1 := isTerminal.from Γ.1
  let wkσ1 : Γ1.1 ⟶ Q1.1 :=
    U1.substWk σ (wkU0 Q0.1) (wkU0 Γ.1) ((S.homSucc 0 h0lt).comp_wkU σ)
  let A_wk1 : Γ1.1 ⟶ U0.Ty :=
    S.el h0lt (U1.var (wkU0 Γ.1)) ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))
  have hwk1_A : wkσ1 ≫ QA1 = A_wk1 :=
    (S.comp_el h0lt wkσ1 (U1.var (wkU0 Q0.1)) _).trans <| by
      have hvar : wkσ1 ≫ U1.var (wkU0 Q0.1) = U1.var (wkU0 Γ.1) := substWk_var ..
      have haux : ∀ (t : Γ1.1 ⟶ U1.Tm) (ht : t ≫ U1.tp = wkU0 Γ1.1) (heq : t = U1.var (wkU0 Γ.1)),
          S.el h0lt t ht = A_wk1 := by rintro _ _ rfl; rfl
      exact haux _ _ hvar
  have hwk1_rel : wkσ1 ≫ QRel1 = relPiTy A_wk1 := comp_relPiTy wkσ1 QA1 A_wk1 hwk1_A
  let Γ2 : S.CObj := Γ1.snoc h1len (relPiTy A_wk1)
  let wkσ2 : Γ2.1 ⟶ Q2.1 := U1.substWk wkσ1 QRel1 (relPiTy A_wk1) hwk1_rel
  have hB1_eq : wkσ1 ≫ P11.Pi (wkU0 Q2.1) = P11.Pi (wkU0 Γ2.1) :=
    (P11.Pi_comp wkσ1 (A := QRel1) (σA := relPiTy A_wk1) (B := wkU0 Q2.1) (eq := hwk1_rel)).symm.trans <|
      congrArg P11.Pi ((S.homSucc 0 h0lt).comp_wkU wkσ2)
  have hwf1 : (σ ≫ quotWitness) ≫ U1.tp = P11.Pi (P11.Pi (wkU0 Γ2.1)) :=
    (Category.assoc σ quotWitness U1.tp).trans <|
      (congrArg (σ ≫ ·) quotWitness_tp).trans <|
        (P11.Pi_comp σ (A := wkU0 Q0.1) (σA := wkU0 Γ.1) (B := P11.Pi (wkU0 Q2.1))
          (eq := (S.homSucc 0 h0lt).comp_wkU σ)).symm.trans <|
          congrArg P11.Pi hB1_eq
  -- Membership of outer codomain `P11.Pi (wkU0 Γ2.1)` in `Γ1`
  have hA_wk1_mem : A_wk1 ∈ I.ofType Γ1 0 (.el (.bvar 0)) h0len :=
    el_mem_ofType I ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))
      (bvar_zero_mem I h1len (wkU0 Γ.1))
  have hRel_wk1_mem : relPiTy A_wk1 ∈
      I.ofType Γ1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) h1len :=
    relPiTy_mem_ofType I A_wk1 hA_wk1_mem rfl
  have hB1_mem : P11.Pi (wkU0 Γ2.1) ∈
      I.ofType Γ1 1
        (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.univ 0)) h1len :=
    I.mem_ofType_pi.2 ⟨rfl, relPiTy A_wk1, hRel_wk1_mem, wkU0 Γ2.1, wkU0_mem_ofType I, rfl⟩
  -- First application `quotWitness a`
  let app1 := P11.app (P11.Pi (wkU0 Γ2.1)) (σ ≫ quotWitness) hwf1 a ha
  have happ1_mem : app1 ∈
      I.ofTerm Γ 1
        (.app 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.univ 0))
          (.ax cQuot (quotExpr χ)) eA) h1len :=
    app_mem_ofTerm I h1len h1len hwf1 ha hB1_mem (ax_mem_ofTerm I h1len (eT := quotExpr χ) hQuot) hma
  have hsecA : U1.sec (wkU0 Γ.1) a ha ≫ A_wk1 = A :=
    (S.comp_el h0lt (U1.sec (wkU0 Γ.1) a ha) (U1.var (wkU0 Γ.1)) _).trans <| by
      have hvar : U1.sec (wkU0 Γ.1) a ha ≫ U1.var (wkU0 Γ.1) = a := sec_var ..
      have haux : ∀ (t : Γ.1 ⟶ U1.Tm) (ht : t ≫ U1.tp = wkU0 Γ.1) (heq : t = a),
          S.el h0lt t ht = A := by rintro _ _ rfl; rfl
      exact haux _ _ hvar
  have hsecRel : U1.sec (wkU0 Γ.1) a ha ≫ relPiTy A_wk1 = relPiTy A :=
    comp_relPiTy (U1.sec (wkU0 Γ.1) a ha) A_wk1 A hsecA
  let Γr : S.CObj := Γ.snoc h1len (relPiTy A)
  let wkSec : Γr.1 ⟶ Γ2.1 :=
    U1.substWk (U1.sec (wkU0 Γ.1) a ha) (relPiTy A_wk1) (relPiTy A) hsecRel
  have happ1_tp : app1 ≫ U1.tp = P11.Pi (wkU0 Γr.1) :=
    (P11.app_tp ..).trans <|
      (P11.Pi_comp (U1.sec (wkU0 Γ.1) a ha) (A := relPiTy A_wk1) (σA := relPiTy A) (B := wkU0 Γ2.1)
        (eq := hsecRel)).symm.trans <|
        congrArg P11.Pi ((S.homSucc 0 h0lt).comp_wkU wkSec)
  -- Second application `(quotWitness a) r`
  let app2 := P11.app (wkU0 Γr.1) app1 happ1_tp r hr
  have happ2_mem : app2 ∈
      I.ofTerm Γ 1
        (.app 1 (.univ 0)
          (.app 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.univ 0))
            (.ax cQuot (quotExpr χ)) eA) eR) h1len :=
    app_mem_ofTerm I h1len h1len happ1_tp hr (wkU0_mem_ofType I) happ1_mem hmr
  -- Beta-reduce `app2` to `S.code h0lt (s0QuotTy A (relTyOfTm A r hr))`
  have hbody2_tp : (wkσ2 ≫ quotBody) ≫ U1.tp = wkU0 Γ2.1 :=
    (Category.assoc wkσ2 quotBody U1.tp).trans
      ((congrArg (wkσ2 ≫ ·) quotBody_tp).trans ((S.homSucc 0 h0lt).comp_wkU wkσ2))
  have hbodyr_tp : (wkSec ≫ wkσ2 ≫ quotBody) ≫ U1.tp = wkU0 Γr.1 :=
    (Category.assoc wkSec (wkσ2 ≫ quotBody) U1.tp).trans
      ((congrArg (wkSec ≫ ·) hbody2_tp).trans ((S.homSucc 0 h0lt).comp_wkU wkSec))
  have happ1_eq : app1 = P11.lam (wkU0 Γr.1) (wkSec ≫ wkσ2 ≫ quotBody) hbodyr_tp := by
    have h1 : σ ≫ quotWitness =
        P11.lam (P11.Pi (wkU0 Γ2.1))
          (P11.lam (wkU0 Γ2.1) (wkσ2 ≫ quotBody) hbody2_tp)
          (P11.lam_tp ..) := by
      unfold quotWitness
      have hl1 := P11.lam_comp σ (P11.Pi (wkU0 Q2.1)) (P11.lam (wkU0 Q2.1) quotBody quotBody_tp)
        (P11.lam_tp ..) (σA := wkU0 Γ.1) (eq := (S.homSucc 0 h0lt).comp_wkU σ)
      refine hl1.symm.trans ?_
      have hl2 := P11.lam_comp wkσ1 (wkU0 Q2.1) quotBody quotBody_tp
        (σA := relPiTy A_wk1) (eq := hwk1_rel)
      have haux : ∀ (B₁ B₂ : Γ1.1 ⟶ U1.Ty) (hB : B₁ = B₂)
          (t₁ t₂ : Γ1.1 ⟶ U1.Tm) (ht : t₁ = t₂)
          (ht₁ : t₁ ≫ U1.tp = B₁) (ht₂ : t₂ ≫ U1.tp = B₂),
          P11.lam B₁ t₁ ht₁ = P11.lam B₂ t₂ ht₂ := by
        rintro _ _ rfl _ _ rfl _ _; rfl
      refine haux _ _ hB1_eq _ _ (hl2.symm.trans ?_) _ _
      have haux2 : ∀ (C₁ C₂ : Γ2.1 ⟶ U1.Ty) (hC : C₁ = C₂)
          (u : Γ2.1 ⟶ U1.Tm) (hu₁ : u ≫ U1.tp = C₁) (hu₂ : u ≫ U1.tp = C₂),
          P11.lam C₁ u hu₁ = P11.lam C₂ u hu₂ := by
        rintro _ _ rfl _ _ _; rfl
      exact haux2 _ _ ((S.homSucc 0 h0lt).comp_wkU wkσ2) _ _ _
    have hβ1 : app1 = U1.sec (wkU0 Γ.1) a ha ≫
        P11.lam (wkU0 Γ2.1) (wkσ2 ≫ quotBody) hbody2_tp := by
      dsimp only [app1, PolymorphicPi.app]
      have hun := P11.unLam_lam (P11.Pi (wkU0 Γ2.1))
        (P11.lam (wkU0 Γ2.1) (wkσ2 ≫ quotBody) hbody2_tp) (P11.lam_tp ..)
      have haux : ∀ (f : Γ.1 ⟶ U1.Tm) (hf : f ≫ U1.tp = P11.Pi (P11.Pi (wkU0 Γ2.1)))
          (heq : f = P11.lam (P11.Pi (wkU0 Γ2.1))
            (P11.lam (wkU0 Γ2.1) (wkσ2 ≫ quotBody) hbody2_tp) (P11.lam_tp ..)),
          P11.unLam _ f hf = P11.lam (wkU0 Γ2.1) (wkσ2 ≫ quotBody) hbody2_tp := by
        rintro _ hf rfl; exact hun
      exact congrArg (U1.sec (wkU0 Γ.1) a ha ≫ ·) (haux _ hwf1 h1)
    refine hβ1.trans ?_
    have hl3 := P11.lam_comp (U1.sec (wkU0 Γ.1) a ha) (wkU0 Γ2.1) (wkσ2 ≫ quotBody) hbody2_tp
      (σA := relPiTy A) (eq := hsecRel)
    refine hl3.symm.trans ?_
    have haux : ∀ (C₁ C₂ : Γr.1 ⟶ U1.Ty) (hC : C₁ = C₂)
        (u : Γr.1 ⟶ U1.Tm) (hu₁ : u ≫ U1.tp = C₁) (hu₂ : u ≫ U1.tp = C₂),
        P11.lam C₁ u hu₁ = P11.lam C₂ u hu₂ := by
      rintro _ _ rfl _ _ _; rfl
    exact haux _ _ ((S.homSucc 0 h0lt).comp_wkU wkSec) _ _ _
  have hcode : app2 = S.code h0lt (s0QuotTy A (relTyOfTm A r hr)) := by
    have hβ2 : app2 = U1.sec (relPiTy A) r hr ≫ wkSec ≫ wkσ2 ≫ quotBody := by
      dsimp only [app2, PolymorphicPi.app]
      have hun := P11.unLam_lam (wkU0 Γr.1) (wkSec ≫ wkσ2 ≫ quotBody) hbodyr_tp
      have haux : ∀ (f : Γ.1 ⟶ U1.Tm) (hf : f ≫ U1.tp = P11.Pi (wkU0 Γr.1))
          (heq : f = P11.lam (wkU0 Γr.1) (wkSec ≫ wkσ2 ≫ quotBody) hbodyr_tp),
          P11.unLam _ f hf = wkSec ≫ wkσ2 ≫ quotBody := by
        rintro _ hf rfl; exact hun
      exact congrArg (U1.sec (relPiTy A) r hr ≫ ·) (haux _ happ1_tp happ1_eq)
    refine hβ2.trans ?_
    let τ : Γ.1 ⟶ Q2.1 := U1.sec (relPiTy A) r hr ≫ wkSec ≫ wkσ2
    have hτA : τ ≫ QA2 = A := by
      have h1 : wkσ2 ≫ U1.disp QRel1 = U1.disp (relPiTy A_wk1) ≫ wkσ1 := substWk_disp ..
      have h2 : wkSec ≫ U1.disp (relPiTy A_wk1) = U1.disp (relPiTy A) ≫ U1.sec (wkU0 Γ.1) a ha := substWk_disp ..
      have h3 : U1.sec (relPiTy A) r hr ≫ U1.disp (relPiTy A) = 𝟙 Γ.1 := sec_disp ..
      have step1 : wkσ2 ≫ QA2 = U1.disp (relPiTy A_wk1) ≫ A_wk1 :=
        (Category.assoc wkσ2 (U1.disp QRel1) QA1).symm.trans <|
          (congrArg (· ≫ QA1) h1).trans <|
            (Category.assoc (U1.disp (relPiTy A_wk1)) wkσ1 QA1).trans <|
              congrArg (U1.disp (relPiTy A_wk1) ≫ ·) hwk1_A
      have step2 : wkSec ≫ wkσ2 ≫ QA2 = U1.disp (relPiTy A) ≫ A :=
        (congrArg (wkSec ≫ ·) step1).trans <|
          (Category.assoc wkSec (U1.disp (relPiTy A_wk1)) A_wk1).symm.trans <|
            (congrArg (· ≫ A_wk1) h2).trans <|
              (Category.assoc (U1.disp (relPiTy A)) (U1.sec (wkU0 Γ.1) a ha) A_wk1).trans <|
                congrArg (U1.disp (relPiTy A) ≫ ·) hsecA
      exact (Category.assoc (U1.sec (relPiTy A) r hr) (wkSec ≫ wkσ2) QA2).trans <|
        (congrArg (U1.sec (relPiTy A) r hr ≫ ·) ((Category.assoc wkSec wkσ2 QA2).trans step2)).trans <|
          (Category.assoc (U1.sec (relPiTy A) r hr) (U1.disp (relPiTy A)) A).symm.trans <|
            (congrArg (· ≫ A) h3).trans (Category.id_comp A)
    have hτr : τ ≫ U1.var QRel1 = r := by
      have h1 : wkσ2 ≫ U1.var QRel1 = U1.var (relPiTy A_wk1) := substWk_var ..
      have h2 : wkSec ≫ U1.var (relPiTy A_wk1) = U1.var (relPiTy A) := substWk_var ..
      have h3 : U1.sec (relPiTy A) r hr ≫ U1.var (relPiTy A) = r := sec_var ..
      exact (Category.assoc (U1.sec (relPiTy A) r hr) (wkSec ≫ wkσ2) (U1.var QRel1)).trans <|
        (congrArg (U1.sec (relPiTy A) r hr ≫ ·)
          ((Category.assoc wkSec wkσ2 (U1.var QRel1)).trans ((congrArg (wkSec ≫ ·) h1).trans h2))).trans h3
    have hτR : U0.substWk (U0.substWk τ QA2 A hτA) (U0.disp QA2 ≫ QA2) (U0.disp A ≫ A)
        (by rw [← Category.assoc, substWk_disp, Category.assoc, hτA]) ≫ QR2 = relTyOfTm A r hr := by
      refine (comp_relTyOfTm τ QA2 A hτA (U1.var QRel1) _).trans ?_
      have haux : ∀ (t₁ t₂ : Γ.1 ⟶ U1.Tm) (ht : t₁ = t₂)
          (ht₁ : t₁ ≫ U1.tp = relPiTy A) (ht₂ : t₂ ≫ U1.tp = relPiTy A),
          relTyOfTm A t₁ ht₁ = relTyOfTm A t₂ ht₂ := by
        rintro _ _ rfl _ _; rfl
      exact haux _ _ hτr _ _
    have hτcode : U1.sec (relPiTy A) r hr ≫ wkSec ≫ wkσ2 ≫ quotBody = τ ≫ S.code h0lt QTy2 :=
      (congrArg (U1.sec (relPiTy A) r hr ≫ ·) (Category.assoc wkSec wkσ2 (S.code h0lt QTy2)).symm).trans
        (Category.assoc (U1.sec (relPiTy A) r hr) (wkSec ≫ wkσ2) (S.code h0lt QTy2)).symm
    exact hτcode.trans <|
      (S.comp_code h0lt τ QTy2).trans <|
        congrArg (S.code h0lt) (s0Comp_quotTy τ QA2 QR2 A hτA (relTyOfTm A r hr) hτR)
  have hel : S.el h0lt app2 ((P11.app_tp ..).trans ((S.homSucc 0 h0lt).comp_wkU _)) =
      s0QuotTy A (relTyOfTm A r hr) := by
    have haux : ∀ (t : Γ.1 ⟶ U1.Tm) (ht : t ≫ U1.tp = wkU0 Γ.1)
        (heq : t = S.code h0lt (s0QuotTy A (relTyOfTm A r hr))),
        S.el h0lt t ht = s0QuotTy A (relTyOfTm A r hr) := by
      rintro _ ht rfl; exact S.el_code h0lt _
    exact haux _ _ hcode
  rw [← hel]
  exact el_mem_ofType I _ happ2_mem

/-! ## 2. `SetQuot.mk : (A : Type) → (R : A → A → Type) → A → SetQuot A R` (level 1) -/

/-- Closed semantic witness for `HoTT0.SetQuot.mk` in `SetModel.uHomSeq`. -/
def quotMkWitness : Q0.1 ⟶ U1.Tm :=
  P11.lam (P10.Pi (P00.Pi (U0.disp QA2 ≫ QTy2)))
    (P10.lam (P00.Pi (U0.disp QA2 ≫ QTy2))
      (P00.lam (U0.disp QA2 ≫ QTy2) (s0QuotMk QA2 QR2) (s0QuotMk_tp QA2 QR2))
      (P00.lam_tp ..))
    (P10.lam_tp ..)

lemma quotMkWitness_tp :
    quotMkWitness ≫ U1.tp = P11.Pi (P10.Pi (P00.Pi (U0.disp QA2 ≫ QTy2))) :=
  P11.lam_tp ..

/-- Syntactic normal-form type of `HoTT0.SetQuot.mk`. -/
def quotMkExpr {χ : Type*} (cQuot : χ) : SynthLean.Expr χ :=
  let eQ (kA kR : Nat) : SynthLean.Expr χ :=
    .el (.app 1 (.univ 0)
      (.app 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.univ 0))
        (.ax cQuot (quotExpr χ)) (.bvar kA)) (.bvar kR))
  .pi 1 1 (.univ 0)
    (.pi 1 0 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0)))
      (.pi 0 0 (.el (.bvar 1)) (eQ 2 1)))

set_option backward.isDefEq.respectTransparency false in
lemma quotMkWitness_mem_ofType {χ : Type*} (I : Interpretation χ S)
    {cQuot : χ} (hQuot : I.ax cQuot 1 h1len = some quotWitness) :
    quotMkWitness ≫ U1.tp ∈ I.ofType S.nilCObj 1 (quotMkExpr cQuot) h1len := by
  rw [quotMkWitness_tp]
  have hA1 : QA1 ∈ I.ofType Q1 0 (.el (.bvar 0)) h0len :=
    el_mem_ofType I ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))
      (bvar_zero_mem I h1len (wkU0 Q0.1))
  have hRel1 : QRel1 ∈ I.ofType Q1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) h1len :=
    relPiTy_mem_ofType I QA1 hA1 rfl
  have hA2 : QA2 ∈ I.ofType Q2 0 (.el (.bvar 1)) h0len :=
    mem_ofType_wk_eq I h1len h0len QRel1 hA1 rfl
  have hvA2 : U1.disp QRel1 ≫ U1.var (wkU0 Q0.1) ∈ I.ofTerm Q2 1 (.bvar 1) h1len :=
    bvar_succ_mem I h1len h1len QRel1 (bvar_zero_mem I h1len (wkU0 Q0.1))
  have hvA2_tp : (U1.disp QRel1 ≫ U1.var (wkU0 Q0.1)) ≫ U1.tp = wkU0 Q2.1 :=
    (Category.assoc ..).trans <|
      (congrArg (U1.disp QRel1 ≫ ·) ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))).trans
        ((S.homSucc 0 h0lt).comp_wkU _)
  have hQA2_el : S.el h0lt (U1.disp QRel1 ≫ U1.var (wkU0 Q0.1)) hvA2_tp = QA2 :=
    (S.comp_el h0lt (U1.disp QRel1) (U1.var (wkU0 Q0.1)) _).symm
  have hQTy2 : QTy2 ∈
      I.ofType Q2 0
        (.el (.app 1 (.univ 0)
          (.app 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.univ 0))
            (.ax cQuot (quotExpr χ)) (.bvar 1)) (.bvar 0))) h0len := by
    have haux : ∀ (A' : Q2.1 ⟶ U0.Ty) (hA' : A' = QA2)
        (hr' : U1.var QRel1 ≫ U1.tp = relPiTy A'),
        s0QuotTy A' (relTyOfTm A' (U1.var QRel1) hr') = QTy2 := by
      rintro _ rfl _; rfl
    rw [← haux _ hQA2_el (by rw [hQA2_el, U1.var_tp, comp_relPiTy (U1.disp QRel1) QA1 QA2 rfl])]
    exact quotTy_mem_ofType I hQuot hvA2_tp hvA2 _ (bvar_zero_mem I h1len QRel1)
  have hQTy3 : U0.disp QA2 ≫ QTy2 ∈
      I.ofType (Q2.snoc h0len QA2) 0
        (.el (.app 1 (.univ 0)
          (.app 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.univ 0))
            (.ax cQuot (quotExpr χ)) (.bvar 2)) (.bvar 1))) h0len :=
    mem_ofType_wk_eq I h0len h0len QA2 hQTy2
      (by simp only [SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk,
        SynthLean.Expr.snoc, SynthLean.Expr.ofRen, SynthLean.Expr.rename, Function.comp, quotExpr])
  exact pi_mem_ofType I h1len h1len (wkU0 Q0.1) (P10.Pi (P00.Pi (U0.disp QA2 ≫ QTy2)))
    (wkU0_mem_ofType I)
    (pi_mem_ofType I h1len h0len QRel1 (P00.Pi (U0.disp QA2 ≫ QTy2)) hRel1
      (pi_mem_ofType I h0len h0len QA2 (U0.disp QA2 ≫ QTy2) hA2 hQTy3))

/-! ## 3. `SetQuot.isSet : (A : Type) → (R : A → A → Type) → isSet₀ (SetQuot A R)` (level 1) -/

namespace QuotIsSetCtx

abbrev C3 : S.CObj := Q2.snoc h0len QTy2
abbrev Q3 : C3.1 ⟶ U0.Ty := U0.disp QTy2 ≫ QTy2
abbrev C4 : S.CObj := C3.snoc h0len Q3
abbrev idQ4 : C4.1 ⟶ U0.Ty :=
  I0.Id (U0.disp Q3 ≫ U0.var QTy2) (U0.var Q3)
    ((Category.assoc ..).trans (congrArg (U0.disp Q3 ≫ ·) (U0.var_tp QTy2)))
    (U0.var_tp Q3)
abbrev C5 : S.CObj := C4.snoc h0len idQ4
abbrev idQ5 : C5.1 ⟶ U0.Ty := U0.disp idQ4 ≫ idQ4
abbrev C6 : S.CObj := C5.snoc h0len idQ5
abbrev idIdQ6 : C6.1 ⟶ U0.Ty :=
  I0.Id (U0.disp idQ5 ≫ U0.var idQ4) (U0.var idQ5)
    ((Category.assoc ..).trans (congrArg (U0.disp idQ5 ≫ ·) (U0.var_tp idQ4)))
    (U0.var_tp idQ5)

def body : C6.1 ⟶ U0.Tm := s0DiscreteIsSet QTy2

lemma body_tp : body ≫ U0.tp = idIdQ6 := discreteIdInh_tp ..

end QuotIsSetCtx

/-- Closed semantic witness for `HoTT0.SetQuot.isSet` in `SetModel.uHomSeq`. -/
def quotIsSetWitness : Q0.1 ⟶ U1.Tm :=
  P11.lam (P10.Pi (P00.Pi (P00.Pi (P00.Pi (P00.Pi QuotIsSetCtx.idIdQ6)))))
    (P10.lam (P00.Pi (P00.Pi (P00.Pi (P00.Pi QuotIsSetCtx.idIdQ6))))
      (P00.lam (P00.Pi (P00.Pi (P00.Pi QuotIsSetCtx.idIdQ6)))
        (P00.lam (P00.Pi (P00.Pi QuotIsSetCtx.idIdQ6))
          (P00.lam (P00.Pi QuotIsSetCtx.idIdQ6)
            (P00.lam QuotIsSetCtx.idIdQ6 QuotIsSetCtx.body QuotIsSetCtx.body_tp)
            (P00.lam_tp ..))
          (P00.lam_tp ..))
        (P00.lam_tp ..))
      (P00.lam_tp ..))
    (P10.lam_tp ..)

lemma quotIsSetWitness_tp :
    quotIsSetWitness ≫ U1.tp =
      P11.Pi (P10.Pi (P00.Pi (P00.Pi (P00.Pi (P00.Pi QuotIsSetCtx.idIdQ6))))) :=
  P11.lam_tp ..

/-- Syntactic normal-form type of `HoTT0.SetQuot.isSet`. -/
def quotIsSetExpr {χ : Type*} (cQuot : χ) : SynthLean.Expr χ :=
  let eQ (kA kR : Nat) : SynthLean.Expr χ :=
    .el (.app 1 (.univ 0)
      (.app 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.univ 0))
        (.ax cQuot (quotExpr χ)) (.bvar kA)) (.bvar kR))
  .pi 1 1 (.univ 0)
    (.pi 1 0 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0)))
      (.pi 0 0 (eQ 1 0)
        (.pi 0 0 (eQ 2 1)
          (.pi 0 0 (.Id (eQ 3 2) (.bvar 1) (.bvar 0))
            (.pi 0 0 (.Id (eQ 4 3) (.bvar 2) (.bvar 1))
              (.Id (.Id (eQ 5 4) (.bvar 3) (.bvar 2)) (.bvar 1) (.bvar 0)))))))

set_option backward.isDefEq.respectTransparency false in
lemma quotIsSetWitness_mem_ofType {χ : Type*} (I : Interpretation χ S)
    {cQuot : χ} (hQuot : I.ax cQuot 1 h1len = some quotWitness) :
    quotIsSetWitness ≫ U1.tp ∈ I.ofType S.nilCObj 1 (quotIsSetExpr cQuot) h1len := by
  rw [quotIsSetWitness_tp]
  have hA1 : QA1 ∈ I.ofType Q1 0 (.el (.bvar 0)) h0len :=
    el_mem_ofType I ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))
      (bvar_zero_mem I h1len (wkU0 Q0.1))
  have hRel1 : QRel1 ∈ I.ofType Q1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) h1len :=
    relPiTy_mem_ofType I QA1 hA1 rfl
  have hvA2 : U1.disp QRel1 ≫ U1.var (wkU0 Q0.1) ∈ I.ofTerm Q2 1 (.bvar 1) h1len :=
    bvar_succ_mem I h1len h1len QRel1 (bvar_zero_mem I h1len (wkU0 Q0.1))
  have hvA2_tp : (U1.disp QRel1 ≫ U1.var (wkU0 Q0.1)) ≫ U1.tp = wkU0 Q2.1 :=
    (Category.assoc ..).trans <|
      (congrArg (U1.disp QRel1 ≫ ·) ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))).trans
        ((S.homSucc 0 h0lt).comp_wkU _)
  have hQA2_el : S.el h0lt (U1.disp QRel1 ≫ U1.var (wkU0 Q0.1)) hvA2_tp = QA2 :=
    (S.comp_el h0lt (U1.disp QRel1) (U1.var (wkU0 Q0.1)) _).symm
  have hQ2 : QTy2 ∈
      I.ofType Q2 0
        (.el (.app 1 (.univ 0)
          (.app 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.univ 0))
            (.ax cQuot (quotExpr χ)) (.bvar 1)) (.bvar 0))) h0len := by
    have haux : ∀ (A' : Q2.1 ⟶ U0.Ty) (hA' : A' = QA2)
        (hr' : U1.var QRel1 ≫ U1.tp = relPiTy A'),
        s0QuotTy A' (relTyOfTm A' (U1.var QRel1) hr') = QTy2 := by
      rintro _ rfl _; rfl
    rw [← haux _ hQA2_el (by rw [hQA2_el, U1.var_tp, comp_relPiTy (U1.disp QRel1) QA1 QA2 rfl])]
    exact quotTy_mem_ofType I hQuot hvA2_tp hvA2 _ (bvar_zero_mem I h1len QRel1)
  have hQ3 : QuotIsSetCtx.Q3 ∈
      I.ofType QuotIsSetCtx.C3 0
        (.el (.app 1 (.univ 0)
          (.app 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.univ 0))
            (.ax cQuot (quotExpr χ)) (.bvar 2)) (.bvar 1))) h0len :=
    mem_ofType_wk_eq I h0len h0len QTy2 hQ2
      (by simp only [SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk,
        SynthLean.Expr.snoc, SynthLean.Expr.ofRen, SynthLean.Expr.rename, Function.comp, quotExpr])
  have hQ4 : U0.disp QuotIsSetCtx.Q3 ≫ QuotIsSetCtx.Q3 ∈
      I.ofType QuotIsSetCtx.C4 0
        (.el (.app 1 (.univ 0)
          (.app 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.univ 0))
            (.ax cQuot (quotExpr χ)) (.bvar 3)) (.bvar 2))) h0len :=
    mem_ofType_wk_eq I h0len h0len QuotIsSetCtx.Q3 hQ3
      (by simp only [SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk,
        SynthLean.Expr.snoc, SynthLean.Expr.ofRen, SynthLean.Expr.rename, Function.comp, quotExpr])
  have hId4 : QuotIsSetCtx.idQ4 ∈
      I.ofType QuotIsSetCtx.C4 0
        (.Id (.el (.app 1 (.univ 0)
          (.app 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.univ 0))
            (.ax cQuot (quotExpr χ)) (.bvar 3)) (.bvar 2))) (.bvar 1) (.bvar 0)) h0len :=
    id_mem_ofType0 I _ _ hQ4
      (bvar_succ_mem I h0len h0len QuotIsSetCtx.Q3 (bvar_zero_mem I h0len QTy2))
      (bvar_zero_mem I h0len QuotIsSetCtx.Q3)
  have hId5 : QuotIsSetCtx.idQ5 ∈
      I.ofType QuotIsSetCtx.C5 0
        (.Id (.el (.app 1 (.univ 0)
          (.app 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.univ 0))
            (.ax cQuot (quotExpr χ)) (.bvar 4)) (.bvar 3))) (.bvar 2) (.bvar 1)) h0len :=
    mem_ofType_wk_eq I h0len h0len QuotIsSetCtx.idQ4 hId4
      (by simp only [SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk,
        SynthLean.Expr.snoc, SynthLean.Expr.ofRen, SynthLean.Expr.rename, Function.comp, quotExpr])
  have hId6 : U0.disp QuotIsSetCtx.idQ5 ≫ QuotIsSetCtx.idQ5 ∈
      I.ofType QuotIsSetCtx.C6 0
        (.Id (.el (.app 1 (.univ 0)
          (.app 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.univ 0))
            (.ax cQuot (quotExpr χ)) (.bvar 5)) (.bvar 4))) (.bvar 3) (.bvar 2)) h0len :=
    mem_ofType_wk_eq I h0len h0len QuotIsSetCtx.idQ5 hId5
      (by simp only [SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk,
        SynthLean.Expr.snoc, SynthLean.Expr.ofRen, SynthLean.Expr.rename, Function.comp, quotExpr])
  have hIdId6 : QuotIsSetCtx.idIdQ6 ∈
      I.ofType QuotIsSetCtx.C6 0
        (.Id (.Id (.el (.app 1 (.univ 0)
          (.app 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.univ 0))
            (.ax cQuot (quotExpr χ)) (.bvar 5)) (.bvar 4))) (.bvar 3) (.bvar 2)) (.bvar 1) (.bvar 0)) h0len :=
    id_mem_ofType0 I _ _ hId6
      (bvar_succ_mem I h0len h0len QuotIsSetCtx.idQ5 (bvar_zero_mem I h0len QuotIsSetCtx.idQ4))
      (bvar_zero_mem I h0len QuotIsSetCtx.idQ5)
  exact pi_mem_ofType I h1len h1len (wkU0 Q0.1)
    (P10.Pi (P00.Pi (P00.Pi (P00.Pi (P00.Pi QuotIsSetCtx.idIdQ6))))) (wkU0_mem_ofType I)
    (pi_mem_ofType I h1len h0len QRel1 (P00.Pi (P00.Pi (P00.Pi (P00.Pi QuotIsSetCtx.idIdQ6)))) hRel1
      (pi_mem_ofType I h0len h0len QTy2 (P00.Pi (P00.Pi (P00.Pi QuotIsSetCtx.idIdQ6))) hQ2
        (pi_mem_ofType I h0len h0len QuotIsSetCtx.Q3 (P00.Pi (P00.Pi QuotIsSetCtx.idIdQ6)) hQ3
          (pi_mem_ofType I h0len h0len QuotIsSetCtx.idQ4 (P00.Pi QuotIsSetCtx.idIdQ6) hId4
            (pi_mem_ofType I h0len h0len QuotIsSetCtx.idQ5 QuotIsSetCtx.idIdQ6 hId5 hIdId6)))))

end

end GroupoidModel.SetModel.QuotBridge
