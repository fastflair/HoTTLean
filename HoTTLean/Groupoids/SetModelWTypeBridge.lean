module

public import HoTTLean.Groupoids.SetModelWTypeRec
public import HoTTLean.Groupoids.SetModelQuotBridge

/-!
# Semantic Witnesses & Bridges for `W` and `W.sup`

Constructs closed semantic witnesses in `GroupoidModel.SetModel.uHomSeq` for:
- `HoTT0.W : (A : Type) → (A → Type) → Type`
- `HoTT0.W.sup : ∀ {A : Type} {B : A → Type} (a : A) (f : B a → W A B), W A B`

and proves `Interpretation.ofType` / `Interpretation.ofTerm` membership lemmas connecting
each witness to its syntactic normal-form type, plus evaluation lemmas `wTy_mem_ofType`
and `wSup_mem_ofTerm` used by `SetModelWTypeBridgeRec`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory ChosenTerminal
open Model.UnstructuredUniverse Interpretation
open GroupoidModel GroupoidModel.SetModel GroupoidModel.SetModel.WType
open GroupoidModel.SetModel.CircleBridge GroupoidModel.SetModel.TruncBridge
open GroupoidModel.SetModel.QuotBridge

namespace GroupoidModel.SetModel.WTypeBridge

@[expose] public section

/-! ## `U0`-typed aliases for `WType` operations -/

def s0WTy {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U0.Ty) : Γ ⟶ U0.Ty :=
  wTy A B

def s0WSubPiTy {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U0.Ty) : U0.ext A ⟶ U0.Ty :=
  P00.Pi (U0.disp B ≫ U0.disp A ≫ s0WTy A B)

def s0WSup {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U0.Ty) :
    U0.ext (s0WSubPiTy A B) ⟶ U0.Tm :=
  wSup A B

lemma s0WSup_tp {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U0.Ty) :
    s0WSup A B ≫ U0.tp = U0.disp (s0WSubPiTy A B) ≫ U0.disp A ≫ s0WTy A B :=
  wSup_tp A B

lemma s0Comp_wTy {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U0.Ty)
    (A' : Δ ⟶ U0.Ty) (hA : σ ≫ A = A')
    (B' : U0.ext A' ⟶ U0.Ty) (hB : U0.substWk σ A A' hA ≫ B = B') :
    σ ≫ s0WTy A B = s0WTy A' B' :=
  comp_wTy σ A B A' hA B' hB

lemma s0Comp_wSubPiTy {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U0.Ty)
    (A' : Δ ⟶ U0.Ty) (hA : σ ≫ A = A')
    (B' : U0.ext A' ⟶ U0.Ty) (hB : U0.substWk σ A A' hA ≫ B = B') :
    U0.substWk σ A A' hA ≫ s0WSubPiTy A B = s0WSubPiTy A' B' := by
  dsimp only [s0WSubPiTy]
  rw [← P00.Pi_comp (σ := U0.substWk σ A A' hA) (A := B) (σA := B') (eq := hB)]
  congr 1
  rw [← Category.assoc, substWk_disp, Category.assoc, ← Category.assoc (U0.substWk σ A A' hA),
    substWk_disp, Category.assoc, s0Comp_wTy σ A B A' hA B' hB]

/-! ## Family Uncurrying Helper `famTyOfTm` (`B : A → Type`) -/

/-- The level-1 type `A → Type` over a context `Γ` with `A : Γ ⟶ U0.Ty`. -/
abbrev famPiTy {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty) : Γ ⟶ U1.Ty :=
  P01.Pi (wkU0 (U0.ext A))

lemma comp_famPiTy {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (A : Γ ⟶ U0.Ty) (A' : Δ ⟶ U0.Ty) (hA : σ ≫ A = A') :
    σ ≫ famPiTy A = famPiTy A' := by
  subst hA
  dsimp only [famPiTy]
  rw [← P01.Pi_comp (σA := σ ≫ A) (eq := rfl), (S.homSucc 0 h0lt).comp_wkU]

/-- Uncurry a level-1 term `b : Γ ⟶ U1.Tm` of type `A → Type` into a `U0.Ty` over `Γ.A`. -/
def famTyOfTm {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty) (b : Γ ⟶ U1.Tm) (hb : b ≫ U1.tp = famPiTy A) :
    U0.ext A ⟶ U0.Ty :=
  S.el h0lt (P01.unLam (wkU0 (U0.ext A)) b hb) (P01.unLam_tp ..)

lemma comp_famTyOfTm {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (A : Γ ⟶ U0.Ty) (A' : Δ ⟶ U0.Ty) (hA : σ ≫ A = A')
    (b : Γ ⟶ U1.Tm) (hb : b ≫ U1.tp = famPiTy A) :
    U0.substWk σ A A' hA ≫ famTyOfTm A b hb =
      famTyOfTm A' (σ ≫ b) ((Category.assoc ..).trans ((congrArg (σ ≫ ·) hb).trans (comp_famPiTy σ A A' hA))) := by
  subst hA
  unfold famTyOfTm
  rw [S.comp_el]
  have h1 : U0.substWk σ A (σ ≫ A) rfl ≫ P01.unLam (wkU0 (U0.ext A)) b hb =
      P01.unLam (wkU0 (U0.ext (σ ≫ A))) (σ ≫ b)
        ((Category.assoc ..).trans ((congrArg (σ ≫ ·) hb).trans (comp_famPiTy σ A (σ ≫ A) rfl))) := by
    have hu := P01.unLam_comp (B := wkU0 (U0.ext A)) (σ := σ) (f := b) (f_tp := hb)
      (σA := σ ≫ A) (eq := rfl)
    refine hu.symm.trans ?_
    have haux : ∀ (B₁ B₂ : U0.ext (σ ≫ A) ⟶ U1.Ty) (hB : B₁ = B₂)
        (f : Δ ⟶ U1.Tm) (hf₁ : f ≫ U1.tp = P01.Pi B₁) (hf₂ : f ≫ U1.tp = P01.Pi B₂),
        P01.unLam B₁ f hf₁ = P01.unLam B₂ f hf₂ := by
      rintro _ _ rfl _ _ _; rfl
    exact haux _ _ ((S.homSucc 0 h0lt).comp_wkU _) _ _ _
  have haux : ∀ (t₁ t₂ : U0.ext (σ ≫ A) ⟶ U1.Tm) (ht : t₁ = t₂)
      (ht₁ : t₁ ≫ U1.tp = wkU0 _) (ht₂ : t₂ ≫ U1.tp = wkU0 _),
      S.el h0lt t₁ ht₁ = S.el h0lt t₂ ht₂ := by
    rintro _ _ rfl _ _; rfl
  exact haux _ _ h1 _ _

lemma famPiTy_mem_ofType {χ : Type*} (I : Interpretation χ S) {Γ : S.CObj}
    (A : Γ.1 ⟶ U0.Ty) {eA : SynthLean.Expr χ}
    (hA : A ∈ I.ofType Γ 0 eA h0len) :
    famPiTy A ∈ I.ofType Γ 1 (.pi 0 1 eA (.univ 0)) h1len :=
  I.mem_ofType_pi.2 ⟨rfl, A, hA, wkU0 (U0.ext A), wkU0_mem_ofType I, rfl⟩

/-- Applying a level-1 family term `b : A → Type` to `a : A` gives `U0.sec A a ha ≫ famTyOfTm A b hb`. -/
lemma famApp_mem_ofType {χ : Type*} (I : Interpretation χ S) {Γ : S.CObj}
    (A : Γ.1 ⟶ U0.Ty) {eb ea : SynthLean.Expr χ}
    {b : Γ.1 ⟶ U1.Tm} (hb : b ≫ U1.tp = famPiTy A) (hmb : b ∈ I.ofTerm Γ 1 eb h1len)
    {a : Γ.1 ⟶ U0.Tm} (ha : a ≫ U0.tp = A) (hma : a ∈ I.ofTerm Γ 0 ea h0len) :
    U0.sec A a ha ≫ famTyOfTm A b hb ∈
      I.ofType Γ 0 (.el (.app 0 (.univ 0) eb ea)) h0len := by
  have happ_mem : P01.app (wkU0 (U0.ext A)) b hb a ha ∈
      I.ofTerm Γ 1 (.app 0 (.univ 0) eb ea) h1len :=
    app_mem_ofTerm I h0len h1len hb ha (wkU0_mem_ofType I) hmb hma
  have heq : S.el h0lt (P01.app (wkU0 (U0.ext A)) b hb a ha)
      ((P01.app_tp ..).trans ((S.homSucc 0 h0lt).comp_wkU _)) =
      U0.sec A a ha ≫ famTyOfTm A b hb := by
    unfold famTyOfTm
    rw [S.comp_el]
    have haux : ∀ (t₁ t₂ : Γ.1 ⟶ U1.Tm) (ht : t₁ = t₂)
        (ht₁ : t₁ ≫ U1.tp = wkU0 Γ.1) (ht₂ : t₂ ≫ U1.tp = wkU0 Γ.1),
        S.el h0lt t₁ ht₁ = S.el h0lt t₂ ht₂ := by
      rintro _ _ rfl _ _; rfl
    exact haux _ _ rfl _ _
  rw [← heq]
  exact el_mem_ofType I _ happ_mem

/-- Base context `W0 → A : Type (W1) → B : A → Type (W2)` shared across all `W` axioms. -/
abbrev W0 : S.CObj := S.nilCObj
abbrev W1 : S.CObj := W0.snoc h1len (wkU0 W0.1)
abbrev WA1 : W1.1 ⟶ U0.Ty :=
  S.el h0lt (U1.var (wkU0 W0.1)) ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))
abbrev WFam1 : W1.1 ⟶ U1.Ty := famPiTy WA1
abbrev W2 : S.CObj := W1.snoc h1len WFam1
abbrev WA2 : W2.1 ⟶ U0.Ty := U1.disp WFam1 ≫ WA1
abbrev WB2 : U0.ext WA2 ⟶ U0.Ty :=
  famTyOfTm WA2 (U1.var WFam1) ((U1.var_tp WFam1).trans (comp_famPiTy (U1.disp WFam1) WA1 WA2 rfl))
abbrev WTy2 : W2.1 ⟶ U0.Ty := s0WTy WA2 WB2

/-! ## 1. `W : (A : Type) → (A → Type) → Type` (level 1) -/

def wBody : W2.1 ⟶ U1.Tm := S.code h0lt WTy2

lemma wBody_tp : wBody ≫ U1.tp = wkU0 W2.1 := S.code_tp h0lt WTy2

/-- Closed semantic witness for `HoTT0.W` in `SetModel.uHomSeq`. -/
def wWitness : W0.1 ⟶ U1.Tm :=
  P11.lam (P11.Pi (wkU0 W2.1))
    (P11.lam (wkU0 W2.1) wBody wBody_tp)
    (P11.lam_tp ..)

lemma wWitness_tp : wWitness ≫ U1.tp = P11.Pi (P11.Pi (wkU0 W2.1)) :=
  P11.lam_tp ..

/-- Syntactic normal-form type of `HoTT0.W`. -/
def wExpr (χ : Type*) : SynthLean.Expr χ :=
  .pi 1 1 (.univ 0)
    (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0))
      (.univ 0))

lemma wWitness_mem_ofType {χ : Type*} (I : Interpretation χ S) :
    wWitness ≫ U1.tp ∈ I.ofType S.nilCObj 1 (wExpr χ) h1len := by
  rw [wWitness_tp]
  have hA1 : WA1 ∈ I.ofType W1 0 (.el (.bvar 0)) h0len :=
    el_mem_ofType I ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))
      (bvar_zero_mem I h1len (wkU0 W0.1))
  have hFam1 : WFam1 ∈ I.ofType W1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) h1len :=
    famPiTy_mem_ofType I WA1 hA1
  exact pi_mem_ofType I h1len h1len (wkU0 W0.1) (P11.Pi (wkU0 W2.1)) (wkU0_mem_ofType I)
    (pi_mem_ofType I h1len h1len WFam1 (wkU0 W2.1) hFam1 (wkU0_mem_ofType I))

/-- Evaluating `.el (.app 1 (.univ 0) (.app 1 _ (.ax cW _) eA) eB)` produces `s0WTy A B`. -/
lemma wTy_mem_ofType {χ : Type*} (I : Interpretation χ S) {Γ : S.CObj}
    {cW : χ} (hW : I.ax cW 1 h1len = some wWitness)
    {eA eB : SynthLean.Expr χ}
    {a : Γ.1 ⟶ U1.Tm} (ha : a ≫ U1.tp = wkU0 Γ.1) (hma : a ∈ I.ofTerm Γ 1 eA h1len)
    {b : Γ.1 ⟶ U1.Tm} (hb : b ≫ U1.tp = famPiTy (S.el h0lt a ha)) (hmb : b ∈ I.ofTerm Γ 1 eB h1len) :
    s0WTy (S.el h0lt a ha) (famTyOfTm (S.el h0lt a ha) b hb) ∈
      I.ofType Γ 0
        (.el (.app 1 (.univ 0)
          (.app 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) (.univ 0))
            (.ax cW (wExpr χ)) eA) eB)) h0len := by
  let Γ1 : S.CObj := Γ.snoc h1len (wkU0 Γ.1)
  let A : Γ.1 ⟶ U0.Ty := S.el h0lt a ha
  let σ : Γ.1 ⟶ W0.1 := isTerminal.from Γ.1
  let wkσ1 : Γ1.1 ⟶ W1.1 :=
    U1.substWk σ (wkU0 W0.1) (wkU0 Γ.1) ((S.homSucc 0 h0lt).comp_wkU σ)
  let A_wk1 : Γ1.1 ⟶ U0.Ty :=
    S.el h0lt (U1.var (wkU0 Γ.1)) ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))
  have hwk1_A : wkσ1 ≫ WA1 = A_wk1 :=
    (S.comp_el h0lt wkσ1 (U1.var (wkU0 W0.1)) _).trans <| by
      have hvar : wkσ1 ≫ U1.var (wkU0 W0.1) = U1.var (wkU0 Γ.1) := substWk_var ..
      have haux : ∀ (t : Γ1.1 ⟶ U1.Tm) (ht : t ≫ U1.tp = wkU0 Γ1.1) (heq : t = U1.var (wkU0 Γ.1)),
          S.el h0lt t ht = A_wk1 := by rintro _ _ rfl; rfl
      exact haux _ _ hvar
  have hwk1_fam : wkσ1 ≫ WFam1 = famPiTy A_wk1 := comp_famPiTy wkσ1 WA1 A_wk1 hwk1_A
  let Γ2 : S.CObj := Γ1.snoc h1len (famPiTy A_wk1)
  let wkσ2 : Γ2.1 ⟶ W2.1 := U1.substWk wkσ1 WFam1 (famPiTy A_wk1) hwk1_fam
  have hB1_eq : wkσ1 ≫ P11.Pi (wkU0 W2.1) = P11.Pi (wkU0 Γ2.1) :=
    (P11.Pi_comp wkσ1 (A := WFam1) (σA := famPiTy A_wk1) (B := wkU0 W2.1) (eq := hwk1_fam)).symm.trans <|
      congrArg P11.Pi ((S.homSucc 0 h0lt).comp_wkU wkσ2)
  have hwf1 : (σ ≫ wWitness) ≫ U1.tp = P11.Pi (P11.Pi (wkU0 Γ2.1)) :=
    (Category.assoc σ wWitness U1.tp).trans <|
      (congrArg (σ ≫ ·) wWitness_tp).trans <|
        (P11.Pi_comp σ (A := wkU0 W0.1) (σA := wkU0 Γ.1) (B := P11.Pi (wkU0 W2.1))
          (eq := (S.homSucc 0 h0lt).comp_wkU σ)).symm.trans <|
          congrArg P11.Pi hB1_eq
  have hA_wk1_mem : A_wk1 ∈ I.ofType Γ1 0 (.el (.bvar 0)) h0len :=
    el_mem_ofType I ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))
      (bvar_zero_mem I h1len (wkU0 Γ.1))
  have hFam_wk1_mem : famPiTy A_wk1 ∈
      I.ofType Γ1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) h1len :=
    famPiTy_mem_ofType I A_wk1 hA_wk1_mem
  have hB1_mem : P11.Pi (wkU0 Γ2.1) ∈
      I.ofType Γ1 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) (.univ 0)) h1len :=
    I.mem_ofType_pi.2 ⟨rfl, famPiTy A_wk1, hFam_wk1_mem, wkU0 Γ2.1, wkU0_mem_ofType I, rfl⟩
  let app1 := P11.app (P11.Pi (wkU0 Γ2.1)) (σ ≫ wWitness) hwf1 a ha
  have happ1_mem : app1 ∈
      I.ofTerm Γ 1
        (.app 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) (.univ 0))
          (.ax cW (wExpr χ)) eA) h1len :=
    app_mem_ofTerm I h1len h1len hwf1 ha hB1_mem (ax_mem_ofTerm I h1len (eT := wExpr χ) hW) hma
  have hsecA : U1.sec (wkU0 Γ.1) a ha ≫ A_wk1 = A :=
    (S.comp_el h0lt (U1.sec (wkU0 Γ.1) a ha) (U1.var (wkU0 Γ.1)) _).trans <| by
      have hvar : U1.sec (wkU0 Γ.1) a ha ≫ U1.var (wkU0 Γ.1) = a := sec_var ..
      have haux : ∀ (t : Γ.1 ⟶ U1.Tm) (ht : t ≫ U1.tp = wkU0 Γ.1) (heq : t = a),
          S.el h0lt t ht = A := by rintro _ _ rfl; rfl
      exact haux _ _ hvar
  have hsecFam : U1.sec (wkU0 Γ.1) a ha ≫ famPiTy A_wk1 = famPiTy A :=
    comp_famPiTy (U1.sec (wkU0 Γ.1) a ha) A_wk1 A hsecA
  let Γb : S.CObj := Γ.snoc h1len (famPiTy A)
  let wkSec : Γb.1 ⟶ Γ2.1 :=
    U1.substWk (U1.sec (wkU0 Γ.1) a ha) (famPiTy A_wk1) (famPiTy A) hsecFam
  have happ1_tp : app1 ≫ U1.tp = P11.Pi (wkU0 Γb.1) :=
    (P11.app_tp ..).trans <|
      (P11.Pi_comp (U1.sec (wkU0 Γ.1) a ha) (A := famPiTy A_wk1) (σA := famPiTy A) (B := wkU0 Γ2.1)
        (eq := hsecFam)).symm.trans <|
        congrArg P11.Pi ((S.homSucc 0 h0lt).comp_wkU wkSec)
  let app2 := P11.app (wkU0 Γb.1) app1 happ1_tp b hb
  have happ2_mem : app2 ∈
      I.ofTerm Γ 1
        (.app 1 (.univ 0)
          (.app 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) (.univ 0))
            (.ax cW (wExpr χ)) eA) eB) h1len :=
    app_mem_ofTerm I h1len h1len happ1_tp hb (wkU0_mem_ofType I) happ1_mem hmb
  have hbody2_tp : (wkσ2 ≫ wBody) ≫ U1.tp = wkU0 Γ2.1 :=
    (Category.assoc wkσ2 wBody U1.tp).trans
      ((congrArg (wkσ2 ≫ ·) wBody_tp).trans ((S.homSucc 0 h0lt).comp_wkU wkσ2))
  have hbodyb_tp : (wkSec ≫ wkσ2 ≫ wBody) ≫ U1.tp = wkU0 Γb.1 :=
    (Category.assoc wkSec (wkσ2 ≫ wBody) U1.tp).trans
      ((congrArg (wkSec ≫ ·) hbody2_tp).trans ((S.homSucc 0 h0lt).comp_wkU wkSec))
  have happ1_eq : app1 = P11.lam (wkU0 Γb.1) (wkSec ≫ wkσ2 ≫ wBody) hbodyb_tp := by
    have h1 : σ ≫ wWitness =
        P11.lam (P11.Pi (wkU0 Γ2.1))
          (P11.lam (wkU0 Γ2.1) (wkσ2 ≫ wBody) hbody2_tp)
          (P11.lam_tp ..) := by
      unfold wWitness
      have hl1 := P11.lam_comp σ (P11.Pi (wkU0 W2.1)) (P11.lam (wkU0 W2.1) wBody wBody_tp)
        (P11.lam_tp ..) (σA := wkU0 Γ.1) (eq := (S.homSucc 0 h0lt).comp_wkU σ)
      refine hl1.symm.trans ?_
      have hl2 := P11.lam_comp wkσ1 (wkU0 W2.1) wBody wBody_tp
        (σA := famPiTy A_wk1) (eq := hwk1_fam)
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
        P11.lam (wkU0 Γ2.1) (wkσ2 ≫ wBody) hbody2_tp := by
      have haux : ∀ (f : Γ.1 ⟶ U1.Tm) (hf : f ≫ U1.tp = P11.Pi (P11.Pi (wkU0 Γ2.1)))
          (heq : f = P11.lam (P11.Pi (wkU0 Γ2.1))
            (P11.lam (wkU0 Γ2.1) (wkσ2 ≫ wBody) hbody2_tp) (P11.lam_tp ..)),
          P11.app (P11.Pi (wkU0 Γ2.1)) f hf a ha =
            U1.sec (wkU0 Γ.1) a ha ≫ P11.lam (wkU0 Γ2.1) (wkσ2 ≫ wBody) hbody2_tp := by
        rintro _ hf rfl; exact P11.app_lam ..
      exact haux (σ ≫ wWitness) hwf1 h1
    refine hβ1.trans ?_
    have hl3 := P11.lam_comp (U1.sec (wkU0 Γ.1) a ha) (wkU0 Γ2.1) (wkσ2 ≫ wBody) hbody2_tp
      (σA := famPiTy A) (eq := hsecFam)
    refine hl3.symm.trans ?_
    have haux : ∀ (C₁ C₂ : Γb.1 ⟶ U1.Ty) (hC : C₁ = C₂)
        (u : Γb.1 ⟶ U1.Tm) (hu₁ : u ≫ U1.tp = C₁) (hu₂ : u ≫ U1.tp = C₂),
        P11.lam C₁ u hu₁ = P11.lam C₂ u hu₂ := by
      rintro _ _ rfl _ _ _; rfl
    exact haux _ _ ((S.homSucc 0 h0lt).comp_wkU wkSec) _ _ _
  have hβ2 : app2 = U1.sec (famPiTy A) b hb ≫ wkSec ≫ wkσ2 ≫ wBody := by
    have haux : ∀ (f : Γ.1 ⟶ U1.Tm) (hf : f ≫ U1.tp = P11.Pi (wkU0 Γb.1))
        (heq : f = P11.lam (wkU0 Γb.1) (wkSec ≫ wkσ2 ≫ wBody) hbodyb_tp),
        P11.app (wkU0 Γb.1) f hf b hb = U1.sec (famPiTy A) b hb ≫ wkSec ≫ wkσ2 ≫ wBody := by
      rintro _ hf rfl; exact P11.app_lam ..
    exact haux app1 happ1_tp happ1_eq
  have hcode : app2 = S.code h0lt (s0WTy A (famTyOfTm A b hb)) := by
    refine hβ2.trans ?_
    let τ : Γ.1 ⟶ W2.1 := U1.sec (famPiTy A) b hb ≫ wkSec ≫ wkσ2
    have hτA : τ ≫ WA2 = A := by
      have h1 : wkσ2 ≫ U1.disp WFam1 = U1.disp (famPiTy A_wk1) ≫ wkσ1 := substWk_disp ..
      have h2 : wkSec ≫ U1.disp (famPiTy A_wk1) = U1.disp (famPiTy A) ≫ U1.sec (wkU0 Γ.1) a ha :=
        substWk_disp ..
      have h3 : U1.sec (famPiTy A) b hb ≫ U1.disp (famPiTy A) = 𝟙 Γ.1 := sec_disp ..
      have step1 : wkσ2 ≫ WA2 = U1.disp (famPiTy A_wk1) ≫ A_wk1 :=
        (Category.assoc wkσ2 (U1.disp WFam1) WA1).symm.trans <|
          (congrArg (· ≫ WA1) h1).trans <|
            (Category.assoc (U1.disp (famPiTy A_wk1)) wkσ1 WA1).trans <|
              congrArg (U1.disp (famPiTy A_wk1) ≫ ·) hwk1_A
      have step2 : wkSec ≫ wkσ2 ≫ WA2 = U1.disp (famPiTy A) ≫ A :=
        (congrArg (wkSec ≫ ·) step1).trans <|
          (Category.assoc wkSec (U1.disp (famPiTy A_wk1)) A_wk1).symm.trans <|
            (congrArg (· ≫ A_wk1) h2).trans <|
              (Category.assoc (U1.disp (famPiTy A)) (U1.sec (wkU0 Γ.1) a ha) A_wk1).trans <|
                congrArg (U1.disp (famPiTy A) ≫ ·) hsecA
      exact (Category.assoc (U1.sec (famPiTy A) b hb) (wkSec ≫ wkσ2) WA2).trans <|
        (congrArg (U1.sec (famPiTy A) b hb ≫ ·) ((Category.assoc wkSec wkσ2 WA2).trans step2)).trans <|
          (Category.assoc (U1.sec (famPiTy A) b hb) (U1.disp (famPiTy A)) A).symm.trans <|
            (congrArg (· ≫ A) h3).trans (Category.id_comp A)
    have hτb : τ ≫ U1.var WFam1 = b := by
      have h1 : wkσ2 ≫ U1.var WFam1 = U1.var (famPiTy A_wk1) := substWk_var ..
      have h2 : wkSec ≫ U1.var (famPiTy A_wk1) = U1.var (famPiTy A) := substWk_var ..
      have h3 : U1.sec (famPiTy A) b hb ≫ U1.var (famPiTy A) = b := sec_var ..
      exact (Category.assoc (U1.sec (famPiTy A) b hb) (wkSec ≫ wkσ2) (U1.var WFam1)).trans <|
        (congrArg (U1.sec (famPiTy A) b hb ≫ ·)
          ((Category.assoc wkSec wkσ2 (U1.var WFam1)).trans ((congrArg (wkSec ≫ ·) h1).trans h2))).trans h3
    have hτB : U0.substWk τ WA2 A hτA ≫ WB2 = famTyOfTm A b hb := by
      refine (comp_famTyOfTm τ WA2 A hτA (U1.var WFam1) _).trans ?_
      have haux : ∀ (t₁ t₂ : Γ.1 ⟶ U1.Tm) (ht : t₁ = t₂)
          (ht₁ : t₁ ≫ U1.tp = famPiTy A) (ht₂ : t₂ ≫ U1.tp = famPiTy A),
          famTyOfTm A t₁ ht₁ = famTyOfTm A t₂ ht₂ := by
        rintro _ _ rfl _ _; rfl
      exact haux _ _ hτb _ _
    have hτcode : U1.sec (famPiTy A) b hb ≫ wkSec ≫ wkσ2 ≫ wBody = τ ≫ S.code h0lt WTy2 :=
      (congrArg (U1.sec (famPiTy A) b hb ≫ ·) (Category.assoc wkSec wkσ2 (S.code h0lt WTy2)).symm).trans
        (Category.assoc (U1.sec (famPiTy A) b hb) (wkSec ≫ wkσ2) (S.code h0lt WTy2)).symm
    exact hτcode.trans <|
      (S.comp_code h0lt τ WTy2).trans <|
        congrArg (S.code h0lt) (s0Comp_wTy τ WA2 WB2 A hτA (famTyOfTm A b hb) hτB)
  have hel : S.el h0lt app2 ((P11.app_tp ..).trans ((S.homSucc 0 h0lt).comp_wkU _)) =
      s0WTy A (famTyOfTm A b hb) := by
    have haux : ∀ (t : Γ.1 ⟶ U1.Tm) (ht : t ≫ U1.tp = wkU0 Γ.1)
        (heq : t = S.code h0lt (s0WTy A (famTyOfTm A b hb))),
        S.el h0lt t ht = s0WTy A (famTyOfTm A b hb) := by
      rintro _ ht rfl; exact S.el_code h0lt _
    exact haux _ _ hcode
  rw [← hel]
  exact el_mem_ofType I _ happ2_mem

/-! ## 2. `W.sup : ∀ {A : Type} {B : A → Type} (a : A) (f : B a → W A B), W A B` (level 1) -/

/-- Closed semantic witness for `HoTT0.W.sup` in `SetModel.uHomSeq`. -/
def wSupWitness : W0.1 ⟶ U1.Tm :=
  P11.lam (P10.Pi (P00.Pi (P00.Pi (U0.disp (s0WSubPiTy WA2 WB2) ≫ U0.disp WA2 ≫ WTy2))))
    (P10.lam (P00.Pi (P00.Pi (U0.disp (s0WSubPiTy WA2 WB2) ≫ U0.disp WA2 ≫ WTy2)))
      (P00.lam (P00.Pi (U0.disp (s0WSubPiTy WA2 WB2) ≫ U0.disp WA2 ≫ WTy2))
        (P00.lam (U0.disp (s0WSubPiTy WA2 WB2) ≫ U0.disp WA2 ≫ WTy2)
          (s0WSup WA2 WB2) (s0WSup_tp WA2 WB2))
        (P00.lam_tp ..))
      (P00.lam_tp ..))
    (P10.lam_tp ..)

lemma wSupWitness_tp :
    wSupWitness ≫ U1.tp =
      P11.Pi (P10.Pi (P00.Pi (P00.Pi (U0.disp (s0WSubPiTy WA2 WB2) ≫ U0.disp WA2 ≫ WTy2)))) :=
  P11.lam_tp ..

/-- Syntactic `W A B` expression referencing de Bruijn variables `kA`, `kB`. -/
def eWApp {χ : Type*} (cW : χ) (kA kB : Nat) : SynthLean.Expr χ :=
  .el (.app 1 (.univ 0)
    (.app 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) (.univ 0))
      (.ax cW (wExpr χ)) (.bvar kA)) (.bvar kB))

lemma wExpr_subst_wk (χ : Type*) :
    (wExpr χ).subst SynthLean.Expr.wk = wExpr χ := by
  simp only [wExpr, SynthLean.Expr.subst, SynthLean.Expr.up]; rfl

lemma eWApp_subst_wk {χ : Type*} (cW : χ) (kA kB : Nat) :
    (eWApp cW kA kB).subst SynthLean.Expr.wk = eWApp cW (kA + 1) (kB + 1) := by
  simp only [eWApp, SynthLean.Expr.subst, SynthLean.Expr.up, wExpr_subst_wk]; rfl

/-- Syntactic normal-form type of `HoTT0.W.sup`. -/
def wSupExpr {χ : Type*} (cW : χ) : SynthLean.Expr χ :=
  .pi 1 1 (.univ 0)
    (.pi 1 0 (.pi 0 1 (.el (.bvar 0)) (.univ 0))
      (.pi 0 0 (.el (.bvar 1))
        (.pi 0 0 (.pi 0 0 (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0))) (eWApp cW 3 2))
          (eWApp cW 3 2))))

set_option backward.isDefEq.respectTransparency false in
lemma wSubPiTy_mem_ofType {χ : Type*} (I : Interpretation χ S) {Γ : S.CObj}
    {cW : χ} (hW : I.ax cW 1 h1len = some wWitness)
    {eA eB : SynthLean.Expr χ}
    {a : Γ.1 ⟶ U1.Tm} (ha : a ≫ U1.tp = wkU0 Γ.1) (hma : a ∈ I.ofTerm Γ 1 eA h1len)
    {b : Γ.1 ⟶ U1.Tm} (hb : b ≫ U1.tp = famPiTy (S.el h0lt a ha)) (hmb : b ∈ I.ofTerm Γ 1 eB h1len)
    {eA1 eB1 eA2 eB2 : SynthLean.Expr χ}
    (heA1 : eA.subst SynthLean.Expr.wk = eA1) (heB1 : eB.subst SynthLean.Expr.wk = eB1)
    (heA2 : eA1.subst SynthLean.Expr.wk = eA2) (heB2 : eB1.subst SynthLean.Expr.wk = eB2) :
    s0WSubPiTy (S.el h0lt a ha) (famTyOfTm (S.el h0lt a ha) b hb) ∈
      I.ofType (Γ.snoc h0len (S.el h0lt a ha)) 0
        (.pi 0 0 (.el (.app 0 (.univ 0) eB1 (.bvar 0)))
          (.el (.app 1 (.univ 0)
            (.app 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) (.univ 0))
              (.ax cW (wExpr χ)) eA2) eB2))) h0len := by
  let A : Γ.1 ⟶ U0.Ty := S.el h0lt a ha
  let ΓA : S.CObj := Γ.snoc h0len A
  let B : ΓA.1 ⟶ U0.Ty := famTyOfTm A b hb
  have hmb1 : U0.disp A ≫ b ∈ I.ofTerm ΓA 1 eB1 h1len := by
    have h := mem_ofTerm_wk I h0len (X := A) hmb
    rwa [heB1] at h
  have hb1_tp : (U0.disp A ≫ b) ≫ U1.tp = famPiTy (U0.disp A ≫ A) :=
    (Category.assoc ..).trans ((congrArg (U0.disp A ≫ ·) hb).trans (comp_famPiTy (U0.disp A) A _ rfl))
  have hB_eq : U0.sec (U0.disp A ≫ A) (U0.var A) (U0.var_tp A) ≫
      famTyOfTm (U0.disp A ≫ A) (U0.disp A ≫ b) hb1_tp = B := by
    have hcomp := comp_famTyOfTm (U0.disp A) A (U0.disp A ≫ A) rfl b hb
    have hsec_wk : U0.sec (U0.disp A ≫ A) (U0.var A) (U0.var_tp A) ≫
        U0.substWk (U0.disp A) A (U0.disp A ≫ A) rfl = 𝟙 (U0.ext A) := by
      apply (U0.disp_pullback A).hom_ext
      · rw [Category.assoc, substWk_var, sec_var, Category.id_comp]
      · rw [Category.assoc, substWk_disp, ← Category.assoc, sec_disp, Category.id_comp]
    rw [← hcomp, ← Category.assoc, hsec_wk, Category.id_comp]
  have hB_mem : B ∈ I.ofType ΓA 0 (.el (.app 0 (.univ 0) eB1 (.bvar 0))) h0len :=
    hB_eq ▸ famApp_mem_ofType I (Γ := ΓA) (U0.disp A ≫ A) hb1_tp hmb1 (U0.var_tp A) (bvar_zero_mem I h0len A)
  have hW0 : s0WTy A B ∈ I.ofType Γ 0
      (.el (.app 1 (.univ 0)
        (.app 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) (.univ 0))
          (.ax cW (wExpr χ)) eA) eB)) h0len :=
    wTy_mem_ofType I hW ha hma hb hmb
  have hW1 : U0.disp A ≫ s0WTy A B ∈ I.ofType ΓA 0
      (.el (.app 1 (.univ 0)
        (.app 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) (.univ 0))
          (.ax cW (wExpr χ)) eA1) eB1)) h0len :=
    mem_ofType_wk_eq I h0len h0len A hW0 (by
      simp only [SynthLean.Expr.subst, wExpr_subst_wk, heA1, heB1, SynthLean.Expr.up]; rfl)
  have hW2 : U0.disp B ≫ U0.disp A ≫ s0WTy A B ∈ I.ofType (ΓA.snoc h0len B) 0
      (.el (.app 1 (.univ 0)
        (.app 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) (.univ 0))
          (.ax cW (wExpr χ)) eA2) eB2)) h0len :=
    mem_ofType_wk_eq I h0len h0len B hW1 (by
      simp only [SynthLean.Expr.subst, wExpr_subst_wk, heA2, heB2, SynthLean.Expr.up]; rfl)
  dsimp only [s0WSubPiTy]
  exact pi_mem_ofType I h0len h0len (Γ := ΓA) B (U0.disp B ≫ U0.disp A ≫ s0WTy A B) hB_mem hW2

set_option backward.isDefEq.respectTransparency false in
lemma wSupWitness_mem_ofType {χ : Type*} (I : Interpretation χ S)
    {cW : χ} (hW : I.ax cW 1 h1len = some wWitness) :
    wSupWitness ≫ U1.tp ∈ I.ofType S.nilCObj 1 (wSupExpr cW) h1len := by
  rw [wSupWitness_tp]
  have hA1 : WA1 ∈ I.ofType W1 0 (.el (.bvar 0)) h0len :=
    el_mem_ofType I ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))
      (bvar_zero_mem I h1len (wkU0 W0.1))
  have hFam1 : WFam1 ∈ I.ofType W1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) h1len :=
    famPiTy_mem_ofType I WA1 hA1
  have hA2 : WA2 ∈ I.ofType W2 0 (.el (.bvar 1)) h0len :=
    mem_ofType_wk_eq I h1len h0len WFam1 hA1 rfl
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
        s0WTy A' (famTyOfTm A' (U1.var WFam1) hb') = WTy2 := by
      rintro _ rfl _; rfl
    rw [← haux _ hWA2_el (by rw [hWA2_el, U1.var_tp, comp_famPiTy (U1.disp WFam1) WA1 WA2 rfl])]
    exact wTy_mem_ofType I hW hvA2_tp hvA2 _ (bvar_zero_mem I h1len WFam1)
  let W3 : S.CObj := W2.snoc h0len WA2
  let WSub3 : W3.1 ⟶ U0.Ty := s0WSubPiTy WA2 WB2
  have hSubPi : WSub3 ∈
      I.ofType W3 0
        (.pi 0 0 (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0))) (eWApp cW 3 2)) h0len := by
    have haux : ∀ (A' : W2.1 ⟶ U0.Ty) (hA' : A' = WA2)
        (hb' : U1.var WFam1 ≫ U1.tp = famPiTy A'),
        (s0WSubPiTy A' (famTyOfTm A' (U1.var WFam1) hb') ∈
          I.ofType (W2.snoc h0len A') 0
            (.pi 0 0 (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0))) (eWApp cW 3 2)) h0len) →
        (WSub3 ∈
          I.ofType W3 0
            (.pi 0 0 (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0))) (eWApp cW 3 2)) h0len) := by
      rintro _ rfl _ h; exact h
    refine haux _ hWA2_el (by rw [hWA2_el, U1.var_tp, comp_famPiTy (U1.disp WFam1) WA1 WA2 rfl]) ?_
    exact wSubPiTy_mem_ofType I hW hvA2_tp hvA2 _ (bvar_zero_mem I h1len WFam1) rfl rfl rfl rfl
  have hWTy3 : U0.disp WA2 ≫ WTy2 ∈ I.ofType W3 0 (eWApp cW 2 1) h0len :=
    mem_ofType_wk_eq I h0len h0len WA2 hWTy2 (eWApp_subst_wk cW 1 0)
  have hWTy4 : U0.disp WSub3 ≫ U0.disp WA2 ≫ WTy2 ∈
      I.ofType (W3.snoc h0len WSub3) 0 (eWApp cW 3 2) h0len :=
    mem_ofType_wk_eq I h0len h0len WSub3 hWTy3 (eWApp_subst_wk cW 2 1)
  exact pi_mem_ofType I h1len h1len (wkU0 W0.1)
    (P10.Pi (P00.Pi (P00.Pi (U0.disp WSub3 ≫ U0.disp WA2 ≫ WTy2))))
    (wkU0_mem_ofType I)
    (pi_mem_ofType I h1len h0len WFam1
      (P00.Pi (P00.Pi (U0.disp WSub3 ≫ U0.disp WA2 ≫ WTy2)))
      hFam1
      (pi_mem_ofType I h0len h0len WA2
        (P00.Pi (U0.disp WSub3 ≫ U0.disp WA2 ≫ WTy2))
        hA2
        (pi_mem_ofType I h0len h0len WSub3
          (U0.disp WSub3 ≫ U0.disp WA2 ≫ WTy2)
          hSubPi hWTy4)))

end

end GroupoidModel.SetModel.WTypeBridge

end
