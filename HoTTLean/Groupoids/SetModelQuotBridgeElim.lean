module

public import HoTTLean.Groupoids.SetModelQuotBridge

/-!
# Semantic Witnesses & Bridges for `SetQuot.sound`, `SetQuot.rec₀`, `SetQuot.rec₀_mk`, `SetQuot.indProp`

Completes the semantic witnesses in `GroupoidModel.SetModel.uHomSeq` for the remaining 4
set-quotient axioms (`SetQuot.sound`, `SetQuot.rec₀`, `SetQuot.rec₀_mk`, `SetQuot.indProp`),
and proves `Interpretation.ofType` membership lemmas matching their syntactic normal forms.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory ChosenTerminal
open Model.UnstructuredUniverse Interpretation
open GroupoidModel GroupoidModel.SetModel GroupoidModel.SetModel.TruncQuot
open GroupoidModel.SetModel.CircleBridge GroupoidModel.SetModel.TruncBridge
open GroupoidModel.SetModel.QuotBridge

namespace GroupoidModel.SetModel.QuotBridge

@[expose] public section

/-! ## Shared `S[0]`-typed aliases & helpers -/

def s0QuotRec {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty)
    (R : U0.ext (U0.disp A ≫ A) ⟶ U0.Ty) (B : Γ ⟶ U0.Ty)
    (f : U0.ext A ⟶ U0.Tm) (hf : f ≫ U0.tp = U0.disp A ≫ B)
    (h : U0.ext R ⟶ U0.Tm)
    (hh : h ≫ U0.tp =
      I0.Id (U0.disp R ≫ U0.disp (U0.disp A ≫ A) ≫ f)
        (U0.disp R ≫ U0.substWk (U0.disp A) A (U0.disp A ≫ A) rfl ≫ f)
        (quot_mkA_tp A R B f hf) (quot_mkB_tp A R B f hf)) :
    U0.ext (s0QuotTy A R) ⟶ U0.Tm :=
  quotRec A R B f hf h hh

lemma s0QuotRec_tp {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty)
    (R : U0.ext (U0.disp A ≫ A) ⟶ U0.Ty) (B : Γ ⟶ U0.Ty)
    (f : U0.ext A ⟶ U0.Tm) (hf : f ≫ U0.tp = U0.disp A ≫ B)
    (h : U0.ext R ⟶ U0.Tm)
    (hh : h ≫ U0.tp =
      I0.Id (U0.disp R ≫ U0.disp (U0.disp A ≫ A) ≫ f)
        (U0.disp R ≫ U0.substWk (U0.disp A) A (U0.disp A ≫ A) rfl ≫ f)
        (quot_mkA_tp A R B f hf) (quot_mkB_tp A R B f hf)) :
    s0QuotRec A R B f hf h hh ≫ U0.tp = U0.disp (s0QuotTy A R) ≫ B :=
  quotRec_tp A R B f hf h hh

def s0QuotRecMk {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty)
    (R : U0.ext (U0.disp A ≫ A) ⟶ U0.Ty) (B : Γ ⟶ U0.Ty)
    (f : U0.ext A ⟶ U0.Tm) (hf : f ≫ U0.tp = U0.disp A ≫ B)
    (h : U0.ext R ⟶ U0.Tm)
    (hh : h ≫ U0.tp =
      I0.Id (U0.disp R ≫ U0.disp (U0.disp A ≫ A) ≫ f)
        (U0.disp R ≫ U0.substWk (U0.disp A) A (U0.disp A ≫ A) rfl ≫ f)
        (quot_mkA_tp A R B f hf) (quot_mkB_tp A R B f hf)) :
    U0.ext A ⟶ U0.Tm :=
  quotRecMk A R B f hf h hh

lemma s0QuotRecMk_tp {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty)
    (R : U0.ext (U0.disp A ≫ A) ⟶ U0.Ty) (B : Γ ⟶ U0.Ty)
    (f : U0.ext A ⟶ U0.Tm) (hf : f ≫ U0.tp = U0.disp A ≫ B)
    (h : U0.ext R ⟶ U0.Tm)
    (hh : h ≫ U0.tp =
      I0.Id (U0.disp R ≫ U0.disp (U0.disp A ≫ A) ≫ f)
        (U0.disp R ≫ U0.substWk (U0.disp A) A (U0.disp A ≫ A) rfl ≫ f)
        (quot_mkA_tp A R B f hf) (quot_mkB_tp A R B f hf)) :
    s0QuotRecMk A R B f hf h hh ≫ U0.tp =
      I0.Id (U0.substCons (U0.disp A) (s0QuotTy A R) (s0QuotMk A R) (s0QuotMk_tp A R) ≫
              s0QuotRec A R B f hf h hh) f
        (by rw [Category.assoc, s0QuotRec_tp, ← Category.assoc, substCons_disp]) hf :=
  discreteIdInh_tp ..

def s0QuotIndProp {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty)
    (R : U0.ext (U0.disp A ≫ A) ⟶ U0.Ty) (P : U0.ext (s0QuotTy A R) ⟶ U0.Ty)
    (hP : U0.ext (U0.disp P ≫ P) ⟶ U0.Tm)
    (hhP : hP ≫ U0.tp =
      I0.Id (U0.disp (U0.disp P ≫ P) ≫ U0.var P) (U0.var (U0.disp P ≫ P))
        (by rw [Category.assoc, U0.var_tp]) (U0.var_tp (U0.disp P ≫ P)))
    (f : U0.ext A ⟶ U0.Tm)
    (hf : f ≫ U0.tp = U0.substCons (U0.disp A) (s0QuotTy A R) (s0QuotMk A R) (s0QuotMk_tp A R) ≫ P) :
    U0.ext (s0QuotTy A R) ⟶ U0.Tm :=
  quotIndProp A R P hP hhP f hf

lemma s0QuotIndProp_tp {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty)
    (R : U0.ext (U0.disp A ≫ A) ⟶ U0.Ty) (P : U0.ext (s0QuotTy A R) ⟶ U0.Ty)
    (hP : U0.ext (U0.disp P ≫ P) ⟶ U0.Tm)
    (hhP : hP ≫ U0.tp =
      I0.Id (U0.disp (U0.disp P ≫ P) ≫ U0.var P) (U0.var (U0.disp P ≫ P))
        (by rw [Category.assoc, U0.var_tp]) (U0.var_tp (U0.disp P ≫ P)))
    (f : U0.ext A ⟶ U0.Tm)
    (hf : f ≫ U0.tp = U0.substCons (U0.disp A) (s0QuotTy A R) (s0QuotMk A R) (s0QuotMk_tp A R) ≫ P) :
    s0QuotIndProp A R P hP hhP f hf ≫ U0.tp = P :=
  quotIndProp_tp A R P hP hhP f hf

/-- Syntactic helper for `SetQuot eA eR`. -/
def eQuot {χ : Type*} (cQuot : χ) (eA eR : SynthLean.Expr χ) : SynthLean.Expr χ :=
  .el (.app 1 (.univ 0)
    (.app 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.univ 0))
      (.ax cQuot (quotExpr χ)) eA) eR)

/-- Syntactic helper for `SetQuot.mk eA eR ex`. -/
def eQuotMk {χ : Type*} (cQuot cQuotMk : χ) (eA eR ex : SynthLean.Expr χ) : SynthLean.Expr χ :=
  let eQ_mk2 : SynthLean.Expr χ :=
    .pi 1 0 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0)))
      (.pi 0 0 (.el (.bvar 1)) (eQuot cQuot (.bvar 2) (.bvar 1)))
  let eQ_mk1 : SynthLean.Expr χ :=
    .pi 0 0 (.el (eA.subst SynthLean.Expr.wk))
      (eQuot cQuot ((eA.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) (.bvar 1))
  let eQ_wk : SynthLean.Expr χ :=
    eQuot cQuot (eA.subst SynthLean.Expr.wk) (eR.subst SynthLean.Expr.wk)
  .app 0 eQ_wk
    (.app 1 eQ_mk1
      (.app 1 eQ_mk2 (.ax cQuotMk (quotMkExpr cQuot)) eA) eR) ex

/-- Evaluating `SetQuot.mk A R x` produces `U0.sec A x hx ≫ s0QuotMk A R`. -/
lemma quotMkApp_mem_ofTerm {χ : Type*} (I : Interpretation χ S) {Γ : S.CObj}
    {cQuot cQuotMk : χ}
    (hQuot : I.ax cQuot 1 h1len = some quotWitness)
    (hQuotMk : I.ax cQuotMk 1 h1len = some quotMkWitness)
    {eA eR ex : SynthLean.Expr χ}
    {a : Γ.1 ⟶ U1.Tm} (ha : a ≫ U1.tp = wkU0 Γ.1) (hma : a ∈ I.ofTerm Γ 1 eA h1len)
    {r : Γ.1 ⟶ U1.Tm} (hr : r ≫ U1.tp = relPiTy (S.el h0lt a ha)) (hmr : r ∈ I.ofTerm Γ 1 eR h1len)
    {x : Γ.1 ⟶ U0.Tm} (hx : x ≫ U0.tp = S.el h0lt a ha) (hmx : x ∈ I.ofTerm Γ 0 ex h0len) :
    U0.sec (S.el h0lt a ha) x hx ≫ s0QuotMk (S.el h0lt a ha) (relTyOfTm (S.el h0lt a ha) r hr) ∈
      I.ofTerm Γ 0 (eQuotMk cQuot cQuotMk eA eR ex) h0len := by
  let A : Γ.1 ⟶ U0.Ty := S.el h0lt a ha
  let R : U0.ext (U0.disp A ≫ A) ⟶ U0.Ty := relTyOfTm A r hr
  let Q : Γ.1 ⟶ U0.Ty := s0QuotTy A R
  let σ : Γ.1 ⟶ Q0.1 := isTerminal.from Γ.1
  let Γ1 : S.CObj := Γ.snoc h1len (wkU0 Γ.1)
  let wkσ1 : Γ1.1 ⟶ Q1.1 := U1.substWk σ (wkU0 Q0.1) (wkU0 Γ.1) ((S.homSucc 0 h0lt).comp_wkU σ)
  let A1 : Γ1.1 ⟶ U0.Ty := S.el h0lt (U1.var (wkU0 Γ.1)) ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))
  have hwk1_A : wkσ1 ≫ QA1 = A1 :=
    (S.comp_el h0lt wkσ1 (U1.var (wkU0 Q0.1)) _).trans <| by
      have hvar : wkσ1 ≫ U1.var (wkU0 Q0.1) = U1.var (wkU0 Γ.1) := substWk_var ..
      have haux : ∀ (t : Γ1.1 ⟶ U1.Tm) (ht : t ≫ U1.tp = wkU0 Γ1.1) (heq : t = U1.var (wkU0 Γ.1)),
          S.el h0lt t ht = A1 := by rintro _ _ rfl; rfl
      exact haux _ _ hvar
  have hwk1_rel : wkσ1 ≫ QRel1 = relPiTy A1 := comp_relPiTy wkσ1 QA1 A1 hwk1_A
  let Γ2 : S.CObj := Γ1.snoc h1len (relPiTy A1)
  let wkσ2 : Γ2.1 ⟶ Q2.1 := U1.substWk wkσ1 QRel1 (relPiTy A1) hwk1_rel
  let A2 : Γ2.1 ⟶ U0.Ty := U1.disp (relPiTy A1) ≫ A1
  have hwk2_A : wkσ2 ≫ QA2 = A2 :=
    (Category.assoc wkσ2 (U1.disp QRel1) QA1).symm.trans <|
      (congrArg (· ≫ QA1) (substWk_disp ..)).trans <|
        (Category.assoc (U1.disp (relPiTy A1)) wkσ1 QA1).trans <|
          congrArg (U1.disp (relPiTy A1) ≫ ·) hwk1_A
  let R2 : U0.ext (U0.disp A2 ≫ A2) ⟶ U0.Ty :=
    relTyOfTm A2 (U1.var (relPiTy A1)) ((U1.var_tp _).trans (comp_relPiTy (U1.disp (relPiTy A1)) A1 A2 rfl))
  have hwk2_R : U0.substWk (U0.substWk wkσ2 QA2 A2 hwk2_A) (U0.disp QA2 ≫ QA2) (U0.disp A2 ≫ A2)
      (by rw [← Category.assoc, substWk_disp, Category.assoc, hwk2_A]) ≫ QR2 = R2 := by
    refine (comp_relTyOfTm wkσ2 QA2 A2 hwk2_A (U1.var QRel1) _).trans ?_
    have hvar : wkσ2 ≫ U1.var QRel1 = U1.var (relPiTy A1) := substWk_var ..
    have haux : ∀ (t₁ t₂ : Γ2.1 ⟶ U1.Tm) (ht : t₁ = t₂)
        (ht₁ : t₁ ≫ U1.tp = relPiTy A2) (ht₂ : t₂ ≫ U1.tp = relPiTy A2),
        relTyOfTm A2 t₁ ht₁ = relTyOfTm A2 t₂ ht₂ := by rintro _ _ rfl _ _; rfl
    exact haux _ _ hvar _ _
  let Q2ty : Γ2.1 ⟶ U0.Ty := s0QuotTy A2 R2
  have hwk2_Q : wkσ2 ≫ QTy2 = Q2ty := s0Comp_quotTy wkσ2 QA2 QR2 A2 hwk2_A R2 hwk2_R
  have hwk2_Pi : wkσ2 ≫ P00.Pi (U0.disp QA2 ≫ QTy2) = P00.Pi (U0.disp A2 ≫ Q2ty) :=
    (P00.Pi_comp wkσ2 (A := QA2) (σA := A2) (B := U0.disp QA2 ≫ QTy2) (eq := hwk2_A)).symm.trans <|
      congrArg P00.Pi <|
        (Category.assoc (U0.substWk wkσ2 QA2 A2 hwk2_A) (U0.disp QA2) QTy2).symm.trans <|
          (congrArg (· ≫ QTy2) (substWk_disp ..)).trans <|
            (Category.assoc (U0.disp A2) wkσ2 QTy2).trans <|
              congrArg (U0.disp A2 ≫ ·) hwk2_Q
  have hwk1_Pi : wkσ1 ≫ P10.Pi (P00.Pi (U0.disp QA2 ≫ QTy2)) = P10.Pi (P00.Pi (U0.disp A2 ≫ Q2ty)) :=
    (P10.Pi_comp wkσ1 (A := QRel1) (σA := relPiTy A1) (B := P00.Pi (U0.disp QA2 ≫ QTy2)) (eq := hwk1_rel)).symm.trans <|
      congrArg P10.Pi hwk2_Pi
  have hwf1 : (σ ≫ quotMkWitness) ≫ U1.tp = P11.Pi (P10.Pi (P00.Pi (U0.disp A2 ≫ Q2ty))) :=
    (Category.assoc σ quotMkWitness U1.tp).trans <|
      (congrArg (σ ≫ ·) quotMkWitness_tp).trans <|
        (P11.Pi_comp σ (A := wkU0 Q0.1) (σA := wkU0 Γ.1) (B := P10.Pi (P00.Pi (U0.disp QA2 ≫ QTy2)))
          (eq := (S.homSucc 0 h0lt).comp_wkU σ)).symm.trans <|
          congrArg P11.Pi hwk1_Pi
  -- Membership of `P10.Pi (P00.Pi (U0.disp A2 ≫ Q2ty))` in `Γ1`
  have hA1_mem : A1 ∈ I.ofType Γ1 0 (.el (.bvar 0)) h0len :=
    el_mem_ofType I ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _)) (bvar_zero_mem I h1len (wkU0 Γ.1))
  have hRel1_mem : relPiTy A1 ∈ I.ofType Γ1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) h1len :=
    relPiTy_mem_ofType I A1 hA1_mem rfl
  have hA2_mem : A2 ∈ I.ofType Γ2 0 (.el (.bvar 1)) h0len :=
    mem_ofType_wk_eq I h1len h0len (relPiTy A1) hA1_mem rfl
  have hvA2_mem : U1.disp (relPiTy A1) ≫ U1.var (wkU0 Γ.1) ∈ I.ofTerm Γ2 1 (.bvar 1) h1len :=
    bvar_succ_mem I h1len h1len (relPiTy A1) (bvar_zero_mem I h1len (wkU0 Γ.1))
  have hvA2_tp : (U1.disp (relPiTy A1) ≫ U1.var (wkU0 Γ.1)) ≫ U1.tp = wkU0 Γ2.1 :=
    (Category.assoc ..).trans <|
      (congrArg (U1.disp (relPiTy A1) ≫ ·) ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))).trans
        ((S.homSucc 0 h0lt).comp_wkU _)
  have hA2_el : S.el h0lt (U1.disp (relPiTy A1) ≫ U1.var (wkU0 Γ.1)) hvA2_tp = A2 :=
    (S.comp_el h0lt (U1.disp (relPiTy A1)) (U1.var (wkU0 Γ.1)) _).symm
  have hQ2_mem : Q2ty ∈ I.ofType Γ2 0 (eQuot cQuot (.bvar 1) (.bvar 0)) h0len := by
    have haux : ∀ (A' : Γ2.1 ⟶ U0.Ty) (hA' : A' = A2)
        (hr' : U1.var (relPiTy A1) ≫ U1.tp = relPiTy A'),
        s0QuotTy A' (relTyOfTm A' (U1.var (relPiTy A1)) hr') = Q2ty := by rintro _ rfl _; rfl
    rw [← haux _ hA2_el (((U1.var_tp (relPiTy A1)).trans (comp_relPiTy (U1.disp (relPiTy A1)) A1 A2 rfl)).trans (congrArg relPiTy hA2_el.symm))]
    exact quotTy_mem_ofType I hQuot hvA2_tp hvA2_mem _ (bvar_zero_mem I h1len (relPiTy A1))
  have hQ2_wk_mem : U0.disp A2 ≫ Q2ty ∈ I.ofType (Γ2.snoc h0len A2) 0 (eQuot cQuot (.bvar 2) (.bvar 1)) h0len :=
    mem_ofType_wk_eq I h0len h0len A2 hQ2_mem
      (by simp only [eQuot, SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk,
        SynthLean.Expr.snoc, SynthLean.Expr.ofRen, SynthLean.Expr.rename, Function.comp, quotExpr])
  have hB1_mem : P10.Pi (P00.Pi (U0.disp A2 ≫ Q2ty)) ∈
      I.ofType Γ1 1
        (.pi 1 0 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0)))
          (.pi 0 0 (.el (.bvar 1)) (eQuot cQuot (.bvar 2) (.bvar 1)))) h1len :=
    I.mem_ofType_pi.2 ⟨rfl, relPiTy A1, hRel1_mem, P00.Pi (U0.disp A2 ≫ Q2ty),
      I.mem_ofType_pi.2 ⟨rfl, A2, hA2_mem, U0.disp A2 ≫ Q2ty, hQ2_wk_mem, rfl⟩, rfl⟩
  -- Step 1: `app1 = quotMkWitness a`
  let app1 := P11.app (P10.Pi (P00.Pi (U0.disp A2 ≫ Q2ty))) (σ ≫ quotMkWitness) hwf1 a ha
  have happ1_mem := app_mem_ofTerm I h1len h1len hwf1 ha hB1_mem
    (ax_mem_ofTerm I h1len (eT := quotMkExpr cQuot) hQuotMk) hma
  have hsecA : U1.sec (wkU0 Γ.1) a ha ≫ A1 = A :=
    (S.comp_el h0lt (U1.sec (wkU0 Γ.1) a ha) (U1.var (wkU0 Γ.1)) _).trans <| by
      have hvar : U1.sec (wkU0 Γ.1) a ha ≫ U1.var (wkU0 Γ.1) = a := sec_var ..
      have haux : ∀ (t : Γ.1 ⟶ U1.Tm) (ht : t ≫ U1.tp = wkU0 Γ.1) (heq : t = a),
          S.el h0lt t ht = A := by rintro _ _ rfl; rfl
      exact haux _ _ hvar
  have hsecRel : U1.sec (wkU0 Γ.1) a ha ≫ relPiTy A1 = relPiTy A :=
    comp_relPiTy (U1.sec (wkU0 Γ.1) a ha) A1 A hsecA
  let Γr : S.CObj := Γ.snoc h1len (relPiTy A)
  let wkSec : Γr.1 ⟶ Γ2.1 := U1.substWk (U1.sec (wkU0 Γ.1) a ha) (relPiTy A1) (relPiTy A) hsecRel
  let Ar : Γr.1 ⟶ U0.Ty := U1.disp (relPiTy A) ≫ A
  have hwkSec_A : wkSec ≫ A2 = Ar :=
    (Category.assoc wkSec (U1.disp (relPiTy A1)) A1).symm.trans <|
      (congrArg (· ≫ A1) (substWk_disp ..)).trans <|
        (Category.assoc (U1.disp (relPiTy A)) (U1.sec (wkU0 Γ.1) a ha) A1).trans <|
          congrArg (U1.disp (relPiTy A) ≫ ·) hsecA
  let Rr : U0.ext (U0.disp Ar ≫ Ar) ⟶ U0.Ty :=
    relTyOfTm Ar (U1.var (relPiTy A)) ((U1.var_tp _).trans (comp_relPiTy (U1.disp (relPiTy A)) A Ar rfl))
  have hwkSec_R : U0.substWk (U0.substWk wkSec A2 Ar hwkSec_A) (U0.disp A2 ≫ A2) (U0.disp Ar ≫ Ar)
      (by rw [← Category.assoc, substWk_disp, Category.assoc, hwkSec_A]) ≫ R2 = Rr := by
    refine (comp_relTyOfTm wkSec A2 Ar hwkSec_A (U1.var (relPiTy A1)) _).trans ?_
    have hvar : wkSec ≫ U1.var (relPiTy A1) = U1.var (relPiTy A) := substWk_var ..
    have haux : ∀ (t₁ t₂ : Γr.1 ⟶ U1.Tm) (ht : t₁ = t₂)
        (ht₁ : t₁ ≫ U1.tp = relPiTy Ar) (ht₂ : t₂ ≫ U1.tp = relPiTy Ar),
        relTyOfTm Ar t₁ ht₁ = relTyOfTm Ar t₂ ht₂ := by rintro _ _ rfl _ _; rfl
    exact haux _ _ hvar _ _
  let Qr : Γr.1 ⟶ U0.Ty := s0QuotTy Ar Rr
  have hwkSec_Q : wkSec ≫ Q2ty = Qr := s0Comp_quotTy wkSec A2 R2 Ar hwkSec_A Rr hwkSec_R
  have happ1_tp : app1 ≫ U1.tp = P10.Pi (P00.Pi (U0.disp Ar ≫ Qr)) :=
    (P11.app_tp ..).trans <|
      (P10.Pi_comp (U1.sec (wkU0 Γ.1) a ha) (A := relPiTy A1) (σA := relPiTy A)
        (B := P00.Pi (U0.disp A2 ≫ Q2ty)) (eq := hsecRel)).symm.trans <|
        congrArg P10.Pi <|
          (P00.Pi_comp wkSec (A := A2) (σA := Ar) (B := U0.disp A2 ≫ Q2ty) (eq := hwkSec_A)).symm.trans <|
            congrArg P00.Pi <|
              (Category.assoc (U0.substWk wkSec A2 Ar hwkSec_A) (U0.disp A2) Q2ty).symm.trans <|
                (congrArg (· ≫ Q2ty) (substWk_disp ..)).trans <|
                  (Category.assoc (U0.disp Ar) wkSec Q2ty).trans <|
                    congrArg (U0.disp Ar ≫ ·) hwkSec_Q
  -- Membership of `P00.Pi (U0.disp Ar ≫ Qr)` in `Γr`
  have ha_wk_mem : U1.disp (relPiTy A) ≫ a ∈ I.ofTerm Γr 1 (eA.subst SynthLean.Expr.wk) h1len :=
    I.mem_ofTerm_wk h1len (X := relPiTy A) hma
  have ha_wk_tp : (U1.disp (relPiTy A) ≫ a) ≫ U1.tp = wkU0 Γr.1 :=
    (Category.assoc ..).trans ((congrArg (U1.disp (relPiTy A) ≫ ·) ha).trans ((S.homSucc 0 h0lt).comp_wkU _))
  have hAr_el : S.el h0lt (U1.disp (relPiTy A) ≫ a) ha_wk_tp = Ar :=
    (S.comp_el h0lt (U1.disp (relPiTy A)) a ha).symm
  have hAr_mem : Ar ∈ I.ofType Γr 0 (.el (eA.subst SynthLean.Expr.wk)) h0len := by
    rw [← hAr_el]; exact el_mem_ofType I ha_wk_tp ha_wk_mem
  have hQr_mem : Qr ∈ I.ofType Γr 0 (eQuot cQuot (eA.subst SynthLean.Expr.wk) (.bvar 0)) h0len := by
    have haux : ∀ (A' : Γr.1 ⟶ U0.Ty) (hA' : A' = Ar)
        (hr' : U1.var (relPiTy A) ≫ U1.tp = relPiTy A'),
        s0QuotTy A' (relTyOfTm A' (U1.var (relPiTy A)) hr') = Qr := by rintro _ rfl _; rfl
    rw [← haux _ hAr_el (((U1.var_tp (relPiTy A)).trans (comp_relPiTy (U1.disp (relPiTy A)) A Ar rfl)).trans (congrArg relPiTy hAr_el.symm))]
    exact quotTy_mem_ofType I hQuot ha_wk_tp ha_wk_mem _ (bvar_zero_mem I h1len (relPiTy A))
  have hQr_wk_mem : U0.disp Ar ≫ Qr ∈
      I.ofType (Γr.snoc h0len Ar) 0
        (eQuot cQuot ((eA.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) (.bvar 1)) h0len :=
    mem_ofType_wk_eq I h0len h0len Ar hQr_mem
      (by simp only [eQuot, SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk,
        SynthLean.Expr.snoc, SynthLean.Expr.ofRen, SynthLean.Expr.rename, Function.comp, quotExpr])
  have hB2_mem : P00.Pi (U0.disp Ar ≫ Qr) ∈
      I.ofType Γr 0
        (.pi 0 0 (.el (eA.subst SynthLean.Expr.wk))
          (eQuot cQuot ((eA.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) (.bvar 1))) h0len :=
    I.mem_ofType_pi.2 ⟨rfl, Ar, hAr_mem, U0.disp Ar ≫ Qr, hQr_wk_mem, rfl⟩
  -- Step 2: `app2 = (quotMkWitness a) r`
  let app2 := P10.app (P00.Pi (U0.disp Ar ≫ Qr)) app1 happ1_tp r hr
  have happ2_mem := app_mem_ofTerm I h1len h0len happ1_tp hr hB2_mem happ1_mem hmr
  have hsecr_A : U1.sec (relPiTy A) r hr ≫ Ar = A :=
    (Category.assoc (U1.sec (relPiTy A) r hr) (U1.disp (relPiTy A)) A).symm.trans <|
      (congrArg (· ≫ A) (sec_disp ..)).trans (Category.id_comp A)
  have hsecr_R : U0.substWk (U0.substWk (U1.sec (relPiTy A) r hr) Ar A hsecr_A) (U0.disp Ar ≫ Ar) (U0.disp A ≫ A)
      ((Category.assoc ..).symm.trans <| (congrArg (· ≫ Ar) (substWk_disp ..)).trans <|
        (Category.assoc ..).trans (congrArg (U0.disp A ≫ ·) hsecr_A)) ≫ Rr = R := by
    refine (comp_relTyOfTm (U1.sec (relPiTy A) r hr) Ar A hsecr_A (U1.var (relPiTy A)) _).trans ?_
    have hvar : U1.sec (relPiTy A) r hr ≫ U1.var (relPiTy A) = r := sec_var ..
    have haux : ∀ (t₁ t₂ : Γ.1 ⟶ U1.Tm) (ht : t₁ = t₂)
        (ht₁ : t₁ ≫ U1.tp = relPiTy A) (ht₂ : t₂ ≫ U1.tp = relPiTy A),
        relTyOfTm A t₁ ht₁ = relTyOfTm A t₂ ht₂ := by rintro _ _ rfl _ _; rfl
    exact haux _ _ hvar _ _
  have hsecr_Q : U1.sec (relPiTy A) r hr ≫ Qr = Q := s0Comp_quotTy (U1.sec (relPiTy A) r hr) Ar Rr A hsecr_A R hsecr_R
  have happ2_tp : app2 ≫ U0.tp = P00.Pi (U0.disp A ≫ Q) :=
    (P10.app_tp ..).trans <|
      (P00.Pi_comp (U1.sec (relPiTy A) r hr) (A := Ar) (σA := A) (B := U0.disp Ar ≫ Qr) (eq := hsecr_A)).symm.trans <|
        congrArg P00.Pi <|
          (Category.assoc (U0.substWk (U1.sec (relPiTy A) r hr) Ar A hsecr_A) (U0.disp Ar) Qr).symm.trans <|
            (congrArg (· ≫ Qr) (substWk_disp ..)).trans <|
              (Category.assoc (U0.disp A) (U1.sec (relPiTy A) r hr) Qr).trans <|
                congrArg (U0.disp A ≫ ·) hsecr_Q
  -- Step 3: `app3 = ((quotMkWitness a) r) x`
  have hQ_mem : Q ∈ I.ofType Γ 0 (eQuot cQuot eA eR) h0len := quotTy_mem_ofType I hQuot ha hma hr hmr
  have hQ_wk_mem : U0.disp A ≫ Q ∈
      I.ofType (Γ.snoc h0len A) 0 (eQuot cQuot (eA.subst SynthLean.Expr.wk) (eR.subst SynthLean.Expr.wk)) h0len :=
    mem_ofType_wk_eq I h0len h0len A hQ_mem
      (by simp only [eQuot, SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk,
        SynthLean.Expr.snoc, SynthLean.Expr.rename, Function.comp, quotExpr])
  let app3 := P00.app (U0.disp A ≫ Q) app2 happ2_tp x hx
  have happ3_mem := app_mem_ofTerm I h0len h0len happ2_tp hx hQ_wk_mem happ2_mem hmx
  -- Beta-reduce `app3` to `U0.sec A x hx ≫ s0QuotMk A R`
  have happ2_eq : app2 = P00.lam (U0.disp A ≫ Q) (s0QuotMk A R) (s0QuotMk_tp A R) := by
    -- Pull `quotMkWitness` along `σ`, then apply `a` and `r`
    have hmk2 : U0.substWk wkσ2 QA2 A2 hwk2_A ≫ s0QuotMk QA2 QR2 = s0QuotMk A2 R2 :=
      s0Comp_quotMk wkσ2 QA2 QR2 A2 hwk2_A R2 hwk2_R
    have hlam2 : wkσ2 ≫ P00.lam (U0.disp QA2 ≫ QTy2) (s0QuotMk QA2 QR2) (s0QuotMk_tp QA2 QR2) =
        P00.lam (U0.disp A2 ≫ Q2ty) (s0QuotMk A2 R2) (s0QuotMk_tp A2 R2) := by
      have hl := P00.lam_comp wkσ2 (U0.disp QA2 ≫ QTy2) (s0QuotMk QA2 QR2) (s0QuotMk_tp QA2 QR2)
        (σA := A2) (eq := hwk2_A)
      refine hl.symm.trans ?_
      have haux : ∀ (B₁ B₂ : U0.ext A2 ⟶ U0.Ty) (hB : B₁ = B₂)
          (t₁ t₂ : U0.ext A2 ⟶ U0.Tm) (ht : t₁ = t₂)
          (ht₁ : t₁ ≫ U0.tp = B₁) (ht₂ : t₂ ≫ U0.tp = B₂),
          P00.lam B₁ t₁ ht₁ = P00.lam B₂ t₂ ht₂ := by rintro _ _ rfl _ _ rfl _ _; rfl
      exact haux _ _
        ((Category.assoc (U0.substWk wkσ2 QA2 A2 hwk2_A) (U0.disp QA2) QTy2).symm.trans <|
          (congrArg (· ≫ QTy2) (substWk_disp ..)).trans <|
            (Category.assoc (U0.disp A2) wkσ2 QTy2).trans (congrArg (U0.disp A2 ≫ ·) hwk2_Q))
        _ _ hmk2 _ _
    have hlam1 : σ ≫ quotMkWitness =
        P11.lam (P10.Pi (P00.Pi (U0.disp A2 ≫ Q2ty)))
          (P10.lam (P00.Pi (U0.disp A2 ≫ Q2ty))
            (P00.lam (U0.disp A2 ≫ Q2ty) (s0QuotMk A2 R2) (s0QuotMk_tp A2 R2)) (P00.lam_tp ..))
          (P10.lam_tp ..) := by
      unfold quotMkWitness
      have hl1 := P11.lam_comp σ (P10.Pi (P00.Pi (U0.disp QA2 ≫ QTy2)))
        (P10.lam (P00.Pi (U0.disp QA2 ≫ QTy2))
          (P00.lam (U0.disp QA2 ≫ QTy2) (s0QuotMk QA2 QR2) (s0QuotMk_tp QA2 QR2)) (P00.lam_tp ..))
        (P10.lam_tp ..) (σA := wkU0 Γ.1) (eq := (S.homSucc 0 h0lt).comp_wkU σ)
      refine hl1.symm.trans ?_
      have hl2 := P10.lam_comp wkσ1 (P00.Pi (U0.disp QA2 ≫ QTy2))
        (P00.lam (U0.disp QA2 ≫ QTy2) (s0QuotMk QA2 QR2) (s0QuotMk_tp QA2 QR2)) (P00.lam_tp ..)
        (σA := relPiTy A1) (eq := hwk1_rel)
      have haux1 : ∀ (B₁ B₂ : Γ1.1 ⟶ U1.Ty) (hB : B₁ = B₂)
          (t₁ t₂ : Γ1.1 ⟶ U1.Tm) (ht : t₁ = t₂)
          (ht₁ : t₁ ≫ U1.tp = B₁) (ht₂ : t₂ ≫ U1.tp = B₂),
          P11.lam B₁ t₁ ht₁ = P11.lam B₂ t₂ ht₂ := by rintro _ _ rfl _ _ rfl _ _; rfl
      refine haux1 _ _ hwk1_Pi _ _ (hl2.symm.trans ?_) _ _
      have haux2 : ∀ (C₁ C₂ : Γ2.1 ⟶ U0.Ty) (hC : C₁ = C₂)
          (u₁ u₂ : Γ2.1 ⟶ U0.Tm) (hu : u₁ = u₂)
          (hu₁ : u₁ ≫ U0.tp = C₁) (hu₂ : u₂ ≫ U0.tp = C₂),
          P10.lam C₁ u₁ hu₁ = P10.lam C₂ u₂ hu₂ := by rintro _ _ rfl _ _ rfl _ _; rfl
      exact haux2 _ _ hwk2_Pi _ _ hlam2 _ _
    have happ1_eq : app1 = P10.lam (P00.Pi (U0.disp Ar ≫ Qr))
        (P00.lam (U0.disp Ar ≫ Qr) (s0QuotMk Ar Rr) (s0QuotMk_tp Ar Rr)) (P00.lam_tp ..) := by
      have hβ1 : app1 = U1.sec (wkU0 Γ.1) a ha ≫
          P10.lam (P00.Pi (U0.disp A2 ≫ Q2ty))
            (P00.lam (U0.disp A2 ≫ Q2ty) (s0QuotMk A2 R2) (s0QuotMk_tp A2 R2)) (P00.lam_tp ..) := by
        dsimp only [app1, PolymorphicPi.app]
        have hun := P11.unLam_lam (P10.Pi (P00.Pi (U0.disp A2 ≫ Q2ty)))
          (P10.lam (P00.Pi (U0.disp A2 ≫ Q2ty))
            (P00.lam (U0.disp A2 ≫ Q2ty) (s0QuotMk A2 R2) (s0QuotMk_tp A2 R2)) (P00.lam_tp ..))
          (P10.lam_tp ..)
        have haux : ∀ (f : Γ.1 ⟶ U1.Tm) (hf : f ≫ U1.tp = P11.Pi (P10.Pi (P00.Pi (U0.disp A2 ≫ Q2ty))))
            (heq : f = P11.lam (P10.Pi (P00.Pi (U0.disp A2 ≫ Q2ty)))
              (P10.lam (P00.Pi (U0.disp A2 ≫ Q2ty))
                (P00.lam (U0.disp A2 ≫ Q2ty) (s0QuotMk A2 R2) (s0QuotMk_tp A2 R2)) (P00.lam_tp ..))
              (P10.lam_tp ..)),
            P11.unLam _ f hf = P10.lam (P00.Pi (U0.disp A2 ≫ Q2ty))
              (P00.lam (U0.disp A2 ≫ Q2ty) (s0QuotMk A2 R2) (s0QuotMk_tp A2 R2)) (P00.lam_tp ..) := by
          rintro _ hf rfl; exact hun
        exact congrArg (U1.sec (wkU0 Γ.1) a ha ≫ ·) (haux _ hwf1 hlam1)
      refine hβ1.trans ?_
      have hl := P10.lam_comp (U1.sec (wkU0 Γ.1) a ha) (P00.Pi (U0.disp A2 ≫ Q2ty))
        (P00.lam (U0.disp A2 ≫ Q2ty) (s0QuotMk A2 R2) (s0QuotMk_tp A2 R2)) (P00.lam_tp ..)
        (σA := relPiTy A) (eq := hsecRel)
      refine hl.symm.trans ?_
      have hlam_r : wkSec ≫ P00.lam (U0.disp A2 ≫ Q2ty) (s0QuotMk A2 R2) (s0QuotMk_tp A2 R2) =
          P00.lam (U0.disp Ar ≫ Qr) (s0QuotMk Ar Rr) (s0QuotMk_tp Ar Rr) := by
        have hl' := P00.lam_comp wkSec (U0.disp A2 ≫ Q2ty) (s0QuotMk A2 R2) (s0QuotMk_tp A2 R2)
          (σA := Ar) (eq := hwkSec_A)
        refine hl'.symm.trans ?_
        have haux : ∀ (B₁ B₂ : U0.ext Ar ⟶ U0.Ty) (hB : B₁ = B₂)
            (t₁ t₂ : U0.ext Ar ⟶ U0.Tm) (ht : t₁ = t₂)
            (ht₁ : t₁ ≫ U0.tp = B₁) (ht₂ : t₂ ≫ U0.tp = B₂),
            P00.lam B₁ t₁ ht₁ = P00.lam B₂ t₂ ht₂ := by rintro _ _ rfl _ _ rfl _ _; rfl
        exact haux _ _
          ((Category.assoc (U0.substWk wkSec A2 Ar hwkSec_A) (U0.disp A2) Q2ty).symm.trans <|
            (congrArg (· ≫ Q2ty) (substWk_disp ..)).trans <|
              (Category.assoc (U0.disp Ar) wkSec Q2ty).trans (congrArg (U0.disp Ar ≫ ·) hwkSec_Q))
          _ _ (s0Comp_quotMk wkSec A2 R2 Ar hwkSec_A Rr hwkSec_R) _ _
      have haux2 : ∀ (C₁ C₂ : Γr.1 ⟶ U0.Ty) (hC : C₁ = C₂)
          (u₁ u₂ : Γr.1 ⟶ U0.Tm) (hu : u₁ = u₂)
          (hu₁ : u₁ ≫ U0.tp = C₁) (hu₂ : u₂ ≫ U0.tp = C₂),
          P10.lam C₁ u₁ hu₁ = P10.lam C₂ u₂ hu₂ := by rintro _ _ rfl _ _ rfl _ _; rfl
      exact haux2 _ _
        ((P00.Pi_comp wkSec (A := A2) (σA := Ar) (B := U0.disp A2 ≫ Q2ty) (eq := hwkSec_A)).symm.trans <|
          congrArg P00.Pi <|
            (Category.assoc (U0.substWk wkSec A2 Ar hwkSec_A) (U0.disp A2) Q2ty).symm.trans <|
              (congrArg (· ≫ Q2ty) (substWk_disp ..)).trans <|
                (Category.assoc (U0.disp Ar) wkSec Q2ty).trans (congrArg (U0.disp Ar ≫ ·) hwkSec_Q))
        _ _ hlam_r _ _
    have hβ2 : app2 = U1.sec (relPiTy A) r hr ≫
        P00.lam (U0.disp Ar ≫ Qr) (s0QuotMk Ar Rr) (s0QuotMk_tp Ar Rr) := by
      dsimp only [app2, PolymorphicPi.app]
      have hun := P10.unLam_lam (P00.Pi (U0.disp Ar ≫ Qr))
        (P00.lam (U0.disp Ar ≫ Qr) (s0QuotMk Ar Rr) (s0QuotMk_tp Ar Rr)) (P00.lam_tp ..)
      have haux : ∀ (f : Γ.1 ⟶ U1.Tm) (hf : f ≫ U1.tp = P10.Pi (P00.Pi (U0.disp Ar ≫ Qr)))
          (heq : f = P10.lam (P00.Pi (U0.disp Ar ≫ Qr))
            (P00.lam (U0.disp Ar ≫ Qr) (s0QuotMk Ar Rr) (s0QuotMk_tp Ar Rr)) (P00.lam_tp ..)),
          P10.unLam _ f hf = P00.lam (U0.disp Ar ≫ Qr) (s0QuotMk Ar Rr) (s0QuotMk_tp Ar Rr) := by
        rintro _ hf rfl; exact hun
      exact congrArg (U1.sec (relPiTy A) r hr ≫ ·) (haux _ happ1_tp happ1_eq)
    refine hβ2.trans ?_
    have hl := P00.lam_comp (U1.sec (relPiTy A) r hr) (U0.disp Ar ≫ Qr) (s0QuotMk Ar Rr) (s0QuotMk_tp Ar Rr)
      (σA := A) (eq := hsecr_A)
    refine hl.symm.trans ?_
    have haux : ∀ (B₁ B₂ : U0.ext A ⟶ U0.Ty) (hB : B₁ = B₂)
        (t₁ t₂ : U0.ext A ⟶ U0.Tm) (ht : t₁ = t₂)
        (ht₁ : t₁ ≫ U0.tp = B₁) (ht₂ : t₂ ≫ U0.tp = B₂),
        P00.lam B₁ t₁ ht₁ = P00.lam B₂ t₂ ht₂ := by rintro _ _ rfl _ _ rfl _ _; rfl
    exact haux _ _
      ((Category.assoc (U0.substWk (U1.sec (relPiTy A) r hr) Ar A hsecr_A) (U0.disp Ar) Qr).symm.trans <|
        (congrArg (· ≫ Qr) (substWk_disp ..)).trans <|
          (Category.assoc (U0.disp A) (U1.sec (relPiTy A) r hr) Qr).trans (congrArg (U0.disp A ≫ ·) hsecr_Q))
      _ _ (s0Comp_quotMk (U1.sec (relPiTy A) r hr) Ar Rr A hsecr_A R hsecr_R) _ _
  have happ3_eq : app3 = U0.sec A x hx ≫ s0QuotMk A R := by
    dsimp only [app3, PolymorphicPi.app]
    have hun := P00.unLam_lam (U0.disp A ≫ Q) (s0QuotMk A R) (s0QuotMk_tp A R)
    have haux : ∀ (f : Γ.1 ⟶ U0.Tm) (hf : f ≫ U0.tp = P00.Pi (U0.disp A ≫ Q))
        (heq : f = P00.lam (U0.disp A ≫ Q) (s0QuotMk A R) (s0QuotMk_tp A R)),
        P00.unLam _ f hf = s0QuotMk A R := by rintro _ hf rfl; exact hun
    exact congrArg (U0.sec A x hx ≫ ·) (haux _ happ2_tp happ2_eq)
  rw [← happ3_eq]
  exact happ3_mem

/-! ## 4. `SetQuot.sound : ∀ {A R a b}, R a b → Identity (mk a) (mk b)` (level 1) -/

namespace QuotSoundCtx

abbrev C3 : S.CObj := Q2.snoc h0len QA2
abbrev A3 : C3.1 ⟶ U0.Ty := U0.disp QA2 ≫ QA2
abbrev C4 : S.CObj := C3.snoc h0len A3
abbrev C5 : S.CObj := C4.snoc h0len QR2

abbrev idSound5 : C5.1 ⟶ U0.Ty :=
  I0.Id
    (U0.disp QR2 ≫ U0.disp A3 ≫ s0QuotMk QA2 QR2)
    (U0.disp QR2 ≫ U0.substWk (U0.disp QA2) QA2 A3 rfl ≫ s0QuotMk QA2 QR2)
    (quot_mkA_tp QA2 QR2 QTy2 (s0QuotMk QA2 QR2) (s0QuotMk_tp QA2 QR2))
    (quot_mkB_tp QA2 QR2 QTy2 (s0QuotMk QA2 QR2) (s0QuotMk_tp QA2 QR2))

def body : C5.1 ⟶ U0.Tm := s0QuotSound QA2 QR2
lemma body_tp : body ≫ U0.tp = idSound5 := s0QuotSound_tp QA2 QR2

end QuotSoundCtx

/-- Closed semantic witness for `HoTT0.SetQuot.sound` in `SetModel.uHomSeq`. -/
def quotSoundWitness : Q0.1 ⟶ U1.Tm :=
  P11.lam (P10.Pi (P00.Pi (P00.Pi (P00.Pi QuotSoundCtx.idSound5))))
    (P10.lam (P00.Pi (P00.Pi (P00.Pi QuotSoundCtx.idSound5)))
      (P00.lam (P00.Pi (P00.Pi QuotSoundCtx.idSound5))
        (P00.lam (P00.Pi QuotSoundCtx.idSound5)
          (P00.lam QuotSoundCtx.idSound5 QuotSoundCtx.body QuotSoundCtx.body_tp)
          (P00.lam_tp ..))
        (P00.lam_tp ..))
      (P00.lam_tp ..))
    (P10.lam_tp ..)

lemma quotSoundWitness_tp :
    quotSoundWitness ≫ U1.tp =
      P11.Pi (P10.Pi (P00.Pi (P00.Pi (P00.Pi QuotSoundCtx.idSound5)))) :=
  P11.lam_tp ..

/-- Syntactic normal-form type of `HoTT0.SetQuot.sound`. -/
def quotSoundExpr {χ : Type*} (cQuot cQuotMk : χ) : SynthLean.Expr χ :=
  .pi 1 1 (.univ 0)
    (.pi 1 0 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0)))
      (.pi 0 0 (.el (.bvar 1))
        (.pi 0 0 (.el (.bvar 2))
          (.pi 0 0 (.el (.app 0 (.univ 0) (.app 0 (.pi 0 1 (.el (.bvar 4)) (.univ 0)) (.bvar 2) (.bvar 1)) (.bvar 0)))
            (.Id (eQuot cQuot (.bvar 4) (.bvar 3))
              (eQuotMk cQuot cQuotMk (.bvar 4) (.bvar 3) (.bvar 2))
              (eQuotMk cQuot cQuotMk (.bvar 4) (.bvar 3) (.bvar 1)))))))

/-- Helper: `relTyOfTm A r hr ∈ I.ofType (Γ.snoc A |>.snoc (U0.disp A ≫ A)) 0 (.el (.app 0 (.univ 0) (.app 0 (.pi 0 1 eA3 (.univ 0)) eR2 (.bvar 1)) (.bvar 0)))`. -/
lemma relTyOfTm_mem_ofType {χ : Type*} (I : Interpretation χ S) {Γ : S.CObj}
    (A : Γ.1 ⟶ U0.Ty) (r : Γ.1 ⟶ U1.Tm) (hr : r ≫ U1.tp = relPiTy A)
    {eA eA1 eA2 eR eR1 : SynthLean.Expr χ}
    (hA : A ∈ I.ofType Γ 0 eA h0len)
    (heA1 : eA.subst SynthLean.Expr.wk = eA1)
    (heA2 : eA1.subst SynthLean.Expr.wk = eA2)
    (hmr : r ∈ I.ofTerm Γ 1 eR h1len)
    (heR1 : eR.subst SynthLean.Expr.wk = eR1) :
    relTyOfTm A r hr ∈
      I.ofType ((Γ.snoc h0len A).snoc h0len (U0.disp A ≫ A)) 0
        (.el (.app 0 (.univ 0)
          ((SynthLean.Expr.app 0 (.pi 0 1 eA2 (.univ 0)) eR1 (.bvar 0)).subst SynthLean.Expr.wk)
          (.bvar 0))) h0len := by
  let Γ1 : S.CObj := Γ.snoc h0len A
  let A1 : Γ1.1 ⟶ U0.Ty := U0.disp A ≫ A
  let Γ2 : S.CObj := Γ1.snoc h0len A1
  have hA1 : A1 ∈ I.ofType Γ1 0 eA1 h0len := mem_ofType_wk_eq I h0len h0len A hA heA1
  have hA2 : U0.disp A1 ≫ A1 ∈ I.ofType Γ2 0 eA2 h0len := mem_ofType_wk_eq I h0len h0len A1 hA1 heA2
  have hr1 : U0.disp A ≫ r ∈ I.ofTerm Γ1 1 eR1 h1len := mem_ofTerm_wk_eq I h0len h1len A hmr heR1
  have hr1_tp : (U0.disp A ≫ r) ≫ U1.tp =
      P01.Pi (U0.substWk (U0.disp A) A A1 rfl ≫ P01.Pi (wkU0 (U0.ext A1))) := by
    rw [Category.assoc, hr]
    exact (P01.Pi_comp (U0.disp A) (A := A) (σA := A1) (B := P01.Pi (wkU0 (U0.ext A1))) (eq := rfl)).symm
  have hB1_eq : U0.substWk (U0.disp A) A A1 rfl ≫ P01.Pi (wkU0 (U0.ext A1)) =
      P01.Pi (wkU0 (U0.ext (U0.disp A1 ≫ A1))) :=
    (P01.Pi_comp (U0.substWk (U0.disp A) A A1 rfl) (A := A1) (σA := U0.disp A1 ≫ A1)
      (B := wkU0 (U0.ext A1))
      (eq := (Category.assoc ..).symm.trans <| (congrArg (· ≫ A) (substWk_disp ..)).trans (Category.assoc ..))).symm.trans
      (congrArg P01.Pi ((S.homSucc 0 h0lt).comp_wkU _))
  have hB1_mem : U0.substWk (U0.disp A) A A1 rfl ≫ P01.Pi (wkU0 (U0.ext A1)) ∈
      I.ofType Γ2 1 (.pi 0 1 eA2 (.univ 0)) h1len := by
    rw [hB1_eq]
    exact I.mem_ofType_pi.2 ⟨rfl, U0.disp A1 ≫ A1, hA2, wkU0 (U0.ext (U0.disp A1 ≫ A1)), wkU0_mem_ofType I, rfl⟩
  have hApp1 : P01.unLam (P01.Pi (wkU0 (U0.ext A1))) r hr ∈
      I.ofTerm Γ1 1 (.app 0 (.pi 0 1 eA2 (.univ 0)) eR1 (.bvar 0)) h1len := by
    rw [← app_disp_var_eq_unLam P01 (P01.Pi (wkU0 (U0.ext A1))) r hr]
    exact app_mem_ofTerm I h0len h1len hr1_tp (U0.var_tp A) hB1_mem hr1 (bvar_zero_mem I h0len A)
  have hApp1_wk : U0.disp A1 ≫ P01.unLam (P01.Pi (wkU0 (U0.ext A1))) r hr ∈
      I.ofTerm Γ2 1 ((SynthLean.Expr.app 0 (.pi 0 1 eA2 (.univ 0)) eR1 (.bvar 0)).subst SynthLean.Expr.wk) h1len :=
    I.mem_ofTerm_wk h0len (X := A1) hApp1
  have hApp1_wk_tp : (U0.disp A1 ≫ P01.unLam (P01.Pi (wkU0 (U0.ext A1))) r hr) ≫ U1.tp =
      P01.Pi (U0.substWk (U0.disp A1) A1 (U0.disp A1 ≫ A1) rfl ≫ wkU0 (U0.ext A1)) :=
    (Category.assoc ..).trans <|
      (congrArg (U0.disp A1 ≫ ·) (P01.unLam_tp ..)).trans
        (P01.Pi_comp (U0.disp A1) (A := A1) (σA := U0.disp A1 ≫ A1) (B := wkU0 (U0.ext A1)) (eq := rfl)).symm
  have hB2_mem : U0.substWk (U0.disp A1) A1 (U0.disp A1 ≫ A1) rfl ≫ wkU0 (U0.ext A1) ∈
      I.ofType (Γ2.snoc h0len (U0.disp A1 ≫ A1)) 1 (.univ 0) h1len :=
    ((S.homSucc 0 h0lt).comp_wkU _).symm ▸ wkU0_mem_ofType I
  have hApp2 : P01.unLam (wkU0 (U0.ext A1)) (P01.unLam (P01.Pi (wkU0 (U0.ext A1))) r hr) (P01.unLam_tp ..) ∈
      I.ofTerm Γ2 1
        (SynthLean.Expr.app 0 (.univ 0)
          ((SynthLean.Expr.app 0 (.pi 0 1 eA2 (.univ 0)) eR1 (.bvar 0)).subst SynthLean.Expr.wk)
          (.bvar 0)) h1len :=
    (app_disp_var_eq_unLam P01 (wkU0 (U0.ext A1))
      (P01.unLam (P01.Pi (wkU0 (U0.ext A1))) r hr) (P01.unLam_tp ..)) ▸
      app_mem_ofTerm I h0len h1len hApp1_wk_tp (U0.var_tp A1) hB2_mem hApp1_wk (bvar_zero_mem I h0len A1)
  exact el_mem_ofType I (P01.unLam_tp ..) hApp2

/-- Helper: `U0.sec A x hx ≫ s0QuotMk A R` simplifies when `A, R` are pulled back along `σ`. -/
lemma sec_comp_s0QuotMk_of_substWk {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (A : Γ ⟶ U0.Ty)
    (R : U0.ext (U0.disp A ≫ A) ⟶ U0.Ty)
    (A' : Δ ⟶ U0.Ty) (hA : σ ≫ A = A')
    (R' : U0.ext (U0.disp A' ≫ A') ⟶ U0.Ty)
    (hR : U0.substWk (U0.substWk σ A A' hA) (U0.disp A ≫ A) (U0.disp A' ≫ A')
      (by rw [← Category.assoc, substWk_disp, Category.assoc, hA]) ≫ R = R')
    (x : Δ ⟶ U0.Tm) (hx : x ≫ U0.tp = A') :
    U0.sec A' x hx ≫ s0QuotMk A' R' = U0.substCons σ A x (hx.trans hA.symm) ≫ s0QuotMk A R := by
  rw [← s0Comp_quotMk σ A R A' hA R' hR, ← Category.assoc]
  congr 1
  apply (U0.disp_pullback A).hom_ext
  · rw [Category.assoc, substWk_var, sec_var, substCons_var]
  · rw [Category.assoc, substWk_disp, ← Category.assoc, sec_disp, Category.id_comp, substCons_disp]

lemma quotSoundWitness_mem_ofType {χ : Type*} (I : Interpretation χ S)
    {cQuot cQuotMk : χ}
    (hQuot : I.ax cQuot 1 h1len = some quotWitness)
    (hQuotMk : I.ax cQuotMk 1 h1len = some quotMkWitness) :
    quotSoundWitness ≫ U1.tp ∈ I.ofType S.nilCObj 1 (quotSoundExpr cQuot cQuotMk) h1len := by
  rw [quotSoundWitness_tp]
  have hA1 : QA1 ∈ I.ofType Q1 0 (.el (.bvar 0)) h0len :=
    el_mem_ofType I ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))
      (bvar_zero_mem I h1len (wkU0 Q0.1))
  have hRel1 : QRel1 ∈ I.ofType Q1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) h1len :=
    relPiTy_mem_ofType I QA1 hA1 rfl
  have hA2 : QA2 ∈ I.ofType Q2 0 (.el (.bvar 1)) h0len :=
    mem_ofType_wk_eq I h1len h0len QRel1 hA1 rfl
  have hA3 : QuotSoundCtx.A3 ∈ I.ofType QuotSoundCtx.C3 0 (.el (.bvar 2)) h0len :=
    mem_ofType_wk_eq I h0len h0len QA2 hA2 rfl
  have hR4 : QR2 ∈ I.ofType QuotSoundCtx.C4 0
      (.el (.app 0 (.univ 0) (.app 0 (.pi 0 1 (.el (.bvar 4)) (.univ 0)) (.bvar 2) (.bvar 1)) (.bvar 0))) h0len := by
    have h := relTyOfTm_mem_ofType I QA2 (U1.var QRel1)
      ((U1.var_tp QRel1).trans (comp_relPiTy (U1.disp QRel1) QA1 QA2 rfl))
      (eA1 := .el (.bvar 2)) (eA2 := .el (.bvar 3)) (eR1 := .bvar 1)
      hA2 rfl rfl (bvar_zero_mem I h1len QRel1) rfl
    have heq : ((SynthLean.Expr.app 0 (SynthLean.Expr.pi 0 1 (SynthLean.Expr.bvar 3).el (SynthLean.Expr.univ 0))
        (SynthLean.Expr.bvar 1) (SynthLean.Expr.bvar 0) : SynthLean.Expr χ).subst SynthLean.Expr.wk) =
        .app 0 (.pi 0 1 (.el (.bvar 4)) (.univ 0)) (.bvar 2) (.bvar 1) := by
      simp only [SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk,
        SynthLean.Expr.snoc, SynthLean.Expr.ofRen, SynthLean.Expr.rename, Function.comp]
    rw [heq] at h
    exact h
  -- Context `C5`: `A5, r5, mkA, mkB`
  let σ52 : QuotSoundCtx.C5.1 ⟶ Q2.1 := U0.disp QR2 ≫ U0.disp QuotSoundCtx.A3 ≫ U0.disp QA2
  have hvA5 : σ52 ≫ U1.disp QRel1 ≫ U1.var (wkU0 Q0.1) ∈ I.ofTerm QuotSoundCtx.C5 1 (.bvar 4) h1len := by
    have h1 := bvar_succ_mem I h1len h1len QRel1 (bvar_zero_mem I h1len (wkU0 Q0.1))
    have h2 := bvar_succ_mem I h0len h1len QA2 h1
    have h3 := bvar_succ_mem I h0len h1len QuotSoundCtx.A3 h2
    have h4 := bvar_succ_mem I h0len h1len QR2 h3
    have heq : U0.disp QR2 ≫ U0.disp QuotSoundCtx.A3 ≫ U0.disp QA2 ≫ U1.disp QRel1 ≫ U1.var (wkU0 Q0.1) =
        σ52 ≫ U1.disp QRel1 ≫ U1.var (wkU0 Q0.1) :=
      ((Category.assoc (U0.disp QR2) (U0.disp QuotSoundCtx.A3 ≫ U0.disp QA2)
        (U1.disp QRel1 ≫ U1.var (wkU0 Q0.1))).trans
        (congrArg (U0.disp QR2 ≫ ·)
          (Category.assoc (U0.disp QuotSoundCtx.A3) (U0.disp QA2) (U1.disp QRel1 ≫ U1.var (wkU0 Q0.1))))).symm
    exact heq ▸ h4
  have hvA5_tp : (σ52 ≫ U1.disp QRel1 ≫ U1.var (wkU0 Q0.1)) ≫ U1.tp = wkU0 QuotSoundCtx.C5.1 :=
    (Category.assoc ..).trans <| (congrArg (σ52 ≫ ·) ((Category.assoc ..).trans <|
      (congrArg (U1.disp QRel1 ≫ ·) (U1.var_tp (wkU0 Q0.1))).trans
        ((S.homSucc 0 h0lt).comp_wkU _))).trans ((S.homSucc 0 h0lt).comp_wkU _)
  let A5 : QuotSoundCtx.C5.1 ⟶ U0.Ty := S.el h0lt (σ52 ≫ U1.disp QRel1 ≫ U1.var (wkU0 Q0.1)) hvA5_tp
  have hA5_el : A5 = σ52 ≫ QA2 :=
    (S.comp_el h0lt σ52 (U1.disp QRel1 ≫ U1.var (wkU0 Q0.1))
      ((Category.assoc ..).trans <| (congrArg (U1.disp QRel1 ≫ ·) (U1.var_tp (wkU0 Q0.1))).trans
        ((S.homSucc 0 h0lt).comp_wkU _))).symm.trans
      (congrArg (σ52 ≫ ·) (S.comp_el h0lt (U1.disp QRel1) (U1.var (wkU0 Q0.1))
        ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))).symm)
  have hvR5 : σ52 ≫ U1.var QRel1 ∈ I.ofTerm QuotSoundCtx.C5 1 (.bvar 3) h1len := by
    have h1 := bvar_succ_mem I h0len h1len QA2 (bvar_zero_mem I h1len QRel1)
    have h2 := bvar_succ_mem I h0len h1len QuotSoundCtx.A3 h1
    have h3 := bvar_succ_mem I h0len h1len QR2 h2
    have heq : U0.disp QR2 ≫ U0.disp QuotSoundCtx.A3 ≫ U0.disp QA2 ≫ U1.var QRel1 =
        σ52 ≫ U1.var QRel1 :=
      ((Category.assoc (U0.disp QR2) (U0.disp QuotSoundCtx.A3 ≫ U0.disp QA2) (U1.var QRel1)).trans
        (congrArg (U0.disp QR2 ≫ ·)
          (Category.assoc (U0.disp QuotSoundCtx.A3) (U0.disp QA2) (U1.var QRel1)))).symm
    exact heq ▸ h3
  have hvR5_tp : (σ52 ≫ U1.var QRel1) ≫ U1.tp = relPiTy A5 :=
    (Category.assoc ..).trans <|
      (congrArg (σ52 ≫ ·) ((U1.var_tp QRel1).trans (comp_relPiTy (U1.disp QRel1) QA1 QA2 rfl))).trans
        (comp_relPiTy σ52 QA2 A5 hA5_el.symm)
  have hR5_eq : U0.substWk (U0.substWk σ52 QA2 A5 hA5_el.symm)
      (U0.disp QA2 ≫ QA2) (U0.disp A5 ≫ A5)
      ((Category.assoc ..).symm.trans <| (congrArg (· ≫ QA2) (substWk_disp ..)).trans <|
        (Category.assoc ..).trans (congrArg (U0.disp A5 ≫ ·) hA5_el.symm)) ≫ QR2 =
      relTyOfTm A5 (σ52 ≫ U1.var QRel1) hvR5_tp :=
    comp_relTyOfTm σ52 QA2 A5 hA5_el.symm (U1.var QRel1) _
  have hQ5_eq : s0QuotTy A5 (relTyOfTm A5 (σ52 ≫ U1.var QRel1) hvR5_tp) =
      U0.disp QR2 ≫ U0.disp QuotSoundCtx.A3 ≫ U0.disp QA2 ≫ QTy2 :=
    (s0Comp_quotTy σ52 QA2 QR2 A5 hA5_el.symm _ hR5_eq).symm.trans
      ((Category.assoc ..).trans (congrArg (U0.disp QR2 ≫ ·) (Category.assoc ..)))
  have hQ5_mem : U0.disp QR2 ≫ U0.disp QuotSoundCtx.A3 ≫ U0.disp QA2 ≫ QTy2 ∈
      I.ofType QuotSoundCtx.C5 0 (eQuot cQuot (.bvar 4) (.bvar 3)) h0len :=
    hQ5_eq ▸ quotTy_mem_ofType I hQuot hvA5_tp hvA5 hvR5_tp hvR5
  -- `mk a` in `C5`
  have hva5 : U0.disp QR2 ≫ U0.disp QuotSoundCtx.A3 ≫ U0.var QA2 ∈ I.ofTerm QuotSoundCtx.C5 0 (.bvar 2) h0len := by
    have h1 := bvar_zero_mem I h0len QA2
    have h2 := bvar_succ_mem I h0len h0len QuotSoundCtx.A3 h1
    have h3 := bvar_succ_mem I h0len h0len QR2 h2
    exact h3
  have hva5_tp : (U0.disp QR2 ≫ U0.disp QuotSoundCtx.A3 ≫ U0.var QA2) ≫ U0.tp = A5 :=
    ((Category.assoc ..).trans <| (congrArg (U0.disp QR2 ≫ ·) ((Category.assoc ..).trans
      (congrArg (U0.disp QuotSoundCtx.A3 ≫ ·) (U0.var_tp QA2)))).trans <|
      (congrArg (U0.disp QR2 ≫ ·) (Category.assoc (U0.disp QuotSoundCtx.A3) (U0.disp QA2) QA2).symm).trans
        (Category.assoc (U0.disp QR2) (U0.disp QuotSoundCtx.A3 ≫ U0.disp QA2) QA2).symm).trans hA5_el.symm
  have hmkA_eq : U0.sec A5 (U0.disp QR2 ≫ U0.disp QuotSoundCtx.A3 ≫ U0.var QA2) hva5_tp ≫
      s0QuotMk A5 (relTyOfTm A5 (σ52 ≫ U1.var QRel1) hvR5_tp) =
      U0.disp QR2 ≫ U0.disp QuotSoundCtx.A3 ≫ s0QuotMk QA2 QR2 := by
    have hsub : U0.substCons σ52 QA2 (U0.disp QR2 ≫ U0.disp QuotSoundCtx.A3 ≫ U0.var QA2) (hva5_tp.trans hA5_el) =
        U0.disp QR2 ≫ U0.disp QuotSoundCtx.A3 :=
      (U0.disp_pullback QA2).hom_ext
        ((substCons_var ..).trans (Category.assoc ..).symm)
        ((substCons_disp ..).trans (Category.assoc ..).symm)
    exact (sec_comp_s0QuotMk_of_substWk σ52 QA2 QR2 A5 hA5_el.symm _ hR5_eq _ hva5_tp).trans
      ((congrArg (· ≫ s0QuotMk QA2 QR2) hsub).trans (Category.assoc ..))
  have hmkA_mem : U0.disp QR2 ≫ U0.disp QuotSoundCtx.A3 ≫ s0QuotMk QA2 QR2 ∈
      I.ofTerm QuotSoundCtx.C5 0 (eQuotMk cQuot cQuotMk (.bvar 4) (.bvar 3) (.bvar 2)) h0len :=
    hmkA_eq ▸ quotMkApp_mem_ofTerm I hQuot hQuotMk hvA5_tp hvA5 hvR5_tp hvR5 hva5_tp hva5
  -- `mk b` in `C5`
  have hvb5 : U0.disp QR2 ≫ U0.var QuotSoundCtx.A3 ∈ I.ofTerm QuotSoundCtx.C5 0 (.bvar 1) h0len := by
    have h1 := bvar_zero_mem I h0len QuotSoundCtx.A3
    have h2 := bvar_succ_mem I h0len h0len QR2 h1
    exact h2
  have hvb5_tp : (U0.disp QR2 ≫ U0.var QuotSoundCtx.A3) ≫ U0.tp = A5 :=
    ((Category.assoc ..).trans <| (congrArg (U0.disp QR2 ≫ ·) (U0.var_tp QuotSoundCtx.A3)).trans <|
      (congrArg (U0.disp QR2 ≫ ·) (Category.assoc (U0.disp QuotSoundCtx.A3) (U0.disp QA2) QA2).symm).trans
        (Category.assoc (U0.disp QR2) (U0.disp QuotSoundCtx.A3 ≫ U0.disp QA2) QA2).symm).trans hA5_el.symm
  have hmkB_eq : U0.sec A5 (U0.disp QR2 ≫ U0.var QuotSoundCtx.A3) hvb5_tp ≫
      s0QuotMk A5 (relTyOfTm A5 (σ52 ≫ U1.var QRel1) hvR5_tp) =
      U0.disp QR2 ≫ U0.substWk (U0.disp QA2) QA2 QuotSoundCtx.A3 rfl ≫ s0QuotMk QA2 QR2 := by
    have hsub : U0.substCons σ52 QA2 (U0.disp QR2 ≫ U0.var QuotSoundCtx.A3) (hvb5_tp.trans hA5_el) =
        U0.disp QR2 ≫ U0.substWk (U0.disp QA2) QA2 QuotSoundCtx.A3 rfl :=
      (U0.disp_pullback QA2).hom_ext
        ((substCons_var ..).trans <| (congrArg (U0.disp QR2 ≫ ·) (substWk_var ..).symm).trans (Category.assoc ..).symm)
        ((substCons_disp ..).trans <| (congrArg (U0.disp QR2 ≫ ·) (substWk_disp ..).symm).trans (Category.assoc ..).symm)
    exact (sec_comp_s0QuotMk_of_substWk σ52 QA2 QR2 A5 hA5_el.symm _ hR5_eq _ hvb5_tp).trans
      ((congrArg (· ≫ s0QuotMk QA2 QR2) hsub).trans (Category.assoc ..))
  have hmkB_mem : U0.disp QR2 ≫ U0.substWk (U0.disp QA2) QA2 QuotSoundCtx.A3 rfl ≫ s0QuotMk QA2 QR2 ∈
      I.ofTerm QuotSoundCtx.C5 0 (eQuotMk cQuot cQuotMk (.bvar 4) (.bvar 3) (.bvar 1)) h0len :=
    hmkB_eq ▸ quotMkApp_mem_ofTerm I hQuot hQuotMk hvA5_tp hvA5 hvR5_tp hvR5 hvb5_tp hvb5
  have hId5 : QuotSoundCtx.idSound5 ∈
      I.ofType QuotSoundCtx.C5 0
        (.Id (eQuot cQuot (.bvar 4) (.bvar 3))
          (eQuotMk cQuot cQuotMk (.bvar 4) (.bvar 3) (.bvar 2))
          (eQuotMk cQuot cQuotMk (.bvar 4) (.bvar 3) (.bvar 1))) h0len :=
    id_mem_ofType0 I
      (quot_mkA_tp QA2 QR2 QTy2 (s0QuotMk QA2 QR2) (s0QuotMk_tp QA2 QR2))
      (quot_mkB_tp QA2 QR2 QTy2 (s0QuotMk QA2 QR2) (s0QuotMk_tp QA2 QR2))
      hQ5_mem hmkA_mem hmkB_mem
  have hPi4 := pi_mem_ofType I h0len h0len (Γ := QuotSoundCtx.C4) QR2 QuotSoundCtx.idSound5 hR4 hId5
  have hPi3 := pi_mem_ofType I h0len h0len (Γ := QuotSoundCtx.C3) QuotSoundCtx.A3 (P00.Pi QuotSoundCtx.idSound5) hA3 hPi4
  have hPi2 := pi_mem_ofType I h0len h0len (Γ := Q2) QA2 (P00.Pi (P00.Pi QuotSoundCtx.idSound5)) hA2 hPi3
  have hPi1 := pi_mem_ofType I h1len h0len (Γ := Q1) QRel1 (P00.Pi (P00.Pi (P00.Pi QuotSoundCtx.idSound5))) hRel1 hPi2
  have hPi0 := pi_mem_ofType I h1len h1len (Γ := Q0) (wkU0 Q0.1)
    (P10.Pi (P00.Pi (P00.Pi (P00.Pi QuotSoundCtx.idSound5)))) (wkU0_mem_ofType I) hPi1
  exact hPi0

end

end GroupoidModel.SetModel.QuotBridge
