module

public import HoTTLean.Groupoids.SetModelQuotBridgeRec

/-!
# Semantic Witness & Bridge for `SetQuot.indProp`

Constructs the closed semantic witness in `GroupoidModel.SetModel.uHomSeq` for
`HoTT0.SetQuot.indProp` and proves its `Interpretation.ofType` membership lemma.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory ChosenTerminal
open Model.UnstructuredUniverse Interpretation
open GroupoidModel GroupoidModel.SetModel GroupoidModel.SetModel.TruncQuot
open GroupoidModel.SetModel.CircleBridge GroupoidModel.SetModel.TruncBridge
open GroupoidModel.SetModel.QuotBridge

namespace GroupoidModel.SetModel.QuotBridge

@[expose] public section

/-! ## Helper: pulling back `isProp0Ty` along a substitution -/

lemma comp_isProp0Ty {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (X : Γ ⟶ U0.Ty) (X' : Δ ⟶ U0.Ty) (hX : σ ≫ X = X') :
    σ ≫ isProp0Ty X = isProp0Ty X' := by
  let w1 := U0.substWk σ X X' hX
  have hXX : w1 ≫ U0.disp X ≫ X = U0.disp X' ≫ X' :=
    (Category.assoc ..).symm.trans <| (congrArg (· ≫ X) (substWk_disp ..)).trans <|
      (Category.assoc ..).trans (congrArg (U0.disp X' ≫ ·) hX)
  let w2 := U0.substWk w1 (U0.disp X ≫ X) (U0.disp X' ≫ X') hXX
  dsimp only [isProp0Ty]
  refine (P00.Pi_comp σ (A := X) (σA := X') (B := _) (eq := hX)).symm.trans (congrArg P00.Pi ?_)
  refine (P00.Pi_comp w1 (A := U0.disp X ≫ X) (σA := U0.disp X' ≫ X') (B := _) (eq := hXX)).symm.trans (congrArg P00.Pi ?_)
  refine (I0.Id_comp w2 ..).symm.trans ?_
  have hw2_X : w2 ≫ U0.disp (U0.disp X ≫ X) ≫ U0.disp X ≫ X =
      U0.disp (U0.disp X' ≫ X') ≫ U0.disp X' ≫ X' := by
    rw [← Category.assoc, substWk_disp, Category.assoc, hXX]
  have hw2_v1 : w2 ≫ U0.disp (U0.disp X ≫ X) ≫ U0.var X =
      U0.disp (U0.disp X' ≫ X') ≫ U0.var X' := by
    rw [← Category.assoc, substWk_disp, Category.assoc, substWk_var]
  have hw2_v0 : w2 ≫ U0.var (U0.disp X ≫ X) = U0.var (U0.disp X' ≫ X') := substWk_var ..
  exact id0_congr hw2_X hw2_v1 hw2_v0 _ _ _ _

/-! ## 7. `SetQuot.indProp` (level 1) -/

namespace QuotIndCtx

/-- `PTy2 = (SetQuot A R → Type)` in `Q2`. -/
abbrev PTy2 : Q2.1 ⟶ U1.Ty := P01.Pi (wkU0 (U0.ext QTy2))

/-- `C3 = (A : Type, R : A → A → Type, P : SetQuot A R → Type)`. -/
abbrev C3 : S.CObj := Q2.snoc h1len PTy2
abbrev A3 : C3.1 ⟶ U0.Ty := U1.disp PTy2 ≫ QA2

lemma vR3_tp : (U1.disp PTy2 ≫ U1.var QRel1) ≫ U1.tp = relPiTy A3 :=
  (Category.assoc ..).trans <|
    (congrArg (U1.disp PTy2 ≫ ·) ((U1.var_tp QRel1).trans (comp_relPiTy (U1.disp QRel1) QA1 QA2 rfl))).trans
      (comp_relPiTy (U1.disp PTy2) QA2 A3 rfl)

abbrev R3 : U0.ext (U0.disp A3 ≫ A3) ⟶ U0.Ty := relTyOfTm A3 (U1.disp PTy2 ≫ U1.var QRel1) vR3_tp
abbrev Q3 : C3.1 ⟶ U0.Ty := s0QuotTy A3 R3

lemma disp_QTy2_eq_Q3 : U1.disp PTy2 ≫ QTy2 = Q3 :=
  s0Comp_quotTy (U1.disp PTy2) QA2 QR2 A3 rfl R3 (comp_relTyOfTm (U1.disp PTy2) QA2 A3 rfl (U1.var QRel1) _)

lemma vP3_tp : U1.var PTy2 ≫ U1.tp = P01.Pi (wkU0 (U0.ext Q3)) :=
  (U1.var_tp PTy2).trans <|
    (P01.Pi_comp (U1.disp PTy2) (A := QTy2) (σA := Q3) (B := wkU0 (U0.ext QTy2)) (eq := disp_QTy2_eq_Q3)).symm.trans <|
      congrArg P01.Pi ((S.homSucc 0 h0lt).comp_wkU _)

abbrev P3 : U0.ext Q3 ⟶ U0.Ty :=
  S.el h0lt (P01.unLam (wkU0 (U0.ext Q3)) (U1.var PTy2) vP3_tp) (P01.unLam_tp ..)

abbrev hPTy3 : C3.1 ⟶ U0.Ty := P00.Pi (isProp0Ty P3)

/-- `C4 = (A, R, P, hP : ∀ q, isProp₀ (P q))`. -/
abbrev C4 : S.CObj := C3.snoc h0len hPTy3
abbrev A4 : C4.1 ⟶ U0.Ty := U0.disp hPTy3 ≫ A3
abbrev σ42 : C4.1 ⟶ Q2.1 := U0.disp hPTy3 ≫ U1.disp PTy2

lemma σ42_A : σ42 ≫ QA2 = A4 := Category.assoc ..

lemma vR4_tp : (σ42 ≫ U1.var QRel1) ≫ U1.tp = relPiTy A4 :=
  (Category.assoc ..).trans <|
    (congrArg (σ42 ≫ ·) ((U1.var_tp QRel1).trans (comp_relPiTy (U1.disp QRel1) QA1 QA2 rfl))).trans
      (comp_relPiTy σ42 QA2 A4 σ42_A)

abbrev R4 : U0.ext (U0.disp A4 ≫ A4) ⟶ U0.Ty := relTyOfTm A4 (σ42 ≫ U1.var QRel1) vR4_tp
abbrev Q4 : C4.1 ⟶ U0.Ty := s0QuotTy A4 R4

lemma disp_R3_eq_R4 :
    U0.substWk (U0.substWk (U0.disp hPTy3) A3 A4 rfl) (U0.disp A3 ≫ A3) (U0.disp A4 ≫ A4)
      ((Category.assoc ..).symm.trans <| (congrArg (· ≫ A3) (substWk_disp ..)).trans (Category.assoc ..)) ≫ R3 = R4 := by
  refine (comp_relTyOfTm (U0.disp hPTy3) A3 A4 rfl (U1.disp PTy2 ≫ U1.var QRel1) vR3_tp).trans ?_
  have haux : ∀ (t₁ t₂ : C4.1 ⟶ U1.Tm) (ht : t₁ = t₂)
      (ht₁ : t₁ ≫ U1.tp = relPiTy A4) (ht₂ : t₂ ≫ U1.tp = relPiTy A4),
      relTyOfTm A4 t₁ ht₁ = relTyOfTm A4 t₂ ht₂ := by rintro _ _ rfl _ _; rfl
  exact haux _ _ (Category.assoc (U0.disp hPTy3) (U1.disp PTy2) (U1.var QRel1)).symm _ _

lemma disp_Q3_eq_Q4 : U0.disp hPTy3 ≫ Q3 = Q4 :=
  s0Comp_quotTy (U0.disp hPTy3) A3 R3 A4 rfl R4 disp_R3_eq_R4

abbrev P4 : U0.ext Q4 ⟶ U0.Ty := U0.substWk (U0.disp hPTy3) Q3 Q4 disp_Q3_eq_Q4 ≫ P3

abbrev fTy4 : C4.1 ⟶ U0.Ty :=
  P00.Pi (U0.substCons (U0.disp A4) Q4 (s0QuotMk A4 R4) (s0QuotMk_tp A4 R4) ≫ P4)

/-- `C5 = (A, R, P, hP, f : ∀ a, P (SetQuot.mk a))`. -/
abbrev C5 : S.CObj := C4.snoc h0len fTy4
abbrev A5 : C5.1 ⟶ U0.Ty := U0.disp fTy4 ≫ A4
abbrev σ52 : C5.1 ⟶ Q2.1 := U0.disp fTy4 ≫ σ42

lemma σ52_A : σ52 ≫ QA2 = A5 :=
  (Category.assoc ..).trans (congrArg (U0.disp fTy4 ≫ ·) σ42_A)

lemma vR5_tp : (σ52 ≫ U1.var QRel1) ≫ U1.tp = relPiTy A5 :=
  (Category.assoc ..).trans <|
    (congrArg (σ52 ≫ ·) ((U1.var_tp QRel1).trans (comp_relPiTy (U1.disp QRel1) QA1 QA2 rfl))).trans
      (comp_relPiTy σ52 QA2 A5 σ52_A)

abbrev R5 : U0.ext (U0.disp A5 ≫ A5) ⟶ U0.Ty := relTyOfTm A5 (σ52 ≫ U1.var QRel1) vR5_tp
abbrev Q5 : C5.1 ⟶ U0.Ty := s0QuotTy A5 R5

lemma disp_R4_eq_R5 :
    U0.substWk (U0.substWk (U0.disp fTy4) A4 A5 rfl) (U0.disp A4 ≫ A4) (U0.disp A5 ≫ A5)
      ((Category.assoc ..).symm.trans <| (congrArg (· ≫ A4) (substWk_disp ..)).trans (Category.assoc ..)) ≫ R4 = R5 := by
  refine (comp_relTyOfTm (U0.disp fTy4) A4 A5 rfl (σ42 ≫ U1.var QRel1) vR4_tp).trans ?_
  have haux : ∀ (t₁ t₂ : C5.1 ⟶ U1.Tm) (ht : t₁ = t₂)
      (ht₁ : t₁ ≫ U1.tp = relPiTy A5) (ht₂ : t₂ ≫ U1.tp = relPiTy A5),
      relTyOfTm A5 t₁ ht₁ = relTyOfTm A5 t₂ ht₂ := by rintro _ _ rfl _ _; rfl
  exact haux _ _ (Category.assoc (U0.disp fTy4) σ42 (U1.var QRel1)).symm _ _

lemma disp_Q4_eq_Q5 : U0.disp fTy4 ≫ Q4 = Q5 :=
  s0Comp_quotTy (U0.disp fTy4) A4 R4 A5 rfl R5 disp_R4_eq_R5

abbrev P5 : U0.ext Q5 ⟶ U0.Ty := U0.substWk (U0.disp fTy4) Q4 Q5 disp_Q4_eq_Q5 ≫ P4

lemma disp5_Q3_eq_Q5 : (U0.disp fTy4 ≫ U0.disp hPTy3) ≫ Q3 = Q5 :=
  (Category.assoc ..).trans <| (congrArg (U0.disp fTy4 ≫ ·) disp_Q3_eq_Q4).trans disp_Q4_eq_Q5

lemma substWk_P3_eq_P5 : U0.substWk (U0.disp fTy4 ≫ U0.disp hPTy3) Q3 Q5 disp5_Q3_eq_Q5 ≫ P3 = P5 := by
  let w45 := U0.substWk (U0.disp fTy4) Q4 Q5 disp_Q4_eq_Q5
  let w34 := U0.substWk (U0.disp hPTy3) Q3 Q4 disp_Q3_eq_Q4
  have hsub : U0.substWk (U0.disp fTy4 ≫ U0.disp hPTy3) Q3 Q5 disp5_Q3_eq_Q5 = w45 ≫ w34 :=
    (U0.disp_pullback Q3).hom_ext
      ((substWk_var ..).trans <| ((Category.assoc ..).trans <| (congrArg (w45 ≫ ·) (substWk_var ..)).trans (substWk_var ..)).symm)
      ((substWk_disp ..).trans <| ((Category.assoc ..).trans <| (congrArg (w45 ≫ ·) (substWk_disp ..)).trans <|
        (Category.assoc ..).symm.trans <| (congrArg (· ≫ U0.disp hPTy3) (substWk_disp ..)).trans (Category.assoc ..)).symm)
  exact (congrArg (· ≫ P3) hsub).trans (Category.assoc ..)

lemma vHP5_tp : (U0.disp fTy4 ≫ U0.var hPTy3) ≫ U0.tp = P00.Pi (isProp0Ty P5) := by
  refine (Category.assoc ..).trans <| (congrArg (U0.disp fTy4 ≫ ·) (U0.var_tp hPTy3)).trans ?_
  refine (Category.assoc ..).symm.trans ?_
  refine (P00.Pi_comp (U0.disp fTy4 ≫ U0.disp hPTy3) (A := Q3) (σA := Q5) (B := isProp0Ty P3) (eq := disp5_Q3_eq_Q5)).symm.trans ?_
  exact congrArg P00.Pi (comp_isProp0Ty _ P3 P5 substWk_P3_eq_P5)

def hPTm5 : U0.ext (U0.disp P5 ≫ P5) ⟶ U0.Tm :=
  P00.unLam _
    (P00.unLam _
      (P00.unLam (isProp0Ty P5) (U0.disp fTy4 ≫ U0.var hPTy3) vHP5_tp)
      (P00.unLam_tp ..))
    (P00.unLam_tp ..)

lemma hPTm5_tp : hPTm5 ≫ U0.tp =
    I0.Id (U0.disp (U0.disp P5 ≫ P5) ≫ U0.var P5) (U0.var (U0.disp P5 ≫ P5))
      (by rw [Category.assoc, U0.var_tp]) (U0.var_tp (U0.disp P5 ≫ P5)) :=
  P00.unLam_tp ..

lemma vF5_tp : U0.var fTy4 ≫ U0.tp =
    P00.Pi (U0.substCons (U0.disp A5) Q5 (s0QuotMk A5 R5) (s0QuotMk_tp A5 R5) ≫ P5) := by
  refine (U0.var_tp fTy4).trans ?_
  refine (P00.Pi_comp (U0.disp fTy4) (A := A4) (σA := A5)
    (B := U0.substCons (U0.disp A4) Q4 (s0QuotMk A4 R4) (s0QuotMk_tp A4 R4) ≫ P4) (eq := rfl)).symm.trans ?_
  refine congrArg P00.Pi ?_
  let wa := U0.substWk (U0.disp fTy4) A4 A5 rfl
  let sc5 := U0.substCons (U0.disp A5) Q5 (s0QuotMk A5 R5) (s0QuotMk_tp A5 R5)
  have hsub : wa ≫ U0.substCons (U0.disp A4) Q4 (s0QuotMk A4 R4) (s0QuotMk_tp A4 R4) =
      sc5 ≫ U0.substWk (U0.disp fTy4) Q4 Q5 disp_Q4_eq_Q5 :=
    (U0.disp_pullback Q4).hom_ext
      ((Category.assoc ..).trans <| (congrArg (wa ≫ ·) (substCons_var ..)).trans <|
        (s0Comp_quotMk (U0.disp fTy4) A4 R4 A5 rfl R5 disp_R4_eq_R5).trans <|
          ((Category.assoc ..).trans <| (congrArg (sc5 ≫ ·) (substWk_var ..)).trans (substCons_var ..)).symm)
      ((Category.assoc ..).trans <| (congrArg (wa ≫ ·) (substCons_disp ..)).trans <|
        (substWk_disp ..).trans <|
          ((Category.assoc ..).trans <| (congrArg (sc5 ≫ ·) (substWk_disp ..)).trans <|
            (Category.assoc ..).symm.trans (congrArg (· ≫ U0.disp fTy4) (substCons_disp ..))).symm)
  exact (Category.assoc ..).symm.trans <| (congrArg (· ≫ P4) hsub).trans (Category.assoc ..)

def fTm5 : U0.ext A5 ⟶ U0.Tm :=
  P00.unLam (U0.substCons (U0.disp A5) Q5 (s0QuotMk A5 R5) (s0QuotMk_tp A5 R5) ≫ P5) (U0.var fTy4) vF5_tp

lemma fTm5_tp : fTm5 ≫ U0.tp =
    U0.substCons (U0.disp A5) Q5 (s0QuotMk A5 R5) (s0QuotMk_tp A5 R5) ≫ P5 :=
  P00.unLam_tp ..

def indBody5 : C5.1 ⟶ U0.Tm :=
  P00.lam P5 (s0QuotIndProp A5 R5 P5 hPTm5 hPTm5_tp fTm5 fTm5_tp) (s0QuotIndProp_tp ..)

lemma indBody5_tp : indBody5 ≫ U0.tp = P00.Pi P5 := P00.lam_tp ..

end QuotIndCtx

/-- Closed semantic witness for `HoTT0.SetQuot.indProp` in `SetModel.uHomSeq`. -/
def quotIndPropWitness : Q0.1 ⟶ U1.Tm :=
  P11.lam (P11.Pi (P10.Pi (P00.Pi (P00.Pi (P00.Pi QuotIndCtx.P5)))))
    (P11.lam (P10.Pi (P00.Pi (P00.Pi (P00.Pi QuotIndCtx.P5))))
      (P10.lam (P00.Pi (P00.Pi (P00.Pi QuotIndCtx.P5)))
        (P00.lam (P00.Pi (P00.Pi QuotIndCtx.P5))
          (P00.lam (P00.Pi QuotIndCtx.P5) QuotIndCtx.indBody5 QuotIndCtx.indBody5_tp)
          (P00.lam_tp ..))
        (P00.lam_tp ..))
      (P10.lam_tp ..))
    (P11.lam_tp ..)

lemma quotIndPropWitness_tp :
    quotIndPropWitness ≫ U1.tp =
      P11.Pi (P11.Pi (P10.Pi (P00.Pi (P00.Pi (P00.Pi QuotIndCtx.P5))))) :=
  P11.lam_tp ..

/-- Syntactic normal-form type of `HoTT0.SetQuot.indProp`. -/
def quotIndPropExpr {χ : Type*} (cQuot cQuotMk : χ) : SynthLean.Expr χ :=
  .pi 1 1 (.univ 0)
    (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0)))
      (.pi 1 0 (.pi 0 1 (eQuot cQuot (.bvar 1) (.bvar 0)) (.univ 0))
        (.pi 0 0
          (.pi 0 0 (eQuot cQuot (.bvar 2) (.bvar 1))
            (eIsProp0
              (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0)))
              (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 1)))
              (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 2)))))
          (.pi 0 0
            (.pi 0 0 (.el (.bvar 3))
              (.el (.app 0 (.univ 0) (.bvar 2) (eQuotMk cQuot cQuotMk (.bvar 4) (.bvar 3) (.bvar 0)))))
            (.pi 0 0 (eQuot cQuot (.bvar 4) (.bvar 3))
              (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0))))))))

/-- Helper: `P(x)` membership from `p : Q → Type` and `x : Q`. -/
private lemma famApp_mem_ofType {χ : Type*} (I : Interpretation χ S) {Γ : S.CObj}
    (Q : Γ.1 ⟶ U0.Ty) (p : Γ.1 ⟶ U1.Tm) (hp : p ≫ U1.tp = P01.Pi (wkU0 (U0.ext Q)))
    (x : Γ.1 ⟶ U0.Tm) (hx : x ≫ U0.tp = Q)
    {ep ex : SynthLean.Expr χ}
    (hmp : p ∈ I.ofTerm Γ 1 ep h1len)
    (hmx : x ∈ I.ofTerm Γ 0 ex h0len) :
    U0.sec Q x hx ≫ S.el h0lt (P01.unLam (wkU0 (U0.ext Q)) p hp) (P01.unLam_tp ..) ∈
      I.ofType Γ 0 (.el (.app 0 (.univ 0) ep ex)) h0len := by
  have happ := app_mem_ofTerm I h0len h1len hp hx (wkU0_mem_ofType I (Γ := Γ.snoc h0len Q)) hmp hmx
  have hel := el_mem_ofType I ((P01.app_tp ..).trans ((S.homSucc 0 h0lt).comp_wkU _)) happ
  have heq : S.el h0lt (P01.app (wkU0 (U0.ext Q)) p hp x hx)
      ((P01.app_tp ..).trans ((S.homSucc 0 h0lt).comp_wkU _)) =
      U0.sec Q x hx ≫ S.el h0lt (P01.unLam (wkU0 (U0.ext Q)) p hp) (P01.unLam_tp ..) :=
    (S.comp_el h0lt (U0.sec Q x hx) (P01.unLam (wkU0 (U0.ext Q)) p hp) (P01.unLam_tp ..)).symm
  exact heq ▸ hel

lemma quotIndPropWitness_mem_ofType {χ : Type*} (I : Interpretation χ S)
    {cQuot cQuotMk : χ}
    (hQuot : I.ax cQuot 1 h1len = some quotWitness)
    (hQuotMk : I.ax cQuotMk 1 h1len = some quotMkWitness) :
    quotIndPropWitness ≫ U1.tp ∈ I.ofType S.nilCObj 1 (quotIndPropExpr cQuot cQuotMk) h1len := by
  rw [quotIndPropWitness_tp]
  have hA1 : QA1 ∈ I.ofType Q1 0 (.el (.bvar 0)) h0len :=
    el_mem_ofType I ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))
      (bvar_zero_mem I h1len (wkU0 Q0.1))
  have hRel1 : QRel1 ∈ I.ofType Q1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) h1len :=
    relPiTy_mem_ofType I QA1 hA1 rfl
  have hA2 : QA2 ∈ I.ofType Q2 0 (.el (.bvar 1)) h0len :=
    mem_ofType_wk_eq I h1len h0len QRel1 hA1 rfl
  -- `QTy2 ∈ I.ofType Q2 0 (eQuot cQuot (.bvar 1) (.bvar 0))`
  have hvA2 : U1.disp QRel1 ≫ U1.var (wkU0 Q0.1) ∈ I.ofTerm Q2 1 (.bvar 1) h1len := by
    have h0 := bvar_zero_mem I h1len (wkU0 Q0.1)
    have h1 := bvar_succ_mem I h1len h1len QRel1 h0
    exact h1
  have hvA2_tp : (U1.disp QRel1 ≫ U1.var (wkU0 Q0.1)) ≫ U1.tp = wkU0 Q2.1 :=
    (Category.assoc ..).trans <| (congrArg (U1.disp QRel1 ≫ ·) (U1.var_tp (wkU0 Q0.1))).trans
      ((S.homSucc 0 h0lt).comp_wkU _)
  let QA2' : Q2.1 ⟶ U0.Ty := S.el h0lt (U1.disp QRel1 ≫ U1.var (wkU0 Q0.1)) hvA2_tp
  have hQA2_el : QA2' = QA2 :=
    (S.comp_el h0lt (U1.disp QRel1) (U1.var (wkU0 Q0.1))
      ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))).symm
  have hQ2 : QTy2 ∈ I.ofType Q2 0 (eQuot cQuot (.bvar 1) (.bvar 0)) h0len := by
    have haux : ∀ (A' : Q2.1 ⟶ U0.Ty) (hA' : A' = QA2)
        (hr' : U1.var QRel1 ≫ U1.tp = relPiTy A'),
        s0QuotTy A' (relTyOfTm A' (U1.var QRel1) hr') = QTy2 := by rintro _ rfl _; rfl
    have hr' : U1.var QRel1 ≫ U1.tp = relPiTy QA2' :=
      ((U1.var_tp QRel1).trans (comp_relPiTy (U1.disp QRel1) QA1 QA2 rfl)).trans (congrArg relPiTy hQA2_el.symm)
    exact haux QA2' hQA2_el hr' ▸ quotTy_mem_ofType I hQuot hvA2_tp hvA2 hr' (bvar_zero_mem I h1len QRel1)
  have hPTy2 : QuotIndCtx.PTy2 ∈ I.ofType Q2 1 (.pi 0 1 (eQuot cQuot (.bvar 1) (.bvar 0)) (.univ 0)) h1len :=
    pi_mem_ofType I h0len h1len (Γ := Q2) QTy2 (wkU0 (U0.ext QTy2)) hQ2 (wkU0_mem_ofType I)
  -- Context `C3`: `Q3`, `P3`, `hPTy3`
  have hA3 := mem_ofType_wk_eq I h1len h0len (Γ := Q2) QuotIndCtx.PTy2 hA2 (e' := .el (.bvar 2)) rfl
  have hQ3_w := mem_ofType_wk_eq I h1len h0len (Γ := Q2) QuotIndCtx.PTy2 hQ2 (e' := eQuot cQuot (.bvar 2) (.bvar 1))
    (by simp only [eQuot, SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk,
      SynthLean.Expr.snoc, SynthLean.Expr.ofRen, SynthLean.Expr.rename, Function.comp, quotExpr])
  have hQ3 : QuotIndCtx.Q3 ∈ I.ofType QuotIndCtx.C3 0 (eQuot cQuot (.bvar 2) (.bvar 1)) h0len :=
    QuotIndCtx.disp_QTy2_eq_Q3 ▸ hQ3_w
  have hP3 : QuotIndCtx.P3 ∈
      I.ofType (QuotIndCtx.C3.snoc h0len QuotIndCtx.Q3) 0 (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0))) h0len := by
    let C3q : S.CObj := QuotIndCtx.C3.snoc h0len QuotIndCtx.Q3
    let Q3q : C3q.1 ⟶ U0.Ty := U0.disp QuotIndCtx.Q3 ≫ QuotIndCtx.Q3
    have hvp3q : U0.disp QuotIndCtx.Q3 ≫ U1.var QuotIndCtx.PTy2 ∈ I.ofTerm C3q 1 (.bvar 1) h1len := by
      have h0 := bvar_zero_mem I h1len QuotIndCtx.PTy2
      have h1 := bvar_succ_mem I h0len h1len QuotIndCtx.Q3 h0
      exact h1
    have hvp3q_tp : (U0.disp QuotIndCtx.Q3 ≫ U1.var QuotIndCtx.PTy2) ≫ U1.tp = P01.Pi (wkU0 (U0.ext Q3q)) :=
      (Category.assoc ..).trans <| (congrArg (U0.disp QuotIndCtx.Q3 ≫ ·) QuotIndCtx.vP3_tp).trans <|
        (P01.Pi_comp (U0.disp QuotIndCtx.Q3) (A := QuotIndCtx.Q3) (σA := Q3q)
          (B := wkU0 (U0.ext QuotIndCtx.Q3)) (eq := rfl)).symm.trans <|
          congrArg P01.Pi ((S.homSucc 0 h0lt).comp_wkU _)
    have happ := app_mem_ofTerm I h0len h1len hvp3q_tp (U0.var_tp QuotIndCtx.Q3)
      (wkU0_mem_ofType I (Γ := C3q.snoc h0len Q3q)) hvp3q (bvar_zero_mem I h0len QuotIndCtx.Q3)
    have hβ : P01.app (wkU0 (U0.ext Q3q)) (U0.disp QuotIndCtx.Q3 ≫ U1.var QuotIndCtx.PTy2) hvp3q_tp
        (U0.var QuotIndCtx.Q3) (U0.var_tp QuotIndCtx.Q3) =
        P01.unLam (wkU0 (U0.ext QuotIndCtx.Q3)) (U1.var QuotIndCtx.PTy2) QuotIndCtx.vP3_tp := by
      have haux : ∀ (B₁ B₂ : U0.ext Q3q ⟶ U1.Ty) (hB : B₁ = B₂)
          (ht₁ : (U0.disp QuotIndCtx.Q3 ≫ U1.var QuotIndCtx.PTy2) ≫ U1.tp = P01.Pi B₁)
          (ht₂ : (U0.disp QuotIndCtx.Q3 ≫ U1.var QuotIndCtx.PTy2) ≫ U1.tp = P01.Pi B₂),
          P01.app B₁ (U0.disp QuotIndCtx.Q3 ≫ U1.var QuotIndCtx.PTy2) ht₁ (U0.var QuotIndCtx.Q3) (U0.var_tp QuotIndCtx.Q3) =
          P01.app B₂ (U0.disp QuotIndCtx.Q3 ≫ U1.var QuotIndCtx.PTy2) ht₂ (U0.var QuotIndCtx.Q3) (U0.var_tp QuotIndCtx.Q3) := by
        rintro _ _ rfl _ _; rfl
      exact (haux _ _ ((S.homSucc 0 h0lt).comp_wkU _).symm hvp3q_tp _).trans
        (app_disp_var_eq_unLam P01 (wkU0 (U0.ext QuotIndCtx.Q3)) (U1.var QuotIndCtx.PTy2) QuotIndCtx.vP3_tp)
    exact el_mem_ofType I (P01.unLam_tp ..) (hβ ▸ happ)
  have hIsProp3 := isProp0Ty_mem_ofType I (Γ := QuotIndCtx.C3.snoc h0len QuotIndCtx.Q3) QuotIndCtx.P3 hP3
    (eX1 := .el (.app 0 (.univ 0) (.bvar 2) (.bvar 1)))
    (eX2 := .el (.app 0 (.univ 0) (.bvar 3) (.bvar 2)))
    (by simp only [SynthLean.Expr.subst, SynthLean.Expr.wk, SynthLean.Expr.ofRen])
    (by simp only [SynthLean.Expr.subst, SynthLean.Expr.wk, SynthLean.Expr.ofRen])
  have hhPTy3 : QuotIndCtx.hPTy3 ∈ I.ofType QuotIndCtx.C3 0
      (.pi 0 0 (eQuot cQuot (.bvar 2) (.bvar 1))
        (eIsProp0
          (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0)))
          (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 1)))
          (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 2))))) h0len :=
    pi_mem_ofType I h0len h0len (Γ := QuotIndCtx.C3) QuotIndCtx.Q3 (isProp0Ty QuotIndCtx.P3) hQ3 hIsProp3
  -- Context `C4`: `A4`, `Q4`, `fTy4`
  have hA4 := mem_ofType_wk_eq I h0len h0len (Γ := QuotIndCtx.C3) QuotIndCtx.hPTy3 hA3 (e' := .el (.bvar 3)) rfl
  have hQ4_w := mem_ofType_wk_eq I h0len h0len (Γ := QuotIndCtx.C3) QuotIndCtx.hPTy3 hQ3 (e' := eQuot cQuot (.bvar 3) (.bvar 2))
    (by simp only [eQuot, SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk,
      SynthLean.Expr.snoc, SynthLean.Expr.ofRen, SynthLean.Expr.rename, Function.comp, quotExpr])
  have hQ4 : QuotIndCtx.Q4 ∈ I.ofType QuotIndCtx.C4 0 (eQuot cQuot (.bvar 3) (.bvar 2)) h0len :=
    QuotIndCtx.disp_Q3_eq_Q4 ▸ hQ4_w
  -- `P(mk a)` in `C4a = C4.snoc h0len A4`
  let C4a : S.CObj := QuotIndCtx.C4.snoc h0len QuotIndCtx.A4
  have hP4_mk : U0.substCons (U0.disp QuotIndCtx.A4) QuotIndCtx.Q4 (s0QuotMk QuotIndCtx.A4 QuotIndCtx.R4)
      (s0QuotMk_tp QuotIndCtx.A4 QuotIndCtx.R4) ≫ QuotIndCtx.P4 ∈
      I.ofType C4a 0 (.el (.app 0 (.univ 0) (.bvar 2) (eQuotMk cQuot cQuotMk (.bvar 4) (.bvar 3) (.bvar 0)))) h0len := by
    let σ4a2 : C4a.1 ⟶ Q2.1 := U0.disp QuotIndCtx.A4 ≫ QuotIndCtx.σ42
    have hvA4a : σ4a2 ≫ U1.disp QRel1 ≫ U1.var (wkU0 Q0.1) ∈ I.ofTerm C4a 1 (.bvar 4) h1len := by
      have h0 := bvar_zero_mem I h1len (wkU0 Q0.1)
      have h1 := bvar_succ_mem I h1len h1len QRel1 h0
      have h2 := bvar_succ_mem I h1len h1len QuotIndCtx.PTy2 h1
      have h3 := bvar_succ_mem I h0len h1len QuotIndCtx.hPTy3 h2
      have h4 := bvar_succ_mem I h0len h1len QuotIndCtx.A4 h3
      have heq : U0.disp QuotIndCtx.A4 ≫ U0.disp QuotIndCtx.hPTy3 ≫ U1.disp QuotIndCtx.PTy2 ≫
          U1.disp QRel1 ≫ U1.var (wkU0 Q0.1) = σ4a2 ≫ U1.disp QRel1 ≫ U1.var (wkU0 Q0.1) :=
        ((Category.assoc (U0.disp QuotIndCtx.A4) QuotIndCtx.σ42 (U1.disp QRel1 ≫ U1.var (wkU0 Q0.1))).trans <|
          congrArg (U0.disp QuotIndCtx.A4 ≫ ·)
            (Category.assoc (U0.disp QuotIndCtx.hPTy3) (U1.disp QuotIndCtx.PTy2) (U1.disp QRel1 ≫ U1.var (wkU0 Q0.1)))).symm
      exact heq ▸ h4
    have hvA4a_tp : (σ4a2 ≫ U1.disp QRel1 ≫ U1.var (wkU0 Q0.1)) ≫ U1.tp = wkU0 C4a.1 :=
      (Category.assoc ..).trans <| (congrArg (σ4a2 ≫ ·) ((Category.assoc ..).trans <|
        (congrArg (U1.disp QRel1 ≫ ·) (U1.var_tp (wkU0 Q0.1))).trans
          ((S.homSucc 0 h0lt).comp_wkU _))).trans ((S.homSucc 0 h0lt).comp_wkU _)
    let A4a : C4a.1 ⟶ U0.Ty := S.el h0lt (σ4a2 ≫ U1.disp QRel1 ≫ U1.var (wkU0 Q0.1)) hvA4a_tp
    have hA4a_el : A4a = U0.disp QuotIndCtx.A4 ≫ QuotIndCtx.A4 :=
      ((S.comp_el h0lt σ4a2 (U1.disp QRel1 ≫ U1.var (wkU0 Q0.1))
        ((Category.assoc ..).trans <| (congrArg (U1.disp QRel1 ≫ ·) (U1.var_tp (wkU0 Q0.1))).trans
          ((S.homSucc 0 h0lt).comp_wkU _))).symm.trans
        (congrArg (σ4a2 ≫ ·) (S.comp_el h0lt (U1.disp QRel1) (U1.var (wkU0 Q0.1))
          ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))).symm)).trans <|
        (Category.assoc ..).trans (congrArg (U0.disp QuotIndCtx.A4 ≫ ·) QuotIndCtx.σ42_A)
    have hvR4a : σ4a2 ≫ U1.var QRel1 ∈ I.ofTerm C4a 1 (.bvar 3) h1len := by
      have h0 := bvar_zero_mem I h1len QRel1
      have h1 := bvar_succ_mem I h1len h1len QuotIndCtx.PTy2 h0
      have h2 := bvar_succ_mem I h0len h1len QuotIndCtx.hPTy3 h1
      have h3 := bvar_succ_mem I h0len h1len QuotIndCtx.A4 h2
      have heq : U0.disp QuotIndCtx.A4 ≫ U0.disp QuotIndCtx.hPTy3 ≫ U1.disp QuotIndCtx.PTy2 ≫ U1.var QRel1 =
          σ4a2 ≫ U1.var QRel1 :=
        ((Category.assoc (U0.disp QuotIndCtx.A4) QuotIndCtx.σ42 (U1.var QRel1)).trans <|
          congrArg (U0.disp QuotIndCtx.A4 ≫ ·)
            (Category.assoc (U0.disp QuotIndCtx.hPTy3) (U1.disp QuotIndCtx.PTy2) (U1.var QRel1))).symm
      exact heq ▸ h3
    have hvR4a_tp : (σ4a2 ≫ U1.var QRel1) ≫ U1.tp = relPiTy A4a :=
      (Category.assoc ..).trans <|
        (congrArg (σ4a2 ≫ ·) ((U1.var_tp QRel1).trans (comp_relPiTy (U1.disp QRel1) QA1 QA2 rfl))).trans
          (comp_relPiTy σ4a2 QA2 A4a ((Category.assoc ..).trans (congrArg (U0.disp QuotIndCtx.A4 ≫ ·) QuotIndCtx.σ42_A) |>.trans hA4a_el.symm))
    have hR4a_eq : U0.substWk (U0.substWk (U0.disp QuotIndCtx.A4) QuotIndCtx.A4 A4a hA4a_el.symm)
        (U0.disp QuotIndCtx.A4 ≫ QuotIndCtx.A4) (U0.disp A4a ≫ A4a)
        ((Category.assoc ..).symm.trans <| (congrArg (· ≫ QuotIndCtx.A4) (substWk_disp ..)).trans <|
          (Category.assoc ..).trans (congrArg (U0.disp A4a ≫ ·) hA4a_el.symm)) ≫ QuotIndCtx.R4 =
        relTyOfTm A4a (σ4a2 ≫ U1.var QRel1) hvR4a_tp := by
      refine (comp_relTyOfTm (U0.disp QuotIndCtx.A4) QuotIndCtx.A4 A4a hA4a_el.symm (QuotIndCtx.σ42 ≫ U1.var QRel1) QuotIndCtx.vR4_tp).trans ?_
      have haux : ∀ (t₁ t₂ : C4a.1 ⟶ U1.Tm) (ht : t₁ = t₂)
          (ht₁ : t₁ ≫ U1.tp = relPiTy A4a) (ht₂ : t₂ ≫ U1.tp = relPiTy A4a),
          relTyOfTm A4a t₁ ht₁ = relTyOfTm A4a t₂ ht₂ := by rintro _ _ rfl _ _; rfl
      exact haux _ _ (Category.assoc (U0.disp QuotIndCtx.A4) QuotIndCtx.σ42 (U1.var QRel1)).symm _ _
    have hva4a_tp : U0.var QuotIndCtx.A4 ≫ U0.tp = A4a := (U0.var_tp QuotIndCtx.A4).trans hA4a_el.symm
    have hmk4a_eq : U0.sec A4a (U0.var QuotIndCtx.A4) hva4a_tp ≫
        s0QuotMk A4a (relTyOfTm A4a (σ4a2 ≫ U1.var QRel1) hvR4a_tp) =
        s0QuotMk QuotIndCtx.A4 QuotIndCtx.R4 := by
      have hsub : U0.substCons (U0.disp QuotIndCtx.A4) QuotIndCtx.A4 (U0.var QuotIndCtx.A4) (hva4a_tp.trans hA4a_el) = 𝟙 C4a.1 :=
        (U0.disp_pullback QuotIndCtx.A4).hom_ext
          ((substCons_var ..).trans (Category.id_comp _).symm)
          ((substCons_disp ..).trans (Category.id_comp _).symm)
      exact (sec_comp_s0QuotMk_of_substWk (U0.disp QuotIndCtx.A4) QuotIndCtx.A4 QuotIndCtx.R4 A4a hA4a_el.symm _ hR4a_eq _ hva4a_tp).trans
        ((congrArg (· ≫ s0QuotMk QuotIndCtx.A4 QuotIndCtx.R4) hsub).trans (Category.id_comp _))
    have hmk4a_mem : s0QuotMk QuotIndCtx.A4 QuotIndCtx.R4 ∈
        I.ofTerm C4a 0 (eQuotMk cQuot cQuotMk (.bvar 4) (.bvar 3) (.bvar 0)) h0len :=
      hmk4a_eq ▸ quotMkApp_mem_ofTerm I hQuot hQuotMk hvA4a_tp hvA4a hvR4a_tp hvR4a hva4a_tp (bvar_zero_mem I h0len QuotIndCtx.A4)
    have hvp4a : U0.disp QuotIndCtx.A4 ≫ U0.disp QuotIndCtx.hPTy3 ≫ U1.var QuotIndCtx.PTy2 ∈ I.ofTerm C4a 1 (.bvar 2) h1len := by
      have h0 := bvar_zero_mem I h1len QuotIndCtx.PTy2
      have h1 := bvar_succ_mem I h0len h1len QuotIndCtx.hPTy3 h0
      have h2 := bvar_succ_mem I h0len h1len QuotIndCtx.A4 h1
      exact h2
    have hQ4a_eq : (U0.disp QuotIndCtx.A4 ≫ U0.disp QuotIndCtx.hPTy3) ≫ QuotIndCtx.Q3 = U0.disp QuotIndCtx.A4 ≫ QuotIndCtx.Q4 :=
      (Category.assoc ..).trans (congrArg (U0.disp QuotIndCtx.A4 ≫ ·) QuotIndCtx.disp_Q3_eq_Q4)
    have hvp4a_tp : (U0.disp QuotIndCtx.A4 ≫ U0.disp QuotIndCtx.hPTy3 ≫ U1.var QuotIndCtx.PTy2) ≫ U1.tp =
        P01.Pi (wkU0 (U0.ext (U0.disp QuotIndCtx.A4 ≫ QuotIndCtx.Q4))) :=
      (Category.assoc ..).trans <| (congrArg (U0.disp QuotIndCtx.A4 ≫ ·) <|
        (Category.assoc ..).trans (congrArg (U0.disp QuotIndCtx.hPTy3 ≫ ·) QuotIndCtx.vP3_tp)).trans <|
        (Category.assoc ..).symm.trans <|
          (P01.Pi_comp (U0.disp QuotIndCtx.A4 ≫ U0.disp QuotIndCtx.hPTy3) (A := QuotIndCtx.Q3)
            (σA := U0.disp QuotIndCtx.A4 ≫ QuotIndCtx.Q4) (B := wkU0 (U0.ext QuotIndCtx.Q3)) (eq := hQ4a_eq)).symm.trans <|
            congrArg P01.Pi ((S.homSucc 0 h0lt).comp_wkU _)
    have hfam := famApp_mem_ofType I (Γ := C4a) (U0.disp QuotIndCtx.A4 ≫ QuotIndCtx.Q4)
      (U0.disp QuotIndCtx.A4 ≫ U0.disp QuotIndCtx.hPTy3 ≫ U1.var QuotIndCtx.PTy2) hvp4a_tp
      (s0QuotMk QuotIndCtx.A4 QuotIndCtx.R4) (s0QuotMk_tp QuotIndCtx.A4 QuotIndCtx.R4) hvp4a hmk4a_mem
    have hfam_eq : U0.sec (U0.disp QuotIndCtx.A4 ≫ QuotIndCtx.Q4) (s0QuotMk QuotIndCtx.A4 QuotIndCtx.R4) (s0QuotMk_tp QuotIndCtx.A4 QuotIndCtx.R4) ≫
          S.el h0lt (P01.unLam (wkU0 (U0.ext (U0.disp QuotIndCtx.A4 ≫ QuotIndCtx.Q4)))
            (U0.disp QuotIndCtx.A4 ≫ U0.disp QuotIndCtx.hPTy3 ≫ U1.var QuotIndCtx.PTy2) hvp4a_tp) (P01.unLam_tp ..) =
        U0.substCons (U0.disp QuotIndCtx.A4) QuotIndCtx.Q4 (s0QuotMk QuotIndCtx.A4 QuotIndCtx.R4) (s0QuotMk_tp QuotIndCtx.A4 QuotIndCtx.R4) ≫
          QuotIndCtx.P4 := by
      have hun := P01.unLam_comp (U0.disp QuotIndCtx.A4 ≫ U0.disp QuotIndCtx.hPTy3) hQ4a_eq
        (U1.var QuotIndCtx.PTy2) QuotIndCtx.vP3_tp (B := wkU0 (U0.ext QuotIndCtx.Q3))
      have haux : ∀ (B₁ B₂ : U0.ext (U0.disp QuotIndCtx.A4 ≫ QuotIndCtx.Q4) ⟶ U1.Ty) (hB : B₁ = B₂)
          (t₁ t₂ : C4a.1 ⟶ U1.Tm) (ht : t₁ = t₂)
          (ht₁ : t₁ ≫ U1.tp = P01.Pi B₁) (ht₂ : t₂ ≫ U1.tp = P01.Pi B₂),
          P01.unLam B₁ t₁ ht₁ = P01.unLam B₂ t₂ ht₂ := by rintro _ _ rfl _ _ rfl _ _; rfl
      have hel_eq : S.el h0lt (P01.unLam (wkU0 (U0.ext (U0.disp QuotIndCtx.A4 ≫ QuotIndCtx.Q4)))
            (U0.disp QuotIndCtx.A4 ≫ U0.disp QuotIndCtx.hPTy3 ≫ U1.var QuotIndCtx.PTy2) hvp4a_tp) (P01.unLam_tp ..) =
          U0.substWk (U0.disp QuotIndCtx.A4 ≫ U0.disp QuotIndCtx.hPTy3) QuotIndCtx.Q3 (U0.disp QuotIndCtx.A4 ≫ QuotIndCtx.Q4) hQ4a_eq ≫
            QuotIndCtx.P3 := by
        have hu : P01.unLam (wkU0 (U0.ext (U0.disp QuotIndCtx.A4 ≫ QuotIndCtx.Q4)))
              (U0.disp QuotIndCtx.A4 ≫ U0.disp QuotIndCtx.hPTy3 ≫ U1.var QuotIndCtx.PTy2) hvp4a_tp =
            U0.substWk (U0.disp QuotIndCtx.A4 ≫ U0.disp QuotIndCtx.hPTy3) QuotIndCtx.Q3 (U0.disp QuotIndCtx.A4 ≫ QuotIndCtx.Q4) hQ4a_eq ≫
              P01.unLam (wkU0 (U0.ext QuotIndCtx.Q3)) (U1.var QuotIndCtx.PTy2) QuotIndCtx.vP3_tp :=
          (haux _ _ ((S.homSucc 0 h0lt).comp_wkU _).symm _ _
            (Category.assoc (U0.disp QuotIndCtx.A4) (U0.disp QuotIndCtx.hPTy3) (U1.var QuotIndCtx.PTy2)).symm hvp4a_tp _).trans hun
        have hauxEl : ∀ (u₁ u₂ : U0.ext (U0.disp QuotIndCtx.A4 ≫ QuotIndCtx.Q4) ⟶ U1.Tm) (hu : u₁ = u₂)
            (hu₁ : u₁ ≫ U1.tp = wkU0 _) (hu₂ : u₂ ≫ U1.tp = wkU0 _),
            S.el h0lt u₁ hu₁ = S.el h0lt u₂ hu₂ := by rintro _ _ rfl _ _; rfl
        exact (hauxEl _ _ hu (P01.unLam_tp ..) _).trans
          (S.comp_el h0lt _ (P01.unLam (wkU0 (U0.ext QuotIndCtx.Q3)) (U1.var QuotIndCtx.PTy2) QuotIndCtx.vP3_tp) (P01.unLam_tp ..)).symm
      let sec4 := U0.sec (U0.disp QuotIndCtx.A4 ≫ QuotIndCtx.Q4) (s0QuotMk QuotIndCtx.A4 QuotIndCtx.R4) (s0QuotMk_tp QuotIndCtx.A4 QuotIndCtx.R4)
      let sc4 := U0.substCons (U0.disp QuotIndCtx.A4) QuotIndCtx.Q4 (s0QuotMk QuotIndCtx.A4 QuotIndCtx.R4) (s0QuotMk_tp QuotIndCtx.A4 QuotIndCtx.R4)
      have hsec : sec4 ≫ U0.substWk (U0.disp QuotIndCtx.A4 ≫ U0.disp QuotIndCtx.hPTy3) QuotIndCtx.Q3 (U0.disp QuotIndCtx.A4 ≫ QuotIndCtx.Q4) hQ4a_eq =
          sc4 ≫ U0.substWk (U0.disp QuotIndCtx.hPTy3) QuotIndCtx.Q3 QuotIndCtx.Q4 QuotIndCtx.disp_Q3_eq_Q4 :=
        (U0.disp_pullback QuotIndCtx.Q3).hom_ext
          ((Category.assoc ..).trans <| (congrArg (sec4 ≫ ·) (substWk_var ..)).trans <| (sec_var ..).trans <|
            ((Category.assoc ..).trans <| (congrArg (sc4 ≫ ·) (substWk_var ..)).trans (substCons_var ..)).symm)
          ((Category.assoc ..).trans <| (congrArg (sec4 ≫ ·) (substWk_disp ..)).trans <|
            (Category.assoc ..).symm.trans <| (congrArg (· ≫ (U0.disp QuotIndCtx.A4 ≫ U0.disp QuotIndCtx.hPTy3)) (sec_disp ..)).trans <|
              (Category.id_comp _).trans <|
                ((Category.assoc ..).trans <| (congrArg (sc4 ≫ ·) (substWk_disp ..)).trans <|
                  (Category.assoc ..).symm.trans (congrArg (· ≫ U0.disp QuotIndCtx.hPTy3) (substCons_disp ..))).symm)
      exact (congrArg (sec4 ≫ ·) hel_eq).trans <|
        (Category.assoc ..).symm.trans <| (congrArg (· ≫ QuotIndCtx.P3) hsec).trans (Category.assoc ..)
    exact hfam_eq ▸ hfam
  have hfTy4 : QuotIndCtx.fTy4 ∈ I.ofType QuotIndCtx.C4 0
      (.pi 0 0 (.el (.bvar 3))
        (.el (.app 0 (.univ 0) (.bvar 2) (eQuotMk cQuot cQuotMk (.bvar 4) (.bvar 3) (.bvar 0))))) h0len :=
    pi_mem_ofType I h0len h0len (Γ := QuotIndCtx.C4) QuotIndCtx.A4
      (U0.substCons (U0.disp QuotIndCtx.A4) QuotIndCtx.Q4 (s0QuotMk QuotIndCtx.A4 QuotIndCtx.R4)
        (s0QuotMk_tp QuotIndCtx.A4 QuotIndCtx.R4) ≫ QuotIndCtx.P4)
      hA4 hP4_mk
  -- Context `C5`: `Q5`, `P5`
  have hQ5_w := mem_ofType_wk_eq I h0len h0len (Γ := QuotIndCtx.C4) QuotIndCtx.fTy4 hQ4 (e' := eQuot cQuot (.bvar 4) (.bvar 3))
    (by simp only [eQuot, SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk,
      SynthLean.Expr.snoc, SynthLean.Expr.ofRen, SynthLean.Expr.rename, Function.comp, quotExpr])
  have hQ5 : QuotIndCtx.Q5 ∈ I.ofType QuotIndCtx.C5 0 (eQuot cQuot (.bvar 4) (.bvar 3)) h0len :=
    QuotIndCtx.disp_Q4_eq_Q5 ▸ hQ5_w
  have hP5 : QuotIndCtx.P5 ∈ I.ofType (QuotIndCtx.C5.snoc h0len QuotIndCtx.Q5) 0
      (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0))) h0len := by
    let C5q : S.CObj := QuotIndCtx.C5.snoc h0len QuotIndCtx.Q5
    have hvp5q : U0.disp QuotIndCtx.Q5 ≫ U0.disp QuotIndCtx.fTy4 ≫ U0.disp QuotIndCtx.hPTy3 ≫ U1.var QuotIndCtx.PTy2 ∈
        I.ofTerm C5q 1 (.bvar 3) h1len := by
      have h0 := bvar_zero_mem I h1len QuotIndCtx.PTy2
      have h1 := bvar_succ_mem I h0len h1len QuotIndCtx.hPTy3 h0
      have h2 := bvar_succ_mem I h0len h1len QuotIndCtx.fTy4 h1
      have h3 := bvar_succ_mem I h0len h1len QuotIndCtx.Q5 h2
      exact h3
    let σ5q3 : C5q.1 ⟶ QuotIndCtx.C3.1 := U0.disp QuotIndCtx.Q5 ≫ U0.disp QuotIndCtx.fTy4 ≫ U0.disp QuotIndCtx.hPTy3
    have hσ5q3_Q : σ5q3 ≫ QuotIndCtx.Q3 = U0.disp QuotIndCtx.Q5 ≫ QuotIndCtx.Q5 :=
      (Category.assoc ..).trans (congrArg (U0.disp QuotIndCtx.Q5 ≫ ·) QuotIndCtx.disp5_Q3_eq_Q5)
    have hvp5q_tp : (U0.disp QuotIndCtx.Q5 ≫ U0.disp QuotIndCtx.fTy4 ≫ U0.disp QuotIndCtx.hPTy3 ≫ U1.var QuotIndCtx.PTy2) ≫ U1.tp =
        P01.Pi (wkU0 (U0.ext (U0.disp QuotIndCtx.Q5 ≫ QuotIndCtx.Q5))) :=
      (Category.assoc ..).trans <| (congrArg (U0.disp QuotIndCtx.Q5 ≫ ·) <|
        (Category.assoc ..).trans <| (congrArg (U0.disp QuotIndCtx.fTy4 ≫ ·) <|
          (Category.assoc ..).trans (congrArg (U0.disp QuotIndCtx.hPTy3 ≫ ·) QuotIndCtx.vP3_tp))).trans <|
        ((Category.assoc ..).symm.trans <| (congrArg (· ≫ P01.Pi (wkU0 (U0.ext QuotIndCtx.Q3)))
          (Category.assoc (U0.disp QuotIndCtx.Q5) (U0.disp QuotIndCtx.fTy4) (U0.disp QuotIndCtx.hPTy3)))).trans <|
          (P01.Pi_comp σ5q3 (A := QuotIndCtx.Q3) (σA := U0.disp QuotIndCtx.Q5 ≫ QuotIndCtx.Q5)
            (B := wkU0 (U0.ext QuotIndCtx.Q3)) (eq := hσ5q3_Q)).symm.trans <|
            congrArg P01.Pi ((S.homSucc 0 h0lt).comp_wkU _)
    have hfam := famApp_mem_ofType I (Γ := C5q) (U0.disp QuotIndCtx.Q5 ≫ QuotIndCtx.Q5)
      (U0.disp QuotIndCtx.Q5 ≫ U0.disp QuotIndCtx.fTy4 ≫ U0.disp QuotIndCtx.hPTy3 ≫ U1.var QuotIndCtx.PTy2) hvp5q_tp
      (U0.var QuotIndCtx.Q5) (U0.var_tp QuotIndCtx.Q5) hvp5q (bvar_zero_mem I h0len QuotIndCtx.Q5)
    have hfam_eq : U0.sec (U0.disp QuotIndCtx.Q5 ≫ QuotIndCtx.Q5) (U0.var QuotIndCtx.Q5) (U0.var_tp QuotIndCtx.Q5) ≫
          S.el h0lt (P01.unLam (wkU0 (U0.ext (U0.disp QuotIndCtx.Q5 ≫ QuotIndCtx.Q5)))
            (U0.disp QuotIndCtx.Q5 ≫ U0.disp QuotIndCtx.fTy4 ≫ U0.disp QuotIndCtx.hPTy3 ≫ U1.var QuotIndCtx.PTy2) hvp5q_tp) (P01.unLam_tp ..) =
        QuotIndCtx.P5 := by
      have hun := P01.unLam_comp σ5q3 hσ5q3_Q (U1.var QuotIndCtx.PTy2) QuotIndCtx.vP3_tp (B := wkU0 (U0.ext QuotIndCtx.Q3))
      have haux : ∀ (B₁ B₂ : U0.ext (U0.disp QuotIndCtx.Q5 ≫ QuotIndCtx.Q5) ⟶ U1.Ty) (hB : B₁ = B₂)
          (t₁ t₂ : C5q.1 ⟶ U1.Tm) (ht : t₁ = t₂)
          (ht₁ : t₁ ≫ U1.tp = P01.Pi B₁) (ht₂ : t₂ ≫ U1.tp = P01.Pi B₂),
          P01.unLam B₁ t₁ ht₁ = P01.unLam B₂ t₂ ht₂ := by rintro _ _ rfl _ _ rfl _ _; rfl
      have ht_eq : U0.disp QuotIndCtx.Q5 ≫ U0.disp QuotIndCtx.fTy4 ≫ U0.disp QuotIndCtx.hPTy3 ≫ U1.var QuotIndCtx.PTy2 =
          σ5q3 ≫ U1.var QuotIndCtx.PTy2 :=
        ((Category.assoc (U0.disp QuotIndCtx.Q5) (U0.disp QuotIndCtx.fTy4 ≫ U0.disp QuotIndCtx.hPTy3) (U1.var QuotIndCtx.PTy2)).trans <|
          congrArg (U0.disp QuotIndCtx.Q5 ≫ ·)
            (Category.assoc (U0.disp QuotIndCtx.fTy4) (U0.disp QuotIndCtx.hPTy3) (U1.var QuotIndCtx.PTy2))).symm
      have hel_eq : S.el h0lt (P01.unLam (wkU0 (U0.ext (U0.disp QuotIndCtx.Q5 ≫ QuotIndCtx.Q5)))
            (U0.disp QuotIndCtx.Q5 ≫ U0.disp QuotIndCtx.fTy4 ≫ U0.disp QuotIndCtx.hPTy3 ≫ U1.var QuotIndCtx.PTy2) hvp5q_tp) (P01.unLam_tp ..) =
          U0.substWk σ5q3 QuotIndCtx.Q3 (U0.disp QuotIndCtx.Q5 ≫ QuotIndCtx.Q5) hσ5q3_Q ≫ QuotIndCtx.P3 := by
        have hu := (haux _ _ ((S.homSucc 0 h0lt).comp_wkU _).symm _ _ ht_eq hvp5q_tp _).trans hun
        have hauxEl : ∀ (u₁ u₂ : U0.ext (U0.disp QuotIndCtx.Q5 ≫ QuotIndCtx.Q5) ⟶ U1.Tm) (hu : u₁ = u₂)
            (hu₁ : u₁ ≫ U1.tp = wkU0 _) (hu₂ : u₂ ≫ U1.tp = wkU0 _),
            S.el h0lt u₁ hu₁ = S.el h0lt u₂ hu₂ := by rintro _ _ rfl _ _; rfl
        exact (hauxEl _ _ hu (P01.unLam_tp ..) _).trans
          (S.comp_el h0lt _ (P01.unLam (wkU0 (U0.ext QuotIndCtx.Q3)) (U1.var QuotIndCtx.PTy2) QuotIndCtx.vP3_tp) (P01.unLam_tp ..)).symm
      let sec5 := U0.sec (U0.disp QuotIndCtx.Q5 ≫ QuotIndCtx.Q5) (U0.var QuotIndCtx.Q5) (U0.var_tp QuotIndCtx.Q5)
      have hsec : sec5 ≫ U0.substWk σ5q3 QuotIndCtx.Q3 (U0.disp QuotIndCtx.Q5 ≫ QuotIndCtx.Q5) hσ5q3_Q =
          U0.substWk (U0.disp QuotIndCtx.fTy4 ≫ U0.disp QuotIndCtx.hPTy3) QuotIndCtx.Q3 QuotIndCtx.Q5 QuotIndCtx.disp5_Q3_eq_Q5 :=
        (U0.disp_pullback QuotIndCtx.Q3).hom_ext
          ((Category.assoc ..).trans <| (congrArg (sec5 ≫ ·) (substWk_var ..)).trans <| (sec_var ..).trans (substWk_var ..).symm)
          ((Category.assoc ..).trans <| (congrArg (sec5 ≫ ·) (substWk_disp ..)).trans <|
            (Category.assoc ..).symm.trans <| (congrArg (· ≫ σ5q3) (sec_disp ..)).trans <|
              (Category.id_comp _).trans (substWk_disp ..).symm)
      exact (congrArg (sec5 ≫ ·) hel_eq).trans <|
        (Category.assoc ..).symm.trans <| (congrArg (· ≫ QuotIndCtx.P3) hsec).trans QuotIndCtx.substWk_P3_eq_P5
    exact hfam_eq ▸ hfam
  -- Wrap in 6 Pis
  have hPi5 := pi_mem_ofType I h0len h0len (Γ := QuotIndCtx.C5) QuotIndCtx.Q5 QuotIndCtx.P5 hQ5 hP5
  have hPi4 := pi_mem_ofType I h0len h0len (Γ := QuotIndCtx.C4) QuotIndCtx.fTy4 (P00.Pi QuotIndCtx.P5) hfTy4 hPi5
  have hPi3 := pi_mem_ofType I h0len h0len (Γ := QuotIndCtx.C3) QuotIndCtx.hPTy3 (P00.Pi (P00.Pi QuotIndCtx.P5)) hhPTy3 hPi4
  have hPi2 := pi_mem_ofType I h1len h0len (Γ := Q2) QuotIndCtx.PTy2 (P00.Pi (P00.Pi (P00.Pi QuotIndCtx.P5))) hPTy2 hPi3
  have hPi1 := pi_mem_ofType I h1len h1len (Γ := Q1) QRel1 (P10.Pi (P00.Pi (P00.Pi (P00.Pi QuotIndCtx.P5)))) hRel1 hPi2
  exact pi_mem_ofType I h1len h1len (Γ := Q0) (wkU0 Q0.1) (P11.Pi (P10.Pi (P00.Pi (P00.Pi (P00.Pi QuotIndCtx.P5))))) (wkU0_mem_ofType I) hPi1

end

end GroupoidModel.SetModel.QuotBridge
