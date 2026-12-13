module

public import HoTTLean.Groupoids.SetModelQuotBridgeElim

/-!
# Semantic Witnesses & Bridges for `SetQuot.rec₀` and `SetQuot.rec₀_mk`

Constructs closed semantic witnesses in `GroupoidModel.SetModel.uHomSeq` for:
- `HoTT0.SetQuot.rec₀`
- `HoTT0.SetQuot.rec₀_mk`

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

/-! ## Reusable `isProp₀` / `isSet₀` semantic types -/

/-- `isProp₀ X := ∀ x y : X, Id X x y` at level 0. -/
def isProp0Ty {Γ : Ctx.{4}} (X : Γ ⟶ U0.Ty) : Γ ⟶ U0.Ty :=
  let X1 : U0.ext X ⟶ U0.Ty := U0.disp X ≫ X
  let X2 : U0.ext X1 ⟶ U0.Ty := U0.disp X1 ≫ X1
  let idX : U0.ext X1 ⟶ U0.Ty :=
    I0.Id (U0.disp X1 ≫ U0.var X) (U0.var X1)
      ((Category.assoc ..).trans (congrArg (U0.disp X1 ≫ ·) (U0.var_tp X)))
      (U0.var_tp X1)
  let _ := X2
  P00.Pi (P00.Pi idX)

/-- `isSet₀ X := ∀ x y : X, ∀ p q : Id X x y, Id (Id X x y) p q` at level 0. -/
def isSet0Ty {Γ : Ctx.{4}} (X : Γ ⟶ U0.Ty) : Γ ⟶ U0.Ty :=
  let X1 : U0.ext X ⟶ U0.Ty := U0.disp X ≫ X
  let idX2 : U0.ext X1 ⟶ U0.Ty :=
    I0.Id (U0.disp X1 ≫ U0.var X) (U0.var X1)
      ((Category.assoc ..).trans (congrArg (U0.disp X1 ≫ ·) (U0.var_tp X)))
      (U0.var_tp X1)
  P00.Pi (P00.Pi (isProp0Ty idX2))

/-- Syntactic `isProp₀ eX` where `eX1 = wk eX`, `eX2 = wk eX1`. -/
def eIsProp0 {χ : Type*} (eX eX1 eX2 : SynthLean.Expr χ) : SynthLean.Expr χ :=
  .pi 0 0 eX (.pi 0 0 eX1 (.Id eX2 (.bvar 1) (.bvar 0)))

/-- Syntactic `isSet₀ eX` where `eX1..eX4` are 1..4 weakenings of `eX`. -/
def eIsSet0 {χ : Type*} (eX eX1 eX2 eX3 eX4 : SynthLean.Expr χ) : SynthLean.Expr χ :=
  .pi 0 0 eX (.pi 0 0 eX1
    (.pi 0 0 (.Id eX2 (.bvar 1) (.bvar 0))
      (.pi 0 0 (.Id eX3 (.bvar 2) (.bvar 1))
        (.Id (.Id eX4 (.bvar 3) (.bvar 2)) (.bvar 1) (.bvar 0)))))

lemma isProp0Ty_mem_ofType {χ : Type*} (I : Interpretation χ S) {Γ : S.CObj}
    (X : Γ.1 ⟶ U0.Ty) {eX eX1 eX2 : SynthLean.Expr χ}
    (hX : X ∈ I.ofType Γ 0 eX h0len)
    (he1 : eX.subst SynthLean.Expr.wk = eX1)
    (he2 : eX1.subst SynthLean.Expr.wk = eX2) :
    isProp0Ty X ∈ I.ofType Γ 0 (eIsProp0 eX eX1 eX2) h0len := by
  let Γ1 : S.CObj := Γ.snoc h0len X
  let X1 : Γ1.1 ⟶ U0.Ty := U0.disp X ≫ X
  let Γ2 : S.CObj := Γ1.snoc h0len X1
  let X2 : Γ2.1 ⟶ U0.Ty := U0.disp X1 ≫ X1
  have hX1 : X1 ∈ I.ofType Γ1 0 eX1 h0len := mem_ofType_wk_eq I h0len h0len X hX he1
  have hX2 : X2 ∈ I.ofType Γ2 0 eX2 h0len := mem_ofType_wk_eq I h0len h0len X1 hX1 he2
  have hv1 : U0.disp X1 ≫ U0.var X ∈ I.ofTerm Γ2 0 (.bvar 1) h0len := by
    have h0 := bvar_zero_mem I h0len X
    have h1 := bvar_succ_mem I h0len h0len X1 h0
    exact h1
  have hv0 : U0.var X1 ∈ I.ofTerm Γ2 0 (.bvar 0) h0len := bvar_zero_mem I h0len X1
  have hId : I0.Id (U0.disp X1 ≫ U0.var X) (U0.var X1)
      ((Category.assoc ..).trans (congrArg (U0.disp X1 ≫ ·) (U0.var_tp X))) (U0.var_tp X1) ∈
      I.ofType Γ2 0 (.Id eX2 (.bvar 1) (.bvar 0)) h0len :=
    id_mem_ofType0 I _ _ hX2 hv1 hv0
  have hPi1 := pi_mem_ofType I h0len h0len (Γ := Γ1) X1 _ hX1 hId
  exact pi_mem_ofType I h0len h0len (Γ := Γ) X _ hX hPi1

lemma isSet0Ty_mem_ofType {χ : Type*} (I : Interpretation χ S) {Γ : S.CObj}
    (X : Γ.1 ⟶ U0.Ty) {eX eX1 eX2 eX3 eX4 : SynthLean.Expr χ}
    (hX : X ∈ I.ofType Γ 0 eX h0len)
    (he1 : eX.subst SynthLean.Expr.wk = eX1)
    (he2 : eX1.subst SynthLean.Expr.wk = eX2)
    (he3 : eX2.subst SynthLean.Expr.wk = eX3)
    (he4 : eX3.subst SynthLean.Expr.wk = eX4) :
    isSet0Ty X ∈ I.ofType Γ 0 (eIsSet0 eX eX1 eX2 eX3 eX4) h0len := by
  let Γ1 : S.CObj := Γ.snoc h0len X
  let X1 : Γ1.1 ⟶ U0.Ty := U0.disp X ≫ X
  let Γ2 : S.CObj := Γ1.snoc h0len X1
  let X2 : Γ2.1 ⟶ U0.Ty := U0.disp X1 ≫ X1
  have hX1 : X1 ∈ I.ofType Γ1 0 eX1 h0len := mem_ofType_wk_eq I h0len h0len X hX he1
  have hX2 : X2 ∈ I.ofType Γ2 0 eX2 h0len := mem_ofType_wk_eq I h0len h0len X1 hX1 he2
  have hv1 : U0.disp X1 ≫ U0.var X ∈ I.ofTerm Γ2 0 (.bvar 1) h0len := by
    have h0 := bvar_zero_mem I h0len X
    have h1 := bvar_succ_mem I h0len h0len X1 h0
    exact h1
  have hv0 : U0.var X1 ∈ I.ofTerm Γ2 0 (.bvar 0) h0len := bvar_zero_mem I h0len X1
  let idX2 : Γ2.1 ⟶ U0.Ty :=
    I0.Id (U0.disp X1 ≫ U0.var X) (U0.var X1)
      ((Category.assoc ..).trans (congrArg (U0.disp X1 ≫ ·) (U0.var_tp X))) (U0.var_tp X1)
  have hId2 : idX2 ∈ I.ofType Γ2 0 (.Id eX2 (.bvar 1) (.bvar 0)) h0len :=
    id_mem_ofType0 I _ _ hX2 hv1 hv0
  have hProp2 : isProp0Ty idX2 ∈
      I.ofType Γ2 0
        (eIsProp0 (.Id eX2 (.bvar 1) (.bvar 0)) (.Id eX3 (.bvar 2) (.bvar 1)) (.Id eX4 (.bvar 3) (.bvar 2))) h0len :=
    isProp0Ty_mem_ofType I idX2 hId2
      (by simp only [SynthLean.Expr.subst, he3]; rfl)
      (by simp only [SynthLean.Expr.subst, he4]; rfl)
  have hPi1 := pi_mem_ofType I h0len h0len (Γ := Γ1) X1 (isProp0Ty idX2) hX1 hProp2
  exact pi_mem_ofType I h0len h0len (Γ := Γ) X (P00.Pi (isProp0Ty idX2)) hX hPi1

/-! ## Helper: pulling back `R`-respecting map type `hTy` along a substitution -/

lemma comp_hTy_id {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ)
    (A : Γ ⟶ U0.Ty) (R : U0.ext (U0.disp A ≫ A) ⟶ U0.Ty) (B : Γ ⟶ U0.Ty)
    (f : U0.ext A ⟶ U0.Tm) (hf : f ≫ U0.tp = U0.disp A ≫ B)
    (A' : Δ ⟶ U0.Ty) (hA : σ ≫ A = A')
    (R' : U0.ext (U0.disp A' ≫ A') ⟶ U0.Ty)
    (hR : U0.substWk (U0.substWk σ A A' hA) (U0.disp A ≫ A) (U0.disp A' ≫ A')
      ((Category.assoc ..).symm.trans <| (congrArg (· ≫ A) (substWk_disp ..)).trans <|
        (Category.assoc ..).trans (congrArg (U0.disp A' ≫ ·) hA)) ≫ R = R')
    (B' : Δ ⟶ U0.Ty) (hB : σ ≫ B = B')
    (f' : U0.ext A' ⟶ U0.Tm) (hf_eq : U0.substWk σ A A' hA ≫ f = f')
    (hf' : f' ≫ U0.tp = U0.disp A' ≫ B') :
    σ ≫ P00.Pi (P00.Pi (P00.Pi
      (I0.Id (U0.disp R ≫ U0.disp (U0.disp A ≫ A) ≫ f)
        (U0.disp R ≫ U0.substWk (U0.disp A) A (U0.disp A ≫ A) rfl ≫ f)
        (quot_mkA_tp A R B f hf) (quot_mkB_tp A R B f hf)))) =
    P00.Pi (P00.Pi (P00.Pi
      (I0.Id (U0.disp R' ≫ U0.disp (U0.disp A' ≫ A') ≫ f')
        (U0.disp R' ≫ U0.substWk (U0.disp A') A' (U0.disp A' ≫ A') rfl ≫ f')
        (quot_mkA_tp A' R' B' f' hf') (quot_mkB_tp A' R' B' f' hf')))) := by
  let w1 := U0.substWk σ A A' hA
  have hAA : w1 ≫ U0.disp A ≫ A = U0.disp A' ≫ A' :=
    (Category.assoc ..).symm.trans <| (congrArg (· ≫ A) (substWk_disp ..)).trans <|
      (Category.assoc ..).trans (congrArg (U0.disp A' ≫ ·) hA)
  let w2 := U0.substWk w1 (U0.disp A ≫ A) (U0.disp A' ≫ A') hAA
  let w3 := U0.substWk w2 R R' hR
  refine (P00.Pi_comp σ (A := A) (σA := A') (B := _) (eq := hA)).symm.trans (congrArg P00.Pi ?_)
  refine (P00.Pi_comp w1 (A := U0.disp A ≫ A) (σA := U0.disp A' ≫ A') (B := _) (eq := hAA)).symm.trans (congrArg P00.Pi ?_)
  refine (P00.Pi_comp w2 (A := R) (σA := R') (B := _) (eq := hR)).symm.trans (congrArg P00.Pi ?_)
  refine (I0.Id_comp w3 ..).symm.trans ?_
  have hw3_B : w3 ≫ U0.disp R ≫ U0.disp (U0.disp A ≫ A) ≫ U0.disp A ≫ B =
      U0.disp R' ≫ U0.disp (U0.disp A' ≫ A') ≫ U0.disp A' ≫ B' := by
    have s1 : w3 ≫ U0.disp R = U0.disp R' ≫ w2 := substWk_disp ..
    have s2 : w2 ≫ U0.disp (U0.disp A ≫ A) = U0.disp (U0.disp A' ≫ A') ≫ w1 := substWk_disp ..
    have s3 : w1 ≫ U0.disp A = U0.disp A' ≫ σ := substWk_disp ..
    rw [← Category.assoc, s1, Category.assoc, ← Category.assoc w2, s2, Category.assoc,
      ← Category.assoc w1, s3, Category.assoc, hB]
  have hw3_fa : w3 ≫ U0.disp R ≫ U0.disp (U0.disp A ≫ A) ≫ f =
      U0.disp R' ≫ U0.disp (U0.disp A' ≫ A') ≫ f' := by
    have s1 : w3 ≫ U0.disp R = U0.disp R' ≫ w2 := substWk_disp ..
    have s2 : w2 ≫ U0.disp (U0.disp A ≫ A) = U0.disp (U0.disp A' ≫ A') ≫ w1 := substWk_disp ..
    rw [← Category.assoc, s1, Category.assoc, ← Category.assoc w2, s2, Category.assoc, hf_eq]
  have hw3_fb : w3 ≫ U0.disp R ≫ U0.substWk (U0.disp A) A (U0.disp A ≫ A) rfl ≫ f =
      U0.disp R' ≫ U0.substWk (U0.disp A') A' (U0.disp A' ≫ A') rfl ≫ f' := by
    have s1 : w3 ≫ U0.disp R = U0.disp R' ≫ w2 := substWk_disp ..
    have sw : w2 ≫ U0.substWk (U0.disp A) A (U0.disp A ≫ A) rfl =
        U0.substWk (U0.disp A') A' (U0.disp A' ≫ A') rfl ≫ w1 := by
      apply (U0.disp_pullback A).hom_ext
      · rw [Category.assoc, substWk_var, substWk_var, Category.assoc, substWk_var, substWk_var]
      · rw [Category.assoc, substWk_disp, ← Category.assoc, substWk_disp, Category.assoc,
          substWk_disp, Category.assoc (U0.substWk ..), substWk_disp,
          ← Category.assoc (U0.substWk ..), substWk_disp, Category.assoc]
    rw [← Category.assoc, s1, Category.assoc, ← Category.assoc w2, sw, Category.assoc, hf_eq]
  exact id0_congr hw3_B hw3_fa hw3_fb _ _ _ _

/-! ## 5. `SetQuot.rec₀` & 6. `SetQuot.rec₀_mk` (shared context `QuotRecCtx`) -/

namespace QuotRecCtx

/-- `C3 = (A : Type, R : A → A → Type, B : Type)`. -/
abbrev C3 : S.CObj := Q2.snoc h1len (wkU0 Q2.1)
abbrev A3 : C3.1 ⟶ U0.Ty := U1.disp (wkU0 Q2.1) ≫ QA2
abbrev B3 : C3.1 ⟶ U0.Ty :=
  S.el h0lt (U1.var (wkU0 Q2.1)) ((U1.var_tp (wkU0 Q2.1)).trans ((S.homSucc 0 h0lt).comp_wkU _))
abbrev isSetB3 : C3.1 ⟶ U0.Ty := isSet0Ty B3

/-- `C4 = (A, R, B, hB : isSet₀ B)`. -/
abbrev C4 : S.CObj := C3.snoc h0len isSetB3
abbrev A4 : C4.1 ⟶ U0.Ty := U0.disp isSetB3 ≫ A3
abbrev B4 : C4.1 ⟶ U0.Ty := U0.disp isSetB3 ≫ B3
abbrev fTy4 : C4.1 ⟶ U0.Ty := P00.Pi (U0.disp A4 ≫ B4)

/-- `C5 = (A, R, B, hB, f : A → B)`. -/
abbrev C5 : S.CObj := C4.snoc h0len fTy4
abbrev A5 : C5.1 ⟶ U0.Ty := U0.disp fTy4 ≫ A4
abbrev B5 : C5.1 ⟶ U0.Ty := U0.disp fTy4 ≫ B4
abbrev σ52 : C5.1 ⟶ Q2.1 := U0.disp fTy4 ≫ U0.disp isSetB3 ≫ U1.disp (wkU0 Q2.1)

lemma σ52_A : σ52 ≫ QA2 = A5 :=
  (Category.assoc ..).trans (congrArg (U0.disp fTy4 ≫ ·) (Category.assoc ..))

lemma vR5_tp : (σ52 ≫ U1.var QRel1) ≫ U1.tp = relPiTy A5 :=
  (Category.assoc ..).trans <|
    (congrArg (σ52 ≫ ·) ((U1.var_tp QRel1).trans (comp_relPiTy (U1.disp QRel1) QA1 QA2 rfl))).trans
      (comp_relPiTy σ52 QA2 A5 σ52_A)

abbrev R5 : U0.ext (U0.disp A5 ≫ A5) ⟶ U0.Ty := relTyOfTm A5 (σ52 ≫ U1.var QRel1) vR5_tp

lemma vF5_tp : U0.var fTy4 ≫ U0.tp = P00.Pi (U0.disp A5 ≫ B5) :=
  (U0.var_tp fTy4).trans <|
    (P00.Pi_comp (U0.disp fTy4) (A := A4) (σA := A5) (B := U0.disp A4 ≫ B4) (eq := rfl)).symm.trans <|
      congrArg P00.Pi <|
        (Category.assoc (U0.substWk (U0.disp fTy4) A4 A5 rfl) (U0.disp A4) B4).symm.trans <|
          (congrArg (· ≫ B4) (substWk_disp ..)).trans (Category.assoc ..)

def fTm5 : U0.ext A5 ⟶ U0.Tm := P00.unLam (U0.disp A5 ≫ B5) (U0.var fTy4) vF5_tp
lemma fTm5_tp : fTm5 ≫ U0.tp = U0.disp A5 ≫ B5 := P00.unLam_tp ..

abbrev hId5 : U0.ext R5 ⟶ U0.Ty :=
  I0.Id (U0.disp R5 ≫ U0.disp (U0.disp A5 ≫ A5) ≫ fTm5)
    (U0.disp R5 ≫ U0.substWk (U0.disp A5) A5 (U0.disp A5 ≫ A5) rfl ≫ fTm5)
    (quot_mkA_tp A5 R5 B5 fTm5 fTm5_tp) (quot_mkB_tp A5 R5 B5 fTm5 fTm5_tp)

abbrev hTy5 : C5.1 ⟶ U0.Ty := P00.Pi (P00.Pi (P00.Pi hId5))

/-- `C6 = (A, R, B, hB, f, h : ∀ a b, R a b → Id (f a) (f b))`. -/
abbrev C6 : S.CObj := C5.snoc h0len hTy5
abbrev A6 : C6.1 ⟶ U0.Ty := U0.disp hTy5 ≫ A5
abbrev B6 : C6.1 ⟶ U0.Ty := U0.disp hTy5 ≫ B5
abbrev σ62 : C6.1 ⟶ Q2.1 := U0.disp hTy5 ≫ σ52

lemma σ62_A : σ62 ≫ QA2 = A6 :=
  (Category.assoc ..).trans (congrArg (U0.disp hTy5 ≫ ·) σ52_A)

lemma vR6_tp : (σ62 ≫ U1.var QRel1) ≫ U1.tp = relPiTy A6 :=
  (Category.assoc ..).trans <|
    (congrArg (σ62 ≫ ·) ((U1.var_tp QRel1).trans (comp_relPiTy (U1.disp QRel1) QA1 QA2 rfl))).trans
      (comp_relPiTy σ62 QA2 A6 σ62_A)

abbrev R6 : U0.ext (U0.disp A6 ≫ A6) ⟶ U0.Ty := relTyOfTm A6 (σ62 ≫ U1.var QRel1) vR6_tp

lemma disp_R5_eq_R6 :
    U0.substWk (U0.substWk (U0.disp hTy5) A5 A6 rfl) (U0.disp A5 ≫ A5) (U0.disp A6 ≫ A6)
      ((Category.assoc ..).symm.trans <| (congrArg (· ≫ A5) (substWk_disp ..)).trans (Category.assoc ..)) ≫ R5 = R6 := by
  refine (comp_relTyOfTm (U0.disp hTy5) A5 A6 rfl (σ52 ≫ U1.var QRel1) vR5_tp).trans ?_
  have haux : ∀ (t₁ t₂ : C6.1 ⟶ U1.Tm) (ht : t₁ = t₂)
      (ht₁ : t₁ ≫ U1.tp = relPiTy A6) (ht₂ : t₂ ≫ U1.tp = relPiTy A6),
      relTyOfTm A6 t₁ ht₁ = relTyOfTm A6 t₂ ht₂ := by rintro _ _ rfl _ _; rfl
  exact haux _ _ (Category.assoc (U0.disp hTy5) σ52 (U1.var QRel1)).symm _ _

abbrev Q6 : C6.1 ⟶ U0.Ty := s0QuotTy A6 R6

def fTm6 : U0.ext A6 ⟶ U0.Tm := U0.substWk (U0.disp hTy5) A5 A6 rfl ≫ fTm5
lemma fTm6_tp : fTm6 ≫ U0.tp = U0.disp A6 ≫ B6 :=
  (Category.assoc ..).trans <| (congrArg (U0.substWk (U0.disp hTy5) A5 A6 rfl ≫ ·) fTm5_tp).trans <|
    (Category.assoc ..).symm.trans <| (congrArg (· ≫ B5) (substWk_disp ..)).trans (Category.assoc ..)

abbrev hId6 : U0.ext R6 ⟶ U0.Ty :=
  I0.Id (U0.disp R6 ≫ U0.disp (U0.disp A6 ≫ A6) ≫ fTm6)
    (U0.disp R6 ≫ U0.substWk (U0.disp A6) A6 (U0.disp A6 ≫ A6) rfl ≫ fTm6)
    (quot_mkA_tp A6 R6 B6 fTm6 fTm6_tp) (quot_mkB_tp A6 R6 B6 fTm6 fTm6_tp)

lemma vH6_tp : U0.var hTy5 ≫ U0.tp = P00.Pi (P00.Pi (P00.Pi hId6)) :=
  (U0.var_tp hTy5).trans (comp_hTy_id (U0.disp hTy5) A5 R5 B5 fTm5 fTm5_tp A6 rfl R6 disp_R5_eq_R6 B6 rfl fTm6 rfl fTm6_tp)

def hTm6 : U0.ext R6 ⟶ U0.Tm :=
  P00.unLam hId6
    (P00.unLam (P00.Pi hId6)
      (P00.unLam (P00.Pi (P00.Pi hId6)) (U0.var hTy5) vH6_tp)
      (P00.unLam_tp ..))
    (P00.unLam_tp ..)

lemma hTm6_tp : hTm6 ≫ U0.tp = hId6 := P00.unLam_tp ..

/-- Body of `SetQuot.rec₀` in `C6`: `SetQuot A R → B`. -/
def recBody6 : C6.1 ⟶ U0.Tm :=
  P00.lam (U0.disp Q6 ≫ B6)
    (s0QuotRec A6 R6 B6 fTm6 fTm6_tp hTm6 hTm6_tp)
    (s0QuotRec_tp A6 R6 B6 fTm6 fTm6_tp hTm6 hTm6_tp)

lemma recBody6_tp : recBody6 ≫ U0.tp = P00.Pi (U0.disp Q6 ≫ B6) := P00.lam_tp ..

/-- `C7 = (A, R, B, hB, f, h, a : A)` for `SetQuot.rec₀_mk`. -/
abbrev C7 : S.CObj := C6.snoc h0len A6

abbrev recMkId7 : C7.1 ⟶ U0.Ty :=
  I0.Id
    (U0.substCons (U0.disp A6) Q6 (s0QuotMk A6 R6) (s0QuotMk_tp A6 R6) ≫
      s0QuotRec A6 R6 B6 fTm6 fTm6_tp hTm6 hTm6_tp)
    fTm6
    ((Category.assoc ..).trans <|
      (congrArg (U0.substCons (U0.disp A6) Q6 (s0QuotMk A6 R6) (s0QuotMk_tp A6 R6) ≫ ·)
        (s0QuotRec_tp A6 R6 B6 fTm6 fTm6_tp hTm6 hTm6_tp)).trans <|
      (Category.assoc ..).symm.trans (congrArg (· ≫ B6) (substCons_disp ..)))
    fTm6_tp

def recMkBody7 : C7.1 ⟶ U0.Tm := s0QuotRecMk A6 R6 B6 fTm6 fTm6_tp hTm6 hTm6_tp
lemma recMkBody7_tp : recMkBody7 ≫ U0.tp = recMkId7 := s0QuotRecMk_tp A6 R6 B6 fTm6 fTm6_tp hTm6 hTm6_tp

end QuotRecCtx

/-- Closed semantic witness for `HoTT0.SetQuot.rec₀` in `SetModel.uHomSeq`. -/
def quotRecWitness : Q0.1 ⟶ U1.Tm :=
  P11.lam (P11.Pi (P10.Pi (P00.Pi (P00.Pi (P00.Pi (P00.Pi (U0.disp QuotRecCtx.Q6 ≫ QuotRecCtx.B6)))))))
    (P11.lam (P10.Pi (P00.Pi (P00.Pi (P00.Pi (P00.Pi (U0.disp QuotRecCtx.Q6 ≫ QuotRecCtx.B6))))))
      (P10.lam (P00.Pi (P00.Pi (P00.Pi (P00.Pi (U0.disp QuotRecCtx.Q6 ≫ QuotRecCtx.B6)))))
        (P00.lam (P00.Pi (P00.Pi (P00.Pi (U0.disp QuotRecCtx.Q6 ≫ QuotRecCtx.B6))))
          (P00.lam (P00.Pi (P00.Pi (U0.disp QuotRecCtx.Q6 ≫ QuotRecCtx.B6)))
            (P00.lam (P00.Pi (U0.disp QuotRecCtx.Q6 ≫ QuotRecCtx.B6))
              QuotRecCtx.recBody6 QuotRecCtx.recBody6_tp)
            (P00.lam_tp ..))
          (P00.lam_tp ..))
        (P00.lam_tp ..))
      (P10.lam_tp ..))
    (P11.lam_tp ..)

lemma quotRecWitness_tp :
    quotRecWitness ≫ U1.tp =
      P11.Pi (P11.Pi (P10.Pi (P00.Pi (P00.Pi (P00.Pi (P00.Pi (U0.disp QuotRecCtx.Q6 ≫ QuotRecCtx.B6))))))) :=
  P11.lam_tp ..

/-- Closed semantic witness for `HoTT0.SetQuot.rec₀_mk` in `SetModel.uHomSeq`. -/
def quotRecMkWitness : Q0.1 ⟶ U1.Tm :=
  P11.lam (P11.Pi (P10.Pi (P00.Pi (P00.Pi (P00.Pi (P00.Pi QuotRecCtx.recMkId7))))))
    (P11.lam (P10.Pi (P00.Pi (P00.Pi (P00.Pi (P00.Pi QuotRecCtx.recMkId7)))))
      (P10.lam (P00.Pi (P00.Pi (P00.Pi (P00.Pi QuotRecCtx.recMkId7))))
        (P00.lam (P00.Pi (P00.Pi (P00.Pi QuotRecCtx.recMkId7)))
          (P00.lam (P00.Pi (P00.Pi QuotRecCtx.recMkId7))
            (P00.lam (P00.Pi QuotRecCtx.recMkId7)
              (P00.lam QuotRecCtx.recMkId7 QuotRecCtx.recMkBody7 QuotRecCtx.recMkBody7_tp)
              (P00.lam_tp ..))
            (P00.lam_tp ..))
          (P00.lam_tp ..))
        (P00.lam_tp ..))
      (P10.lam_tp ..))
    (P11.lam_tp ..)

lemma quotRecMkWitness_tp :
    quotRecMkWitness ≫ U1.tp =
      P11.Pi (P11.Pi (P10.Pi (P00.Pi (P00.Pi (P00.Pi (P00.Pi QuotRecCtx.recMkId7)))))) :=
  P11.lam_tp ..

/-! ## Syntactic normal forms for `SetQuot.rec₀` and `SetQuot.rec₀_mk` -/

/-- Syntactic normal-form type of `h : ∀ a b, R a b → Id B (f a) (f b)` in `C5`. -/
def eRecH {χ : Type*} : SynthLean.Expr χ :=
  .pi 0 0 (.el (.bvar 4))
    (.pi 0 0 (.el (.bvar 5))
      (.pi 0 0 (.el (.app 0 (.univ 0) (.app 0 (.pi 0 1 (.el (.bvar 7)) (.univ 0)) (.bvar 5) (.bvar 1)) (.bvar 0)))
        (.Id (.el (.bvar 5))
          (.app 0 (.el (.bvar 6)) (.bvar 3) (.bvar 2))
          (.app 0 (.el (.bvar 6)) (.bvar 3) (.bvar 1)))))

/-- Syntactic normal-form type of `HoTT0.SetQuot.rec₀`. -/
def quotRecExpr {χ : Type*} (cQuot : χ) : SynthLean.Expr χ :=
  .pi 1 1 (.univ 0)
    (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0)))
      (.pi 1 0 (.univ 0)
        (.pi 0 0 (eIsSet0 (.el (.bvar 0)) (.el (.bvar 1)) (.el (.bvar 2)) (.el (.bvar 3)) (.el (.bvar 4)))
          (.pi 0 0 (.pi 0 0 (.el (.bvar 3)) (.el (.bvar 2)))
            (.pi 0 0 eRecH
              (.pi 0 0 (eQuot cQuot (.bvar 5) (.bvar 4)) (.el (.bvar 4))))))))

/-- Syntactic helper: apply `lam_unfold_mem_ofTerm` expression step. -/
def eUnLam {χ : Type*} (l₁ : Nat) (eB ef : SynthLean.Expr χ) : SynthLean.Expr χ :=
  .app l₁ (eB.subst (SynthLean.Expr.up SynthLean.Expr.wk)) (ef.subst SynthLean.Expr.wk) (.bvar 0)

/-- Syntactic expression for `SetQuot.rec₀ A R B hB f h` in `C6` (de Bruijn variables 5..0). -/
def eQuotRecVars6 {χ : Type*} (cQuot cQuotRec : χ)
    (eRecTp : SynthLean.Expr χ := quotRecExpr cQuot) : SynthLean.Expr χ :=
  let eB6 : SynthLean.Expr χ := .pi 0 0 (eQuot cQuot (.bvar 5) (.bvar 4)) (.el (.bvar 4))
  let eB5 : SynthLean.Expr χ := .pi 0 0 eRecH eB6
  let eB4 : SynthLean.Expr χ := .pi 0 0 (.pi 0 0 (.el (.bvar 3)) (.el (.bvar 2))) eB5
  let eB3 : SynthLean.Expr χ := .pi 0 0 (eIsSet0 (.el (.bvar 0)) (.el (.bvar 1)) (.el (.bvar 2)) (.el (.bvar 3)) (.el (.bvar 4))) eB4
  let eB2 : SynthLean.Expr χ := .pi 1 0 (.univ 0) eB3
  let eB1 : SynthLean.Expr χ := .pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) eB2
  let ef1 := eUnLam 1 eB1 (.ax cQuotRec eRecTp)
  let ef2 := eUnLam 1 eB2 ef1
  let ef3 := eUnLam 1 eB3 ef2
  let ef4 := eUnLam 0 eB4 ef3
  let ef5 := eUnLam 0 eB5 ef4
  eUnLam 0 eB6 ef5

/-- Universal 1-step un-lambda lemma: if `P.lam B body hbody ∈ I.ofTerm Γ (max l₁ l₂) ef`
    and `B ∈ I.ofType (Γ.snoc hl₁ A) l₂ eB`, then `body ∈ I.ofTerm (Γ.snoc hl₁ A) l₂ (eUnLam l₁ eB ef)`. -/
lemma lam_unfold_mem_ofTerm {χ : Type*} (I : Interpretation χ S)
    {l₁ l₂ : Nat} (hl₁ : l₁ < S.length + 1) (hl₂ : l₂ < S.length + 1)
    {Γ : S.CObj} (A : Γ.1 ⟶ S[l₁].Ty) (B : (Γ.snoc hl₁ A).1 ⟶ S[l₂].Ty)
    (body : (Γ.snoc hl₁ A).1 ⟶ S[l₂].Tm) (hbody : body ≫ S[l₂].tp = B)
    {eB ef : SynthLean.Expr χ}
    (hB : B ∈ I.ofType (Γ.snoc hl₁ A) l₂ eB hl₂)
    (hf : (S.polyPi l₁ l₂ hl₁ hl₂).lam B body hbody ∈
      I.ofTerm Γ (max l₁ l₂) ef (Nat.max_lt.mpr ⟨hl₁, hl₂⟩)) :
    body ∈ I.ofTerm (Γ.snoc hl₁ A) l₂ (eUnLam l₁ eB ef) hl₂ := by
  let P := S.polyPi l₁ l₂ hl₁ hl₂
  let A1 : (Γ.snoc hl₁ A).1 ⟶ S[l₁].Ty := S[l₁].disp A ≫ A
  let Γ2 : S.CObj := (Γ.snoc hl₁ A).snoc hl₁ A1
  let csbBase : I.CSb Γ2 Γ (S[l₁].disp A1 ≫ S[l₁].disp A) false :=
    .comp (.wk hl₁ A1 false) (.wk hl₁ A false)
  have hv0_tp : S[l₁].var A1 ≫ S[l₁].tp = (S[l₁].disp A1 ≫ S[l₁].disp A) ≫ A :=
    (S[l₁].var_tp A1).trans (Category.assoc ..).symm
  let csbUp : I.CSb Γ2 (Γ.snoc hl₁ A) (S[l₁].substCons (S[l₁].disp A1 ≫ S[l₁].disp A) A (S[l₁].var A1) hv0_tp) false :=
    .snoc' csbBase hl₁ A (.bvar 0) (fun _ => ⟨0, rfl⟩) hv0_tp (bvar_zero_mem I hl₁ A1)
  have hcsb_eq : S[l₁].substCons (S[l₁].disp A1 ≫ S[l₁].disp A) A (S[l₁].var A1) hv0_tp =
      S[l₁].substWk (S[l₁].disp A) A A1 rfl :=
    (S[l₁].disp_pullback A).hom_ext
      ((substCons_var ..).trans (substWk_var ..).symm)
      ((substCons_disp ..).trans (substWk_disp ..).symm)
  have htoSb : csbUp.toSb = SynthLean.Expr.up SynthLean.Expr.wk := by
    funext i; cases i <;>
      simp only [csbUp, csbBase, CSb.toSb, SynthLean.Expr.up, SynthLean.Expr.comp, SynthLean.Expr.wk,
        SynthLean.Expr.snoc, SynthLean.Expr.ofRen, SynthLean.Expr.subst, SynthLean.Expr.rename, Function.comp]
  have hB_up : S[l₁].substWk (S[l₁].disp A) A A1 rfl ≫ B ∈
      I.ofType Γ2 l₂ (eB.subst (SynthLean.Expr.up SynthLean.Expr.wk)) hl₂ :=
    hcsb_eq ▸ (I.mem_ofType_ofTerm_subst hl₂ csbUp htoSb).1 hB
  have hf_wk : S[l₁].disp A ≫ P.lam B body hbody ∈
      I.ofTerm (Γ.snoc hl₁ A) (max l₁ l₂) (ef.subst SynthLean.Expr.wk) (Nat.max_lt.mpr ⟨hl₁, hl₂⟩) :=
    I.mem_ofTerm_wk hl₁ (X := A) hf
  have hf_wk_tp : (S[l₁].disp A ≫ P.lam B body hbody) ≫ S[max l₁ l₂].tp =
      P.Pi (S[l₁].substWk (S[l₁].disp A) A A1 rfl ≫ B) :=
    (Category.assoc ..).trans <| (congrArg (S[l₁].disp A ≫ ·) (P.lam_tp ..)).trans
      (P.Pi_comp (S[l₁].disp A) (A := A) (σA := A1) (B := B) (eq := rfl)).symm
  have happ := app_mem_ofTerm I hl₁ hl₂ hf_wk_tp (S[l₁].var_tp A) hB_up hf_wk (bvar_zero_mem I hl₁ A)
  have hβ : P.app (S[l₁].substWk (S[l₁].disp A) A A1 rfl ≫ B)
      (S[l₁].disp A ≫ P.lam B body hbody) hf_wk_tp (S[l₁].var A) (S[l₁].var_tp A) = body :=
    (app_disp_var_eq_unLam P B (P.lam B body hbody) (P.lam_tp ..)).trans (P.unLam_lam B body hbody)
  exact hβ ▸ happ

/-- Flat normal-form expression for `SetQuot.rec₀ A R B hB f h` in `C7` (zero `Expr.subst`). -/
def eQuotRecVars7 {χ : Type*} (cQuot cQuotRec : χ)
    (eRecTp : SynthLean.Expr χ := quotRecExpr cQuot) : SynthLean.Expr χ :=
  let eC1 : SynthLean.Expr χ :=
    .pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0)))
      (.pi 1 0 (.univ 0)
        (.pi 0 0 (eIsSet0 (.el (.bvar 0)) (.el (.bvar 1)) (.el (.bvar 2)) (.el (.bvar 3)) (.el (.bvar 4)))
          (.pi 0 0 (.pi 0 0 (.el (.bvar 3)) (.el (.bvar 2)))
            (.pi 0 0 eRecH (.pi 0 0 (eQuot cQuot (.bvar 5) (.bvar 4)) (.el (.bvar 4)))))))
  let eC2 : SynthLean.Expr χ :=
    .pi 1 0 (.univ 0)
      (.pi 0 0 (eIsSet0 (.el (.bvar 0)) (.el (.bvar 1)) (.el (.bvar 2)) (.el (.bvar 3)) (.el (.bvar 4)))
        (.pi 0 0 (.pi 0 0 (.el (.bvar 9)) (.el (.bvar 2)))
          (.pi 0 0
            (.pi 0 0 (.el (.bvar 10))
              (.pi 0 0 (.el (.bvar 11))
                (.pi 0 0 (.el (.app 0 (.univ 0) (.app 0 (.pi 0 1 (.el (.bvar 13)) (.univ 0)) (.bvar 5) (.bvar 1)) (.bvar 0)))
                  (.Id (.el (.bvar 5))
                    (.app 0 (.el (.bvar 6)) (.bvar 3) (.bvar 2))
                    (.app 0 (.el (.bvar 6)) (.bvar 3) (.bvar 1))))))
            (.pi 0 0 (eQuot cQuot (.bvar 11) (.bvar 4)) (.el (.bvar 4))))))
  let eC3 : SynthLean.Expr χ :=
    .pi 0 0 (eIsSet0 (.el (.bvar 0)) (.el (.bvar 1)) (.el (.bvar 2)) (.el (.bvar 3)) (.el (.bvar 4)))
      (.pi 0 0 (.pi 0 0 (.el (.bvar 8)) (.el (.bvar 2)))
        (.pi 0 0
          (.pi 0 0 (.el (.bvar 9))
            (.pi 0 0 (.el (.bvar 10))
              (.pi 0 0 (.el (.app 0 (.univ 0) (.app 0 (.pi 0 1 (.el (.bvar 12)) (.univ 0)) (.bvar 10) (.bvar 1)) (.bvar 0)))
                (.Id (.el (.bvar 5))
                  (.app 0 (.el (.bvar 6)) (.bvar 3) (.bvar 2))
                  (.app 0 (.el (.bvar 6)) (.bvar 3) (.bvar 1))))))
          (.pi 0 0 (eQuot cQuot (.bvar 10) (.bvar 9)) (.el (.bvar 4)))))
  let eC4 : SynthLean.Expr χ :=
    .pi 0 0 (.pi 0 0 (.el (.bvar 7)) (.el (.bvar 6)))
      (.pi 0 0
        (.pi 0 0 (.el (.bvar 8))
          (.pi 0 0 (.el (.bvar 9))
            (.pi 0 0 (.el (.app 0 (.univ 0) (.app 0 (.pi 0 1 (.el (.bvar 11)) (.univ 0)) (.bvar 9) (.bvar 1)) (.bvar 0)))
              (.Id (.el (.bvar 9))
                (.app 0 (.el (.bvar 10)) (.bvar 3) (.bvar 2))
                (.app 0 (.el (.bvar 10)) (.bvar 3) (.bvar 1))))))
        (.pi 0 0 (eQuot cQuot (.bvar 9) (.bvar 8)) (.el (.bvar 8))))
  let eC5 : SynthLean.Expr χ :=
    .pi 0 0
      (.pi 0 0 (.el (.bvar 7))
        (.pi 0 0 (.el (.bvar 8))
          (.pi 0 0 (.el (.app 0 (.univ 0) (.app 0 (.pi 0 1 (.el (.bvar 10)) (.univ 0)) (.bvar 8) (.bvar 1)) (.bvar 0)))
            (.Id (.el (.bvar 8))
              (.app 0 (.el (.bvar 9)) (.bvar 3) (.bvar 2))
              (.app 0 (.el (.bvar 9)) (.bvar 3) (.bvar 1))))))
      (.pi 0 0 (eQuot cQuot (.bvar 8) (.bvar 7)) (.el (.bvar 7)))
  let eC6 : SynthLean.Expr χ :=
    .pi 0 0 (eQuot cQuot (.bvar 7) (.bvar 6)) (.el (.bvar 6))
  .app 0 eC6
    (.app 0 eC5
      (.app 0 eC4
        (.app 1 eC3
          (.app 1 eC2
            (.app 1 eC1 (.ax cQuotRec eRecTp) (.bvar 6))
            (.bvar 5))
          (.bvar 4))
        (.bvar 3))
      (.bvar 2))
    (.bvar 1)

private lemma eQuotRecVars6_subst_wk {χ : Type*} (cQuot cQuotRec : χ) (eRecTp : SynthLean.Expr χ)
    (heClosed : eRecTp.isClosed 0 = true) :
    (eQuotRecVars6 cQuot cQuotRec eRecTp).subst SynthLean.Expr.wk =
      eQuotRecVars7 cQuot cQuotRec eRecTp := by
  simp only [eQuotRecVars6, eQuotRecVars7, eUnLam, eRecH, eIsSet0, eQuot, quotExpr,
    SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk, SynthLean.Expr.snoc,
    SynthLean.Expr.ofRen, SynthLean.Expr.rename, Function.comp,
    SynthLean.Expr.subst_of_isClosed _ heClosed]

/-- Syntactic normal-form type of `HoTT0.SetQuot.rec₀_mk`. -/
def quotRecMkExpr {χ : Type*} (cQuot cQuotMk cQuotRec : χ)
    (eRecTp : SynthLean.Expr χ := quotRecExpr cQuot) : SynthLean.Expr χ :=
  .pi 1 1 (.univ 0)
    (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0)))
      (.pi 1 0 (.univ 0)
        (.pi 0 0 (eIsSet0 (.el (.bvar 0)) (.el (.bvar 1)) (.el (.bvar 2)) (.el (.bvar 3)) (.el (.bvar 4)))
          (.pi 0 0 (.pi 0 0 (.el (.bvar 3)) (.el (.bvar 2)))
            (.pi 0 0 eRecH
              (.pi 0 0 (.el (.bvar 5))
                (.Id (.el (.bvar 4))
                  (.app 0 (.el (.bvar 5))
                    (eQuotRecVars7 cQuot cQuotRec eRecTp)
                    (eQuotMk cQuot cQuotMk (.bvar 6) (.bvar 5) (.bvar 0)))
                  (.app 0 (.el (.bvar 5)) (.bvar 2) (.bvar 0)))))))))

/-! ## Membership proofs for `SetQuot.rec₀` and `SetQuot.rec₀_mk` -/

/-- Shared context-typing facts for `QuotRecCtx.C3..C6`. -/
private lemma quotRecCtx_prefix {χ : Type*} (I : Interpretation χ S) :
    QA1 ∈ I.ofType Q1 0 (.el (.bvar 0)) h0len ∧
    QRel1 ∈ I.ofType Q1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) h1len ∧
    QuotRecCtx.isSetB3 ∈ I.ofType QuotRecCtx.C3 0
      (eIsSet0 (.el (.bvar 0)) (.el (.bvar 1)) (.el (.bvar 2)) (.el (.bvar 3)) (.el (.bvar 4))) h0len ∧
    QuotRecCtx.fTy4 ∈ I.ofType QuotRecCtx.C4 0 (.pi 0 0 (.el (.bvar 3)) (.el (.bvar 2))) h0len ∧
    QuotRecCtx.hTy5 ∈ I.ofType QuotRecCtx.C5 0 eRecH h0len ∧
    QuotRecCtx.A6 ∈ I.ofType QuotRecCtx.C6 0 (.el (.bvar 5)) h0len ∧
    QuotRecCtx.B6 ∈ I.ofType QuotRecCtx.C6 0 (.el (.bvar 3)) h0len := by
  have hA1 : QA1 ∈ I.ofType Q1 0 (.el (.bvar 0)) h0len :=
    el_mem_ofType I ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))
      (bvar_zero_mem I h1len (wkU0 Q0.1))
  have hRel1 : QRel1 ∈ I.ofType Q1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) h1len :=
    relPiTy_mem_ofType I QA1 hA1 rfl
  have hA2 : QA2 ∈ I.ofType Q2 0 (.el (.bvar 1)) h0len :=
    mem_ofType_wk_eq I h1len h0len QRel1 hA1 rfl
  have hA3 : QuotRecCtx.A3 ∈ I.ofType QuotRecCtx.C3 0 (.el (.bvar 2)) h0len :=
    mem_ofType_wk_eq I h1len h0len (wkU0 Q2.1) hA2 rfl
  have hB3 : QuotRecCtx.B3 ∈ I.ofType QuotRecCtx.C3 0 (.el (.bvar 0)) h0len :=
    el_mem_ofType I ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))
      (bvar_zero_mem I h1len (wkU0 Q2.1))
  have hIsSet3 : QuotRecCtx.isSetB3 ∈ I.ofType QuotRecCtx.C3 0
      (eIsSet0 (.el (.bvar 0)) (.el (.bvar 1)) (.el (.bvar 2)) (.el (.bvar 3)) (.el (.bvar 4))) h0len :=
    isSet0Ty_mem_ofType I QuotRecCtx.B3 hB3 rfl rfl rfl rfl
  have hA4 : QuotRecCtx.A4 ∈ I.ofType QuotRecCtx.C4 0 (.el (.bvar 3)) h0len :=
    mem_ofType_wk_eq I h0len h0len QuotRecCtx.isSetB3 hA3 rfl
  have hB4 : QuotRecCtx.B4 ∈ I.ofType QuotRecCtx.C4 0 (.el (.bvar 1)) h0len :=
    mem_ofType_wk_eq I h0len h0len QuotRecCtx.isSetB3 hB3 rfl
  have hB4_wk : U0.disp QuotRecCtx.A4 ≫ QuotRecCtx.B4 ∈
      I.ofType (QuotRecCtx.C4.snoc h0len QuotRecCtx.A4) 0 (.el (.bvar 2)) h0len :=
    mem_ofType_wk_eq I h0len h0len QuotRecCtx.A4 hB4 rfl
  have hfTy4 : QuotRecCtx.fTy4 ∈ I.ofType QuotRecCtx.C4 0 (.pi 0 0 (.el (.bvar 3)) (.el (.bvar 2))) h0len :=
    pi_mem_ofType I h0len h0len (Γ := QuotRecCtx.C4) QuotRecCtx.A4 (U0.disp QuotRecCtx.A4 ≫ QuotRecCtx.B4) hA4 hB4_wk
  have hA5 : QuotRecCtx.A5 ∈ I.ofType QuotRecCtx.C5 0 (.el (.bvar 4)) h0len :=
    mem_ofType_wk_eq I h0len h0len QuotRecCtx.fTy4 hA4 rfl
  have hB5 : QuotRecCtx.B5 ∈ I.ofType QuotRecCtx.C5 0 (.el (.bvar 2)) h0len :=
    mem_ofType_wk_eq I h0len h0len QuotRecCtx.fTy4 hB4 rfl
  -- Membership of `hTy5` in `C5`
  let C5a : S.CObj := QuotRecCtx.C5.snoc h0len QuotRecCtx.A5
  let A5a : C5a.1 ⟶ U0.Ty := U0.disp QuotRecCtx.A5 ≫ QuotRecCtx.A5
  let C5b : S.CObj := C5a.snoc h0len A5a
  let C5r : S.CObj := C5b.snoc h0len QuotRecCtx.R5
  have hA5a : A5a ∈ I.ofType C5a 0 (.el (.bvar 5)) h0len :=
    mem_ofType_wk_eq I h0len h0len QuotRecCtx.A5 hA5 rfl
  have hB5a : U0.disp QuotRecCtx.A5 ≫ QuotRecCtx.B5 ∈ I.ofType C5a 0 (.el (.bvar 3)) h0len :=
    mem_ofType_wk_eq I h0len h0len QuotRecCtx.A5 hB5 rfl
  have hB5b : U0.disp A5a ≫ U0.disp QuotRecCtx.A5 ≫ QuotRecCtx.B5 ∈ I.ofType C5b 0 (.el (.bvar 4)) h0len :=
    mem_ofType_wk_eq I h0len h0len A5a hB5a rfl
  have hB5r := mem_ofType_wk_eq I h0len h0len (Γ := C5b) QuotRecCtx.R5 hB5b (e' := .el (.bvar 5)) rfl
  have hvR5 : QuotRecCtx.σ52 ≫ U1.var QRel1 ∈ I.ofTerm QuotRecCtx.C5 1 (.bvar 3) h1len := by
    have h0 := bvar_zero_mem I h1len QRel1
    have h1 := bvar_succ_mem I h1len h1len (wkU0 Q2.1) h0
    have h2 := bvar_succ_mem I h0len h1len QuotRecCtx.isSetB3 h1
    have h3 := bvar_succ_mem I h0len h1len QuotRecCtx.fTy4 h2
    have heq : U0.disp QuotRecCtx.fTy4 ≫ U0.disp QuotRecCtx.isSetB3 ≫ U1.disp (wkU0 Q2.1) ≫ U1.var QRel1 =
        QuotRecCtx.σ52 ≫ U1.var QRel1 :=
      ((Category.assoc (U0.disp QuotRecCtx.fTy4) (U0.disp QuotRecCtx.isSetB3 ≫ U1.disp (wkU0 Q2.1)) (U1.var QRel1)).trans
        (congrArg (U0.disp QuotRecCtx.fTy4 ≫ ·)
          (Category.assoc (U0.disp QuotRecCtx.isSetB3) (U1.disp (wkU0 Q2.1)) (U1.var QRel1)))).symm
    exact heq ▸ h3
  have hR5 : QuotRecCtx.R5 ∈ I.ofType C5b 0
      (.el (.app 0 (.univ 0) (.app 0 (.pi 0 1 (.el (.bvar 7)) (.univ 0)) (.bvar 5) (.bvar 1)) (.bvar 0))) h0len := by
    have h := relTyOfTm_mem_ofType I QuotRecCtx.A5 (QuotRecCtx.σ52 ≫ U1.var QRel1) QuotRecCtx.vR5_tp
      (eA1 := .el (.bvar 5)) (eA2 := .el (.bvar 6)) (eR1 := .bvar 4) hA5 rfl rfl hvR5 rfl
    have heq : ((SynthLean.Expr.app 0 (SynthLean.Expr.pi 0 1 (SynthLean.Expr.bvar 6).el (SynthLean.Expr.univ 0))
        (SynthLean.Expr.bvar 4) (SynthLean.Expr.bvar 0) : SynthLean.Expr χ).subst SynthLean.Expr.wk) =
        .app 0 (.pi 0 1 (.el (.bvar 7)) (.univ 0)) (.bvar 5) (.bvar 1) := by
      simp only [SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk,
        SynthLean.Expr.snoc, SynthLean.Expr.ofRen, SynthLean.Expr.rename, Function.comp]
    rw [heq] at h
    exact h
  -- `fTm5 ∈ I.ofTerm C5a 0 (.app 0 (.el (.bvar 4)) (.bvar 1) (.bvar 0))`
  have hfa5a : QuotRecCtx.fTm5 ∈ I.ofTerm C5a 0 (.app 0 (.el (.bvar 4)) (.bvar 1) (.bvar 0)) h0len := by
    have hf5a : U0.disp QuotRecCtx.A5 ≫ U0.var QuotRecCtx.fTy4 ∈ I.ofTerm C5a 0 (.bvar 1) h0len := by
      have h0 := bvar_zero_mem I h0len QuotRecCtx.fTy4
      have h1 := bvar_succ_mem I h0len h0len QuotRecCtx.A5 h0
      exact h1
    have hf5a_tp : (U0.disp QuotRecCtx.A5 ≫ U0.var QuotRecCtx.fTy4) ≫ U0.tp =
        P00.Pi (U0.substWk (U0.disp QuotRecCtx.A5) QuotRecCtx.A5 A5a rfl ≫ U0.disp QuotRecCtx.A5 ≫ QuotRecCtx.B5) :=
      (Category.assoc ..).trans <| (congrArg (U0.disp QuotRecCtx.A5 ≫ ·) QuotRecCtx.vF5_tp).trans
        (P00.Pi_comp (U0.disp QuotRecCtx.A5) (A := QuotRecCtx.A5) (σA := A5a)
          (B := U0.disp QuotRecCtx.A5 ≫ QuotRecCtx.B5) (eq := rfl)).symm
    have hB5a_eq : U0.substWk (U0.disp QuotRecCtx.A5) QuotRecCtx.A5 A5a rfl ≫ U0.disp QuotRecCtx.A5 ≫ QuotRecCtx.B5 =
        U0.disp A5a ≫ U0.disp QuotRecCtx.A5 ≫ QuotRecCtx.B5 :=
      (Category.assoc ..).symm.trans <| (congrArg (· ≫ QuotRecCtx.B5) (substWk_disp ..)).trans (Category.assoc ..)
    have hB5a_mem : U0.substWk (U0.disp QuotRecCtx.A5) QuotRecCtx.A5 A5a rfl ≫ U0.disp QuotRecCtx.A5 ≫ QuotRecCtx.B5 ∈
        I.ofType C5b 0 (.el (.bvar 4)) h0len := hB5a_eq.symm ▸ hB5b
    dsimp only [QuotRecCtx.fTm5]
    exact (app_disp_var_eq_unLam P00 (U0.disp QuotRecCtx.A5 ≫ QuotRecCtx.B5) (U0.var QuotRecCtx.fTy4) QuotRecCtx.vF5_tp) ▸
      app_mem_ofTerm I h0len h0len hf5a_tp (U0.var_tp QuotRecCtx.A5) hB5a_mem hf5a (bvar_zero_mem I h0len QuotRecCtx.A5)
  have hfa5b : U0.disp A5a ≫ QuotRecCtx.fTm5 ∈ I.ofTerm C5b 0 (.app 0 (.el (.bvar 5)) (.bvar 2) (.bvar 1)) h0len :=
    mem_ofTerm_wk_eq I h0len h0len A5a hfa5a
      (by simp only [SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk,
        SynthLean.Expr.snoc, SynthLean.Expr.ofRen, SynthLean.Expr.rename, Function.comp])
  have hfa5r := mem_ofTerm_wk_eq I h0len h0len (Γ := C5b) QuotRecCtx.R5 hfa5b
    (e' := .app 0 (.el (.bvar 6)) (.bvar 3) (.bvar 2))
    (by simp only [SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk,
      SynthLean.Expr.snoc, SynthLean.Expr.ofRen, SynthLean.Expr.rename, Function.comp])
  -- `f b` in `C5b`, then weaken to `C5r`
  have hfb5b : U0.substWk (U0.disp QuotRecCtx.A5) QuotRecCtx.A5 A5a rfl ≫ QuotRecCtx.fTm5 ∈
      I.ofTerm C5b 0 (.app 0 (.el (.bvar 5)) (.bvar 2) (.bvar 0)) h0len := by
    have hf5b : U0.disp A5a ≫ U0.disp QuotRecCtx.A5 ≫ U0.var QuotRecCtx.fTy4 ∈ I.ofTerm C5b 0 (.bvar 2) h0len := by
      have h0 := bvar_zero_mem I h0len QuotRecCtx.fTy4
      have h1 := bvar_succ_mem I h0len h0len QuotRecCtx.A5 h0
      have h2 := bvar_succ_mem I h0len h0len A5a h1
      exact h2
    let A5b : C5b.1 ⟶ U0.Ty := U0.disp A5a ≫ A5a
    have hA5b_eq : (U0.disp A5a ≫ U0.disp QuotRecCtx.A5) ≫ QuotRecCtx.A5 = A5b := Category.assoc ..
    have hf5b_tp : (U0.disp A5a ≫ U0.disp QuotRecCtx.A5 ≫ U0.var QuotRecCtx.fTy4) ≫ U0.tp =
        P00.Pi (U0.substWk (U0.disp A5a ≫ U0.disp QuotRecCtx.A5) QuotRecCtx.A5 A5b hA5b_eq ≫
          U0.disp QuotRecCtx.A5 ≫ QuotRecCtx.B5) :=
      (Category.assoc ..).trans <| (congrArg (U0.disp A5a ≫ ·) <|
        (Category.assoc ..).trans (congrArg (U0.disp QuotRecCtx.A5 ≫ ·) QuotRecCtx.vF5_tp)).trans <|
        ((Category.assoc ..).symm.trans <|
          (P00.Pi_comp (U0.disp A5a ≫ U0.disp QuotRecCtx.A5) (A := QuotRecCtx.A5) (σA := A5b)
            (B := U0.disp QuotRecCtx.A5 ≫ QuotRecCtx.B5) (eq := hA5b_eq)).symm)
    have hB5b_wk_eq : U0.substWk (U0.disp A5a ≫ U0.disp QuotRecCtx.A5) QuotRecCtx.A5 A5b hA5b_eq ≫
          U0.disp QuotRecCtx.A5 ≫ QuotRecCtx.B5 =
        U0.disp A5b ≫ U0.disp A5a ≫ U0.disp QuotRecCtx.A5 ≫ QuotRecCtx.B5 :=
      (Category.assoc ..).symm.trans <| (congrArg (· ≫ QuotRecCtx.B5) (substWk_disp ..)).trans <|
        (Category.assoc ..).trans (congrArg (U0.disp A5b ≫ ·) (Category.assoc ..))
    have hB5b_wk : U0.substWk (U0.disp A5a ≫ U0.disp QuotRecCtx.A5) QuotRecCtx.A5 A5b hA5b_eq ≫
          U0.disp QuotRecCtx.A5 ≫ QuotRecCtx.B5 ∈
        I.ofType (C5b.snoc h0len A5b) 0 (.el (.bvar 5)) h0len :=
      hB5b_wk_eq.symm ▸ mem_ofType_wk_eq I h0len h0len A5b hB5b rfl
    have happ := app_mem_ofTerm I h0len h0len hf5b_tp (U0.var_tp A5a) hB5b_wk hf5b (bvar_zero_mem I h0len A5a)
    have hβ : P00.app (U0.substWk (U0.disp A5a ≫ U0.disp QuotRecCtx.A5) QuotRecCtx.A5 A5b hA5b_eq ≫
          U0.disp QuotRecCtx.A5 ≫ QuotRecCtx.B5)
        (U0.disp A5a ≫ U0.disp QuotRecCtx.A5 ≫ U0.var QuotRecCtx.fTy4) hf5b_tp (U0.var A5a) (U0.var_tp A5a) =
        U0.substWk (U0.disp QuotRecCtx.A5) QuotRecCtx.A5 A5a rfl ≫ QuotRecCtx.fTm5 := by
      dsimp only [PolymorphicPi.app, QuotRecCtx.fTm5]
      let Bf := U0.substWk (U0.disp A5a ≫ U0.disp QuotRecCtx.A5) QuotRecCtx.A5 A5b hA5b_eq ≫
        U0.disp QuotRecCtx.A5 ≫ QuotRecCtx.B5
      have hun := P00.unLam_comp (U0.disp A5a ≫ U0.disp QuotRecCtx.A5) hA5b_eq
        (U0.var QuotRecCtx.fTy4) QuotRecCtx.vF5_tp (B := U0.disp QuotRecCtx.A5 ≫ QuotRecCtx.B5)
      have haux : ∀ (t₁ t₂ : C5b.1 ⟶ U0.Tm) (ht : t₁ = t₂)
          (ht₁ : t₁ ≫ U0.tp = P00.Pi Bf) (ht₂ : t₂ ≫ U0.tp = P00.Pi Bf),
          P00.unLam Bf t₁ ht₁ = P00.unLam Bf t₂ ht₂ := by rintro _ _ rfl _ _; rfl
      have hsec : U0.sec A5b (U0.var A5a) (U0.var_tp A5a) ≫
            U0.substWk (U0.disp A5a ≫ U0.disp QuotRecCtx.A5) QuotRecCtx.A5 A5b hA5b_eq =
          U0.substWk (U0.disp QuotRecCtx.A5) QuotRecCtx.A5 A5a rfl :=
        (U0.disp_pullback QuotRecCtx.A5).hom_ext
          ((Category.assoc ..).trans <| (congrArg (U0.sec .. ≫ ·) (substWk_var ..)).trans <| (sec_var ..).trans (substWk_var ..).symm)
          ((Category.assoc ..).trans <| (congrArg (U0.sec .. ≫ ·) (substWk_disp ..)).trans <|
            (Category.assoc ..).symm.trans <| (congrArg (· ≫ (U0.disp A5a ≫ U0.disp QuotRecCtx.A5)) (sec_disp ..)).trans <|
              (Category.id_comp _).trans (substWk_disp ..).symm)
      exact (congrArg (U0.sec A5b (U0.var A5a) (U0.var_tp A5a) ≫ ·) <|
        (haux _ _ (Category.assoc (U0.disp A5a) (U0.disp QuotRecCtx.A5) (U0.var QuotRecCtx.fTy4)).symm hf5b_tp _).trans hun).trans <|
        (Category.assoc ..).symm.trans (congrArg (· ≫ _) hsec)
    exact hβ ▸ happ
  have hfb5r := mem_ofTerm_wk_eq I h0len h0len (Γ := C5b) QuotRecCtx.R5 hfb5b
    (e' := .app 0 (.el (.bvar 6)) (.bvar 3) (.bvar 1))
    (by simp only [SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk,
      SynthLean.Expr.snoc, SynthLean.Expr.ofRen, SynthLean.Expr.rename, Function.comp])
  have hId5 : QuotRecCtx.hId5 ∈ I.ofType C5r 0
      (.Id (.el (.bvar 5)) (.app 0 (.el (.bvar 6)) (.bvar 3) (.bvar 2)) (.app 0 (.el (.bvar 6)) (.bvar 3) (.bvar 1))) h0len :=
    id_mem_ofType0 I
      (quot_mkA_tp QuotRecCtx.A5 QuotRecCtx.R5 QuotRecCtx.B5 QuotRecCtx.fTm5 QuotRecCtx.fTm5_tp)
      (quot_mkB_tp QuotRecCtx.A5 QuotRecCtx.R5 QuotRecCtx.B5 QuotRecCtx.fTm5 QuotRecCtx.fTm5_tp)
      hB5r hfa5r hfb5r
  have hPi_r := pi_mem_ofType I h0len h0len (Γ := C5b) QuotRecCtx.R5 QuotRecCtx.hId5 hR5 hId5
  have hPi_b := pi_mem_ofType I h0len h0len (Γ := C5a) A5a (P00.Pi QuotRecCtx.hId5) hA5a hPi_r
  have hhTy5 : QuotRecCtx.hTy5 ∈ I.ofType QuotRecCtx.C5 0 eRecH h0len :=
    pi_mem_ofType I h0len h0len (Γ := QuotRecCtx.C5) QuotRecCtx.A5 (P00.Pi (P00.Pi QuotRecCtx.hId5)) hA5 hPi_b
  have hA6 : QuotRecCtx.A6 ∈ I.ofType QuotRecCtx.C6 0 (.el (.bvar 5)) h0len :=
    mem_ofType_wk_eq I h0len h0len QuotRecCtx.hTy5 hA5 rfl
  have hB6 : QuotRecCtx.B6 ∈ I.ofType QuotRecCtx.C6 0 (.el (.bvar 3)) h0len :=
    mem_ofType_wk_eq I h0len h0len QuotRecCtx.hTy5 hB5 rfl
  exact ⟨hA1, hRel1, hIsSet3, hfTy4, hhTy5, hA6, hB6⟩

lemma quotRecWitness_mem_ofType {χ : Type*} (I : Interpretation χ S) {cQuot : χ}
    (hQuot : I.ax cQuot 1 h1len = some quotWitness) :
    quotRecWitness ≫ U1.tp ∈ I.ofType S.nilCObj 1 (quotRecExpr cQuot) h1len := by
  rw [quotRecWitness_tp]
  obtain ⟨_, hRel1, hIsSet3, hfTy4, hhTy5, _, hB6⟩ := quotRecCtx_prefix I
  -- `Q6 = s0QuotTy A6 R6 ∈ I.ofType C6 0 (eQuot cQuot (.bvar 5) (.bvar 4))`
  have hvA6 : QuotRecCtx.σ62 ≫ U1.disp QRel1 ≫ U1.var (wkU0 Q0.1) ∈ I.ofTerm QuotRecCtx.C6 1 (.bvar 5) h1len := by
    have h0 := bvar_zero_mem I h1len (wkU0 Q0.1)
    have h1 := bvar_succ_mem I h1len h1len QRel1 h0
    have h2 := bvar_succ_mem I h1len h1len (wkU0 Q2.1) h1
    have h3 := bvar_succ_mem I h0len h1len QuotRecCtx.isSetB3 h2
    have h4 := bvar_succ_mem I h0len h1len QuotRecCtx.fTy4 h3
    have h5 := bvar_succ_mem I h0len h1len QuotRecCtx.hTy5 h4
    have heq : U0.disp QuotRecCtx.hTy5 ≫ U0.disp QuotRecCtx.fTy4 ≫ U0.disp QuotRecCtx.isSetB3 ≫
        U1.disp (wkU0 Q2.1) ≫ U1.disp QRel1 ≫ U1.var (wkU0 Q0.1) =
        QuotRecCtx.σ62 ≫ U1.disp QRel1 ≫ U1.var (wkU0 Q0.1) :=
      ((Category.assoc (U0.disp QuotRecCtx.hTy5) QuotRecCtx.σ52 (U1.disp QRel1 ≫ U1.var (wkU0 Q0.1))).trans <|
        congrArg (U0.disp QuotRecCtx.hTy5 ≫ ·) <|
          (Category.assoc (U0.disp QuotRecCtx.fTy4) (U0.disp QuotRecCtx.isSetB3 ≫ U1.disp (wkU0 Q2.1))
            (U1.disp QRel1 ≫ U1.var (wkU0 Q0.1))).trans <|
            congrArg (U0.disp QuotRecCtx.fTy4 ≫ ·)
              (Category.assoc (U0.disp QuotRecCtx.isSetB3) (U1.disp (wkU0 Q2.1))
                (U1.disp QRel1 ≫ U1.var (wkU0 Q0.1)))).symm
    exact heq ▸ h5
  have hvA6_tp : (QuotRecCtx.σ62 ≫ U1.disp QRel1 ≫ U1.var (wkU0 Q0.1)) ≫ U1.tp = wkU0 QuotRecCtx.C6.1 :=
    (Category.assoc ..).trans <| (congrArg (QuotRecCtx.σ62 ≫ ·) ((Category.assoc ..).trans <|
      (congrArg (U1.disp QRel1 ≫ ·) (U1.var_tp (wkU0 Q0.1))).trans
        ((S.homSucc 0 h0lt).comp_wkU _))).trans ((S.homSucc 0 h0lt).comp_wkU _)
  let A6' : QuotRecCtx.C6.1 ⟶ U0.Ty := S.el h0lt (QuotRecCtx.σ62 ≫ U1.disp QRel1 ≫ U1.var (wkU0 Q0.1)) hvA6_tp
  have hA6_el : A6' = QuotRecCtx.A6 :=
    ((S.comp_el h0lt QuotRecCtx.σ62 (U1.disp QRel1 ≫ U1.var (wkU0 Q0.1))
      ((Category.assoc ..).trans <| (congrArg (U1.disp QRel1 ≫ ·) (U1.var_tp (wkU0 Q0.1))).trans
        ((S.homSucc 0 h0lt).comp_wkU _))).symm.trans
      (congrArg (QuotRecCtx.σ62 ≫ ·) (S.comp_el h0lt (U1.disp QRel1) (U1.var (wkU0 Q0.1))
        ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))).symm)).trans QuotRecCtx.σ62_A
  have hvR6 : QuotRecCtx.σ62 ≫ U1.var QRel1 ∈ I.ofTerm QuotRecCtx.C6 1 (.bvar 4) h1len := by
    have h0 := bvar_zero_mem I h1len QRel1
    have h1 := bvar_succ_mem I h1len h1len (wkU0 Q2.1) h0
    have h2 := bvar_succ_mem I h0len h1len QuotRecCtx.isSetB3 h1
    have h3 := bvar_succ_mem I h0len h1len QuotRecCtx.fTy4 h2
    have h4 := bvar_succ_mem I h0len h1len QuotRecCtx.hTy5 h3
    have heq : U0.disp QuotRecCtx.hTy5 ≫ U0.disp QuotRecCtx.fTy4 ≫ U0.disp QuotRecCtx.isSetB3 ≫
        U1.disp (wkU0 Q2.1) ≫ U1.var QRel1 =
        QuotRecCtx.σ62 ≫ U1.var QRel1 :=
      ((Category.assoc (U0.disp QuotRecCtx.hTy5) QuotRecCtx.σ52 (U1.var QRel1)).trans <|
        congrArg (U0.disp QuotRecCtx.hTy5 ≫ ·) <|
          (Category.assoc (U0.disp QuotRecCtx.fTy4) (U0.disp QuotRecCtx.isSetB3 ≫ U1.disp (wkU0 Q2.1))
            (U1.var QRel1)).trans <|
            congrArg (U0.disp QuotRecCtx.fTy4 ≫ ·)
              (Category.assoc (U0.disp QuotRecCtx.isSetB3) (U1.disp (wkU0 Q2.1)) (U1.var QRel1))).symm
    exact heq ▸ h4
  have hQ6 : QuotRecCtx.Q6 ∈ I.ofType QuotRecCtx.C6 0 (eQuot cQuot (.bvar 5) (.bvar 4)) h0len := by
    have haux : ∀ (A' : QuotRecCtx.C6.1 ⟶ U0.Ty) (hA' : A' = QuotRecCtx.A6)
        (hr' : (QuotRecCtx.σ62 ≫ U1.var QRel1) ≫ U1.tp = relPiTy A'),
        s0QuotTy A' (relTyOfTm A' (QuotRecCtx.σ62 ≫ U1.var QRel1) hr') = QuotRecCtx.Q6 := by
      rintro _ rfl _; rfl
    exact haux A6' hA6_el (QuotRecCtx.vR6_tp.trans (congrArg relPiTy hA6_el.symm)) ▸
      quotTy_mem_ofType I hQuot hvA6_tp hvA6 (QuotRecCtx.vR6_tp.trans (congrArg relPiTy hA6_el.symm)) hvR6
  have hB6_wk : U0.disp QuotRecCtx.Q6 ≫ QuotRecCtx.B6 ∈
      I.ofType (QuotRecCtx.C6.snoc h0len QuotRecCtx.Q6) 0 (.el (.bvar 4)) h0len :=
    mem_ofType_wk_eq I h0len h0len QuotRecCtx.Q6 hB6 rfl
  have hPi6 := pi_mem_ofType I h0len h0len (Γ := QuotRecCtx.C6) QuotRecCtx.Q6 (U0.disp QuotRecCtx.Q6 ≫ QuotRecCtx.B6) hQ6 hB6_wk
  have hPi5 := pi_mem_ofType I h0len h0len (Γ := QuotRecCtx.C5) QuotRecCtx.hTy5 _ hhTy5 hPi6
  have hPi4 := pi_mem_ofType I h0len h0len (Γ := QuotRecCtx.C4) QuotRecCtx.fTy4 _ hfTy4 hPi5
  have hPi3 := pi_mem_ofType I h0len h0len (Γ := QuotRecCtx.C3) QuotRecCtx.isSetB3 _ hIsSet3 hPi4
  have hPi2 := pi_mem_ofType I h1len h0len (Γ := Q2) (wkU0 Q2.1) _ (wkU0_mem_ofType I) hPi3
  have hPi1 := pi_mem_ofType I h1len h1len (Γ := Q1) QRel1 _ hRel1 hPi2
  exact pi_mem_ofType I h1len h1len (Γ := Q0) (wkU0 Q0.1) _ (wkU0_mem_ofType I) hPi1

lemma quotRecMkWitness_mem_ofType {χ : Type*} (I : Interpretation χ S)
    {cQuot cQuotMk cQuotRec : χ} {eRecTp : SynthLean.Expr χ}
    (heClosed : eRecTp.isClosed 0 = true)
    (hQuot : I.ax cQuot 1 h1len = some quotWitness)
    (hQuotMk : I.ax cQuotMk 1 h1len = some quotMkWitness)
    (hQuotRec : I.ax cQuotRec 1 h1len = some quotRecWitness) :
    quotRecMkWitness ≫ U1.tp ∈ I.ofType S.nilCObj 1 (quotRecMkExpr cQuot cQuotMk cQuotRec eRecTp) h1len := by
  rw [quotRecMkWitness_tp]
  obtain ⟨_, hRel1, hIsSet3, hfTy4, hhTy5, hA6, hB6⟩ := quotRecCtx_prefix I
  -- First show `QuotRecCtx.recBody6 ∈ I.ofTerm C6 0 (eQuotRecVars6 cQuot cQuotRec)` by 6× `app_disp_var_eq_unLam`
  -- Step 0: `quotRecWitness` in `Q0`, unLam 6 times across `Q1, Q2, C3, C4, C5, C6`
  let B6_pi := P00.Pi (U0.disp QuotRecCtx.Q6 ≫ QuotRecCtx.B6)
  let B5_pi := P00.Pi B6_pi
  let B4_pi := P00.Pi B5_pi
  let B3_pi := P00.Pi B4_pi
  let B2_pi := P10.Pi B3_pi
  let B1_pi := P11.Pi B2_pi
  -- Body terms at each stage
  let w5 : QuotRecCtx.C5.1 ⟶ U0.Tm := P00.lam B6_pi QuotRecCtx.recBody6 QuotRecCtx.recBody6_tp
  let w4 : QuotRecCtx.C4.1 ⟶ U0.Tm := P00.lam B5_pi w5 (P00.lam_tp ..)
  let w3 : QuotRecCtx.C3.1 ⟶ U0.Tm := P00.lam B4_pi w4 (P00.lam_tp ..)
  let w2 : Q2.1 ⟶ U1.Tm := P10.lam B3_pi w3 (P00.lam_tp ..)
  let w1 : Q1.1 ⟶ U1.Tm := P11.lam B2_pi w2 (P10.lam_tp ..)
  -- Membership of `B6_pi..B1_pi`
  have hvA6 : QuotRecCtx.σ62 ≫ U1.disp QRel1 ≫ U1.var (wkU0 Q0.1) ∈ I.ofTerm QuotRecCtx.C6 1 (.bvar 5) h1len := by
    have h0 := bvar_zero_mem I h1len (wkU0 Q0.1)
    have h1 := bvar_succ_mem I h1len h1len QRel1 h0
    have h2 := bvar_succ_mem I h1len h1len (wkU0 Q2.1) h1
    have h3 := bvar_succ_mem I h0len h1len QuotRecCtx.isSetB3 h2
    have h4 := bvar_succ_mem I h0len h1len QuotRecCtx.fTy4 h3
    have h5 := bvar_succ_mem I h0len h1len QuotRecCtx.hTy5 h4
    have heq : U0.disp QuotRecCtx.hTy5 ≫ U0.disp QuotRecCtx.fTy4 ≫ U0.disp QuotRecCtx.isSetB3 ≫
        U1.disp (wkU0 Q2.1) ≫ U1.disp QRel1 ≫ U1.var (wkU0 Q0.1) =
        QuotRecCtx.σ62 ≫ U1.disp QRel1 ≫ U1.var (wkU0 Q0.1) :=
      ((Category.assoc (U0.disp QuotRecCtx.hTy5) QuotRecCtx.σ52 (U1.disp QRel1 ≫ U1.var (wkU0 Q0.1))).trans <|
        congrArg (U0.disp QuotRecCtx.hTy5 ≫ ·) <|
          (Category.assoc (U0.disp QuotRecCtx.fTy4) (U0.disp QuotRecCtx.isSetB3 ≫ U1.disp (wkU0 Q2.1))
            (U1.disp QRel1 ≫ U1.var (wkU0 Q0.1))).trans <|
            congrArg (U0.disp QuotRecCtx.fTy4 ≫ ·)
              (Category.assoc (U0.disp QuotRecCtx.isSetB3) (U1.disp (wkU0 Q2.1))
                (U1.disp QRel1 ≫ U1.var (wkU0 Q0.1)))).symm
    exact heq ▸ h5
  have hvA6_tp : (QuotRecCtx.σ62 ≫ U1.disp QRel1 ≫ U1.var (wkU0 Q0.1)) ≫ U1.tp = wkU0 QuotRecCtx.C6.1 :=
    (Category.assoc ..).trans <| (congrArg (QuotRecCtx.σ62 ≫ ·) ((Category.assoc ..).trans <|
      (congrArg (U1.disp QRel1 ≫ ·) (U1.var_tp (wkU0 Q0.1))).trans
        ((S.homSucc 0 h0lt).comp_wkU _))).trans ((S.homSucc 0 h0lt).comp_wkU _)
  let A6' : QuotRecCtx.C6.1 ⟶ U0.Ty := S.el h0lt (QuotRecCtx.σ62 ≫ U1.disp QRel1 ≫ U1.var (wkU0 Q0.1)) hvA6_tp
  have hA6_el : A6' = QuotRecCtx.A6 :=
    ((S.comp_el h0lt QuotRecCtx.σ62 (U1.disp QRel1 ≫ U1.var (wkU0 Q0.1))
      ((Category.assoc ..).trans <| (congrArg (U1.disp QRel1 ≫ ·) (U1.var_tp (wkU0 Q0.1))).trans
        ((S.homSucc 0 h0lt).comp_wkU _))).symm.trans
      (congrArg (QuotRecCtx.σ62 ≫ ·) (S.comp_el h0lt (U1.disp QRel1) (U1.var (wkU0 Q0.1))
        ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))).symm)).trans QuotRecCtx.σ62_A
  have hvR6 : QuotRecCtx.σ62 ≫ U1.var QRel1 ∈ I.ofTerm QuotRecCtx.C6 1 (.bvar 4) h1len := by
    have h0 := bvar_zero_mem I h1len QRel1
    have h1 := bvar_succ_mem I h1len h1len (wkU0 Q2.1) h0
    have h2 := bvar_succ_mem I h0len h1len QuotRecCtx.isSetB3 h1
    have h3 := bvar_succ_mem I h0len h1len QuotRecCtx.fTy4 h2
    have h4 := bvar_succ_mem I h0len h1len QuotRecCtx.hTy5 h3
    have heq : U0.disp QuotRecCtx.hTy5 ≫ U0.disp QuotRecCtx.fTy4 ≫ U0.disp QuotRecCtx.isSetB3 ≫
        U1.disp (wkU0 Q2.1) ≫ U1.var QRel1 =
        QuotRecCtx.σ62 ≫ U1.var QRel1 :=
      ((Category.assoc (U0.disp QuotRecCtx.hTy5) QuotRecCtx.σ52 (U1.var QRel1)).trans <|
        congrArg (U0.disp QuotRecCtx.hTy5 ≫ ·) <|
          (Category.assoc (U0.disp QuotRecCtx.fTy4) (U0.disp QuotRecCtx.isSetB3 ≫ U1.disp (wkU0 Q2.1))
            (U1.var QRel1)).trans <|
            congrArg (U0.disp QuotRecCtx.fTy4 ≫ ·)
              (Category.assoc (U0.disp QuotRecCtx.isSetB3) (U1.disp (wkU0 Q2.1)) (U1.var QRel1))).symm
    exact heq ▸ h4
  have hQ6 : QuotRecCtx.Q6 ∈ I.ofType QuotRecCtx.C6 0 (eQuot cQuot (.bvar 5) (.bvar 4)) h0len := by
    have haux : ∀ (A' : QuotRecCtx.C6.1 ⟶ U0.Ty) (hA' : A' = QuotRecCtx.A6)
        (hr' : (QuotRecCtx.σ62 ≫ U1.var QRel1) ≫ U1.tp = relPiTy A'),
        s0QuotTy A' (relTyOfTm A' (QuotRecCtx.σ62 ≫ U1.var QRel1) hr') = QuotRecCtx.Q6 := by
      rintro _ rfl _; rfl
    exact haux A6' hA6_el (QuotRecCtx.vR6_tp.trans (congrArg relPiTy hA6_el.symm)) ▸
      quotTy_mem_ofType I hQuot hvA6_tp hvA6 (QuotRecCtx.vR6_tp.trans (congrArg relPiTy hA6_el.symm)) hvR6
  have hB6_wk : U0.disp QuotRecCtx.Q6 ≫ QuotRecCtx.B6 ∈
      I.ofType (QuotRecCtx.C6.snoc h0len QuotRecCtx.Q6) 0 (.el (.bvar 4)) h0len :=
    mem_ofType_wk_eq I h0len h0len QuotRecCtx.Q6 hB6 rfl
  have hB6_pi := pi_mem_ofType I h0len h0len (Γ := QuotRecCtx.C6) QuotRecCtx.Q6 (U0.disp QuotRecCtx.Q6 ≫ QuotRecCtx.B6) hQ6 hB6_wk
  have hB5_pi := pi_mem_ofType I h0len h0len (Γ := QuotRecCtx.C5) QuotRecCtx.hTy5 B6_pi hhTy5 hB6_pi
  have hB4_pi := pi_mem_ofType I h0len h0len (Γ := QuotRecCtx.C4) QuotRecCtx.fTy4 B5_pi hfTy4 hB5_pi
  have hB3_pi := pi_mem_ofType I h0len h0len (Γ := QuotRecCtx.C3) QuotRecCtx.isSetB3 B4_pi hIsSet3 hB4_pi
  have hB2_pi := pi_mem_ofType I h1len h0len (Γ := Q2) (wkU0 Q2.1) B3_pi (wkU0_mem_ofType I) hB3_pi
  have hB1_pi := pi_mem_ofType I h1len h1len (Γ := Q1) QRel1 B2_pi hRel1 hB2_pi
  -- Now walk `quotRecWitness` down `Q0 → Q1 → Q2 → C3 → C4 → C5 → C6` via 6× `lam_unfold_mem_ofTerm`
  have hw0 : quotRecWitness ∈ I.ofTerm Q0 1 (.ax cQuotRec eRecTp) h1len := by
    have h := ax_mem_ofTerm I (Γ := Q0) h1len (eT := eRecTp) hQuotRec
    have ht : isTerminal.from Q0.1 ≫ quotRecWitness = quotRecWitness :=
      (congrArg (· ≫ quotRecWitness) (isTerminal.hom_ext (isTerminal.from Q0.1) (𝟙 Q0.1))).trans (Category.id_comp _)
    exact ht ▸ h
  have hw1 := lam_unfold_mem_ofTerm I h1len h1len (Γ := Q0) (wkU0 Q0.1) B1_pi w1 (P11.lam_tp ..) hB1_pi hw0
  have hw2 := lam_unfold_mem_ofTerm I h1len h1len (Γ := Q1) QRel1 B2_pi w2 (P10.lam_tp ..) hB2_pi hw1
  have hw3 := lam_unfold_mem_ofTerm I h1len h0len (Γ := Q2) (wkU0 Q2.1) B3_pi w3 (P00.lam_tp ..) hB3_pi hw2
  have hw4 := lam_unfold_mem_ofTerm I h0len h0len (Γ := QuotRecCtx.C3) QuotRecCtx.isSetB3 B4_pi w4 (P00.lam_tp ..) hB4_pi hw3
  have hw5 := lam_unfold_mem_ofTerm I h0len h0len (Γ := QuotRecCtx.C4) QuotRecCtx.fTy4 B5_pi w5 (P00.lam_tp ..) hB5_pi hw4
  have hw6 : QuotRecCtx.recBody6 ∈ I.ofTerm QuotRecCtx.C6 0 (eQuotRecVars6 cQuot cQuotRec eRecTp) h0len :=
    lam_unfold_mem_ofTerm I h0len h0len (Γ := QuotRecCtx.C5) QuotRecCtx.hTy5 B6_pi QuotRecCtx.recBody6 QuotRecCtx.recBody6_tp hB6_pi hw5
  -- Now in `C7 = C6.snoc h0len A6`:
  -- 1. `B7` (`U0.disp A6 ≫ B6`)
  have hB7 : U0.disp QuotRecCtx.A6 ≫ QuotRecCtx.B6 ∈ I.ofType QuotRecCtx.C7 0 (.el (.bvar 4)) h0len :=
    mem_ofType_wk_eq I h0len h0len QuotRecCtx.A6 hB6 rfl
  -- 2. `s0QuotMk A6 R6 ∈ I.ofTerm C7 0 (eQuotMk cQuot cQuotMk (.bvar 6) (.bvar 5) (.bvar 0))`
  let σ76 : QuotRecCtx.C7.1 ⟶ QuotRecCtx.C6.1 := U0.disp QuotRecCtx.A6
  have hvA7 : σ76 ≫ QuotRecCtx.σ62 ≫ U1.disp QRel1 ≫ U1.var (wkU0 Q0.1) ∈ I.ofTerm QuotRecCtx.C7 1 (.bvar 6) h1len := by
    have h := I.mem_ofTerm_wk h0len (X := QuotRecCtx.A6) hvA6
    exact h
  have hvA7_tp : (σ76 ≫ QuotRecCtx.σ62 ≫ U1.disp QRel1 ≫ U1.var (wkU0 Q0.1)) ≫ U1.tp = wkU0 QuotRecCtx.C7.1 :=
    (Category.assoc ..).trans <| (congrArg (σ76 ≫ ·) hvA6_tp).trans ((S.homSucc 0 h0lt).comp_wkU _)
  let A7 : QuotRecCtx.C7.1 ⟶ U0.Ty := S.el h0lt (σ76 ≫ QuotRecCtx.σ62 ≫ U1.disp QRel1 ≫ U1.var (wkU0 Q0.1)) hvA7_tp
  have hA7_el : A7 = σ76 ≫ QuotRecCtx.A6 :=
    ((S.comp_el h0lt σ76 (QuotRecCtx.σ62 ≫ U1.disp QRel1 ≫ U1.var (wkU0 Q0.1)) hvA6_tp).symm).trans
      (congrArg (σ76 ≫ ·) hA6_el)
  have hvR7 : σ76 ≫ QuotRecCtx.σ62 ≫ U1.var QRel1 ∈ I.ofTerm QuotRecCtx.C7 1 (.bvar 5) h1len := by
    have h := I.mem_ofTerm_wk h0len (X := QuotRecCtx.A6) hvR6
    exact h
  have hvR7_tp : (σ76 ≫ QuotRecCtx.σ62 ≫ U1.var QRel1) ≫ U1.tp = relPiTy A7 :=
    (Category.assoc ..).trans <| (congrArg (σ76 ≫ ·) QuotRecCtx.vR6_tp).trans
      (comp_relPiTy σ76 QuotRecCtx.A6 A7 hA7_el.symm)
  have hR7_eq : U0.substWk (U0.substWk σ76 QuotRecCtx.A6 A7 hA7_el.symm)
      (U0.disp QuotRecCtx.A6 ≫ QuotRecCtx.A6) (U0.disp A7 ≫ A7)
      ((Category.assoc ..).symm.trans <| (congrArg (· ≫ QuotRecCtx.A6) (substWk_disp ..)).trans <|
        (Category.assoc ..).trans (congrArg (U0.disp A7 ≫ ·) hA7_el.symm)) ≫ QuotRecCtx.R6 =
      relTyOfTm A7 (σ76 ≫ QuotRecCtx.σ62 ≫ U1.var QRel1) hvR7_tp :=
    comp_relTyOfTm σ76 QuotRecCtx.A6 A7 hA7_el.symm (QuotRecCtx.σ62 ≫ U1.var QRel1) QuotRecCtx.vR6_tp
  have hva7_tp : U0.var QuotRecCtx.A6 ≫ U0.tp = A7 := (U0.var_tp QuotRecCtx.A6).trans hA7_el.symm
  have hmk7_eq : U0.sec A7 (U0.var QuotRecCtx.A6) hva7_tp ≫
      s0QuotMk A7 (relTyOfTm A7 (σ76 ≫ QuotRecCtx.σ62 ≫ U1.var QRel1) hvR7_tp) =
      s0QuotMk QuotRecCtx.A6 QuotRecCtx.R6 := by
    have hsub : U0.substCons σ76 QuotRecCtx.A6 (U0.var QuotRecCtx.A6) (hva7_tp.trans hA7_el) = 𝟙 QuotRecCtx.C7.1 :=
      (U0.disp_pullback QuotRecCtx.A6).hom_ext
        ((substCons_var ..).trans (Category.id_comp _).symm)
        ((substCons_disp ..).trans (Category.id_comp _).symm)
    exact (sec_comp_s0QuotMk_of_substWk σ76 QuotRecCtx.A6 QuotRecCtx.R6 A7 hA7_el.symm _ hR7_eq _ hva7_tp).trans
      ((congrArg (· ≫ s0QuotMk QuotRecCtx.A6 QuotRecCtx.R6) hsub).trans (Category.id_comp _))
  have hmk7_mem : s0QuotMk QuotRecCtx.A6 QuotRecCtx.R6 ∈
      I.ofTerm QuotRecCtx.C7 0 (eQuotMk cQuot cQuotMk (.bvar 6) (.bvar 5) (.bvar 0)) h0len :=
    hmk7_eq ▸ quotMkApp_mem_ofTerm I hQuot hQuotMk hvA7_tp hvA7 hvR7_tp hvR7 hva7_tp (bvar_zero_mem I h0len QuotRecCtx.A6)
  -- 3. LHS: `recBody6` weakened to `C7`, applied to `s0QuotMk A6 R6`
  have hw7 : σ76 ≫ QuotRecCtx.recBody6 ∈
      I.ofTerm QuotRecCtx.C7 0 (eQuotRecVars7 cQuot cQuotRec eRecTp) h0len :=
    mem_ofTerm_wk_eq I h0len h0len (Γ := QuotRecCtx.C6) QuotRecCtx.A6 hw6
      (eQuotRecVars6_subst_wk cQuot cQuotRec eRecTp heClosed)
  let Q7 : QuotRecCtx.C7.1 ⟶ U0.Ty := σ76 ≫ QuotRecCtx.Q6
  have hw7_tp : (σ76 ≫ QuotRecCtx.recBody6) ≫ U0.tp =
      P00.Pi (U0.substWk σ76 QuotRecCtx.Q6 Q7 rfl ≫ U0.disp QuotRecCtx.Q6 ≫ QuotRecCtx.B6) :=
    (Category.assoc ..).trans <| (congrArg (σ76 ≫ ·) QuotRecCtx.recBody6_tp).trans
      (P00.Pi_comp σ76 (A := QuotRecCtx.Q6) (σA := Q7) (B := U0.disp QuotRecCtx.Q6 ≫ QuotRecCtx.B6) (eq := rfl)).symm
  have hB7q_eq : U0.substWk σ76 QuotRecCtx.Q6 Q7 rfl ≫ U0.disp QuotRecCtx.Q6 ≫ QuotRecCtx.B6 =
      U0.disp Q7 ≫ σ76 ≫ QuotRecCtx.B6 :=
    (Category.assoc ..).symm.trans <| (congrArg (· ≫ QuotRecCtx.B6) (substWk_disp ..)).trans (Category.assoc ..)
  have hB7q_mem : U0.substWk σ76 QuotRecCtx.Q6 Q7 rfl ≫ U0.disp QuotRecCtx.Q6 ≫ QuotRecCtx.B6 ∈
      I.ofType (QuotRecCtx.C7.snoc h0len Q7) 0 (.el (.bvar 5)) h0len :=
    hB7q_eq.symm ▸ mem_ofType_wk_eq I h0len h0len Q7 hB7 rfl
  have hlhs_app := app_mem_ofTerm I h0len h0len hw7_tp (s0QuotMk_tp QuotRecCtx.A6 QuotRecCtx.R6) hB7q_mem hw7 hmk7_mem
  have hlhs_eq : P00.app (U0.substWk σ76 QuotRecCtx.Q6 Q7 rfl ≫ U0.disp QuotRecCtx.Q6 ≫ QuotRecCtx.B6)
      (σ76 ≫ QuotRecCtx.recBody6) hw7_tp (s0QuotMk QuotRecCtx.A6 QuotRecCtx.R6) (s0QuotMk_tp QuotRecCtx.A6 QuotRecCtx.R6) =
      U0.substCons (U0.disp QuotRecCtx.A6) QuotRecCtx.Q6 (s0QuotMk QuotRecCtx.A6 QuotRecCtx.R6) (s0QuotMk_tp QuotRecCtx.A6 QuotRecCtx.R6) ≫
        s0QuotRec QuotRecCtx.A6 QuotRecCtx.R6 QuotRecCtx.B6 QuotRecCtx.fTm6 QuotRecCtx.fTm6_tp QuotRecCtx.hTm6 QuotRecCtx.hTm6_tp := by
    dsimp only [PolymorphicPi.app, QuotRecCtx.recBody6]
    let Bq := U0.substWk σ76 QuotRecCtx.Q6 Q7 rfl ≫ U0.disp QuotRecCtx.Q6 ≫ QuotRecCtx.B6
    let tq := U0.substWk σ76 QuotRecCtx.Q6 Q7 rfl ≫
      s0QuotRec QuotRecCtx.A6 QuotRecCtx.R6 QuotRecCtx.B6 QuotRecCtx.fTm6 QuotRecCtx.fTm6_tp QuotRecCtx.hTm6 QuotRecCtx.hTm6_tp
    have htq_tp : tq ≫ U0.tp = Bq :=
      (Category.assoc ..).trans (congrArg (U0.substWk σ76 QuotRecCtx.Q6 Q7 rfl ≫ ·) (s0QuotRec_tp ..))
    have hl := P00.lam_comp σ76 (U0.disp QuotRecCtx.Q6 ≫ QuotRecCtx.B6)
      (s0QuotRec QuotRecCtx.A6 QuotRecCtx.R6 QuotRecCtx.B6 QuotRecCtx.fTm6 QuotRecCtx.fTm6_tp QuotRecCtx.hTm6 QuotRecCtx.hTm6_tp)
      (s0QuotRec_tp ..) (σA := Q7) (eq := rfl)
    have hun := P00.unLam_lam Bq tq htq_tp
    have haux : ∀ (f : QuotRecCtx.C7.1 ⟶ U0.Tm) (hf : f ≫ U0.tp = P00.Pi Bq)
        (heq : f = P00.lam Bq tq htq_tp),
        P00.unLam Bq f hf = tq := by
      rintro _ hf rfl; exact hun
    have hsec : U0.sec Q7 (s0QuotMk QuotRecCtx.A6 QuotRecCtx.R6) (s0QuotMk_tp ..) ≫ U0.substWk σ76 QuotRecCtx.Q6 Q7 rfl =
        U0.substCons σ76 QuotRecCtx.Q6 (s0QuotMk QuotRecCtx.A6 QuotRecCtx.R6) (s0QuotMk_tp ..) :=
      (U0.disp_pullback QuotRecCtx.Q6).hom_ext
        ((Category.assoc ..).trans <| (congrArg (U0.sec .. ≫ ·) (substWk_var ..)).trans <| (sec_var ..).trans (substCons_var ..).symm)
        ((Category.assoc ..).trans <| (congrArg (U0.sec .. ≫ ·) (substWk_disp ..)).trans <|
          (Category.assoc ..).symm.trans <| (congrArg (· ≫ σ76) (sec_disp ..)).trans <| (Category.id_comp _).trans (substCons_disp ..).symm)
    exact (congrArg (U0.sec Q7 (s0QuotMk QuotRecCtx.A6 QuotRecCtx.R6) (s0QuotMk_tp ..) ≫ ·) (haux _ hw7_tp hl.symm)).trans <|
      (Category.assoc ..).symm.trans (congrArg (· ≫ _) hsec)
  have hlhs_mem : U0.substCons (U0.disp QuotRecCtx.A6) QuotRecCtx.Q6 (s0QuotMk QuotRecCtx.A6 QuotRecCtx.R6) (s0QuotMk_tp QuotRecCtx.A6 QuotRecCtx.R6) ≫
      s0QuotRec QuotRecCtx.A6 QuotRecCtx.R6 QuotRecCtx.B6 QuotRecCtx.fTm6 QuotRecCtx.fTm6_tp QuotRecCtx.hTm6 QuotRecCtx.hTm6_tp ∈
      I.ofTerm QuotRecCtx.C7 0
        (.app 0 (.el (.bvar 5))
          (eQuotRecVars7 cQuot cQuotRec eRecTp)
          (eQuotMk cQuot cQuotMk (.bvar 6) (.bvar 5) (.bvar 0))) h0len :=
    hlhs_eq ▸ hlhs_app
  -- 4. RHS: `fTm6 ∈ I.ofTerm C7 0 (.app 0 (.el (.bvar 5)) (.bvar 2) (.bvar 0))`
  have hrhs_mem : QuotRecCtx.fTm6 ∈ I.ofTerm QuotRecCtx.C7 0 (.app 0 (.el (.bvar 5)) (.bvar 2) (.bvar 0)) h0len := by
    have hf7 : σ76 ≫ U0.disp QuotRecCtx.hTy5 ≫ U0.var QuotRecCtx.fTy4 ∈ I.ofTerm QuotRecCtx.C7 0 (.bvar 2) h0len := by
      have h0 := bvar_zero_mem I h0len QuotRecCtx.fTy4
      have h1 := bvar_succ_mem I h0len h0len QuotRecCtx.hTy5 h0
      have h2 := bvar_succ_mem I h0len h0len QuotRecCtx.A6 h1
      exact h2
    let A7' : QuotRecCtx.C7.1 ⟶ U0.Ty := σ76 ≫ QuotRecCtx.A6
    have hA7'_eq : (σ76 ≫ U0.disp QuotRecCtx.hTy5) ≫ QuotRecCtx.A5 = A7' := Category.assoc ..
    have hf7_tp : (σ76 ≫ U0.disp QuotRecCtx.hTy5 ≫ U0.var QuotRecCtx.fTy4) ≫ U0.tp =
        P00.Pi (U0.substWk (σ76 ≫ U0.disp QuotRecCtx.hTy5) QuotRecCtx.A5 A7' hA7'_eq ≫ U0.disp QuotRecCtx.A5 ≫ QuotRecCtx.B5) :=
      (Category.assoc ..).trans <| (congrArg (σ76 ≫ ·) <|
        (Category.assoc ..).trans (congrArg (U0.disp QuotRecCtx.hTy5 ≫ ·) QuotRecCtx.vF5_tp)).trans <|
        ((Category.assoc ..).symm.trans <|
          (P00.Pi_comp (σ76 ≫ U0.disp QuotRecCtx.hTy5) (A := QuotRecCtx.A5) (σA := A7')
            (B := U0.disp QuotRecCtx.A5 ≫ QuotRecCtx.B5) (eq := hA7'_eq)).symm)
    have hB7a_eq : U0.substWk (σ76 ≫ U0.disp QuotRecCtx.hTy5) QuotRecCtx.A5 A7' hA7'_eq ≫
          U0.disp QuotRecCtx.A5 ≫ QuotRecCtx.B5 =
        U0.disp A7' ≫ σ76 ≫ QuotRecCtx.B6 :=
      (Category.assoc ..).symm.trans <| (congrArg (· ≫ QuotRecCtx.B5) (substWk_disp ..)).trans <|
        (Category.assoc ..).trans (congrArg (U0.disp A7' ≫ ·) (Category.assoc ..))
    have hB7a_mem : U0.substWk (σ76 ≫ U0.disp QuotRecCtx.hTy5) QuotRecCtx.A5 A7' hA7'_eq ≫
          U0.disp QuotRecCtx.A5 ≫ QuotRecCtx.B5 ∈
        I.ofType (QuotRecCtx.C7.snoc h0len A7') 0 (.el (.bvar 5)) h0len :=
      hB7a_eq.symm ▸ mem_ofType_wk_eq I h0len h0len A7' hB7 rfl
    have happ := app_mem_ofTerm I h0len h0len hf7_tp (U0.var_tp QuotRecCtx.A6) hB7a_mem hf7 (bvar_zero_mem I h0len QuotRecCtx.A6)
    have hβ : P00.app (U0.substWk (σ76 ≫ U0.disp QuotRecCtx.hTy5) QuotRecCtx.A5 A7' hA7'_eq ≫
          U0.disp QuotRecCtx.A5 ≫ QuotRecCtx.B5)
        (σ76 ≫ U0.disp QuotRecCtx.hTy5 ≫ U0.var QuotRecCtx.fTy4) hf7_tp (U0.var QuotRecCtx.A6) (U0.var_tp QuotRecCtx.A6) =
        QuotRecCtx.fTm6 := by
      dsimp only [PolymorphicPi.app, QuotRecCtx.fTm6, QuotRecCtx.fTm5]
      let Bf := U0.substWk (σ76 ≫ U0.disp QuotRecCtx.hTy5) QuotRecCtx.A5 A7' hA7'_eq ≫
        U0.disp QuotRecCtx.A5 ≫ QuotRecCtx.B5
      have hun := P00.unLam_comp (σ76 ≫ U0.disp QuotRecCtx.hTy5) hA7'_eq
        (U0.var QuotRecCtx.fTy4) QuotRecCtx.vF5_tp (B := U0.disp QuotRecCtx.A5 ≫ QuotRecCtx.B5)
      have haux : ∀ (t₁ t₂ : QuotRecCtx.C7.1 ⟶ U0.Tm) (ht : t₁ = t₂)
          (ht₁ : t₁ ≫ U0.tp = P00.Pi Bf) (ht₂ : t₂ ≫ U0.tp = P00.Pi Bf),
          P00.unLam Bf t₁ ht₁ = P00.unLam Bf t₂ ht₂ := by rintro _ _ rfl _ _; rfl
      have hsec : U0.sec A7' (U0.var QuotRecCtx.A6) (U0.var_tp QuotRecCtx.A6) ≫
            U0.substWk (σ76 ≫ U0.disp QuotRecCtx.hTy5) QuotRecCtx.A5 A7' hA7'_eq =
          U0.substWk (U0.disp QuotRecCtx.hTy5) QuotRecCtx.A5 QuotRecCtx.A6 rfl :=
        (U0.disp_pullback QuotRecCtx.A5).hom_ext
          ((Category.assoc ..).trans <| (congrArg (U0.sec .. ≫ ·) (substWk_var ..)).trans <| (sec_var ..).trans (substWk_var ..).symm)
          ((Category.assoc ..).trans <| (congrArg (U0.sec .. ≫ ·) (substWk_disp ..)).trans <|
            (Category.assoc ..).symm.trans <| (congrArg (· ≫ (σ76 ≫ U0.disp QuotRecCtx.hTy5)) (sec_disp ..)).trans <|
              (Category.id_comp _).trans (substWk_disp ..).symm)
      exact (congrArg (U0.sec A7' (U0.var QuotRecCtx.A6) (U0.var_tp QuotRecCtx.A6) ≫ ·) <|
        (haux _ _ (Category.assoc σ76 (U0.disp QuotRecCtx.hTy5) (U0.var QuotRecCtx.fTy4)).symm hf7_tp _).trans hun).trans <|
        (Category.assoc ..).symm.trans (congrArg (· ≫ _) hsec)
    exact hβ ▸ happ
  -- 5. Assemble `recMkId7` and wrap in 7 Pis
  have hId7 : QuotRecCtx.recMkId7 ∈ I.ofType QuotRecCtx.C7 0
      (.Id (.el (.bvar 4))
        (.app 0 (.el (.bvar 5))
          (eQuotRecVars7 cQuot cQuotRec eRecTp)
          (eQuotMk cQuot cQuotMk (.bvar 6) (.bvar 5) (.bvar 0)))
        (.app 0 (.el (.bvar 5)) (.bvar 2) (.bvar 0))) h0len :=
    id_mem_ofType0 I
      ((Category.assoc ..).trans <|
        (congrArg (U0.substCons (U0.disp QuotRecCtx.A6) QuotRecCtx.Q6 (s0QuotMk QuotRecCtx.A6 QuotRecCtx.R6)
          (s0QuotMk_tp QuotRecCtx.A6 QuotRecCtx.R6) ≫ ·)
          (s0QuotRec_tp QuotRecCtx.A6 QuotRecCtx.R6 QuotRecCtx.B6 QuotRecCtx.fTm6 QuotRecCtx.fTm6_tp
            QuotRecCtx.hTm6 QuotRecCtx.hTm6_tp)).trans <|
        (Category.assoc ..).symm.trans (congrArg (· ≫ QuotRecCtx.B6) (substCons_disp ..)))
      QuotRecCtx.fTm6_tp
      hB7 hlhs_mem hrhs_mem
  have hPi6 := pi_mem_ofType I h0len h0len (Γ := QuotRecCtx.C6) QuotRecCtx.A6 QuotRecCtx.recMkId7 hA6 hId7
  have hPi5 := pi_mem_ofType I h0len h0len (Γ := QuotRecCtx.C5) QuotRecCtx.hTy5 _ hhTy5 hPi6
  have hPi4 := pi_mem_ofType I h0len h0len (Γ := QuotRecCtx.C4) QuotRecCtx.fTy4 _ hfTy4 hPi5
  have hPi3 := pi_mem_ofType I h0len h0len (Γ := QuotRecCtx.C3) QuotRecCtx.isSetB3 _ hIsSet3 hPi4
  have hPi2 := pi_mem_ofType I h1len h0len (Γ := Q2) (wkU0 Q2.1) _ (wkU0_mem_ofType I) hPi3
  have hPi1 := pi_mem_ofType I h1len h1len (Γ := Q1) QRel1 _ hRel1 hPi2
  exact pi_mem_ofType I h1len h1len (Γ := Q0) (wkU0 Q0.1) _ (wkU0_mem_ofType I) hPi1

end

end GroupoidModel.SetModel.QuotBridge
