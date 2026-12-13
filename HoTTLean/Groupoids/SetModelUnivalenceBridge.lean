module

public import HoTTLean.Groupoids.SetModelUnivalence
public import HoTTLean.Groupoids.SetModelFiniteTypes
public import HoTTLean.Groupoids.SetModelNatType
public import HoTTLean.Groupoids.SetUnivalenceRefutation

/-! # Syntactic-to-Semantic Bridge for `HoTT0.setUv₀₀` in `SetModel.uHomSeq`

Connects the semantic univalence witness `SetUvCtx.setUv₀₀Witness` in
`HoTTLean.Groupoids.SetModelUnivalence` to the `Interpretation.ofType` / `Interpretation.ofTerm`
evaluation of `HoTT0.Identity.toEquiv₀₀` and `HoTT0.setUv₀₀`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Model.UnstructuredUniverse

namespace GroupoidModel.SetModel

namespace SetUvCtx

@[expose] public section

/-! ### Syntactic expressions matching `Identity.toEquiv₀₀` and `setUv₀₀` -/

/-- Type of `Identity.toEquiv₀₀ A B` in `Γ₂ = [A : Type, B : Type]`. -/
def toEquiv₀₀T₂Expr (χ : Type*) : SynthLean.Expr χ :=
  .pi 1 0 (.Id (.univ 0) (.bvar 1) (.bvar 0))
    ((SetUvRefute.equivExpr (.el (.bvar 1)) (.el (.bvar 0))).subst SynthLean.Expr.wk)

/-- Type of `Identity.toEquiv₀₀ A` in `Γ₁ = [A : Type]`. -/
def toEquiv₀₀T₁Expr (χ : Type*) : SynthLean.Expr χ :=
  .pi 1 1 (.univ 0) (toEquiv₀₀T₂Expr χ)

/-- Closed type of `Identity.toEquiv₀₀` in `Γ₀ = []`. -/
def toEquiv₀₀T₀Expr (χ : Type*) : SynthLean.Expr χ :=
  .pi 1 1 (.univ 0) (toEquiv₀₀T₁Expr χ)

/-- Syntactic application `tEVal A B` in `Γ₂`. -/
def toEquiv₀₀App2Expr {χ : Type*} (tEVal : SynthLean.Expr χ) : SynthLean.Expr χ :=
  let wk := SynthLean.Expr.wk (χ := χ)
  let e1 := SynthLean.Expr.app 1 ((toEquiv₀₀T₁Expr χ).subst (SynthLean.Expr.up wk)) (tEVal.subst wk) (.bvar 0)
  SynthLean.Expr.app 1 ((toEquiv₀₀T₂Expr χ).subst (SynthLean.Expr.up wk)) (e1.subst wk) (.bvar 0)

/-- Syntactic `isEquiv₀₀` body `Σ g h, isSection₀₀ f g × isSection₀₀ h f` in `Γ₁ . (f : A → A)`. -/
def isEquiv₀₀BodyExpr {χ : Type*} (eA eB : SynthLean.Expr χ) : SynthLean.Expr χ :=
  let wk := SynthLean.Expr.wk (χ := χ)
  let eBA := SetUvRefute.arrExpr eB eA
  let eBA₁ := eBA.subst wk
  let eBA₂ := eBA₁.subst wk
  let eA₃ := ((eA.subst wk).subst wk).subst wk
  let eB₃ := ((eB.subst wk).subst wk).subst wk
  let eS₁ := SetUvRefute.isSecExpr eA₃ eB₃ (.bvar 2) (.bvar 1)
  let eS₂ := SetUvRefute.isSecExpr eB₃ eA₃ (.bvar 0) (.bvar 2)
  .sigma 0 0 eBA₁ (.sigma 0 0 eBA₂ (.sigma 0 0 eS₁ (eS₂.subst wk)))

/-- Closed type `∀ (A : Type), A → A`. -/
def funAA₁ClosedExpr (χ : Type*) : SynthLean.Expr χ :=
  .pi 1 0 (.univ 0) (SetUvRefute.arrExpr (.el (.bvar 0)) (.el (.bvar 0)))

/-- Closed syntactic expression `fun (A : Type) => (tEVal A A (refl A)).1`. -/
def toEquivReflFstClosedExpr {χ : Type*} (tEVal : SynthLean.Expr χ) : SynthLean.Expr χ :=
  let wk := SynthLean.Expr.wk (χ := χ)
  let diagSb := SynthLean.Expr.snoc SynthLean.Expr.bvar (.bvar 0 : SynthLean.Expr χ)
  let eA : SynthLean.Expr χ := .el (.bvar 0)
  let e1 := SynthLean.Expr.app 1 ((toEquiv₀₀T₁Expr χ).subst (SynthLean.Expr.up wk)) (tEVal.subst wk) (.bvar 0)
  let e2 := SynthLean.Expr.app 1 (toEquiv₀₀T₂Expr χ) e1 (.bvar 0)
  let eEqAA := (SetUvRefute.equivExpr (.el (.bvar 1)) (.el (.bvar 0))).subst diagSb
  let eIsEqAA := (isEquiv₀₀BodyExpr (.el (.bvar 1)) (.el (.bvar 0))).subst (SynthLean.Expr.up diagSb)
  let eRefl := SynthLean.Expr.app 1 (eEqAA.subst wk) e2 (.refl (.bvar 0))
  let eFst := SynthLean.Expr.fst 0 0 (SetUvRefute.arrExpr eA eA) eIsEqAA eRefl
  .lam 1 0 (.univ 0) eFst

/-- Closed syntactic identity `fun (A : Type) (a : A) => a`. -/
def idClosedExpr (χ : Type*) : SynthLean.Expr χ :=
  .lam 1 0 (.univ 0) (.lam 0 0 (.el (.bvar 0)) (.bvar 0))

/-- Closed syntactic type of `HoTT0.setUv₀₀`, parameterized by `tE2` (in `Γ₂`). -/
def setUv₀₀Expr {χ : Type*} (tE2 : SynthLean.Expr χ) : SynthLean.Expr χ :=
  let wk := SynthLean.Expr.wk (χ := χ)
  let eA : SynthLean.Expr χ := .el (.bvar 1)
  let eB : SynthLean.Expr χ := .el (.bvar 0)
  let eId : SynthLean.Expr χ := .Id (.univ 0) (.bvar 1) (.bvar 0)
  let eEq := SetUvRefute.equivExpr eA eB
  let eUa : SynthLean.Expr χ := .pi 0 1 eEq (eId.subst wk)
  let eId2 := (eId.subst wk).subst wk
  let eEq2 := (eEq.subst wk).subst wk
  let tE2_2 := (tE2.subst wk).subst wk
  let eS1 : SynthLean.Expr χ :=
    .pi 1 1 eId2 (.Id (eId2.subst wk)
      (.app 0 ((eId2.subst wk).subst wk) (.bvar 2)
        (.app 1 ((eEq2.subst wk).subst wk) (tE2_2.subst wk) (.bvar 0)))
      (.bvar 0))
  let eS2 : SynthLean.Expr χ :=
    .pi 0 0 eEq2 (.Id (eEq2.subst wk)
      (.app 1 ((eEq2.subst wk).subst wk) (tE2_2.subst wk)
        (.app 0 ((eId2.subst wk).subst wk) (.bvar 1) (.bvar 0)))
      (.bvar 0))
  let eIsEquiv : SynthLean.Expr χ :=
    .sigma 1 1 eUa (.sigma 1 1 (eUa.subst wk) (.sigma 1 0 eS1 (eS2.subst wk)))
  let eSetA := SetUvRefute.isSetExpr eA
  let eSetB := (SetUvRefute.isSetExpr eB).subst wk
  .pi 1 1 (.univ 0) (.pi 1 1 (.univ 0)
    (.pi 0 1 eSetA (.pi 0 1 eSetB ((eIsEquiv.subst wk).subst wk))))

/-! ### `Interpretation.ofType` / `Interpretation.ofTerm` helper lemmas -/

private lemma bvar_zero_mem {χ : Type*} (I : Interpretation χ uHomSeq)
    {l : Nat} (llen : l < uHomSeq.length + 1) {Γ : uHomSeq.CObj} (A : Γ.1 ⟶ uHomSeq[l].Ty) :
    uHomSeq[l].var A ∈ I.ofTerm (Γ.snoc llen A) l (.bvar 0) llen := by
  change uHomSeq[l].var A ∈ (Γ.2.snoc llen A).var llen 0
  simp only [UHomSeq.ExtSeq.var, Part.pure_eq_some]
  exact ⟨⟨rfl, trivial⟩, rfl⟩

private lemma bvar_succ_mem {χ : Type*} (I : Interpretation χ uHomSeq)
    {l l' : Nat} (llen : l < uHomSeq.length + 1) (l'len : l' < uHomSeq.length + 1)
    {Γ : uHomSeq.CObj} (A : Γ.1 ⟶ uHomSeq[l].Ty) {i : Nat} {t : Γ.1 ⟶ uHomSeq[l'].Tm}
    (ht : t ∈ I.ofTerm Γ l' (.bvar i) l'len) :
    uHomSeq[l].disp A ≫ t ∈ I.ofTerm (Γ.snoc llen A) l' (.bvar (i + 1)) l'len :=
  I.mem_ofTerm_wk llen (X := A) ht

private lemma CSb_substWk_disp {χ : Type*} (I : Interpretation χ uHomSeq)
    {l l' : Nat} (llen : l < uHomSeq.length + 1) (l'len : l' < uHomSeq.length + 1)
    {Γ : uHomSeq.CObj} (A : Γ.1 ⟶ uHomSeq[l].Ty) (X : Γ.1 ⟶ uHomSeq[l'].Ty) :
    ∃ hsb : I.CSb ((Γ.snoc l'len X).snoc llen (uHomSeq[l'].disp X ≫ A)) (Γ.snoc llen A)
      (uHomSeq[l].substWk (uHomSeq[l'].disp X) A (uHomSeq[l'].disp X ≫ A) rfl) false,
      hsb.toSb = SynthLean.Expr.up SynthLean.Expr.wk := by
  let hwk := Interpretation.CSb.wk (I := I) (Γ := Γ) l'len X false
  let hwk2 := Interpretation.CSb.comp (Interpretation.CSb.wk llen (uHomSeq[l'].disp X ≫ A) false) hwk
  have hv0 : uHomSeq[l].var (uHomSeq[l'].disp X ≫ A) ∈
      I.ofTerm ((Γ.snoc l'len X).snoc llen (uHomSeq[l'].disp X ≫ A)) l (.bvar 0) llen :=
    bvar_zero_mem I (Γ := Γ.snoc l'len X) llen (uHomSeq[l'].disp X ≫ A)
  let hsn := Interpretation.CSb.snoc' hwk2 llen A (.bvar 0)
    (fun _ => ⟨0, rfl⟩) ((uHomSeq[l].var_tp (uHomSeq[l'].disp X ≫ A)).trans (Category.assoc _ _ _).symm) hv0
  have heq : uHomSeq[l].substCons (uHomSeq[l].disp (uHomSeq[l'].disp X ≫ A) ≫ uHomSeq[l'].disp X) A
      (uHomSeq[l].var (uHomSeq[l'].disp X ≫ A))
      ((uHomSeq[l].var_tp (uHomSeq[l'].disp X ≫ A)).trans (Category.assoc _ _ _).symm) =
      uHomSeq[l].substWk (uHomSeq[l'].disp X) A (uHomSeq[l'].disp X ≫ A) rfl := by
    apply (uHomSeq[l].disp_pullback A).hom_ext
    · rw [substCons_var, substWk_var]
    · rw [substCons_disp, substWk_disp]
  cases heq
  refine ⟨hsn, ?_⟩
  funext n; cases n <;> (rw [SynthLean.Expr.up_eq_snoc]; rfl)

private lemma mem_ofType_substWk_disp {χ : Type*} (I : Interpretation χ uHomSeq)
    {l₁ l₂ l₃ : Nat} (hl₁ : l₁ < uHomSeq.length + 1) (hl₂ : l₂ < uHomSeq.length + 1)
    (hl₃ : l₃ < uHomSeq.length + 1) {Γ : uHomSeq.CObj}
    (A : Γ.1 ⟶ uHomSeq[l₁].Ty) (C : Γ.1 ⟶ uHomSeq[l₂].Ty)
    {B : (Γ.snoc hl₁ A).1 ⟶ uHomSeq[l₃].Ty} {eB : SynthLean.Expr χ}
    (hB : B ∈ I.ofType (Γ.snoc hl₁ A) l₃ eB hl₃) :
    uHomSeq[l₁].substWk (uHomSeq[l₂].disp C) A (uHomSeq[l₂].disp C ≫ A) rfl ≫ B ∈
      I.ofType ((Γ.snoc hl₂ C).snoc hl₁ (uHomSeq[l₂].disp C ≫ A)) l₃
        (eB.subst (SynthLean.Expr.up SynthLean.Expr.wk)) hl₃ := by
  obtain ⟨hsb, hto⟩ := CSb_substWk_disp I hl₁ hl₂ A C
  exact (I.mem_ofType_ofTerm_subst hl₃ hsb hto).1 hB

private lemma app_disp_var_eq_unLam {l₁ l₂ : Nat} (hl₁ : l₁ < uHomSeq.length + 1)
    (hl₂ : l₂ < uHomSeq.length + 1) {Γ : Ctx.{4}} {A : Γ ⟶ uHomSeq[l₁].Ty}
    (B : uHomSeq[l₁].ext A ⟶ uHomSeq[l₂].Ty)
    (f : Γ ⟶ uHomSeq[max l₁ l₂].Tm)
    (hf : f ≫ uHomSeq[max l₁ l₂].tp = (uHomSeq.polyPi l₁ l₂ hl₁ hl₂).Pi B) :
    (uHomSeq.polyPi l₁ l₂ hl₁ hl₂).app
      (uHomSeq[l₁].substWk (uHomSeq[l₁].disp A) A (uHomSeq[l₁].disp A ≫ A) rfl ≫ B)
      (uHomSeq[l₁].disp A ≫ f)
      ((Category.assoc ..).trans <|
        (congrArg (uHomSeq[l₁].disp A ≫ ·) hf).trans
          ((uHomSeq.polyPi l₁ l₂ hl₁ hl₂).Pi_comp (uHomSeq[l₁].disp A) A rfl B).symm)
      (uHomSeq[l₁].var A) (uHomSeq[l₁].var_tp A) =
    (uHomSeq.polyPi l₁ l₂ hl₁ hl₂).unLam B f hf := by
  dsimp only [PolymorphicPi.app]
  rw [(uHomSeq.polyPi l₁ l₂ hl₁ hl₂).unLam_comp (uHomSeq[l₁].disp A) rfl f hf]
  have hid : uHomSeq[l₁].sec (uHomSeq[l₁].disp A ≫ A) (uHomSeq[l₁].var A) (uHomSeq[l₁].var_tp A) ≫
      uHomSeq[l₁].substWk (uHomSeq[l₁].disp A) A (uHomSeq[l₁].disp A ≫ A) rfl =
      𝟙 (uHomSeq[l₁].ext A) := by
    apply (uHomSeq[l₁].disp_pullback A).hom_ext
    · rw [Category.assoc, substWk_var, uHomSeq[l₁].sec_var, Category.id_comp]
    · rw [Category.assoc, substWk_disp, ← Category.assoc, uHomSeq[l₁].sec_disp,
          Category.id_comp]
  rw [← Category.assoc, hid, Category.id_comp]

private lemma unLam_mem_ofTerm_app {χ : Type*} (I : Interpretation χ uHomSeq)
    {l₁ l₂ : Nat} (hl₁ : l₁ < uHomSeq.length + 1) (hl₂ : l₂ < uHomSeq.length + 1)
    {Γ : uHomSeq.CObj} {A : Γ.1 ⟶ uHomSeq[l₁].Ty} {B : (Γ.snoc hl₁ A).1 ⟶ uHomSeq[l₂].Ty}
    {eB eF : SynthLean.Expr χ}
    {f : Γ.1 ⟶ uHomSeq[max l₁ l₂].Tm}
    (hf_tp : f ≫ uHomSeq[max l₁ l₂].tp = (uHomSeq.polyPi l₁ l₂ hl₁ hl₂).Pi B)
    (hf_mem : f ∈ I.ofTerm Γ (max l₁ l₂) eF (Nat.max_lt.mpr ⟨hl₁, hl₂⟩))
    (hB_mem : B ∈ I.ofType (Γ.snoc hl₁ A) l₂ eB hl₂) :
    (uHomSeq.polyPi l₁ l₂ hl₁ hl₂).unLam B f hf_tp ∈
      I.ofTerm (Γ.snoc hl₁ A) l₂
        (.app l₁ (eB.subst (SynthLean.Expr.up SynthLean.Expr.wk)) (eF.subst SynthLean.Expr.wk) (.bvar 0)) hl₂ := by
  have hf_wk : uHomSeq[l₁].disp A ≫ f ∈ I.ofTerm (Γ.snoc hl₁ A) (max l₁ l₂) (eF.subst SynthLean.Expr.wk)
      (Nat.max_lt.mpr ⟨hl₁, hl₂⟩) := I.mem_ofTerm_wk hl₁ (X := A) hf_mem
  have hv : uHomSeq[l₁].var A ∈ I.ofTerm (Γ.snoc hl₁ A) l₁ (.bvar 0) hl₁ := bvar_zero_mem I hl₁ A
  have hB_wk : uHomSeq[l₁].substWk (uHomSeq[l₁].disp A) A (uHomSeq[l₁].disp A ≫ A) rfl ≫ B ∈
      I.ofType ((Γ.snoc hl₁ A).snoc hl₁ (uHomSeq[l₁].disp A ≫ A)) l₂
        (eB.subst (SynthLean.Expr.up SynthLean.Expr.wk)) hl₂ :=
    mem_ofType_substWk_disp I hl₁ hl₁ hl₂ A A hB_mem
  refine I.mem_ofTerm_app.2 ⟨hl₁, uHomSeq[l₁].disp A ≫ f, hf_wk,
    uHomSeq[l₁].var A, hv, uHomSeq[l₁].disp A ≫ A, uHomSeq[l₁].var_tp A,
    _, hB_wk,
    (Category.assoc (uHomSeq[l₁].disp A) f _).trans <|
      (congrArg (uHomSeq[l₁].disp A ≫ ·) hf_tp).trans
        ((uHomSeq.polyPi l₁ l₂ hl₁ hl₂).Pi_comp (uHomSeq[l₁].disp A) A rfl B).symm,
    (app_disp_var_eq_unLam hl₁ hl₂ B f hf_tp).symm⟩

private lemma disp_disp_comp_eq_substWk_disp {U V : Model.UnstructuredUniverse Ctx.{4}}
    {Γ Δ : Ctx.{4}} (σ : Δ ⟶ Γ) {A : Γ ⟶ U.Ty} {B : Γ ⟶ V.Ty} {σA : Δ ⟶ U.Ty}
    (hσA : σ ≫ A = σA) :
    U.disp σA ≫ σ ≫ B = U.substWk σ A σA hσA ≫ U.disp A ≫ B := by
  rw [← Category.assoc, ← substWk_disp U σ A σA hσA, Category.assoc]

private lemma disp_disp_assoc_substWk {U V : Model.UnstructuredUniverse Ctx.{4}}
    {Δ₁ Δ₂ Γ : Ctx.{4}} (f : Δ₁ ⟶ Δ₂) (g : Δ₂ ⟶ Γ)
    (A : Γ ⟶ U.Ty) (B : Γ ⟶ V.Ty) :
    U.disp (f ≫ g ≫ A) ≫ f ≫ g ≫ B =
      U.substWk (f ≫ g) A (f ≫ g ≫ A) (Category.assoc f g A) ≫ U.disp A ≫ B :=
  (congrArg (U.disp (f ≫ g ≫ A) ≫ ·) (Category.assoc f g B).symm).trans
    (disp_disp_comp_eq_substWk_disp (U := U) (V := V) (f ≫ g) (Category.assoc f g A))

/-! ### `ofType` membership for `isSetTy`, `EquivAB₂`, `toEquiv₀₀`, and `setUv₀₀T₀` -/

private lemma isSetIdab_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq)
    {Γ : uHomSeq.CObj} {A : Γ.1 ⟶ uHomSeq[0].Ty} {eA : SynthLean.Expr χ}
    (hA : A ∈ I.ofType Γ 0 eA) :
    let wk := SynthLean.Expr.wk (χ := χ)
    let Γa := Γ.snoc (l := 0) (by decide) A
    let Aa : Γa.1 ⟶ uHomSeq[0].Ty := DiscreteU.disp A ≫ A
    let Γb := Γa.snoc (l := 0) (by decide) Aa
    isSetIdab A ∈ I.ofType Γb 0 (.Id ((eA.subst wk).subst wk) (.bvar 1) (.bvar 0)) := by
  intro wk Γa Aa Γb
  let db := DiscreteU.disp Aa
  let Ab : Γb.1 ⟶ uHomSeq[0].Ty := db ≫ Aa
  let a_b : Γb.1 ⟶ DiscreteU.Tm := db ≫ DiscreteU.var A
  let b_b : Γb.1 ⟶ DiscreteU.Tm := DiscreteU.var Aa
  have hAa : Aa ∈ I.ofType Γa 0 (eA.subst wk) := I.mem_ofType_wk (by decide) (X := A) hA
  have hAb : Ab ∈ I.ofType Γb 0 ((eA.subst wk).subst wk) := I.mem_ofType_wk (by decide) (X := Aa) hAa
  have ha_a : DiscreteU.var A ∈ I.ofTerm Γa 0 (.bvar 0) := bvar_zero_mem I (by decide) A
  have ha_b : a_b ∈ I.ofTerm Γb 0 (.bvar 1) := bvar_succ_mem I (by decide) (by decide) Aa ha_a
  have hb_b : b_b ∈ I.ofTerm Γb 0 (.bvar 0) := bvar_zero_mem I (by decide) Aa
  dsimp only [isSetIdab]
  exact I.mem_ofType_Id.2 ⟨Ab, hAb, a_b, ha_b, b_b, hb_b,
    (Category.assoc ..).trans (congrArg (db ≫ ·) (DiscreteU.var_tp A)), DiscreteU.var_tp Aa, rfl⟩

private lemma isSetIdpq_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq)
    {Γ : uHomSeq.CObj} {A : Γ.1 ⟶ uHomSeq[0].Ty} {eA : SynthLean.Expr χ}
    (hA : A ∈ I.ofType Γ 0 eA) :
    let wk := SynthLean.Expr.wk (χ := χ)
    let eId := SynthLean.Expr.Id ((eA.subst wk).subst wk) (.bvar 1) (.bvar 0)
    let Γa := Γ.snoc (l := 0) (by decide) A
    let Aa : Γa.1 ⟶ uHomSeq[0].Ty := DiscreteU.disp A ≫ A
    let Γb := Γa.snoc (l := 0) (by decide) Aa
    let Idab := isSetIdab A
    let Γp := Γb.snoc (l := 0) (by decide) Idab
    let Idab_p : Γp.1 ⟶ uHomSeq[0].Ty := DiscreteU.disp Idab ≫ Idab
    let Γq := Γp.snoc (l := 0) (by decide) Idab_p
    isSetIdpq A ∈ I.ofType Γq 0 (.Id ((eId.subst wk).subst wk) (.bvar 1) (.bvar 0)) := by
  intro wk eId Γa Aa Γb Idab Γp Idab_p Γq
  have hIdab : Idab ∈ I.ofType Γb 0 eId := isSetIdab_mem_ofType I hA
  exact isSetIdab_mem_ofType I hIdab

lemma isSetTy_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq)
    {Γ : uHomSeq.CObj} {A : Γ.1 ⟶ uHomSeq[0].Ty} {eA : SynthLean.Expr χ}
    (hA : A ∈ I.ofType Γ 0 eA) :
    isSetTy A ∈ I.ofType Γ 0 (SetUvRefute.isSetExpr eA) := by
  let wk := SynthLean.Expr.wk (χ := χ)
  let eA₁ := eA.subst wk
  let eA₂ := eA₁.subst wk
  let eId := SynthLean.Expr.Id eA₂ (.bvar 1) (.bvar 0)
  let eId₁ := eId.subst wk
  let eId₂ := eId₁.subst wk
  let Γa := Γ.snoc (l := 0) (by decide) A
  let Aa : Γa.1 ⟶ uHomSeq[0].Ty := DiscreteU.disp A ≫ A
  let Γb := Γa.snoc (l := 0) (by decide) Aa
  let Idab := isSetIdab A
  let Γp := Γb.snoc (l := 0) (by decide) Idab
  let Idab_p : Γp.1 ⟶ uHomSeq[0].Ty := DiscreteU.disp Idab ≫ Idab
  have hAa : Aa ∈ I.ofType Γa 0 eA₁ := I.mem_ofType_wk (by decide) (X := A) hA
  have hIdab : Idab ∈ I.ofType Γb 0 eId := isSetIdab_mem_ofType I hA
  have hIdab_p : Idab_p ∈ I.ofType Γp 0 eId₁ := I.mem_ofType_wk (by decide) (X := Idab) hIdab
  have hIdpq := isSetIdpq_mem_ofType I hA
  have hPi4 : discreteMonomorphicPi.Pi (A := Idab_p) (isSetIdpq A) ∈
      I.ofType Γp 0 (.pi 0 0 eId₁ (.Id eId₂ (.bvar 1) (.bvar 0))) :=
    I.mem_ofType_pi.2 ⟨rfl, Idab_p, hIdab_p, isSetIdpq A, hIdpq, rfl⟩
  have hPi3 : discreteMonomorphicPi.Pi (A := Idab) (discreteMonomorphicPi.Pi (A := Idab_p) (isSetIdpq A)) ∈
      I.ofType Γb 0 (.pi 0 0 eId (.pi 0 0 eId₁ (.Id eId₂ (.bvar 1) (.bvar 0)))) :=
    I.mem_ofType_pi.2 ⟨rfl, Idab, hIdab, _, hPi4, rfl⟩
  have hPi2 : discreteMonomorphicPi.Pi (A := Aa)
        (discreteMonomorphicPi.Pi (A := Idab) (discreteMonomorphicPi.Pi (A := Idab_p) (isSetIdpq A))) ∈
      I.ofType Γa 0 (.pi 0 0 eA₁ (.pi 0 0 eId (.pi 0 0 eId₁ (.Id eId₂ (.bvar 1) (.bvar 0))))) :=
    I.mem_ofType_pi.2 ⟨rfl, Aa, hAa, _, hPi3, rfl⟩
  dsimp only [isSetTy]
  exact I.mem_ofType_pi.2 ⟨rfl, A, hA, _, hPi2, rfl⟩

private lemma arrTy_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq)
    {Γ : uHomSeq.CObj} {A B : Γ.1 ⟶ uHomSeq[0].Ty} {eA eB : SynthLean.Expr χ}
    (hA : A ∈ I.ofType Γ 0 eA) (hB : B ∈ I.ofType Γ 0 eB) :
    discreteMonomorphicPi.Pi (A := A) (DiscreteU.disp A ≫ B) ∈
      I.ofType Γ 0 (SetUvRefute.arrExpr eA eB) :=
  I.mem_ofType_pi.2 ⟨rfl, A, hA, DiscreteU.disp A ≫ B, I.mem_ofType_wk (by decide) (X := A) hB, rfl⟩

private lemma isSection₀₀Ty_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq)
    {Γ : uHomSeq.CObj} {A B : Γ.1 ⟶ uHomSeq[0].Ty} {eA eB ef eg : SynthLean.Expr χ}
    (hA : A ∈ I.ofType Γ 0 eA) (hB : B ∈ I.ofType Γ 0 eB)
    (f g : Γ.1 ⟶ DiscreteU.Tm)
    (hf : f ≫ DiscreteU.tp = discreteMonomorphicPi.Pi (A := A) (DiscreteU.disp A ≫ B))
    (hg : g ≫ DiscreteU.tp = discreteMonomorphicPi.Pi (A := B) (DiscreteU.disp B ≫ A))
    (hf_mem : f ∈ I.ofTerm Γ 0 ef) (hg_mem : g ∈ I.ofTerm Γ 0 eg) :
    isSection₀₀Ty f hf g hg ∈ I.ofType Γ 0 (SetUvRefute.isSecExpr eA eB ef eg) := by
  let wk := SynthLean.Expr.wk (χ := χ)
  let Γa := Γ.snoc (l := 0) (by decide) A
  let da := DiscreteU.disp A
  have hAa : da ≫ A ∈ I.ofType Γa 0 (eA.subst wk) := I.mem_ofType_wk (by decide) (X := A) hA
  have hBa : da ≫ B ∈ I.ofType Γa 0 (eB.subst wk) := I.mem_ofType_wk (by decide) (X := A) hB
  have hfa : da ≫ f ∈ I.ofTerm Γa 0 (ef.subst wk) := I.mem_ofTerm_wk (by decide) (X := A) hf_mem
  have hga : da ≫ g ∈ I.ofTerm Γa 0 (eg.subst wk) := I.mem_ofTerm_wk (by decide) (X := A) hg_mem
  have hva : DiscreteU.var A ∈ I.ofTerm Γa 0 (.bvar 0) := bvar_zero_mem I (by decide) A
  have hB_wk : DiscreteU.substWk da A (da ≫ A) rfl ≫ DiscreteU.disp A ≫ B ∈
      I.ofType (Γa.snoc (l := 0) (by decide) (da ≫ A)) 0 ((eB.subst wk).subst wk) := by
    have h := I.mem_ofType_wk (by decide) (X := da ≫ A) hBa
    exact (disp_disp_comp_eq_substWk_disp (U := DiscreteU) da rfl) ▸ h
  have hfa_app : discreteMonomorphicPi.unLam (da ≫ B) f hf ∈
      I.ofTerm Γa 0 (.app 0 ((eB.subst wk).subst wk) (ef.subst wk) (.bvar 0)) := by
    have h : discreteMonomorphicPi.app
        (DiscreteU.substWk da A (da ≫ A) rfl ≫ DiscreteU.disp A ≫ B)
        (da ≫ f)
        ((Category.assoc ..).trans <| (congrArg (da ≫ ·) hf).trans
          (discreteMonomorphicPi.Pi_comp da A rfl (DiscreteU.disp A ≫ B)).symm)
        (DiscreteU.var A) (DiscreteU.var_tp A) ∈
        I.ofTerm Γa 0 (.app 0 ((eB.subst wk).subst wk) (ef.subst wk) (.bvar 0)) :=
      I.mem_ofTerm_app.2 ⟨by decide, da ≫ f, hfa, DiscreteU.var A, hva, da ≫ A, DiscreteU.var_tp A,
        _, hB_wk, _, rfl⟩
    exact (app_disp_var_eq_unLam (l₁ := 0) (l₂ := 0) (by decide) (by decide) (da ≫ B) f hf) ▸ h
  have hA_wk : DiscreteU.substWk da B (da ≫ B) rfl ≫ DiscreteU.disp B ≫ A ∈
      I.ofType (Γa.snoc (l := 0) (by decide) (da ≫ B)) 0 ((eA.subst wk).subst wk) := by
    have h := I.mem_ofType_wk (by decide) (X := da ≫ B) hAa
    exact (disp_disp_comp_eq_substWk_disp (U := DiscreteU) da rfl) ▸ h
  have hgfa_app : isSection₀₀_gfa f hf g hg ∈
      I.ofTerm Γa 0 (.app 0 ((eA.subst wk).subst wk) (eg.subst wk)
        (.app 0 ((eB.subst wk).subst wk) (ef.subst wk) (.bvar 0))) :=
    I.mem_ofTerm_app.2 ⟨by decide, da ≫ g, hga, _, hfa_app, da ≫ B,
      discreteMonomorphicPi.unLam_tp .., _, hA_wk, _, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, A, hA, _,
    I.mem_ofType_Id.2 ⟨da ≫ A, hAa, _, hgfa_app, DiscreteU.var A, hva,
      isSection₀₀_gfa_tp f hf g hg, DiscreteU.var_tp A, rfl⟩, rfl⟩

lemma A₂_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq) :
    A₂ ∈ I.ofType Γ₂ 0 (.el (.bvar 1)) := by
  have hv₁ : vA₁ ∈ I.ofTerm Γ₁ 1 (.bvar 0) := bvar_zero_mem I (by decide) U₀
  have hv₂ : vA₂ ∈ I.ofTerm Γ₂ 1 (.bvar 1) := bvar_succ_mem I (by decide) (by decide) U₁ hv₁
  exact I.mem_ofType_el.2 ⟨by decide, vA₂, hv₂, vA₂_tp, A₂_eq_el⟩

lemma B₂_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq) :
    B₂ ∈ I.ofType Γ₂ 0 (.el (.bvar 0)) := by
  have hvB₂ : vB₂ ∈ I.ofTerm Γ₂ 1 (.bvar 0) := bvar_zero_mem I (by decide) U₁
  exact I.mem_ofType_el.2 ⟨by decide, vB₂, hvB₂, vB₂_tp, rfl⟩

lemma IdAB₂_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq) :
    IdAB₂ ∈ I.ofType Γ₂ 1 (.Id (.univ 0) (.bvar 1) (.bvar 0)) := by
  have hU : (uHomSeq.homSucc 0).wkU Γ₂.1 ∈ I.ofType Γ₂ 1 (.univ 0) :=
    I.mem_ofType_univ.2 ⟨by decide, rfl⟩
  have hv₁ : vA₁ ∈ I.ofTerm Γ₁ 1 (.bvar 0) := bvar_zero_mem I (by decide) U₀
  have hvA₂ : vA₂ ∈ I.ofTerm Γ₂ 1 (.bvar 1) := bvar_succ_mem I (by decide) (by decide) U₁ hv₁
  have hvB₂ : vB₂ ∈ I.ofTerm Γ₂ 1 (.bvar 0) := bvar_zero_mem I (by decide) U₁
  exact I.mem_ofType_Id.2 ⟨_, hU, vA₂, hvA₂, vB₂, hvB₂, vA₂_tp, vB₂_tp, rfl⟩

lemma IsEquiv₀₀_f_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq) :
    IsEquiv₀₀_f ∈ I.ofType Γ₂f 0 (isEquiv₀₀BodyExpr (.el (.bvar 1)) (.el (.bvar 0))) := by
  let wk := SynthLean.Expr.wk (χ := χ)
  let eA : SynthLean.Expr χ := .el (.bvar 1)
  let eB : SynthLean.Expr χ := .el (.bvar 0)
  let eA₃ := ((eA.subst wk).subst wk).subst wk
  let eB₃ := ((eB.subst wk).subst wk).subst wk
  have hA₂ := A₂_mem_ofType I
  have hB₂ := B₂_mem_ofType I
  have hFunBA := arrTy_mem_ofType I hB₂ hA₂
  have hFunBAf := I.mem_ofType_wk (by decide) (X := FunAB₂) hFunBA
  have hFunBAfg := I.mem_ofType_wk (by decide) (X := FunBA₂f) hFunBAf
  have hAf := I.mem_ofType_wk (by decide) (X := FunAB₂) hA₂
  have hAfg := I.mem_ofType_wk (by decide) (X := FunBA₂f) hAf
  have hAfgh : σ_fgh ≫ A₂ ∈ I.ofType Γ₂fgh 0 eA₃ := by
    have h := I.mem_ofType_wk (by decide) (X := FunBA₂fg) hAfg
    have heq : DiscreteU.disp FunBA₂fg ≫ DiscreteU.disp FunBA₂f ≫ DiscreteU.disp FunAB₂ ≫ A₂ = σ_fgh ≫ A₂ :=
      (congrArg (DiscreteU.disp FunBA₂fg ≫ ·) (Category.assoc (DiscreteU.disp FunBA₂f) (DiscreteU.disp FunAB₂) A₂).symm).trans
        (Category.assoc (DiscreteU.disp FunBA₂fg) (DiscreteU.disp FunBA₂f ≫ DiscreteU.disp FunAB₂) A₂).symm
    exact heq ▸ h
  have hBf := I.mem_ofType_wk (by decide) (X := FunAB₂) hB₂
  have hBfg := I.mem_ofType_wk (by decide) (X := FunBA₂f) hBf
  have hBfgh : σ_fgh ≫ B₂ ∈ I.ofType Γ₂fgh 0 eB₃ := by
    have h := I.mem_ofType_wk (by decide) (X := FunBA₂fg) hBfg
    have heq : DiscreteU.disp FunBA₂fg ≫ DiscreteU.disp FunBA₂f ≫ DiscreteU.disp FunAB₂ ≫ B₂ = σ_fgh ≫ B₂ :=
      (congrArg (DiscreteU.disp FunBA₂fg ≫ ·) (Category.assoc (DiscreteU.disp FunBA₂f) (DiscreteU.disp FunAB₂) B₂).symm).trans
        (Category.assoc (DiscreteU.disp FunBA₂fg) (DiscreteU.disp FunBA₂f ≫ DiscreteU.disp FunAB₂) B₂).symm
    exact heq ▸ h
  have hf_f := bvar_zero_mem I (by decide) FunAB₂
  have hf_fg := bvar_succ_mem I (by decide) (by decide) FunBA₂f hf_f
  have hf_fgh : f_fgh ∈ I.ofTerm Γ₂fgh 0 (.bvar 2) := bvar_succ_mem I (by decide) (by decide) FunBA₂fg hf_fg
  have hg_fg := bvar_zero_mem I (by decide) FunBA₂f
  have hg_fgh : g_fgh ∈ I.ofTerm Γ₂fgh 0 (.bvar 1) := bvar_succ_mem I (by decide) (by decide) FunBA₂fg hg_fg
  have hh_fgh : h_fgh ∈ I.ofTerm Γ₂fgh 0 (.bvar 0) := bvar_zero_mem I (by decide) FunBA₂fg
  have hSec1 : Sec1_fgh ∈ I.ofType Γ₂fgh 0 _ :=
    isSection₀₀Ty_mem_ofType I hAfgh hBfgh f_fgh g_fgh _ _ hf_fgh hg_fgh
  have hSec2 : Sec2_fgh ∈ I.ofType Γ₂fgh 0 _ :=
    isSection₀₀Ty_mem_ofType I hBfgh hAfgh h_fgh f_fgh _ _ hh_fgh hf_fgh
  have hSec2_wk := I.mem_ofType_wk (by decide) (X := Sec1_fgh) hSec2
  have hInner : IsEquivInner_fgh ∈ I.ofType Γ₂fgh 0 _ :=
    I.mem_ofType_sigma.2 ⟨rfl, Sec1_fgh, hSec1, _, hSec2_wk, rfl⟩
  have hMid : IsEquivMid_fg ∈ I.ofType Γ₂fg 0 _ :=
    I.mem_ofType_sigma.2 ⟨rfl, FunBA₂fg, hFunBAfg, _, hInner, rfl⟩
  exact I.mem_ofType_sigma.2 ⟨rfl, FunBA₂f, hFunBAf, _, hMid, rfl⟩

lemma EquivAB₂_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq) :
    EquivAB₂ ∈ I.ofType Γ₂ 0 (SetUvRefute.equivExpr (.el (.bvar 1)) (.el (.bvar 0))) := by
  have hA₂ := A₂_mem_ofType I
  have hB₂ := B₂_mem_ofType I
  have hFunAB := arrTy_mem_ofType I hA₂ hB₂
  exact I.mem_ofType_sigma.2 ⟨rfl, FunAB₂, hFunAB, _, IsEquiv₀₀_f_mem_ofType I, rfl⟩

/-- Closed semantic type of `Identity.toEquiv₀₀` in `SetModel.uHomSeq`. -/
def toEquiv₀₀T₁ : Γ₁.1 ⟶ uHomSeq[1].Ty :=
  (uHomSeq.polyPi 1 1 (by decide) (by decide)).Pi (A := U₁) ToEquivTy₂

def toEquiv₀₀T₀ : Γ₀.1 ⟶ uHomSeq[1].Ty :=
  (uHomSeq.polyPi 1 1 (by decide) (by decide)).Pi (A := U₀) toEquiv₀₀T₁

lemma ToEquivTy₂_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq) :
    ToEquivTy₂ ∈ I.ofType Γ₂ 1 (toEquiv₀₀T₂Expr χ) := by
  have hId := IdAB₂_mem_ofType I
  have hEq := EquivAB₂_mem_ofType I
  have hEq_wk := I.mem_ofType_wk (l' := 1) (by decide) (X := IdAB₂) hEq
  exact I.mem_ofType_pi.2 ⟨rfl, IdAB₂, hId, _, hEq_wk, rfl⟩

theorem toEquiv₀₀T₀_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq) :
    toEquiv₀₀T₀ ∈ I.ofType Γ₀ 1 (toEquiv₀₀T₀Expr χ) := by
  have hU₀ : U₀ ∈ I.ofType Γ₀ 1 (.univ 0) := I.mem_ofType_univ.2 ⟨by decide, rfl⟩
  have hU₁ : U₁ ∈ I.ofType Γ₁ 1 (.univ 0) := I.mem_ofType_univ.2 ⟨by decide, rfl⟩
  have hT₂ := ToEquivTy₂_mem_ofType I
  have hT₁ : toEquiv₀₀T₁ ∈ I.ofType Γ₁ 1 (toEquiv₀₀T₁Expr χ) :=
    I.mem_ofType_pi.2 ⟨rfl, U₁, hU₁, ToEquivTy₂, hT₂, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, U₀, hU₀, toEquiv₀₀T₁, hT₁, rfl⟩

/-- Un-lambda a closed `tESem : Γ₀ ⟶ uHomSeq[1].Tm` of type `toEquiv₀₀T₀` twice to `Γ₂`. -/
def toEquiv₂OfClosed (tESem : Γ₀.1 ⟶ uHomSeq[1].Tm)
    (htESem_tp : tESem ≫ uHomSeq[1].tp = toEquiv₀₀T₀) : Γ₂.1 ⟶ uHomSeq[1].Tm :=
  let t1 := (uHomSeq.polyPi 1 1 (by decide) (by decide)).unLam toEquiv₀₀T₁ tESem htESem_tp
  (uHomSeq.polyPi 1 1 (by decide) (by decide)).unLam ToEquivTy₂ t1
    ((uHomSeq.polyPi 1 1 (by decide) (by decide)).unLam_tp ..)

lemma toEquiv₂OfClosed_tp (tESem : Γ₀.1 ⟶ uHomSeq[1].Tm)
    (htESem_tp : tESem ≫ uHomSeq[1].tp = toEquiv₀₀T₀) :
    toEquiv₂OfClosed tESem htESem_tp ≫ uHomSeq[1].tp = ToEquivTy₂ :=
  (uHomSeq.polyPi 1 1 (by decide) (by decide)).unLam_tp ..

theorem toEquiv₂OfClosed_mem {χ : Type*} (I : Interpretation χ uHomSeq)
    {tEVal : SynthLean.Expr χ} {tESem : Γ₀.1 ⟶ uHomSeq[1].Tm}
    (htESem_tp : tESem ≫ uHomSeq[1].tp = toEquiv₀₀T₀)
    (htESem_mem : tESem ∈ I.ofTerm Γ₀ 1 tEVal) :
    toEquiv₂OfClosed tESem htESem_tp ∈ I.ofTerm Γ₂ 1 (toEquiv₀₀App2Expr tEVal) := by
  have hU₁ : U₁ ∈ I.ofType Γ₁ 1 (.univ 0) := I.mem_ofType_univ.2 ⟨by decide, rfl⟩
  have hT₂ := ToEquivTy₂_mem_ofType I
  have hT₁ : toEquiv₀₀T₁ ∈ I.ofType Γ₁ 1 (toEquiv₀₀T₁Expr χ) :=
    I.mem_ofType_pi.2 ⟨rfl, U₁, hU₁, ToEquivTy₂, hT₂, rfl⟩
  have hm1 := unLam_mem_ofTerm_app I (l₁ := 1) (l₂ := 1) (by decide) (by decide) htESem_tp htESem_mem hT₁
  exact unLam_mem_ofTerm_app I (l₁ := 1) (l₂ := 1) (by decide) (by decide)
    ((uHomSeq.polyPi 1 1 (by decide) (by decide)).unLam_tp ..) hm1 hT₂

private lemma S1_uv_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq)
    {tE2Expr : SynthLean.Expr χ}
    {toEquiv₂ : Γ₂.1 ⟶ uHomSeq[1].Tm}
    (htE : toEquiv₂ ≫ uHomSeq[1].tp = ToEquivTy₂)
    (htE_mem : toEquiv₂ ∈ I.ofTerm Γ₂ 1 tE2Expr) :
    let wk := SynthLean.Expr.wk (χ := χ)
    let eId2 := ((SynthLean.Expr.Id (.univ 0) (.bvar 1) (.bvar 0) : SynthLean.Expr χ).subst wk).subst wk
    let eEq2 := ((SetUvRefute.equivExpr (.el (.bvar 1)) (.el (.bvar 0)) : SynthLean.Expr χ).subst wk).subst wk
    let tE2_2 := (tE2Expr.subst wk).subst wk
    S1_uv toEquiv₂ htE ∈
      I.ofType Γ₂gh 1 (.pi 1 1 eId2 (.Id (eId2.subst wk)
        (.app 0 ((eId2.subst wk).subst wk) (.bvar 2)
          (.app 1 ((eEq2.subst wk).subst wk) (tE2_2.subst wk) (.bvar 0))) (.bvar 0))) := by
  intro wk eId2 eEq2 tE2_2
  have hId := IdAB₂_mem_ofType I
  have hEq := EquivAB₂_mem_ofType I
  have hId_g := I.mem_ofType_wk (l' := 1) (by decide) (X := UaTy₂) hId
  have hId_gh : IdAB₂gh ∈ I.ofType Γ₂gh 1 eId2 := by
    have h := I.mem_ofType_wk (l' := 1) (by decide) (X := UaTy₂g) hId_g
    have heq : uHomSeq[1].disp UaTy₂g ≫ uHomSeq[1].disp UaTy₂ ≫ IdAB₂ = IdAB₂gh :=
      (Category.assoc (uHomSeq[1].disp UaTy₂g) (uHomSeq[1].disp UaTy₂) IdAB₂).symm
    exact heq ▸ h
  have hEq_g := I.mem_ofType_wk (l' := 1) (by decide) (X := UaTy₂) hEq
  have hEq_gh : EquivAB₂gh ∈ I.ofType Γ₂gh 0 eEq2 := by
    have h := I.mem_ofType_wk (l' := 1) (by decide) (X := UaTy₂g) hEq_g
    have heq : uHomSeq[1].disp UaTy₂g ≫ uHomSeq[1].disp UaTy₂ ≫ EquivAB₂ = EquivAB₂gh :=
      (Category.assoc (uHomSeq[1].disp UaTy₂g) (uHomSeq[1].disp UaTy₂) EquivAB₂).symm
    exact heq ▸ h
  have htE_g := I.mem_ofTerm_wk (l' := 1) (by decide) (X := UaTy₂) htE_mem
  have htE_gh : σ_gh ≫ toEquiv₂ ∈ I.ofTerm Γ₂gh 1 tE2_2 := by
    have h := I.mem_ofTerm_wk (l' := 1) (by decide) (X := UaTy₂g) htE_g
    have heq : uHomSeq[1].disp UaTy₂g ≫ uHomSeq[1].disp UaTy₂ ≫ toEquiv₂ = σ_gh ≫ toEquiv₂ :=
      (Category.assoc (uHomSeq[1].disp UaTy₂g) (uHomSeq[1].disp UaTy₂) toEquiv₂).symm
    exact heq ▸ h
  have hg_g := bvar_zero_mem I (by decide) UaTy₂
  have hg_gh := bvar_succ_mem I (by decide) (by decide) UaTy₂g hg_g
  have hId_ghP := I.mem_ofType_wk (l' := 1) (by decide) (X := IdAB₂gh) hId_gh
  have hEq_ghP := I.mem_ofType_wk (l' := 1) (by decide) (X := IdAB₂gh) hEq_gh
  have htE_ghP : (uHomSeq[1].disp IdAB₂gh ≫ σ_gh) ≫ toEquiv₂ ∈ I.ofTerm Γ₂ghP 1 (tE2_2.subst wk) :=
    (Category.assoc (uHomSeq[1].disp IdAB₂gh) σ_gh toEquiv₂).symm ▸
      I.mem_ofTerm_wk (l' := 1) (by decide) (X := IdAB₂gh) htE_gh
  have hp_ghP := bvar_zero_mem I (by decide) IdAB₂gh
  have hg_ghP := bvar_succ_mem I (by decide) (by decide) IdAB₂gh hg_gh
  have hEq_ghP_wk : uHomSeq[1].substWk (uHomSeq[1].disp IdAB₂gh ≫ σ_gh) IdAB₂
      (uHomSeq[1].disp IdAB₂gh ≫ IdAB₂gh) (Category.assoc ..) ≫ uHomSeq[1].disp IdAB₂ ≫ EquivAB₂ ∈
      I.ofType (Γ₂ghP.snoc (l := 1) (by decide) (uHomSeq[1].disp IdAB₂gh ≫ IdAB₂gh)) 0 ((eEq2.subst wk).subst wk) := by
    have h := I.mem_ofType_wk (l' := 1) (by decide) (X := uHomSeq[1].disp IdAB₂gh ≫ IdAB₂gh) hEq_ghP
    exact (disp_disp_assoc_substWk (U := uHomSeq[1]) (V := uHomSeq[0])
      (uHomSeq[1].disp IdAB₂gh) σ_gh IdAB₂ EquivAB₂) ▸ h
  have htE_p_mem : tE_p_ghP toEquiv₂ htE ∈
      I.ofTerm Γ₂ghP 0 (.app 1 ((eEq2.subst wk).subst wk) (tE2_2.subst wk) (.bvar 0)) :=
    I.mem_ofTerm_app.2 ⟨by decide, _, htE_ghP, _, hp_ghP, _, uHomSeq[1].var_tp IdAB₂gh, _, hEq_ghP_wk, _, rfl⟩
  have hId_ghP_wk : DiscreteU.substWk (uHomSeq[1].disp IdAB₂gh ≫ σ_gh) EquivAB₂
      (uHomSeq[1].disp IdAB₂gh ≫ EquivAB₂gh) (Category.assoc ..) ≫ DiscreteU.disp EquivAB₂ ≫ IdAB₂ ∈
      I.ofType (Γ₂ghP.snoc (l := 0) (by decide) (uHomSeq[1].disp IdAB₂gh ≫ EquivAB₂gh)) 1 ((eId2.subst wk).subst wk) := by
    have h := I.mem_ofType_wk (l' := 0) (by decide) (X := uHomSeq[1].disp IdAB₂gh ≫ EquivAB₂gh) hId_ghP
    exact (disp_disp_assoc_substWk (U := DiscreteU) (V := uHomSeq[1])
      (uHomSeq[1].disp IdAB₂gh) σ_gh EquivAB₂ IdAB₂) ▸ h
  have hg_tE_p_mem : g_tE_p_ghP toEquiv₂ htE ∈
      I.ofTerm Γ₂ghP 1 (.app 0 ((eId2.subst wk).subst wk) (.bvar 2)
        (.app 1 ((eEq2.subst wk).subst wk) (tE2_2.subst wk) (.bvar 0))) :=
    I.mem_ofTerm_app.2 ⟨by decide, _, hg_ghP, _, htE_p_mem, _, tE_p_ghP_tp toEquiv₂ htE, _, hId_ghP_wk, _, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, IdAB₂gh, hId_gh, _,
    I.mem_ofType_Id.2 ⟨_, hId_ghP, _, hg_tE_p_mem, _, hp_ghP, g_tE_p_ghP_tp toEquiv₂ htE, uHomSeq[1].var_tp IdAB₂gh, rfl⟩, rfl⟩

private lemma S2_uv_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq)
    {tE2Expr : SynthLean.Expr χ}
    {toEquiv₂ : Γ₂.1 ⟶ uHomSeq[1].Tm}
    (htE : toEquiv₂ ≫ uHomSeq[1].tp = ToEquivTy₂)
    (htE_mem : toEquiv₂ ∈ I.ofTerm Γ₂ 1 tE2Expr) :
    let wk := SynthLean.Expr.wk (χ := χ)
    let eId2 := ((SynthLean.Expr.Id (.univ 0) (.bvar 1) (.bvar 0) : SynthLean.Expr χ).subst wk).subst wk
    let eEq2 := ((SetUvRefute.equivExpr (.el (.bvar 1)) (.el (.bvar 0)) : SynthLean.Expr χ).subst wk).subst wk
    let tE2_2 := (tE2Expr.subst wk).subst wk
    S2_uv toEquiv₂ htE ∈
      I.ofType Γ₂gh 0 (.pi 0 0 eEq2 (.Id (eEq2.subst wk)
        (.app 1 ((eEq2.subst wk).subst wk) (tE2_2.subst wk)
          (.app 0 ((eId2.subst wk).subst wk) (.bvar 1) (.bvar 0))) (.bvar 0))) := by
  intro wk eId2 eEq2 tE2_2
  have hId := IdAB₂_mem_ofType I
  have hEq := EquivAB₂_mem_ofType I
  have hId_g := I.mem_ofType_wk (l' := 1) (by decide) (X := UaTy₂) hId
  have hId_gh : IdAB₂gh ∈ I.ofType Γ₂gh 1 eId2 := by
    have h := I.mem_ofType_wk (l' := 1) (by decide) (X := UaTy₂g) hId_g
    have heq : uHomSeq[1].disp UaTy₂g ≫ uHomSeq[1].disp UaTy₂ ≫ IdAB₂ = IdAB₂gh :=
      (Category.assoc (uHomSeq[1].disp UaTy₂g) (uHomSeq[1].disp UaTy₂) IdAB₂).symm
    exact heq ▸ h
  have hEq_g := I.mem_ofType_wk (l' := 1) (by decide) (X := UaTy₂) hEq
  have hEq_gh : EquivAB₂gh ∈ I.ofType Γ₂gh 0 eEq2 := by
    have h := I.mem_ofType_wk (l' := 1) (by decide) (X := UaTy₂g) hEq_g
    have heq : uHomSeq[1].disp UaTy₂g ≫ uHomSeq[1].disp UaTy₂ ≫ EquivAB₂ = EquivAB₂gh :=
      (Category.assoc (uHomSeq[1].disp UaTy₂g) (uHomSeq[1].disp UaTy₂) EquivAB₂).symm
    exact heq ▸ h
  have htE_g := I.mem_ofTerm_wk (l' := 1) (by decide) (X := UaTy₂) htE_mem
  have htE_gh : σ_gh ≫ toEquiv₂ ∈ I.ofTerm Γ₂gh 1 tE2_2 := by
    have h := I.mem_ofTerm_wk (l' := 1) (by decide) (X := UaTy₂g) htE_g
    have heq : uHomSeq[1].disp UaTy₂g ≫ uHomSeq[1].disp UaTy₂ ≫ toEquiv₂ = σ_gh ≫ toEquiv₂ :=
      (Category.assoc (uHomSeq[1].disp UaTy₂g) (uHomSeq[1].disp UaTy₂) toEquiv₂).symm
    exact heq ▸ h
  have hh_gh := bvar_zero_mem I (by decide) UaTy₂g
  have hId_ghE := I.mem_ofType_wk (l' := 0) (by decide) (X := EquivAB₂gh) hId_gh
  have hEq_ghE := I.mem_ofType_wk (l' := 0) (by decide) (X := EquivAB₂gh) hEq_gh
  have htE_ghE : (DiscreteU.disp EquivAB₂gh ≫ σ_gh) ≫ toEquiv₂ ∈ I.ofTerm Γ₂ghE 1 (tE2_2.subst wk) :=
    (Category.assoc (DiscreteU.disp EquivAB₂gh) σ_gh toEquiv₂).symm ▸
      I.mem_ofTerm_wk (l' := 0) (by decide) (X := EquivAB₂gh) htE_gh
  have he_ghE := bvar_zero_mem I (by decide) EquivAB₂gh
  have hh_ghE := bvar_succ_mem I (by decide) (by decide) EquivAB₂gh hh_gh
  have hId_ghE_wk : DiscreteU.substWk (DiscreteU.disp EquivAB₂gh ≫ σ_gh) EquivAB₂
      (DiscreteU.disp EquivAB₂gh ≫ EquivAB₂gh) (Category.assoc ..) ≫ DiscreteU.disp EquivAB₂ ≫ IdAB₂ ∈
      I.ofType (Γ₂ghE.snoc (l := 0) (by decide) (DiscreteU.disp EquivAB₂gh ≫ EquivAB₂gh)) 1 ((eId2.subst wk).subst wk) := by
    have h := I.mem_ofType_wk (l' := 0) (by decide) (X := DiscreteU.disp EquivAB₂gh ≫ EquivAB₂gh) hId_ghE
    exact (disp_disp_assoc_substWk (U := DiscreteU) (V := uHomSeq[1])
      (DiscreteU.disp EquivAB₂gh) σ_gh EquivAB₂ IdAB₂) ▸ h
  have hh_e_mem : h_e_ghE ∈
      I.ofTerm Γ₂ghE 1 (.app 0 ((eId2.subst wk).subst wk) (.bvar 1) (.bvar 0)) :=
    I.mem_ofTerm_app.2 ⟨by decide, _, hh_ghE, _, he_ghE, _, DiscreteU.var_tp EquivAB₂gh, _, hId_ghE_wk, _, rfl⟩
  have hEq_ghE_wk : uHomSeq[1].substWk (DiscreteU.disp EquivAB₂gh ≫ σ_gh) IdAB₂
      (DiscreteU.disp EquivAB₂gh ≫ IdAB₂gh) (Category.assoc ..) ≫ uHomSeq[1].disp IdAB₂ ≫ EquivAB₂ ∈
      I.ofType (Γ₂ghE.snoc (l := 1) (by decide) (DiscreteU.disp EquivAB₂gh ≫ IdAB₂gh)) 0 ((eEq2.subst wk).subst wk) := by
    have h := I.mem_ofType_wk (l' := 1) (by decide) (X := DiscreteU.disp EquivAB₂gh ≫ IdAB₂gh) hEq_ghE
    exact (disp_disp_assoc_substWk (U := uHomSeq[1]) (V := uHomSeq[0])
      (DiscreteU.disp EquivAB₂gh) σ_gh IdAB₂ EquivAB₂) ▸ h
  have htE_h_e_mem : tE_h_e_ghE toEquiv₂ htE ∈
      I.ofTerm Γ₂ghE 0 (.app 1 ((eEq2.subst wk).subst wk) (tE2_2.subst wk)
        (.app 0 ((eId2.subst wk).subst wk) (.bvar 1) (.bvar 0))) :=
    I.mem_ofTerm_app.2 ⟨by decide, _, htE_ghE, _, hh_e_mem, _, h_e_ghE_tp, _, hEq_ghE_wk, _, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, EquivAB₂gh, hEq_gh, _,
    I.mem_ofType_Id.2 ⟨_, hEq_ghE, _, htE_h_e_mem, _, he_ghE, tE_h_e_ghE_tp toEquiv₂ htE, DiscreteU.var_tp EquivAB₂gh, rfl⟩, rfl⟩

/-- `setUv₀₀T₀` matches `I.ofType Γ₀ 1 (setUv₀₀Expr tE2)`. -/
theorem setUv₀₀T₀_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq)
    {tE2Expr : SynthLean.Expr χ}
    {toEquiv₂ : Γ₂.1 ⟶ uHomSeq[1].Tm}
    (htE : toEquiv₂ ≫ uHomSeq[1].tp = ToEquivTy₂)
    (htE_mem : toEquiv₂ ∈ I.ofTerm Γ₂ 1 tE2Expr) :
    setUv₀₀T₀ toEquiv₂ htE ∈ I.ofType Γ₀ 1 (setUv₀₀Expr tE2Expr) := by
  let wk := SynthLean.Expr.wk (χ := χ)
  let eId : SynthLean.Expr χ := .Id (.univ 0) (.bvar 1) (.bvar 0)
  let eEq : SynthLean.Expr χ := SetUvRefute.equivExpr (.el (.bvar 1)) (.el (.bvar 0))
  let eUa : SynthLean.Expr χ := .pi 0 1 eEq (eId.subst wk)
  have hId := IdAB₂_mem_ofType I
  have hEq := EquivAB₂_mem_ofType I
  have hId_wk := I.mem_ofType_wk (l' := 0) (by decide) (X := EquivAB₂) hId
  have hUa : UaTy₂ ∈ I.ofType Γ₂ 1 eUa :=
    I.mem_ofType_pi.2 ⟨rfl, EquivAB₂, hEq, _, hId_wk, rfl⟩
  have hUa_g : UaTy₂g ∈ I.ofType Γ₂g 1 (eUa.subst wk) :=
    I.mem_ofType_wk (l' := 1) (by decide) (X := UaTy₂) hUa
  have hS1 := S1_uv_mem_ofType I htE htE_mem
  have hS2 := S2_uv_mem_ofType I htE htE_mem
  have hS2_wk := I.mem_ofType_wk (l' := 1) (by decide) (X := S1_uv toEquiv₂ htE) hS2
  have hInner : IsEquivInner_gh toEquiv₂ htE ∈ I.ofType Γ₂gh 1 _ :=
    I.mem_ofType_sigma.2 ⟨rfl, S1_uv toEquiv₂ htE, hS1, _, hS2_wk, rfl⟩
  have hMid : IsEquivMid_g toEquiv₂ htE ∈ I.ofType Γ₂g 1 _ :=
    I.mem_ofType_sigma.2 ⟨rfl, UaTy₂g, hUa_g, _, hInner, rfl⟩
  have hIsEq : IsEquiv₁₀_₂ toEquiv₂ htE ∈ I.ofType Γ₂ 1 _ :=
    I.mem_ofType_sigma.2 ⟨rfl, UaTy₂, hUa, _, hMid, rfl⟩
  have hSetA : isSetA₂ ∈ I.ofType Γ₂ 0 (SetUvRefute.isSetExpr (.el (.bvar 1))) :=
    isSetTy_mem_ofType I (A₂_mem_ofType I)
  have hSetB : isSetB₃ ∈ I.ofType Γ₃ 0 ((SetUvRefute.isSetExpr (.el (.bvar 0))).subst wk) :=
    I.mem_ofType_wk (l' := 0) (by decide) (X := isSetA₂) (isSetTy_mem_ofType I (B₂_mem_ofType I))
  have hIsEq₃ := I.mem_ofType_wk (l' := 0) (by decide) (X := isSetA₂) hIsEq
  have hIsEq₄ := I.mem_ofType_wk (l' := 0) (by decide) (X := isSetB₃) hIsEq₃
  have hU₀ : U₀ ∈ I.ofType Γ₀ 1 (.univ 0) := I.mem_ofType_univ.2 ⟨by decide, rfl⟩
  have hU₁ : U₁ ∈ I.ofType Γ₁ 1 (.univ 0) := I.mem_ofType_univ.2 ⟨by decide, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, U₀, hU₀, _,
    I.mem_ofType_pi.2 ⟨rfl, U₁, hU₁, _,
      I.mem_ofType_pi.2 ⟨rfl, isSetA₂, hSetA, _,
        I.mem_ofType_pi.2 ⟨rfl, isSetB₃, hSetB, _, hIsEq₄, rfl⟩, rfl⟩, rfl⟩, rfl⟩

/-! ### Deriving `SetUvReflHyp` from a closed syntactic equality -/

/-- Semantic interpretation of `fun (A : Type) (a : A) => a` in `Γ₁`. -/
private def idFn₁ : Γ₁.1 ⟶ DiscreteU.Tm :=
  discreteMonomorphicPi.lam (A := A₁) (DiscreteU.disp A₁ ≫ A₁)
    (DiscreteU.var A₁) (DiscreteU.var_tp A₁)

private lemma idFn₁_tp :
    idFn₁ ≫ DiscreteU.tp = discreteMonomorphicPi.Pi (A := A₁) (DiscreteU.disp A₁ ≫ A₁) :=
  discreteMonomorphicPi.lam_tp ..

private lemma idClosed_mem {χ : Type*} (I : Interpretation χ uHomSeq) :
    (uHomSeq.polyPi 1 0 (by decide) (by decide)).lam (A := U₀) (idFn₁ ≫ DiscreteU.tp) idFn₁ rfl ∈
      I.ofTerm Γ₀ 1 (idClosedExpr χ) := by
  have hU₀ : U₀ ∈ I.ofType Γ₀ 1 (.univ 0) := I.mem_ofType_univ.2 ⟨by decide, rfl⟩
  have hv₁ : vA₁ ∈ I.ofTerm Γ₁ 1 (.bvar 0) := bvar_zero_mem I (by decide) U₀
  have hA₁ : A₁ ∈ I.ofType Γ₁ 0 (.el (.bvar 0)) := I.mem_ofType_el.2 ⟨by decide, vA₁, hv₁, vA₁_tp, rfl⟩
  have hvA : DiscreteU.var A₁ ∈ I.ofTerm (Γ₁.snoc (by decide) A₁) 0 (.bvar 0) := bvar_zero_mem I (by decide) A₁
  have hid₁ : idFn₁ ∈ I.ofTerm Γ₁ 0 (.lam 0 0 (.el (.bvar 0)) (.bvar 0)) :=
    I.mem_ofTerm_lam.2 ⟨rfl, A₁, hA₁, DiscreteU.var A₁, hvA, by
      dsimp only [idFn₁]
      congr 1; exact (DiscreteU.var_tp A₁).symm⟩
  exact I.mem_ofTerm_lam.2 ⟨rfl, U₀, hU₀, idFn₁, hid₁, rfl⟩

private abbrev FunAA₁ : Γ₁.1 ⟶ uHomSeq[0].Ty :=
  discreteMonomorphicPi.Pi (A := A₁) (DiscreteU.disp A₁ ≫ A₁)

private lemma diag₁_FunAB₂ : diag₁ ≫ FunAB₂ = FunAA₁ := by
  refine (discreteMonomorphicPi.Pi_comp diag₁ A₂ diag₁_A₂ (DiscreteU.disp A₂ ≫ B₂)).symm.trans ?_
  refine congrArg (discreteMonomorphicPi.Pi (A := A₁)) ?_
  exact (Category.assoc ..).symm.trans <|
    (congrArg (· ≫ B₂) (substWk_disp DiscreteU diag₁ A₂ A₁ diag₁_A₂)).trans <|
      (Category.assoc ..).trans (congrArg (DiscreteU.disp A₁ ≫ ·) diag₁_B₂)

private lemma diag₁_EquivAB₂ :
    diag₁ ≫ EquivAB₂ =
      discreteMonomorphicSig.Sig (A := FunAA₁)
        (DiscreteU.substWk diag₁ FunAB₂ FunAA₁ diag₁_FunAB₂ ≫ IsEquiv₀₀_f) :=
  (discreteMonomorphicSig.Sig_comp diag₁ FunAB₂ diag₁_FunAB₂ IsEquiv₀₀_f).symm

private lemma diagRefl_app_eq
    (toEquiv₂ : Γ₂.1 ⟶ uHomSeq[1].Tm) (htE : toEquiv₂ ≫ uHomSeq[1].tp = ToEquivTy₂) :
    let tE_un := (uHomSeq.polyPi 1 0 (by decide) (by decide)).unLam
      (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂) toEquiv₂ htE
    (uHomSeq.polyPi 1 0 (by decide) (by decide)).app
      (uHomSeq[1].disp (diag₁ ≫ IdAB₂) ≫ diag₁ ≫ EquivAB₂)
      (diag₁ ≫ toEquiv₂)
      ((Category.assoc ..).trans <| (congrArg (diag₁ ≫ ·) htE).trans <|
        ((uHomSeq.polyPi 1 0 (by decide) (by decide)).Pi_comp diag₁ IdAB₂ rfl
          (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂)).symm.trans <|
          congrArg ((uHomSeq.polyPi 1 0 (by decide) (by decide)).Pi (A := diag₁ ≫ IdAB₂))
            (disp_disp_comp_eq_substWk_disp (U := uHomSeq[1]) diag₁ rfl).symm)
      reflA₁ reflA₁_tp = diagRefl₁ ≫ tE_un := by
  intro tE_un
  have hB : uHomSeq[1].disp (diag₁ ≫ IdAB₂) ≫ diag₁ ≫ EquivAB₂ =
      uHomSeq[1].substWk diag₁ IdAB₂ (diag₁ ≫ IdAB₂) rfl ≫ uHomSeq[1].disp IdAB₂ ≫ EquivAB₂ :=
    disp_disp_comp_eq_substWk_disp (U := uHomSeq[1]) diag₁ rfl
  have haux : ∀ (B : uHomSeq[1].ext (diag₁ ≫ IdAB₂) ⟶ DiscreteU.Ty)
      (hBeq : B = uHomSeq[1].substWk diag₁ IdAB₂ (diag₁ ≫ IdAB₂) rfl ≫ uHomSeq[1].disp IdAB₂ ≫ EquivAB₂)
      (htp : (diag₁ ≫ toEquiv₂) ≫ uHomSeq[1].tp = (uHomSeq.polyPi 1 0 (by decide) (by decide)).Pi B),
      (uHomSeq.polyPi 1 0 (by decide) (by decide)).app B (diag₁ ≫ toEquiv₂) htp reflA₁ reflA₁_tp =
        uHomSeq[1].sec (diag₁ ≫ IdAB₂) reflA₁ reflA₁_tp ≫
          uHomSeq[1].substWk diag₁ IdAB₂ (diag₁ ≫ IdAB₂) rfl ≫ tE_un := by
    rintro _ rfl htp
    exact congrArg (uHomSeq[1].sec (diag₁ ≫ IdAB₂) reflA₁ reflA₁_tp ≫ ·)
      ((uHomSeq.polyPi 1 0 (by decide) (by decide)).unLam_comp diag₁ rfl toEquiv₂ htE)
  have hsec_sw : uHomSeq[1].sec (diag₁ ≫ IdAB₂) reflA₁ reflA₁_tp ≫
      uHomSeq[1].substWk diag₁ IdAB₂ (diag₁ ≫ IdAB₂) rfl = diagRefl₁ := by
    apply (uHomSeq[1].disp_pullback IdAB₂).hom_ext
    · exact (Category.assoc ..).trans <|
        (congrArg (uHomSeq[1].sec (diag₁ ≫ IdAB₂) reflA₁ reflA₁_tp ≫ ·)
          (substWk_var uHomSeq[1] diag₁ IdAB₂ (diag₁ ≫ IdAB₂) rfl)).trans <|
          (uHomSeq[1].sec_var ..).trans diagRefl₁_var.symm
    · exact (Category.assoc ..).trans <|
        (congrArg (uHomSeq[1].sec (diag₁ ≫ IdAB₂) reflA₁ reflA₁_tp ≫ ·)
          (substWk_disp uHomSeq[1] diag₁ IdAB₂ (diag₁ ≫ IdAB₂) rfl)).trans <|
          (Category.assoc ..).symm.trans <|
            (congrArg (· ≫ diag₁) (uHomSeq[1].sec_disp ..)).trans <|
              (Category.id_comp diag₁).trans diagRefl₁_disp.symm
  exact (haux _ hB _).trans <|
    (Category.assoc (uHomSeq[1].sec (diag₁ ≫ IdAB₂) reflA₁ reflA₁_tp)
      (uHomSeq[1].substWk diag₁ IdAB₂ (diag₁ ≫ IdAB₂) rfl) tE_un).symm.trans
      (congrArg (· ≫ tE_un) hsec_sw)

/-- `diagRefl₁ ≫ tE_un` in `Γ₁`, corresponding to `tEVal A A (refl A)`. -/
private lemma toEquivReflFst_mem {χ : Type*} (I : Interpretation χ uHomSeq)
    {tEVal : SynthLean.Expr χ} {tESem : Γ₀.1 ⟶ uHomSeq[1].Tm}
    (htESem_tp : tESem ≫ uHomSeq[1].tp = toEquiv₀₀T₀)
    (htESem_mem : tESem ∈ I.ofTerm Γ₀ 1 tEVal) :
    let toEquiv₂ := toEquiv₂OfClosed tESem htESem_tp
    let htE := toEquiv₂OfClosed_tp tESem htESem_tp
    let tE_un := (uHomSeq.polyPi 1 0 (by decide) (by decide)).unLam
      (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂) toEquiv₂ htE
    let htE_un : tE_un ≫ DiscreteU.tp = uHomSeq[1].disp IdAB₂ ≫ EquivAB₂ :=
      (uHomSeq.polyPi 1 0 (by decide) (by decide)).unLam_tp ..
    have htE_refl_tp : (diagRefl₁ ≫ tE_un) ≫ DiscreteU.tp =
        discreteMonomorphicSig.Sig (A := FunAA₁)
          (DiscreteU.substWk diag₁ FunAB₂ FunAA₁ diag₁_FunAB₂ ≫ IsEquiv₀₀_f) :=
      (Category.assoc ..).trans <| (congrArg (diagRefl₁ ≫ ·) htE_un).trans <|
        (Category.assoc ..).symm.trans <| (congrArg (· ≫ EquivAB₂) diagRefl₁_disp).trans diag₁_EquivAB₂
    let fst₁ := discreteMonomorphicSig.fst _ (diagRefl₁ ≫ tE_un) htE_refl_tp
    (uHomSeq.polyPi 1 0 (by decide) (by decide)).lam (A := U₀) (fst₁ ≫ DiscreteU.tp) fst₁ rfl ∈
      I.ofTerm Γ₀ 1 (toEquivReflFstClosedExpr tEVal) := by
  intro toEquiv₂ htE tE_un htE_un htE_refl_tp fst₁
  have hU₀ : U₀ ∈ I.ofType Γ₀ 1 (.univ 0) := I.mem_ofType_univ.2 ⟨by decide, rfl⟩
  have hU₁ : U₁ ∈ I.ofType Γ₁ 1 (.univ 0) := I.mem_ofType_univ.2 ⟨by decide, rfl⟩
  have hT₂ := ToEquivTy₂_mem_ofType I
  have hT₁ : toEquiv₀₀T₁ ∈ I.ofType Γ₁ 1 (toEquiv₀₀T₁Expr χ) :=
    I.mem_ofType_pi.2 ⟨rfl, U₁, hU₁, ToEquivTy₂, hT₂, rfl⟩
  have ht1_mem := unLam_mem_ofTerm_app I (l₁ := 1) (l₂ := 1) (by decide) (by decide) htESem_tp htESem_mem hT₁
  have hvA₁ : vA₁ ∈ I.ofTerm Γ₁ 1 (.bvar 0) := bvar_zero_mem I (by decide) U₀
  have hA₁ : A₁ ∈ I.ofType Γ₁ 0 (.el (.bvar 0)) := I.mem_ofType_el.2 ⟨by decide, vA₁, hvA₁, vA₁_tp, rfl⟩
  have hdiag_tE_mem : diag₁ ≫ toEquiv₂ ∈ I.ofTerm Γ₁ 1
      (.app 1 (toEquiv₀₀T₂Expr χ)
        (.app 1 ((toEquiv₀₀T₁Expr χ).subst (SynthLean.Expr.up SynthLean.Expr.wk))
          (tEVal.subst SynthLean.Expr.wk) (.bvar 0))
        (.bvar 0)) :=
    I.mem_ofTerm_app.2 ⟨by decide, _, ht1_mem, vA₁, hvA₁, U₁, vA₁_tp, ToEquivTy₂, hT₂,
      (uHomSeq.polyPi 1 1 (by decide) (by decide)).unLam_tp .., rfl⟩
  have hrefl_mem : reflA₁ ∈ I.ofTerm Γ₁ 1 (.refl (.bvar 0)) :=
    I.mem_ofTerm_refl.2 ⟨vA₁, hvA₁, rfl⟩
  let diagSb := SynthLean.Expr.snoc SynthLean.Expr.bvar (.bvar 0 : SynthLean.Expr χ)
  let eEqAA := (SetUvRefute.equivExpr (.el (.bvar 1)) (.el (.bvar 0))).subst diagSb
  let eIsEqAA := (isEquiv₀₀BodyExpr (.el (.bvar 1)) (.el (.bvar 0))).subst (SynthLean.Expr.up diagSb)
  -- CSb for `diag₁ : Γ₁ ⟶ Γ₂` with `toSb = snoc bvar (bvar 0)`
  let hdiag_sb0 := Interpretation.CSb.snoc' (Interpretation.CSb.id (I := I) Γ₁ false)
    (by decide) U₁ (.bvar 0) (fun _ => ⟨0, rfl⟩)
    (vA₁_tp.trans (Category.id_comp U₁).symm) hvA₁
  have hdiag_eq : uHomSeq[1].substCons (𝟙 Γ₁.1) U₁ vA₁ (vA₁_tp.trans (Category.id_comp U₁).symm) = diag₁ := by
    apply (uHomSeq[1].disp_pullback U₁).hom_ext
    · rw [substCons_var]; exact (uHomSeq[1].sec_var ..).symm
    · rw [substCons_disp]; exact (uHomSeq[1].sec_disp ..).symm
  have hdiag_sb : ∃ hsb : I.CSb Γ₁ Γ₂ diag₁ false, hsb.toSb = diagSb := by
    cases hdiag_eq
    refine ⟨hdiag_sb0, ?_⟩
    funext n; cases n <;> rfl
  obtain ⟨hsb_diag, hto_diag⟩ := hdiag_sb
  have hEqAA_mem : diag₁ ≫ EquivAB₂ ∈ I.ofType Γ₁ 0 eEqAA :=
    (I.mem_ofType_ofTerm_subst (l := 0) (by decide) hsb_diag hto_diag).1 (EquivAB₂_mem_ofType I)
  have hEqAA_wk : uHomSeq[1].disp (diag₁ ≫ IdAB₂) ≫ diag₁ ≫ EquivAB₂ ∈
      I.ofType (Γ₁.snoc (l := 1) (by decide) (diag₁ ≫ IdAB₂)) 0 (eEqAA.subst SynthLean.Expr.wk) :=
    I.mem_ofType_wk (l' := 1) (by decide) (X := diag₁ ≫ IdAB₂) hEqAA_mem
  have htE_refl_mem : diagRefl₁ ≫ tE_un ∈ I.ofTerm Γ₁ 0
      (.app 1 (eEqAA.subst SynthLean.Expr.wk)
        (.app 1 (toEquiv₀₀T₂Expr χ)
          (.app 1 ((toEquiv₀₀T₁Expr χ).subst (SynthLean.Expr.up SynthLean.Expr.wk))
            (tEVal.subst SynthLean.Expr.wk) (.bvar 0))
          (.bvar 0))
        (.refl (.bvar 0))) := by
    have hftp : (diag₁ ≫ toEquiv₂) ≫ uHomSeq[max 1 0].tp =
        (uHomSeq.polyPi 1 0 (by decide) (by decide)).Pi (uHomSeq[1].disp (diag₁ ≫ IdAB₂) ≫ diag₁ ≫ EquivAB₂) :=
      (Category.assoc ..).trans <| (congrArg (diag₁ ≫ ·) htE).trans <|
        ((uHomSeq.polyPi 1 0 (by decide) (by decide)).Pi_comp diag₁ IdAB₂ rfl
          (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂)).symm.trans <|
          congrArg ((uHomSeq.polyPi 1 0 (by decide) (by decide)).Pi (A := diag₁ ≫ IdAB₂))
            (disp_disp_comp_eq_substWk_disp (U := uHomSeq[1]) diag₁ rfl).symm
    have h := I.mem_ofTerm_app.2 ⟨by decide, diag₁ ≫ toEquiv₂, hdiag_tE_mem, reflA₁, hrefl_mem,
      diag₁ ≫ IdAB₂, reflA₁_tp, uHomSeq[1].disp (diag₁ ≫ IdAB₂) ≫ diag₁ ≫ EquivAB₂, hEqAA_wk, hftp, rfl⟩
    exact (diagRefl_app_eq toEquiv₂ htE) ▸ h
  -- fst membership in Γ₁
  have hFunAA_mem : FunAA₁ ∈ I.ofType Γ₁ 0 (SetUvRefute.arrExpr (.el (.bvar 0)) (.el (.bvar 0))) :=
    arrTy_mem_ofType I hA₁ hA₁
  have hIsEqAA_mem : DiscreteU.substWk diag₁ FunAB₂ FunAA₁ diag₁_FunAB₂ ≫ IsEquiv₀₀_f ∈
      I.ofType (Γ₁.snoc (l := 0) (by decide) FunAA₁) 0 eIsEqAA := by
    let hcomp := Interpretation.CSb.comp (Interpretation.CSb.wk (I := I) (Γ := Γ₁) (by decide) FunAA₁ false) hsb_diag
    have hv0 : DiscreteU.var FunAA₁ ∈ I.ofTerm (Γ₁.snoc (l := 0) (by decide) FunAA₁) 0 (.bvar 0) :=
      bvar_zero_mem I (by decide) FunAA₁
    have htp_v0 : DiscreteU.var FunAA₁ ≫ DiscreteU.tp = (DiscreteU.disp FunAA₁ ≫ diag₁) ≫ FunAB₂ :=
      (DiscreteU.var_tp FunAA₁).trans <| (congrArg (DiscreteU.disp FunAA₁ ≫ ·) diag₁_FunAB₂.symm).trans
        (Category.assoc ..).symm
    let hsn := Interpretation.CSb.snoc' hcomp (by decide) FunAB₂ (.bvar 0) (fun _ => ⟨0, rfl⟩) htp_v0 hv0
    have heq : DiscreteU.substCons (DiscreteU.disp FunAA₁ ≫ diag₁) FunAB₂ (DiscreteU.var FunAA₁) htp_v0 =
        DiscreteU.substWk diag₁ FunAB₂ FunAA₁ diag₁_FunAB₂ := by
      apply (DiscreteU.disp_pullback FunAB₂).hom_ext
      · exact (substCons_var DiscreteU ..).trans (substWk_var DiscreteU ..).symm
      · exact (substCons_disp DiscreteU ..).trans (substWk_disp DiscreteU ..).symm
    have hsb_up : ∃ hsb : I.CSb (Γ₁.snoc (l := 0) (by decide) FunAA₁) Γ₂f
        (DiscreteU.substWk diag₁ FunAB₂ FunAA₁ diag₁_FunAB₂) false,
        hsb.toSb = SynthLean.Expr.up diagSb := by
      cases heq
      refine ⟨hsn, ?_⟩
      funext n; cases n with
      | zero => rw [SynthLean.Expr.up_eq_snoc]; rfl
      | succ k =>
        rw [SynthLean.Expr.up_eq_snoc]
        change SynthLean.Expr.subst SynthLean.Expr.wk (hsb_diag.toSb k) =
          SynthLean.Expr.subst SynthLean.Expr.wk (diagSb k)
        rw [hto_diag]
    obtain ⟨hsb', hto'⟩ := hsb_up
    exact (I.mem_ofType_ofTerm_subst (l := 0) (by decide) hsb' hto').1 (IsEquiv₀₀_f_mem_ofType I)
  have hfst_mem : fst₁ ∈ I.ofTerm Γ₁ 0
      (.fst 0 0 (SetUvRefute.arrExpr (.el (.bvar 0)) (.el (.bvar 0)))
        eIsEqAA
        (.app 1 (eEqAA.subst SynthLean.Expr.wk)
          (.app 1 (toEquiv₀₀T₂Expr χ)
            (.app 1 ((toEquiv₀₀T₁Expr χ).subst (SynthLean.Expr.up SynthLean.Expr.wk))
              (tEVal.subst SynthLean.Expr.wk) (.bvar 0))
            (.bvar 0))
          (.refl (.bvar 0)))) :=
    I.mem_ofTerm_fst.2 ⟨by decide, _, hFunAA_mem, _, hIsEqAA_mem, diagRefl₁ ≫ tE_un, htE_refl_mem,
      htE_refl_tp, rfl⟩
  exact I.mem_ofTerm_lam.2 ⟨rfl, U₀, hU₀, fst₁, hfst_mem, rfl⟩

/-- Derive `SetUvReflHyp` from a closed syntactic equality
`fun A => (Identity.toEquiv₀₀ A A (refl A)).1 ≡ fun A (a : A) => a`. -/
theorem toEquivReflFst_of_closed_eq {χ : Type*} (I : Interpretation χ uHomSeq)
    {tEVal : SynthLean.Expr χ} {tESem : Γ₀.1 ⟶ uHomSeq[1].Tm}
    (htESem_tp : tESem ≫ uHomSeq[1].tp = toEquiv₀₀T₀)
    (htESem_mem : tESem ∈ I.ofTerm Γ₀ 1 tEVal)
    (heq : I.ofTerm Γ₀ 1 (toEquivReflFstClosedExpr tEVal) = I.ofTerm Γ₀ 1 (idClosedExpr χ)) :
    SetUvReflHyp (toEquiv₂OfClosed tESem htESem_tp) (toEquiv₂OfClosed_tp tESem htESem_tp) := by
  let toEquiv₂ := toEquiv₂OfClosed tESem htESem_tp
  let htE := toEquiv₂OfClosed_tp tESem htESem_tp
  let tE_un := (uHomSeq.polyPi 1 0 (by decide) (by decide)).unLam
    (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂) toEquiv₂ htE
  have htE_un : tE_un ≫ DiscreteU.tp = uHomSeq[1].disp IdAB₂ ≫ EquivAB₂ :=
    (uHomSeq.polyPi 1 0 (by decide) (by decide)).unLam_tp ..
  have htE_refl_tp : (diagRefl₁ ≫ tE_un) ≫ DiscreteU.tp =
      discreteMonomorphicSig.Sig (A := FunAA₁)
        (DiscreteU.substWk diag₁ FunAB₂ FunAA₁ diag₁_FunAB₂ ≫ IsEquiv₀₀_f) :=
    (Category.assoc ..).trans <| (congrArg (diagRefl₁ ≫ ·) htE_un).trans <|
      (Category.assoc ..).symm.trans <| (congrArg (· ≫ EquivAB₂) diagRefl₁_disp).trans diag₁_EquivAB₂
  let fst₁ : Γ₁.1 ⟶ DiscreteU.Tm := discreteMonomorphicSig.fst _ (diagRefl₁ ≫ tE_un) htE_refl_tp
  have hfst₁_tp : fst₁ ≫ DiscreteU.tp = FunAA₁ := discreteMonomorphicSig.fst_tp ..
  have hlam_eq : (uHomSeq.polyPi 1 0 (by decide) (by decide)).lam (A := U₀) (fst₁ ≫ DiscreteU.tp) fst₁ rfl =
      (uHomSeq.polyPi 1 0 (by decide) (by decide)).lam (A := U₀) (idFn₁ ≫ DiscreteU.tp) idFn₁ rfl :=
    Part.mem_unique (heq ▸ toEquivReflFst_mem I htESem_tp htESem_mem) (idClosed_mem I)
  have hfst_eq_id : fst₁ = idFn₁ := by
    have h1 : (uHomSeq.polyPi 1 0 (by decide) (by decide)).lam (A := U₀) FunAA₁ fst₁ hfst₁_tp =
        (uHomSeq.polyPi 1 0 (by decide) (by decide)).lam (A := U₀) FunAA₁ idFn₁ idFn₁_tp := by
      have aux : ∀ {B₁ B₂ : Γ₁.1 ⟶ DiscreteU.Ty} (hB₁ : B₁ = FunAA₁) (hB₂ : B₂ = FunAA₁)
          (t₁ t₂ : Γ₁.1 ⟶ DiscreteU.Tm) (ht₁ : t₁ ≫ DiscreteU.tp = B₁) (ht₂ : t₂ ≫ DiscreteU.tp = B₂),
          (uHomSeq.polyPi 1 0 (by decide) (by decide)).lam (A := U₀) B₁ t₁ ht₁ =
            (uHomSeq.polyPi 1 0 (by decide) (by decide)).lam (A := U₀) B₂ t₂ ht₂ →
          (uHomSeq.polyPi 1 0 (by decide) (by decide)).lam (A := U₀) FunAA₁ t₁ (ht₁.trans hB₁) =
            (uHomSeq.polyPi 1 0 (by decide) (by decide)).lam (A := U₀) FunAA₁ t₂ (ht₂.trans hB₂) := by
        rintro _ _ rfl rfl _ _ _ _ h; exact h
      exact aux hfst₁_tp idFn₁_tp fst₁ idFn₁ rfl rfl hlam_eq
    have hunLam_inj : ∀ (f₁ f₂ : Γ₀.1 ⟶ uHomSeq[1].Tm) (h : f₁ = f₂)
        (hf₁ : f₁ ≫ uHomSeq[1].tp = (uHomSeq.polyPi 1 0 (by decide) (by decide)).Pi FunAA₁)
        (hf₂ : f₂ ≫ uHomSeq[1].tp = (uHomSeq.polyPi 1 0 (by decide) (by decide)).Pi FunAA₁),
        (uHomSeq.polyPi 1 0 (by decide) (by decide)).unLam FunAA₁ f₁ hf₁ =
          (uHomSeq.polyPi 1 0 (by decide) (by decide)).unLam FunAA₁ f₂ hf₂ := by
      rintro _ _ rfl _ _; rfl
    have h2 := hunLam_inj _ _ h1
      ((uHomSeq.polyPi 1 0 (by decide) (by decide)).lam_tp ..)
      ((uHomSeq.polyPi 1 0 (by decide) (by decide)).lam_tp ..)
    have hL := (uHomSeq.polyPi 1 0 (by decide) (by decide)).unLam_lam FunAA₁ fst₁ hfst₁_tp
    have hR := (uHomSeq.polyPi 1 0 (by decide) (by decide)).unLam_lam FunAA₁ idFn₁ idFn₁_tp
    exact hL.symm.trans (h2.trans hR)
  intro x₁ a
  have hsec_eq : secOfTm fst₁ hfst₁_tp x₁ = secOfTm idFn₁ idFn₁_tp x₁ := by
    have aux : ∀ (t : Γ₁.1 ⟶ DiscreteU.Tm) (ht : t = idFn₁) (htp : t ≫ DiscreteU.tp = FunAA₁),
        secOfTm t htp x₁ = secOfTm idFn₁ idFn₁_tp x₁ := by
      rintro _ rfl _; rfl
    exact aux fst₁ hfst_eq_id hfst₁_tp
  -- Evaluate RHS `secOfTm idFn₁ idFn₁_tp x₁` on any `a₁ : (toCoreAsSmallEquiv A₁).obj x₁`
  have hFunAA₁_obj : (toCoreAsSmallEquiv FunAA₁).obj x₁ =
      ((toCoreAsSmallEquiv A₁).obj x₁ → (toCoreAsSmallEquiv A₁).obj x₁) := by
    change (toCoreAsSmallEquiv (discretePi (DiscreteU.disp A₁ ≫ A₁))).obj x₁ = _
    dsimp only [discretePi]; rw [Equiv.apply_symm_apply]; rfl
  have hid_eval : ∀ a₁ : (toCoreAsSmallEquiv A₁).obj x₁,
      (eqToHom hFunAA₁_obj : _ ⟶ _) (secOfTm idFn₁ idFn₁_tp x₁) a₁ = a₁ := by
    intro a₁
    have h1 : secOfTm idFn₁ idFn₁_tp x₁ =
        (eqToHom hFunAA₁_obj.symm : _ ⟶ _) (fun a' => secOfTm (DiscreteU.var A₁) (DiscreteU.var_tp A₁) ⟨x₁, Discrete.mk a'⟩) := by
      have hsec := secOfTm_tmOfSec FunAA₁
        (fun x a' => secOfTm (DiscreteU.var A₁) (DiscreteU.var_tp A₁) ⟨x, Discrete.mk a'⟩)
        (fun {x y} f => by
          funext a'
          exact secOfTm_natural (DiscreteU.var A₁) (DiscreteU.var_tp A₁) (discreteExtHom A₁ f a')) x₁
      exact hsec.trans (by
        change (fun a' => secOfTm (DiscreteU.var A₁) (DiscreteU.var_tp A₁) ⟨x₁, Discrete.mk a'⟩) = _
        have hcast : ∀ {X Y : Type 0} (h : X = Y) (v : X),
            HEq v ((eqToHom h : X ⟶ Y) v) := by
          rintro _ _ rfl v; rw [eqToHom_refl]; rfl
        exact eq_of_heq (hcast hFunAA₁_obj.symm _))
    have h2 : (eqToHom hFunAA₁_obj : _ ⟶ _) (secOfTm idFn₁ idFn₁_tp x₁) =
        (fun a' => secOfTm (DiscreteU.var A₁) (DiscreteU.var_tp A₁) ⟨x₁, Discrete.mk a'⟩) :=
      (congrArg (eqToHom hFunAA₁_obj : _ ⟶ _) h1).trans
        ((typeCat_eqToHom_trans hFunAA₁_obj.symm hFunAA₁_obj _).trans (typeCat_eqToHom_refl rfl _))
    exact (congrFun h2 a₁).trans (secOfTm_var A₁ x₁ a₁)
  -- Relate LHS `secOfTm fst₁ hfst₁_tp x₁` to `(unpackEquiv (diagRefl₁.obj x₁).base ...).f`
  let x := (diagRefl₁.obj x₁).base
  have hbase : x = diag₁.obj x₁ := congrArg (fun F : Γ₁.1 ⟶ Γ₂.1 => F.obj x₁) diagRefl₁_disp
  have hA_eq : (toCoreAsSmallEquiv A₂).obj x = (toCoreAsSmallEquiv A₁).obj x₁ :=
    (congrArg (toCoreAsSmallEquiv A₂).obj hbase).trans
      (CategoryTheory.Functor.congr_obj (congrArg toCoreAsSmallEquiv diag₁_A₂) x₁)
  have hB_eq : (toCoreAsSmallEquiv B₂).obj x = (toCoreAsSmallEquiv A₁).obj x₁ :=
    (congrArg (toCoreAsSmallEquiv B₂).obj hbase).trans
      (CategoryTheory.Functor.congr_obj (congrArg toCoreAsSmallEquiv diag₁_B₂) x₁)
  have hFun_obj : (toCoreAsSmallEquiv FunAB₂).obj x = (toCoreAsSmallEquiv FunAA₁).obj x₁ :=
    (congrArg (toCoreAsSmallEquiv FunAB₂).obj hbase).trans
      (CategoryTheory.Functor.congr_obj (congrArg toCoreAsSmallEquiv diag₁_FunAB₂) x₁)
  have hfst_val : secOfTm fst₁ hfst₁_tp x₁ = (sigSecOfTm (diagRefl₁ ≫ tE_un) htE_refl_tp x₁).1 :=
    secOfTm_tmOfSec FunAA₁ _ (fun {x y} f => congrArg Sigma.fst (sigSecOfTm_natural (diagRefl₁ ≫ tE_un) htE_refl_tp f)) x₁
  have hsig_heq : HEq (sigSecOfTm (diagRefl₁ ≫ tE_un) htE_refl_tp x₁).1
      ((eqToHom (equivAB_obj_eq x) : _ ⟶ _) (secOfTm tE_un htE_un (diagRefl₁.obj x₁))).1 := by
    have h1 : HEq (secOfTm (diagRefl₁ ≫ tE_un) htE_refl_tp x₁)
        (secOfTm tE_un htE_un (diagRefl₁.obj x₁)) :=
      (secOfTm_cast ((Category.assoc ..).symm.trans <| (congrArg (· ≫ EquivAB₂) diagRefl₁_disp).trans diag₁_EquivAB₂).symm
        (diagRefl₁ ≫ tE_un) htE_refl_tp ((Category.assoc ..).trans (congrArg (diagRefl₁ ≫ ·) htE_un)) x₁).trans
        (heq_of_eq (secOfTm_comp diagRefl₁ tE_un htE_un x₁))
    have hcast : ∀ {X Y : Type 0} (h : X = Y) (v : X), HEq ((eqToHom h : X ⟶ Y) v) v := by
      rintro _ _ rfl v; rw [eqToHom_refl]; rfl
    have hsig_eq : HEq (sigSecOfTm (diagRefl₁ ≫ tE_un) htE_refl_tp x₁)
        ((eqToHom (equivAB_obj_eq x) : _ ⟶ _) (secOfTm tE_un htE_un (diagRefl₁.obj x₁))) :=
      (hcast _ _).trans (h1.trans (hcast _ _).symm)
    have hfst_heq : ∀ {A₁' A₂' : Type 0} {B₁' : A₁' → Type 0} {B₂' : A₂' → Type 0}
        (hA : A₁' = A₂') (hB : HEq B₁' B₂') (p₁ : Σ a, B₁' a) (p₂ : Σ a, B₂' a),
        HEq p₁ p₂ → HEq p₁.1 p₂.1 := by
      rintro _ _ _ _ rfl hB p₁ p₂ hp
      cases eq_of_heq hB
      cases eq_of_heq hp
      rfl
    have hB_heq : HEq (fun a' => (toCoreAsSmallEquiv (DiscreteU.substWk diag₁ FunAB₂ FunAA₁ diag₁_FunAB₂ ≫ IsEquiv₀₀_f)).obj ⟨x₁, Discrete.mk a'⟩)
        (fun a' => (toCoreAsSmallEquiv IsEquiv₀₀_f).obj ⟨x, Discrete.mk a'⟩) := by
      have aux : ∀ (F₁ : Γ₁.1 ⟶ DiscreteU.Ty) (hF : diag₁ ≫ FunAB₂ = F₁)
          (y : Γ₂.1) (hy : y = diag₁.obj x₁),
          HEq (fun a' : (toCoreAsSmallEquiv F₁).obj x₁ =>
                (toCoreAsSmallEquiv (DiscreteU.substWk diag₁ FunAB₂ F₁ hF ≫ IsEquiv₀₀_f)).obj ⟨x₁, Discrete.mk a'⟩)
              (fun a' : (toCoreAsSmallEquiv FunAB₂).obj y =>
                (toCoreAsSmallEquiv IsEquiv₀₀_f).obj ⟨y, Discrete.mk a'⟩) := by
        rintro _ rfl _ rfl
        refine heq_of_eq (funext fun a' => ?_)
        have hwk := congrArg (fun F : DiscreteU.ext (diag₁ ≫ FunAB₂) ⟶ DiscreteU.ext FunAB₂ => F.obj ⟨x₁, Discrete.mk a'⟩)
          (DiscreteU_substWk_eq_pre diag₁ FunAB₂)
        exact congrArg (toCoreAsSmallEquiv IsEquiv₀₀_f).obj hwk
      exact aux FunAA₁ diag₁_FunAB₂ x hbase
    exact hfst_heq hFun_obj.symm hB_heq _ _ hsig_eq
  -- Conclude via `hsec_eq`, `hfst_val`, `hsig_heq`, `hid_eval`
  have h1 : (eqToHom hFun_obj : _ ⟶ _) ((eqToHom (equivAB_obj_eq x) : _ ⟶ _) (secOfTm tE_un htE_un (diagRefl₁.obj x₁))).1 =
      secOfTm idFn₁ idFn₁_tp x₁ := by
    have haux : ∀ {X Y : Type 0} (h : X = Y) (u : X) (v : Y), HEq v u → (eqToHom h : X ⟶ Y) u = v := by
      rintro _ _ rfl u v h; rw [eqToHom_refl]; exact (eq_of_heq h).symm
    exact (haux hFun_obj _ _ hsig_heq).trans (hfst_val.symm.trans hsec_eq)
  have hfn_heq : HEq ((unpackEquiv x (secOfTm tE_un htE_un (diagRefl₁.obj x₁))).f)
      ((eqToHom hFunAA₁_obj : _ ⟶ _) (secOfTm idFn₁ idFn₁_tp x₁)) := by
    have hcast : ∀ {X Y : Type 0} (h : X = Y) (v : X), HEq ((eqToHom h : X ⟶ Y) v) v := by
      rintro _ _ rfl v; rw [eqToHom_refl]; rfl
    exact (hcast (funAB_obj_eq x) _).trans <|
      (hcast hFun_obj _).symm.trans <|
        (heq_of_eq h1).trans (hcast hFunAA₁_obj _).symm
  have happ : ∀ {A' B' C' : Type 0} (hA : A' = C') (hB : B' = C')
      (f : A' → B') (g : C' → C'), HEq f g →
      (∀ c : C', g c = c) → ∀ a' : A', f a' = (eqToHom (hA.trans hB.symm) : A' ⟶ B') a' := by
    rintro _ _ _ rfl rfl f g hfg hg a'
    cases eq_of_heq hfg
    exact (hg a').trans (typeCat_eqToHom_refl rfl a').symm
  exact happ hA_eq hB_eq _ _ hfn_heq hid_eval a

end

end SetUvCtx

end GroupoidModel.SetModel
