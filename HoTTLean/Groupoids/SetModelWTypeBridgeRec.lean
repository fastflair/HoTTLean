module

public import HoTTLean.Groupoids.SetModelWTypeBridge

/-!
# Semantic Witness & Bridge for `W.rec₀`

Provides:
- `s0Comp_wSup` (substitution naturality of `s0WSup`)
- `eW`, `eWSup`, and `wSupApp_mem_ofTerm` (evaluating `W.sup eA eB ea ef` in any context `Γ`)
- `WRecCtx` (shared context tower `W0 → W1 (A) → W2 (B) → W3P (P) → W4S (s)`)
- Closed semantic witness `wRecWitness` for `HoTT0.W.rec₀` in `GroupoidModel.SetModel.uHomSeq`
- `wRecWitness_mem_ofType` matching the syntactic normal-form type `wRecExpr`
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory ChosenTerminal
open Model.UnstructuredUniverse Interpretation
open GroupoidModel GroupoidModel.SetModel GroupoidModel.SetModel.WType GroupoidModel.SetModel.TruncQuot
open GroupoidModel.SetModel.CircleBridge GroupoidModel.SetModel.TruncBridge
open GroupoidModel.SetModel.QuotBridge GroupoidModel.SetModel.WTypeBridge

namespace GroupoidModel.SetModel.WTypeBridge

@[expose] public section

/-! ## Substitution Naturality of `s0WSup` -/

lemma s0Comp_wSup {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U0.Ty)
    (A' : Δ ⟶ U0.Ty) (hA : σ ≫ A = A')
    (B' : U0.ext A' ⟶ U0.Ty) (hB : U0.substWk σ A A' hA ≫ B = B') :
    U0.substWk (U0.substWk σ A A' hA) (s0WSubPiTy A B) (s0WSubPiTy A' B')
        (s0Comp_wSubPiTy σ A B A' hA B' hB) ≫ s0WSup A B =
      s0WSup A' B' := by
  subst hA; subst hB
  let σA := U0.substWk σ A (σ ≫ A) rfl
  let σF := U0.substWk σA (s0WSubPiTy A B) (s0WSubPiTy (σ ≫ A) (σA ≫ B))
    (s0Comp_wSubPiTy σ A B (σ ≫ A) rfl (σA ≫ B) rfl)
  have hlhs_tp : (σF ≫ s0WSup A B) ≫ U0.tp =
      U0.disp (s0WSubPiTy (σ ≫ A) (σA ≫ B)) ≫ U0.disp (σ ≫ A) ≫ s0WTy (σ ≫ A) (σA ≫ B) := by
    rw [Category.assoc, s0WSup_tp, ← Category.assoc, substWk_disp, Category.assoc,
      ← Category.assoc σA, substWk_disp, Category.assoc, s0Comp_wTy σ A B (σ ≫ A) rfl (σA ≫ B) rfl]
  rw [← tmOfSec_secOfTm _ hlhs_tp, ← tmOfSec_secOfTm _ (s0WSup_tp (σ ≫ A) (σA ≫ B))]
  apply tmOfSec_eq_of_sec_eq
  intro p
  rcases p with ⟨⟨x, ⟨a⟩⟩, ⟨f_tm⟩⟩
  let p : DiscreteU.ext (wSubPiTy (σ ≫ A) (σA ≫ B)) := ⟨⟨x, Discrete.mk a⟩, Discrete.mk f_tm⟩
  apply eq_of_heq
  have hcast : ∀ {α β : Type 0} (h : α = β) (v : α), (eqToHom h : α ⟶ β) v ≍ v := by
    rintro _ _ rfl _; exact HEq.rfl
  have hty : U0.disp (s0WSubPiTy (σ ≫ A) (σA ≫ B)) ≫ U0.disp (σ ≫ A) ≫ s0WTy (σ ≫ A) (σA ≫ B) =
      σF ≫ U0.disp (s0WSubPiTy A B) ≫ U0.disp A ≫ s0WTy A B := by
    symm
    rw [← Category.assoc, substWk_disp, Category.assoc,
      ← Category.assoc σA, substWk_disp, Category.assoc, s0Comp_wTy σ A B (σ ≫ A) rfl (σA ≫ B) rfl]
  have h0 := secOfTm_cast (t := σF ≫ wSup A B) (hA := hty) (h₁ := hlhs_tp)
    (h₂ := (Category.assoc ..).trans (congrArg (σF ≫ ·) (wSup_tp A B))) p
  have h1 := secOfTm_comp σF (wSup A B) (wSup_tp A B) p
  have hbase_eq : (σF.obj p).base = ⟨σ.obj x, Discrete.mk a⟩ := by
    have h1 : (σF.obj p).base = σA.obj ⟨x, Discrete.mk a⟩ :=
      CategoryTheory.Functor.congr_obj (U0.substWk_disp σA (s0WSubPiTy A B) _ _) p
    refine h1.trans ?_
    dsimp only [σA, U0, Model.UnstructuredUniverse.substWk]
    refine (DiscreteU_substCons_obj ..).trans ?_
    exact congrArg (fun v => (⟨σ.obj x, Discrete.mk v⟩ : DiscreteU.ext A)) (secOfTm_var (σ ≫ A) x a)
  have h2 : secOfTm (wSup A B) (wSup_tp A B) (σF.obj p) =
      (eqToHom (wTy_obj_eq A B (σF.obj p).base.base).symm : _ ⟶ _)
        (PolyW.sup (σF.obj p).base.fiber.as
          (decodeSubFn A B (σF.obj p).base.base (σF.obj p).base.fiber.as (σF.obj p).fiber.as)) := by
    unfold wSup
    exact secOfTm_tmOfSec ..
  have h3 : secOfTm (s0WSup (σ ≫ A) (σA ≫ B)) (s0WSup_tp (σ ≫ A) (σA ≫ B)) p =
      (eqToHom (wTy_obj_eq (σ ≫ A) (σA ≫ B) x).symm : _ ⟶ _)
        (PolyW.sup a (decodeSubFn (σ ≫ A) (σA ≫ B) x a f_tm)) := by
    unfold s0WSup wSup
    exact secOfTm_tmOfSec ..
  refine h0.trans ((heq_of_eq h1).trans ((heq_of_eq h2).trans ((hcast _ _).trans (HEq.trans ?_
    ((heq_of_eq h3).trans (hcast _ _)).symm))))
  have hftm_heq : (σF.obj p).fiber.as ≍ f_tm := by
    have hobj : σF.obj p = ⟨σA.obj ⟨x, Discrete.mk a⟩,
        Discrete.mk ((eqToHom (CategoryTheory.Functor.congr_obj
          (congrArg toCoreAsSmallEquiv (s0Comp_wSubPiTy σ A B (σ ≫ A) rfl (σA ≫ B) rfl)).symm
          ⟨x, Discrete.mk a⟩) : _ ⟶ _) f_tm)⟩ := by
      dsimp only [σF, U0, Model.UnstructuredUniverse.substWk]
      refine (DiscreteU_substCons_obj ..).trans ?_
      refine congrArg (fun v => (⟨σA.obj ⟨x, Discrete.mk a⟩, Discrete.mk v⟩ : DiscreteU.ext (wSubPiTy A B))) ?_
      apply eq_of_heq
      refine (secOfTm_cast (t := U0.var (s0WSubPiTy (σ ≫ A) (σA ≫ B)))
        (hA := congrArg (U0.disp (s0WSubPiTy (σ ≫ A) (σA ≫ B)) ≫ ·)
          (s0Comp_wSubPiTy σ A B (σ ≫ A) rfl (σA ≫ B) rfl))
        (h₁ := (U0.var_tp (s0WSubPiTy (σ ≫ A) (σA ≫ B))).trans
          (congrArg (U0.disp (s0WSubPiTy (σ ≫ A) (σA ≫ B)) ≫ ·)
            (s0Comp_wSubPiTy σ A B (σ ≫ A) rfl (σA ≫ B) rfl).symm))
        (h₂ := U0.var_tp _) p).trans ?_
      exact (heq_of_eq (secOfTm_var (s0WSubPiTy (σ ≫ A) (σA ≫ B)) ⟨x, Discrete.mk a⟩ f_tm)).trans (hcast _ _).symm
    have hqf : ∀ (q₁ q₂ : DiscreteU.ext (wSubPiTy A B)), q₁ = q₂ → q₁.fiber.as ≍ q₂.fiber.as := by
      rintro _ _ rfl; exact HEq.rfl
    exact (hqf _ _ hobj).trans (hcast _ _)
  generalize hq : σF.obj p = q at hbase_eq hftm_heq
  rcases q with ⟨qb, ⟨qf⟩⟩
  subst hbase_eq
  have hfib_eq : fiberPoly A B (σ.obj x) = fiberPoly (σ ≫ A) (σA ≫ B) x := by
    dsimp only [fiberPoly]
    congr 1
    funext a'
    have hσA_a' : σA.obj ⟨x, Discrete.mk a'⟩ = ⟨σ.obj x, Discrete.mk a'⟩ := by
      dsimp only [σA, U0, Model.UnstructuredUniverse.substWk]
      refine (DiscreteU_substCons_obj ..).trans ?_
      exact congrArg (fun v => (⟨σ.obj x, Discrete.mk v⟩ : DiscreteU.ext A)) (secOfTm_var (σ ≫ A) x a')
    exact congrArg (toCoreAsSmallEquiv B).obj hσA_a'.symm
  have hsup_heq : ∀ (P₁ P₂ : Poly.{0}) (_ : P₁ = P₂)
      (a₁ : P₁.B) (a₂ : P₂.B) (_ : a₁ ≍ a₂)
      (f₁ : P₁.E a₁ → PolyW P₁) (f₂ : P₂.E a₂ → PolyW P₂),
      f₁ ≍ f₂ → (PolyW.sup a₁ f₁ : PolyW P₁) ≍ (PolyW.sup a₂ f₂ : PolyW P₂) := by
    rintro _ _ rfl _ _ ha _ _ hf
    cases eq_of_heq ha
    cases eq_of_heq hf
    exact HEq.rfl
  refine hsup_heq _ _ hfib_eq _ _ HEq.rfl (decodeSubFn A B (σ.obj x) a qf)
    (decodeSubFn (σ ≫ A) (σA ≫ B) x a f_tm) ?_
  have hE_eq : (fiberPoly A B (σ.obj x)).E a = (fiberPoly (σ ≫ A) (σA ≫ B) x).E a := by
    have hσA_a : σA.obj ⟨x, Discrete.mk a⟩ = ⟨σ.obj x, Discrete.mk a⟩ := by
      dsimp only [σA, U0, Model.UnstructuredUniverse.substWk]
      refine (DiscreteU_substCons_obj ..).trans ?_
      exact congrArg (fun v => (⟨σ.obj x, Discrete.mk v⟩ : DiscreteU.ext A)) (secOfTm_var (σ ≫ A) x a)
    exact congrArg (toCoreAsSmallEquiv B).obj hσA_a.symm
  refine Function.hfunext hE_eq fun b₁ b₂ hb => ?_
  dsimp only [decodeSubFn]
  refine (hcast _ _).trans ((hcast _ _).trans (HEq.trans ?_ ((hcast _ _).trans (hcast _ _)).symm))
  have hfun : (eqToHom (wSubPiTy_obj_eq A B ⟨σ.obj x, Discrete.mk a⟩) : _ ⟶ _) qf ≍
      (eqToHom (wSubPiTy_obj_eq (σ ≫ A) (σA ≫ B) ⟨x, Discrete.mk a⟩) : _ ⟶ _) f_tm :=
    (hcast _ _).trans (hftm_heq.trans (hcast _ _).symm)
  have harg : ∀ {α₁ α₂ : Type 0} (hα : α₁ = α₂) {β₁ : α₁ → Type 0} {β₂ : α₂ → Type 0}
      (hβ : ∀ z₁ z₂, z₁ ≍ z₂ → β₁ z₁ = β₂ z₂)
      (g₁ : ∀ z, β₁ z) (g₂ : ∀ z, β₂ z) (_ : g₁ ≍ g₂) (z₁ : α₁) (z₂ : α₂) (_ : z₁ ≍ z₂),
      g₁ z₁ ≍ g₂ z₂ := by
    rintro _ _ rfl β₁ β₂ hβ g₁ g₂ hg z₁ z₂ hz
    cases eq_of_heq hz
    have hβ' : β₁ = β₂ := funext fun z => hβ z z HEq.rfl
    subst hβ'
    cases eq_of_heq hg
    exact HEq.rfl
  exact harg hE_eq (fun b₁ b₂ _ => by
    have hc1 := CategoryTheory.Functor.congr_obj
      (toCoreAsSmallEquiv_apply_comp_left (DiscreteU.disp B ≫ DiscreteU.disp A) (wTy A B))
      ⟨⟨σ.obj x, Discrete.mk a⟩, Discrete.mk b₁⟩
    have hc2 := CategoryTheory.Functor.congr_obj
      (toCoreAsSmallEquiv_apply_comp_left (DiscreteU.disp (σA ≫ B) ≫ DiscreteU.disp (σ ≫ A))
        (wTy (σ ≫ A) (σA ≫ B)))
      ⟨⟨x, Discrete.mk a⟩, Discrete.mk b₂⟩
    have hw := CategoryTheory.Functor.congr_obj
      (congrArg toCoreAsSmallEquiv (s0Comp_wTy σ A B (σ ≫ A) rfl (σA ≫ B) rfl)) x
    exact hc1.trans (hw.trans hc2.symm)) _ _ hfun b₁ b₂ hb

/-! ## Syntactic Helpers `eW` and `eWSup` & Evaluation Lemma `wSupApp_mem_ofTerm` -/

/-- Syntactic helper for `W eA eB`. -/
def eW {χ : Type*} (cW : χ) (eA eB : SynthLean.Expr χ) : SynthLean.Expr χ :=
  .el (.app 1 (.univ 0)
    (.app 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) (.univ 0))
      (.ax cW (wExpr χ)) eA) eB)

/-- Syntactic helper for `W.sup eA eB ea ef`. -/
def eWSup {χ : Type*} (cW cSup : χ) (eA eB ea ef : SynthLean.Expr χ) : SynthLean.Expr χ :=
  let wk := SynthLean.Expr.wk
  let eA1 := eA.subst wk
  let eA2 := eA1.subst wk
  let eA3 := eA2.subst wk
  let eB1 := eB.subst wk
  let eB2 := eB1.subst wk
  let eCod1 : SynthLean.Expr χ :=
    .pi 1 0 (.pi 0 1 (.el (.bvar 0)) (.univ 0))
      (.pi 0 0 (.el (.bvar 1))
        (.pi 0 0 (.pi 0 0 (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0))) (eWApp cW 3 2))
          (eWApp cW 3 2)))
  let eCod2 : SynthLean.Expr χ :=
    .pi 0 0 (.el eA1)
      (.pi 0 0 (.pi 0 0 (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0))) (eW cW eA3 (.bvar 2)))
        (eW cW eA3 (.bvar 2)))
  let eCod3 : SynthLean.Expr χ :=
    .pi 0 0 (.pi 0 0 (.el (.app 0 (.univ 0) eB1 (.bvar 0))) (eW cW eA2 eB2))
      (eW cW eA2 eB2)
  let eCod4 : SynthLean.Expr χ := eW cW eA1 eB1
  .app 0 eCod4
    (.app 0 eCod3
      (.app 1 eCod2
        (.app 1 eCod1 (.ax cSup (wSupExpr cW)) eA) eB) ea) ef

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating `W.sup A B a f` in context `Γ` produces `secF ≫ substWk secA ≫ s0WSup A B`. -/
lemma wSupApp_mem_ofTerm {χ : Type*} (I : Interpretation χ S) {Γ : S.CObj}
    {cW cSup : χ}
    (hW : I.ax cW 1 h1len = some wWitness)
    (hSup : I.ax cSup 1 h1len = some wSupWitness)
    {eA eB ea ef : SynthLean.Expr χ}
    {aTy : Γ.1 ⟶ U1.Tm} (haTy : aTy ≫ U1.tp = wkU0 Γ.1) (hmaTy : aTy ∈ I.ofTerm Γ 1 eA h1len)
    {bTm : Γ.1 ⟶ U1.Tm} (hbTm : bTm ≫ U1.tp = famPiTy (S.el h0lt aTy haTy))
    (hmbTm : bTm ∈ I.ofTerm Γ 1 eB h1len)
    {xTm : Γ.1 ⟶ U0.Tm} (hxTm : xTm ≫ U0.tp = S.el h0lt aTy haTy)
    (hmxTm : xTm ∈ I.ofTerm Γ 0 ea h0len)
    {fTm : Γ.1 ⟶ U0.Tm}
    (hfTm : fTm ≫ U0.tp = U0.sec (S.el h0lt aTy haTy) xTm hxTm ≫
      s0WSubPiTy (S.el h0lt aTy haTy) (famTyOfTm (S.el h0lt aTy haTy) bTm hbTm))
    (hmfTm : fTm ∈ I.ofTerm Γ 0 ef h0len) :
    let A : Γ.1 ⟶ U0.Ty := S.el h0lt aTy haTy
    let B : (Γ.snoc h0len A).1 ⟶ U0.Ty := famTyOfTm A bTm hbTm
    let secA := U0.sec A xTm hxTm
    let secF := U0.sec (secA ≫ s0WSubPiTy A B) fTm hfTm
    secF ≫ U0.substWk secA (s0WSubPiTy A B) (secA ≫ s0WSubPiTy A B) rfl ≫ s0WSup A B ∈
      I.ofTerm Γ 0 (eWSup cW cSup eA eB ea ef) h0len := by
  intro A B secA secF
  let σ : Γ.1 ⟶ W0.1 := isTerminal.from Γ.1
  let Γ1 : S.CObj := Γ.snoc h1len (wkU0 Γ.1)
  let wkσ1 : Γ1.1 ⟶ W1.1 := U1.substWk σ (wkU0 W0.1) (wkU0 Γ.1) ((S.homSucc 0 h0lt).comp_wkU σ)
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
  let A_wk2 : Γ2.1 ⟶ U0.Ty := U1.disp (famPiTy A_wk1) ≫ A_wk1
  have hwk2_A : wkσ2 ≫ WA2 = A_wk2 := by
    rw [← Category.assoc, substWk_disp, Category.assoc, hwk1_A]
  let Γ2A : S.CObj := Γ2.snoc h0len A_wk2
  let B_wk2 : Γ2A.1 ⟶ U0.Ty :=
    famTyOfTm A_wk2 (U1.var (famPiTy A_wk1))
      ((U1.var_tp _).trans (comp_famPiTy (U1.disp (famPiTy A_wk1)) A_wk1 A_wk2 rfl))
  have hwk2_B : U0.substWk wkσ2 WA2 A_wk2 hwk2_A ≫ WB2 = B_wk2 := by
    refine (comp_famTyOfTm wkσ2 WA2 A_wk2 hwk2_A (U1.var WFam1) _).trans ?_
    have hvar : wkσ2 ≫ U1.var WFam1 = U1.var (famPiTy A_wk1) := substWk_var ..
    have haux : ∀ (t : Γ2.1 ⟶ U1.Tm) (ht : t ≫ U1.tp = famPiTy A_wk2)
        (heq : t = U1.var (famPiTy A_wk1)),
        famTyOfTm A_wk2 t ht = B_wk2 := by rintro _ _ rfl; rfl
    exact haux _ _ hvar
  have hwk2_W : wkσ2 ≫ WTy2 = s0WTy A_wk2 B_wk2 := s0Comp_wTy wkσ2 WA2 WB2 A_wk2 hwk2_A B_wk2 hwk2_B
  let WSub_wk2 : Γ2A.1 ⟶ U0.Ty := s0WSubPiTy A_wk2 B_wk2
  let cod4_wk2 : (Γ2A.snoc h0len WSub_wk2).1 ⟶ U0.Ty :=
    U0.disp WSub_wk2 ≫ U0.disp A_wk2 ≫ s0WTy A_wk2 B_wk2
  let cod3_wk2 : Γ2A.1 ⟶ U0.Ty := P00.Pi cod4_wk2
  let cod2_wk2 : Γ2.1 ⟶ U0.Ty := P00.Pi cod3_wk2
  let cod1_wk1 : Γ1.1 ⟶ U1.Ty := P10.Pi cod2_wk2
  -- Naturality of codomains
  have hwk2_cod3 : U0.substWk wkσ2 WA2 A_wk2 hwk2_A ≫
      P00.Pi (U0.disp (s0WSubPiTy WA2 WB2) ≫ U0.disp WA2 ≫ WTy2) = cod3_wk2 := by
    dsimp only [cod3_wk2, cod4_wk2, WSub_wk2]
    rw [← P00.Pi_comp (U0.substWk wkσ2 WA2 A_wk2 hwk2_A)
      (σA := s0WSubPiTy A_wk2 B_wk2) (eq := s0Comp_wSubPiTy wkσ2 WA2 WB2 A_wk2 hwk2_A B_wk2 hwk2_B)]
    congr 1
    rw [← Category.assoc, substWk_disp, Category.assoc,
      ← Category.assoc (U0.substWk wkσ2 WA2 A_wk2 hwk2_A), substWk_disp, Category.assoc, hwk2_W]
  have hwk2_cod2 : wkσ2 ≫ P00.Pi (P00.Pi (U0.disp (s0WSubPiTy WA2 WB2) ≫ U0.disp WA2 ≫ WTy2)) =
      cod2_wk2 := by
    dsimp only [cod2_wk2]
    rw [← P00.Pi_comp wkσ2 (σA := A_wk2) (eq := hwk2_A), hwk2_cod3]
  have hwk1_cod1 : wkσ1 ≫ P10.Pi (P00.Pi (P00.Pi (U0.disp (s0WSubPiTy WA2 WB2) ≫ U0.disp WA2 ≫ WTy2))) =
      cod1_wk1 := by
    dsimp only [cod1_wk1]
    rw [← P10.Pi_comp wkσ1 (σA := famPiTy A_wk1) (eq := hwk1_fam), hwk2_cod2]
  have hσ_sup_tp : (σ ≫ wSupWitness) ≫ U1.tp = P11.Pi cod1_wk1 := by
    rw [Category.assoc, wSupWitness_tp,
      ← P11.Pi_comp σ (σA := wkU0 Γ.1) (eq := (S.homSucc 0 h0lt).comp_wkU σ), hwk1_cod1]
  -- Step 1: `app1 = (wSupWitness) aTy`
  have hA_wk1_mem : A_wk1 ∈ I.ofType Γ1 0 (.el (.bvar 0)) h0len :=
    el_mem_ofType I ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))
      (bvar_zero_mem I h1len (wkU0 Γ.1))
  have hFam_wk1_mem : famPiTy A_wk1 ∈ I.ofType Γ1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) h1len :=
    famPiTy_mem_ofType I A_wk1 hA_wk1_mem
  have hA_wk2_mem : A_wk2 ∈ I.ofType Γ2 0 (.el (.bvar 1)) h0len :=
    mem_ofType_wk_eq I h1len h0len (famPiTy A_wk1) hA_wk1_mem rfl
  have hvA_wk2 : U1.disp (famPiTy A_wk1) ≫ U1.var (wkU0 Γ.1) ∈ I.ofTerm Γ2 1 (.bvar 1) h1len :=
    bvar_succ_mem I h1len h1len (famPiTy A_wk1) (bvar_zero_mem I h1len (wkU0 Γ.1))
  have hvA_wk2_tp : (U1.disp (famPiTy A_wk1) ≫ U1.var (wkU0 Γ.1)) ≫ U1.tp = wkU0 Γ2.1 :=
    (Category.assoc ..).trans <|
      (congrArg (U1.disp (famPiTy A_wk1) ≫ ·) ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))).trans
        ((S.homSucc 0 h0lt).comp_wkU _)
  have hA_wk2_el : S.el h0lt (U1.disp (famPiTy A_wk1) ≫ U1.var (wkU0 Γ.1)) hvA_wk2_tp = A_wk2 :=
    (S.comp_el h0lt (U1.disp (famPiTy A_wk1)) (U1.var (wkU0 Γ.1)) _).symm
  have hWTy_wk2_mem : s0WTy A_wk2 B_wk2 ∈ I.ofType Γ2 0 (eWApp cW 1 0) h0len := by
    have haux : ∀ (A' : Γ2.1 ⟶ U0.Ty) (hA' : A' = A_wk2)
        (hb' : U1.var (famPiTy A_wk1) ≫ U1.tp = famPiTy A'),
        s0WTy A' (famTyOfTm A' (U1.var (famPiTy A_wk1)) hb') = s0WTy A_wk2 B_wk2 := by
      rintro _ rfl _; rfl
    rw [← haux _ hA_wk2_el (by rw [hA_wk2_el, U1.var_tp, comp_famPiTy (U1.disp (famPiTy A_wk1)) A_wk1 A_wk2 rfl])]
    exact wTy_mem_ofType I hW hvA_wk2_tp hvA_wk2 _ (bvar_zero_mem I h1len (famPiTy A_wk1))
  have hSubPi_wk2_mem : WSub_wk2 ∈
      I.ofType Γ2A 0 (.pi 0 0 (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0))) (eWApp cW 3 2)) h0len := by
    have haux : ∀ (A' : Γ2.1 ⟶ U0.Ty) (hA' : A' = A_wk2)
        (hb' : U1.var (famPiTy A_wk1) ≫ U1.tp = famPiTy A'),
        (s0WSubPiTy A' (famTyOfTm A' (U1.var (famPiTy A_wk1)) hb') ∈
          I.ofType (Γ2.snoc h0len A') 0
            (.pi 0 0 (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0))) (eWApp cW 3 2)) h0len) →
        (WSub_wk2 ∈
          I.ofType Γ2A 0
            (.pi 0 0 (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0))) (eWApp cW 3 2)) h0len) := by
      rintro _ rfl _ h; exact h
    refine haux _ hA_wk2_el (by rw [hA_wk2_el, U1.var_tp, comp_famPiTy (U1.disp (famPiTy A_wk1)) A_wk1 A_wk2 rfl]) ?_
    exact wSubPiTy_mem_ofType I hW hvA_wk2_tp hvA_wk2 _ (bvar_zero_mem I h1len (famPiTy A_wk1)) rfl rfl rfl rfl
  have hWTy_wk3_mem : U0.disp A_wk2 ≫ s0WTy A_wk2 B_wk2 ∈ I.ofType Γ2A 0 (eWApp cW 2 1) h0len :=
    mem_ofType_wk_eq I h0len h0len A_wk2 hWTy_wk2_mem (eWApp_subst_wk cW 1 0)
  have hcod4_mem : cod4_wk2 ∈ I.ofType (Γ2A.snoc h0len WSub_wk2) 0 (eWApp cW 3 2) h0len :=
    mem_ofType_wk_eq I h0len h0len WSub_wk2 hWTy_wk3_mem (eWApp_subst_wk cW 2 1)
  have hcod1_mem : cod1_wk1 ∈ I.ofType Γ1 1
      (.pi 1 0 (.pi 0 1 (.el (.bvar 0)) (.univ 0))
        (.pi 0 0 (.el (.bvar 1))
          (.pi 0 0 (.pi 0 0 (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0))) (eWApp cW 3 2)) (eWApp cW 3 2)))) h1len :=
    pi_mem_ofType I h1len h0len (famPiTy A_wk1) cod2_wk2 hFam_wk1_mem
      (pi_mem_ofType I h0len h0len A_wk2 cod3_wk2 hA_wk2_mem
        (pi_mem_ofType I h0len h0len WSub_wk2 cod4_wk2 hSubPi_wk2_mem hcod4_mem))
  let app1 := P11.app cod1_wk1 (σ ≫ wSupWitness) hσ_sup_tp aTy haTy
  have happ1_mem : app1 ∈ I.ofTerm Γ 1
      (.app 1
        (.pi 1 0 (.pi 0 1 (.el (.bvar 0)) (.univ 0))
          (.pi 0 0 (.el (.bvar 1))
            (.pi 0 0 (.pi 0 0 (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0))) (eWApp cW 3 2)) (eWApp cW 3 2))))
        (.ax cSup (wSupExpr cW)) eA) h1len :=
    app_mem_ofTerm I h1len h1len hσ_sup_tp haTy hcod1_mem
      (ax_mem_ofTerm I h1len (eT := wSupExpr cW) hSup) hmaTy
  -- Step 2: `app2 = app1 bTm`
  have hsecA_wk : U1.sec (wkU0 Γ.1) aTy haTy ≫ A_wk1 = A :=
    (S.comp_el h0lt (U1.sec (wkU0 Γ.1) aTy haTy) (U1.var (wkU0 Γ.1)) _).trans <| by
      have hvar : U1.sec (wkU0 Γ.1) aTy haTy ≫ U1.var (wkU0 Γ.1) = aTy := sec_var ..
      have haux : ∀ (t : Γ.1 ⟶ U1.Tm) (ht : t ≫ U1.tp = wkU0 Γ.1) (heq : t = aTy),
          S.el h0lt t ht = A := by rintro _ _ rfl; rfl
      exact haux _ _ hvar
  have hsecFam : U1.sec (wkU0 Γ.1) aTy haTy ≫ famPiTy A_wk1 = famPiTy A :=
    comp_famPiTy (U1.sec (wkU0 Γ.1) aTy haTy) A_wk1 A hsecA_wk
  let Γb : S.CObj := Γ.snoc h1len (famPiTy A)
  let wkSec : Γb.1 ⟶ Γ2.1 := U1.substWk (U1.sec (wkU0 Γ.1) aTy haTy) (famPiTy A_wk1) (famPiTy A) hsecFam
  let Ab : Γb.1 ⟶ U0.Ty := U1.disp (famPiTy A) ≫ A
  let ΓbA : S.CObj := Γb.snoc h0len Ab
  let Bb : ΓbA.1 ⟶ U0.Ty :=
    famTyOfTm Ab (U1.var (famPiTy A))
      ((U1.var_tp _).trans (comp_famPiTy (U1.disp (famPiTy A)) A Ab rfl))
  let WSub_b : ΓbA.1 ⟶ U0.Ty := s0WSubPiTy Ab Bb
  let cod4_b : (ΓbA.snoc h0len WSub_b).1 ⟶ U0.Ty := U0.disp WSub_b ≫ U0.disp Ab ≫ s0WTy Ab Bb
  let cod3_b : ΓbA.1 ⟶ U0.Ty := P00.Pi cod4_b
  let cod2_b : Γb.1 ⟶ U0.Ty := P00.Pi cod3_b
  have hwkSec_A : wkSec ≫ A_wk2 = Ab := by
    rw [← Category.assoc, substWk_disp, Category.assoc, hsecA_wk]
  have hwkSec_B : U0.substWk wkSec A_wk2 Ab hwkSec_A ≫ B_wk2 = Bb := by
    refine (comp_famTyOfTm wkSec A_wk2 Ab hwkSec_A (U1.var (famPiTy A_wk1)) _).trans ?_
    have hvar : wkSec ≫ U1.var (famPiTy A_wk1) = U1.var (famPiTy A) := substWk_var ..
    have haux : ∀ (t : Γb.1 ⟶ U1.Tm) (ht : t ≫ U1.tp = famPiTy Ab)
        (heq : t = U1.var (famPiTy A)),
        famTyOfTm Ab t ht = Bb := by rintro _ _ rfl; rfl
    exact haux _ _ hvar
  have hwkSec_W : wkSec ≫ s0WTy A_wk2 B_wk2 = s0WTy Ab Bb :=
    s0Comp_wTy wkSec A_wk2 B_wk2 Ab hwkSec_A Bb hwkSec_B
  have hwkSec_cod3 : U0.substWk wkSec A_wk2 Ab hwkSec_A ≫ cod3_wk2 = cod3_b := by
    dsimp only [cod3_wk2, cod4_wk2, cod3_b, cod4_b, WSub_wk2, WSub_b]
    rw [← P00.Pi_comp (U0.substWk wkSec A_wk2 Ab hwkSec_A)
      (σA := s0WSubPiTy Ab Bb) (eq := s0Comp_wSubPiTy wkSec A_wk2 B_wk2 Ab hwkSec_A Bb hwkSec_B)]
    congr 1
    rw [← Category.assoc, substWk_disp, Category.assoc,
      ← Category.assoc (U0.substWk wkSec A_wk2 Ab hwkSec_A), substWk_disp, Category.assoc, hwkSec_W]
  have hwkSec_cod2 : wkSec ≫ cod2_wk2 = cod2_b := by
    dsimp only [cod2_wk2, cod2_b]
    rw [← P00.Pi_comp wkSec (σA := Ab) (eq := hwkSec_A), hwkSec_cod3]
  have happ1_tp : app1 ≫ U1.tp = P10.Pi cod2_b := by
    rw [P11.app_tp, ← P10.Pi_comp (U1.sec (wkU0 Γ.1) aTy haTy) (σA := famPiTy A) (eq := hsecFam),
      hwkSec_cod2]
  -- Membership of `cod2_b` in `Γb`
  have hma_b : U1.disp (famPiTy A) ≫ aTy ∈ I.ofTerm Γb 1 (eA.subst SynthLean.Expr.wk) h1len :=
    mem_ofTerm_wk I h1len (X := famPiTy A) hmaTy
  have hma_b_tp : (U1.disp (famPiTy A) ≫ aTy) ≫ U1.tp = wkU0 Γb.1 :=
    (Category.assoc ..).trans <|
      (congrArg (U1.disp (famPiTy A) ≫ ·) haTy).trans ((S.homSucc 0 h0lt).comp_wkU _)
  have hAb_el : S.el h0lt (U1.disp (famPiTy A) ≫ aTy) hma_b_tp = Ab :=
    (S.comp_el h0lt (U1.disp (famPiTy A)) aTy haTy).symm
  have hAb_mem : Ab ∈ I.ofType Γb 0 (.el (eA.subst SynthLean.Expr.wk)) h0len :=
    hAb_el ▸ el_mem_ofType I hma_b_tp hma_b
  have hWTy_b_mem : s0WTy Ab Bb ∈ I.ofType Γb 0 (eW cW (eA.subst SynthLean.Expr.wk) (.bvar 0)) h0len := by
    have haux : ∀ (A' : Γb.1 ⟶ U0.Ty) (hA' : A' = Ab)
        (hb' : U1.var (famPiTy A) ≫ U1.tp = famPiTy A'),
        s0WTy A' (famTyOfTm A' (U1.var (famPiTy A)) hb') = s0WTy Ab Bb := by rintro _ rfl _; rfl
    rw [← haux _ hAb_el (by rw [hAb_el, U1.var_tp, comp_famPiTy (U1.disp (famPiTy A)) A Ab rfl])]
    exact wTy_mem_ofType I hW hma_b_tp hma_b _ (bvar_zero_mem I h1len (famPiTy A))
  have hSubPi_b_mem : WSub_b ∈ I.ofType ΓbA 0
      (.pi 0 0 (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0)))
        (eW cW (((eA.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) (.bvar 2))) h0len := by
    have haux : ∀ (A' : Γb.1 ⟶ U0.Ty) (hA' : A' = Ab)
        (hb' : U1.var (famPiTy A) ≫ U1.tp = famPiTy A'),
        (s0WSubPiTy A' (famTyOfTm A' (U1.var (famPiTy A)) hb') ∈
          I.ofType (Γb.snoc h0len A') 0
            (.pi 0 0 (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0)))
              (eW cW (((eA.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) (.bvar 2))) h0len) →
        (WSub_b ∈
          I.ofType ΓbA 0
            (.pi 0 0 (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0)))
              (eW cW (((eA.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) (.bvar 2))) h0len) := by
      rintro _ rfl _ h; exact h
    refine haux _ hAb_el (by rw [hAb_el, U1.var_tp, comp_famPiTy (U1.disp (famPiTy A)) A Ab rfl]) ?_
    exact wSubPiTy_mem_ofType I hW hma_b_tp hma_b _ (bvar_zero_mem I h1len (famPiTy A)) rfl rfl rfl rfl
  have hWTy_b3_mem : U0.disp Ab ≫ s0WTy Ab Bb ∈
      I.ofType ΓbA 0 (eW cW ((eA.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) (.bvar 1)) h0len :=
    mem_ofType_wk_eq I h0len h0len Ab hWTy_b_mem (by
      simp only [eW, SynthLean.Expr.subst, SynthLean.Expr.up, wExpr_subst_wk]; rfl)
  have hcod4_b_mem : cod4_b ∈
      I.ofType (ΓbA.snoc h0len WSub_b) 0
        (eW cW (((eA.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) (.bvar 2)) h0len :=
    mem_ofType_wk_eq I h0len h0len WSub_b hWTy_b3_mem (by
      simp only [eW, SynthLean.Expr.subst, SynthLean.Expr.up, wExpr_subst_wk]; rfl)
  have hcod2_b_mem : cod2_b ∈ I.ofType Γb 0
      (.pi 0 0 (.el (eA.subst SynthLean.Expr.wk))
        (.pi 0 0 (.pi 0 0 (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0)))
          (eW cW (((eA.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) (.bvar 2)))
          (eW cW (((eA.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) (.bvar 2)))) h0len :=
    pi_mem_ofType I h0len h0len Ab cod3_b hAb_mem
      (pi_mem_ofType I h0len h0len WSub_b cod4_b hSubPi_b_mem hcod4_b_mem)
  let app2 := P10.app cod2_b app1 happ1_tp bTm hbTm
  have happ2_mem : app2 ∈ I.ofTerm Γ 0
      (.app 1
        (.pi 0 0 (.el (eA.subst SynthLean.Expr.wk))
          (.pi 0 0 (.pi 0 0 (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0)))
            (eW cW (((eA.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) (.bvar 2)))
            (eW cW (((eA.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) (.bvar 2))))
        (.app 1
          (.pi 1 0 (.pi 0 1 (.el (.bvar 0)) (.univ 0))
            (.pi 0 0 (.el (.bvar 1))
              (.pi 0 0 (.pi 0 0 (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0))) (eWApp cW 3 2)) (eWApp cW 3 2))))
          (.ax cSup (wSupExpr cW)) eA) eB) h0len :=
    app_mem_ofTerm I h1len h0len happ1_tp hbTm hcod2_b_mem happ1_mem hmbTm
  -- Step 3: `app3 = app2 xTm`
  let ΓA : S.CObj := Γ.snoc h0len A
  let WSub : ΓA.1 ⟶ U0.Ty := s0WSubPiTy A B
  let cod4 : (ΓA.snoc h0len WSub).1 ⟶ U0.Ty := U0.disp WSub ≫ U0.disp A ≫ s0WTy A B
  let cod3 : ΓA.1 ⟶ U0.Ty := P00.Pi cod4
  have hsecB_A : U1.sec (famPiTy A) bTm hbTm ≫ Ab = A := by
    rw [← Category.assoc, sec_disp, Category.id_comp]
  have hsecB_B : U0.substWk (U1.sec (famPiTy A) bTm hbTm) Ab A hsecB_A ≫ Bb = B := by
    refine (comp_famTyOfTm (U1.sec (famPiTy A) bTm hbTm) Ab A hsecB_A (U1.var (famPiTy A)) _).trans ?_
    have hvar : U1.sec (famPiTy A) bTm hbTm ≫ U1.var (famPiTy A) = bTm := sec_var ..
    have haux : ∀ (t : Γ.1 ⟶ U1.Tm) (ht : t ≫ U1.tp = famPiTy A) (heq : t = bTm),
        famTyOfTm A t ht = B := by rintro _ _ rfl; rfl
    exact haux _ _ hvar
  have hsecB_W : U1.sec (famPiTy A) bTm hbTm ≫ s0WTy Ab Bb = s0WTy A B :=
    s0Comp_wTy (U1.sec (famPiTy A) bTm hbTm) Ab Bb A hsecB_A B hsecB_B
  have hsecB_cod3 : U0.substWk (U1.sec (famPiTy A) bTm hbTm) Ab A hsecB_A ≫ cod3_b = cod3 := by
    dsimp only [cod3_b, cod4_b, cod3, cod4, WSub_b, WSub]
    rw [← P00.Pi_comp (U0.substWk (U1.sec (famPiTy A) bTm hbTm) Ab A hsecB_A)
      (σA := s0WSubPiTy A B) (eq := s0Comp_wSubPiTy (U1.sec (famPiTy A) bTm hbTm) Ab Bb A hsecB_A B hsecB_B)]
    congr 1
    rw [← Category.assoc, substWk_disp, Category.assoc,
      ← Category.assoc (U0.substWk (U1.sec (famPiTy A) bTm hbTm) Ab A hsecB_A),
      substWk_disp, Category.assoc, hsecB_W]
  have happ2_tp : app2 ≫ U0.tp = P00.Pi cod3 := by
    rw [P10.app_tp, ← P00.Pi_comp (U1.sec (famPiTy A) bTm hbTm) (σA := A) (eq := hsecB_A), hsecB_cod3]
  have hW0_mem : s0WTy A B ∈ I.ofType Γ 0 (eW cW eA eB) h0len :=
    wTy_mem_ofType I hW haTy hmaTy hbTm hmbTm
  have hW1_mem : U0.disp A ≫ s0WTy A B ∈
      I.ofType ΓA 0 (eW cW (eA.subst SynthLean.Expr.wk) (eB.subst SynthLean.Expr.wk)) h0len :=
    mem_ofType_wk_eq I h0len h0len A hW0_mem (by
      simp only [eW, SynthLean.Expr.subst, SynthLean.Expr.up, wExpr_subst_wk]; rfl)
  have hSubPi_mem : WSub ∈ I.ofType ΓA 0
      (.pi 0 0 (.el (.app 0 (.univ 0) (eB.subst SynthLean.Expr.wk) (.bvar 0)))
        (eW cW ((eA.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)
          ((eB.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk))) h0len :=
    wSubPiTy_mem_ofType I hW haTy hmaTy hbTm hmbTm rfl rfl rfl rfl
  have hcod4_mem' : cod4 ∈ I.ofType (ΓA.snoc h0len WSub) 0
      (eW cW ((eA.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)
        ((eB.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)) h0len :=
    mem_ofType_wk_eq I h0len h0len WSub hW1_mem (by
      simp only [eW, SynthLean.Expr.subst, SynthLean.Expr.up, wExpr_subst_wk]; rfl)
  have hcod3_mem' : cod3 ∈ I.ofType ΓA 0
      (.pi 0 0 (.pi 0 0 (.el (.app 0 (.univ 0) (eB.subst SynthLean.Expr.wk) (.bvar 0)))
        (eW cW ((eA.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)
          ((eB.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)))
        (eW cW ((eA.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)
          ((eB.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk))) h0len :=
    pi_mem_ofType I h0len h0len WSub cod4 hSubPi_mem hcod4_mem'
  let app3 := P00.app cod3 app2 happ2_tp xTm hxTm
  have happ3_mem : app3 ∈ I.ofTerm Γ 0
      (.app 0
        (.pi 0 0 (.pi 0 0 (.el (.app 0 (.univ 0) (eB.subst SynthLean.Expr.wk) (.bvar 0)))
          (eW cW ((eA.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)
            ((eB.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)))
          (eW cW ((eA.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)
            ((eB.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)))
        (.app 1
          (.pi 0 0 (.el (eA.subst SynthLean.Expr.wk))
            (.pi 0 0 (.pi 0 0 (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0)))
              (eW cW (((eA.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) (.bvar 2)))
              (eW cW (((eA.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) (.bvar 2))))
          (.app 1
            (.pi 1 0 (.pi 0 1 (.el (.bvar 0)) (.univ 0))
              (.pi 0 0 (.el (.bvar 1))
                (.pi 0 0 (.pi 0 0 (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0))) (eWApp cW 3 2)) (eWApp cW 3 2))))
            (.ax cSup (wSupExpr cW)) eA) eB) ea) h0len :=
    app_mem_ofTerm I h0len h0len happ2_tp hxTm hcod3_mem' happ2_mem hmxTm
  -- Step 4: `app4 = app3 fTm`
  let WSub_x : Γ.1 ⟶ U0.Ty := secA ≫ WSub
  let cod4_x : (Γ.snoc h0len WSub_x).1 ⟶ U0.Ty := U0.disp WSub_x ≫ s0WTy A B
  have hsecA_cod4 : U0.substWk secA WSub WSub_x rfl ≫ cod4 = cod4_x := by
    dsimp only [cod4, cod4_x]
    rw [← Category.assoc, substWk_disp, Category.assoc, ← Category.assoc secA, sec_disp, Category.id_comp]
  have happ3_tp : app3 ≫ U0.tp = P00.Pi cod4_x := by
    rw [P00.app_tp, ← P00.Pi_comp secA (σA := WSub_x) (eq := rfl), hsecA_cod4]
  have hcod4_x_mem : cod4_x ∈ I.ofType (Γ.snoc h0len WSub_x) 0
      (eW cW (eA.subst SynthLean.Expr.wk) (eB.subst SynthLean.Expr.wk)) h0len :=
    mem_ofType_wk_eq I h0len h0len WSub_x hW0_mem (by
      simp only [eW, SynthLean.Expr.subst, SynthLean.Expr.up, wExpr_subst_wk]; rfl)
  let app4 := P00.app cod4_x app3 happ3_tp fTm hfTm
  have happ4_mem : app4 ∈ I.ofTerm Γ 0 (eWSup cW cSup eA eB ea ef) h0len :=
    app_mem_ofTerm I h0len h0len happ3_tp hfTm hcod4_x_mem happ3_mem hmfTm
  -- Now β-reduce `app4` to `secF ≫ U0.substWk secA (s0WSubPiTy A B) _ rfl ≫ s0WSup A B`
  have hσ_sup_eq : σ ≫ wSupWitness =
      P11.lam cod1_wk1
        (P10.lam cod2_wk2
          (P00.lam cod3_wk2
            (P00.lam cod4_wk2 (s0WSup A_wk2 B_wk2) (s0WSup_tp A_wk2 B_wk2))
            (P00.lam_tp ..))
          (P00.lam_tp ..))
        (P10.lam_tp ..) := by
    unfold wSupWitness
    rw [← P11.lam_comp σ (σA := wkU0 Γ.1) (eq := (S.homSucc 0 h0lt).comp_wkU σ)]
    have haux1 : ∀ (C₁ C₂ : Γ1.1 ⟶ U1.Ty) (hC : C₁ = C₂)
        (u₁ u₂ : Γ1.1 ⟶ U1.Tm) (hu : u₁ = u₂)
        (hu₁ : u₁ ≫ U1.tp = C₁) (hu₂ : u₂ ≫ U1.tp = C₂),
        P11.lam C₁ u₁ hu₁ = P11.lam C₂ u₂ hu₂ := by rintro _ _ rfl _ _ rfl _ _; rfl
    refine haux1 _ _ hwk1_cod1 _ _ ?_ _ _
    rw [← P10.lam_comp wkσ1 (σA := famPiTy A_wk1) (eq := hwk1_fam)]
    have haux2 : ∀ (C₁ C₂ : Γ2.1 ⟶ U0.Ty) (hC : C₁ = C₂)
        (u₁ u₂ : Γ2.1 ⟶ U0.Tm) (hu : u₁ = u₂)
        (hu₁ : u₁ ≫ U0.tp = C₁) (hu₂ : u₂ ≫ U0.tp = C₂),
        P10.lam C₁ u₁ hu₁ = P10.lam C₂ u₂ hu₂ := by rintro _ _ rfl _ _ rfl _ _; rfl
    refine haux2 _ _ hwk2_cod2 _ _ ?_ _ _
    rw [← P00.lam_comp wkσ2 (σA := A_wk2) (eq := hwk2_A)]
    have haux3 : ∀ (C₁ C₂ : Γ2A.1 ⟶ U0.Ty) (hC : C₁ = C₂)
        (u₁ u₂ : Γ2A.1 ⟶ U0.Tm) (hu : u₁ = u₂)
        (hu₁ : u₁ ≫ U0.tp = C₁) (hu₂ : u₂ ≫ U0.tp = C₂),
        P00.lam C₁ u₁ hu₁ = P00.lam C₂ u₂ hu₂ := by rintro _ _ rfl _ _ rfl _ _; rfl
    refine haux3 _ _ hwk2_cod3 _ _ ?_ _ _
    rw [← P00.lam_comp (U0.substWk wkσ2 WA2 A_wk2 hwk2_A)
      (σA := WSub_wk2) (eq := s0Comp_wSubPiTy wkσ2 WA2 WB2 A_wk2 hwk2_A B_wk2 hwk2_B)]
    have haux4 : ∀ (C₁ C₂ : (Γ2A.snoc h0len WSub_wk2).1 ⟶ U0.Ty) (hC : C₁ = C₂)
        (u₁ u₂ : (Γ2A.snoc h0len WSub_wk2).1 ⟶ U0.Tm) (hu : u₁ = u₂)
        (hu₁ : u₁ ≫ U0.tp = C₁) (hu₂ : u₂ ≫ U0.tp = C₂),
        P00.lam C₁ u₁ hu₁ = P00.lam C₂ u₂ hu₂ := by rintro _ _ rfl _ _ rfl _ _; rfl
    have hwk2_cod4 : U0.substWk (U0.substWk wkσ2 WA2 A_wk2 hwk2_A) (s0WSubPiTy WA2 WB2)
        WSub_wk2 (s0Comp_wSubPiTy wkσ2 WA2 WB2 A_wk2 hwk2_A B_wk2 hwk2_B) ≫
        U0.disp (s0WSubPiTy WA2 WB2) ≫ U0.disp WA2 ≫ WTy2 = cod4_wk2 := by
      dsimp only [cod4_wk2, WSub_wk2]
      rw [← Category.assoc, substWk_disp, Category.assoc,
        ← Category.assoc (U0.substWk wkσ2 WA2 A_wk2 hwk2_A), substWk_disp, Category.assoc, hwk2_W]
    exact haux4 _ _ hwk2_cod4 _ _ (s0Comp_wSup wkσ2 WA2 WB2 A_wk2 hwk2_A B_wk2 hwk2_B) _ _
  have happ1_eq : app1 =
      P10.lam cod2_b
        (P00.lam cod3_b
          (P00.lam cod4_b (s0WSup Ab Bb) (s0WSup_tp Ab Bb))
          (P00.lam_tp ..))
        (P00.lam_tp ..) := by
    have hβ1 : app1 = U1.sec (wkU0 Γ.1) aTy haTy ≫
        P10.lam cod2_wk2 (P00.lam cod3_wk2 (P00.lam cod4_wk2 (s0WSup A_wk2 B_wk2) (s0WSup_tp A_wk2 B_wk2))
          (P00.lam_tp ..)) (P00.lam_tp ..) := by
      have haux : ∀ (f : Γ.1 ⟶ U1.Tm) (hf : f ≫ U1.tp = P11.Pi cod1_wk1)
          (heq : f = P11.lam cod1_wk1 (P10.lam cod2_wk2 (P00.lam cod3_wk2
            (P00.lam cod4_wk2 (s0WSup A_wk2 B_wk2) (s0WSup_tp A_wk2 B_wk2)) (P00.lam_tp ..)) (P00.lam_tp ..))
            (P10.lam_tp ..)),
          P11.app cod1_wk1 f hf aTy haTy = U1.sec (wkU0 Γ.1) aTy haTy ≫
            P10.lam cod2_wk2 (P00.lam cod3_wk2 (P00.lam cod4_wk2 (s0WSup A_wk2 B_wk2) (s0WSup_tp A_wk2 B_wk2))
              (P00.lam_tp ..)) (P00.lam_tp ..) := by
        rintro _ hf rfl; exact P11.app_lam ..
      exact haux (σ ≫ wSupWitness) hσ_sup_tp hσ_sup_eq
    refine hβ1.trans ?_
    rw [← P10.lam_comp (U1.sec (wkU0 Γ.1) aTy haTy) (σA := famPiTy A) (eq := hsecFam)]
    have haux2 : ∀ (C₁ C₂ : Γb.1 ⟶ U0.Ty) (hC : C₁ = C₂)
        (u₁ u₂ : Γb.1 ⟶ U0.Tm) (hu : u₁ = u₂)
        (hu₁ : u₁ ≫ U0.tp = C₁) (hu₂ : u₂ ≫ U0.tp = C₂),
        P10.lam C₁ u₁ hu₁ = P10.lam C₂ u₂ hu₂ := by rintro _ _ rfl _ _ rfl _ _; rfl
    refine haux2 _ _ hwkSec_cod2 _ _ ?_ _ _
    rw [← P00.lam_comp wkSec (σA := Ab) (eq := hwkSec_A)]
    have haux3 : ∀ (C₁ C₂ : ΓbA.1 ⟶ U0.Ty) (hC : C₁ = C₂)
        (u₁ u₂ : ΓbA.1 ⟶ U0.Tm) (hu : u₁ = u₂)
        (hu₁ : u₁ ≫ U0.tp = C₁) (hu₂ : u₂ ≫ U0.tp = C₂),
        P00.lam C₁ u₁ hu₁ = P00.lam C₂ u₂ hu₂ := by rintro _ _ rfl _ _ rfl _ _; rfl
    refine haux3 _ _ hwkSec_cod3 _ _ ?_ _ _
    rw [← P00.lam_comp (U0.substWk wkSec A_wk2 Ab hwkSec_A)
      (σA := WSub_b) (eq := s0Comp_wSubPiTy wkSec A_wk2 B_wk2 Ab hwkSec_A Bb hwkSec_B)]
    have haux4 : ∀ (C₁ C₂ : (ΓbA.snoc h0len WSub_b).1 ⟶ U0.Ty) (hC : C₁ = C₂)
        (u₁ u₂ : (ΓbA.snoc h0len WSub_b).1 ⟶ U0.Tm) (hu : u₁ = u₂)
        (hu₁ : u₁ ≫ U0.tp = C₁) (hu₂ : u₂ ≫ U0.tp = C₂),
        P00.lam C₁ u₁ hu₁ = P00.lam C₂ u₂ hu₂ := by rintro _ _ rfl _ _ rfl _ _; rfl
    have hwkSec_cod4 : U0.substWk (U0.substWk wkSec A_wk2 Ab hwkSec_A) WSub_wk2
        WSub_b (s0Comp_wSubPiTy wkSec A_wk2 B_wk2 Ab hwkSec_A Bb hwkSec_B) ≫ cod4_wk2 = cod4_b := by
      dsimp only [cod4_wk2, cod4_b, WSub_wk2, WSub_b]
      rw [← Category.assoc, substWk_disp, Category.assoc,
        ← Category.assoc (U0.substWk wkSec A_wk2 Ab hwkSec_A), substWk_disp, Category.assoc, hwkSec_W]
    exact haux4 _ _ hwkSec_cod4 _ _ (s0Comp_wSup wkSec A_wk2 B_wk2 Ab hwkSec_A Bb hwkSec_B) _ _
  have happ2_eq : app2 =
      P00.lam cod3 (P00.lam cod4 (s0WSup A B) (s0WSup_tp A B)) (P00.lam_tp ..) := by
    have hβ2 : app2 = U1.sec (famPiTy A) bTm hbTm ≫
        P00.lam cod3_b (P00.lam cod4_b (s0WSup Ab Bb) (s0WSup_tp Ab Bb)) (P00.lam_tp ..) := by
      have haux : ∀ (f : Γ.1 ⟶ U1.Tm) (hf : f ≫ U1.tp = P10.Pi cod2_b)
          (heq : f = P10.lam cod2_b (P00.lam cod3_b (P00.lam cod4_b (s0WSup Ab Bb) (s0WSup_tp Ab Bb))
            (P00.lam_tp ..)) (P00.lam_tp ..)),
          P10.app cod2_b f hf bTm hbTm = U1.sec (famPiTy A) bTm hbTm ≫
            P00.lam cod3_b (P00.lam cod4_b (s0WSup Ab Bb) (s0WSup_tp Ab Bb)) (P00.lam_tp ..) := by
        rintro _ hf rfl; exact P10.app_lam ..
      exact haux app1 happ1_tp happ1_eq
    refine hβ2.trans ?_
    rw [← P00.lam_comp (U1.sec (famPiTy A) bTm hbTm) (σA := A) (eq := hsecB_A)]
    have haux3 : ∀ (C₁ C₂ : ΓA.1 ⟶ U0.Ty) (hC : C₁ = C₂)
        (u₁ u₂ : ΓA.1 ⟶ U0.Tm) (hu : u₁ = u₂)
        (hu₁ : u₁ ≫ U0.tp = C₁) (hu₂ : u₂ ≫ U0.tp = C₂),
        P00.lam C₁ u₁ hu₁ = P00.lam C₂ u₂ hu₂ := by rintro _ _ rfl _ _ rfl _ _; rfl
    refine haux3 _ _ hsecB_cod3 _ _ ?_ _ _
    rw [← P00.lam_comp (U0.substWk (U1.sec (famPiTy A) bTm hbTm) Ab A hsecB_A)
      (σA := WSub) (eq := s0Comp_wSubPiTy (U1.sec (famPiTy A) bTm hbTm) Ab Bb A hsecB_A B hsecB_B)]
    have haux4 : ∀ (C₁ C₂ : (ΓA.snoc h0len WSub).1 ⟶ U0.Ty) (hC : C₁ = C₂)
        (u₁ u₂ : (ΓA.snoc h0len WSub).1 ⟶ U0.Tm) (hu : u₁ = u₂)
        (hu₁ : u₁ ≫ U0.tp = C₁) (hu₂ : u₂ ≫ U0.tp = C₂),
        P00.lam C₁ u₁ hu₁ = P00.lam C₂ u₂ hu₂ := by rintro _ _ rfl _ _ rfl _ _; rfl
    have hsecB_cod4 : U0.substWk (U0.substWk (U1.sec (famPiTy A) bTm hbTm) Ab A hsecB_A) WSub_b
        WSub (s0Comp_wSubPiTy (U1.sec (famPiTy A) bTm hbTm) Ab Bb A hsecB_A B hsecB_B) ≫ cod4_b = cod4 := by
      dsimp only [cod4_b, cod4, WSub_b, WSub]
      rw [← Category.assoc, substWk_disp, Category.assoc,
        ← Category.assoc (U0.substWk (U1.sec (famPiTy A) bTm hbTm) Ab A hsecB_A),
        substWk_disp, Category.assoc, hsecB_W]
    exact haux4 _ _ hsecB_cod4 _ _ (s0Comp_wSup (U1.sec (famPiTy A) bTm hbTm) Ab Bb A hsecB_A B hsecB_B) _ _
  have happ3_eq : app3 =
      P00.lam cod4_x (U0.substWk secA WSub WSub_x rfl ≫ s0WSup A B)
        (by rw [Category.assoc, s0WSup_tp, hsecA_cod4]) := by
    have hβ3 : app3 = secA ≫ P00.lam cod4 (s0WSup A B) (s0WSup_tp A B) := by
      have haux : ∀ (f : Γ.1 ⟶ U0.Tm) (hf : f ≫ U0.tp = P00.Pi cod3)
          (heq : f = P00.lam cod3 (P00.lam cod4 (s0WSup A B) (s0WSup_tp A B)) (P00.lam_tp ..)),
          P00.app cod3 f hf xTm hxTm = secA ≫ P00.lam cod4 (s0WSup A B) (s0WSup_tp A B) := by
        rintro _ hf rfl; exact P00.app_lam ..
      exact haux app2 happ2_tp happ2_eq
    refine hβ3.trans ?_
    rw [← P00.lam_comp secA (σA := WSub_x) (eq := rfl)]
    have haux4 : ∀ (C₁ C₂ : (Γ.snoc h0len WSub_x).1 ⟶ U0.Ty) (hC : C₁ = C₂)
        (u : (Γ.snoc h0len WSub_x).1 ⟶ U0.Tm)
        (hu₁ : u ≫ U0.tp = C₁) (hu₂ : u ≫ U0.tp = C₂),
        P00.lam C₁ u hu₁ = P00.lam C₂ u hu₂ := by rintro _ _ rfl _ _ _; rfl
    exact haux4 _ _ hsecA_cod4 _ _ _
  have happ4_eq : app4 = secF ≫ U0.substWk secA WSub WSub_x rfl ≫ s0WSup A B := by
    have haux : ∀ (f : Γ.1 ⟶ U0.Tm) (hf : f ≫ U0.tp = P00.Pi cod4_x)
        (heq : f = P00.lam cod4_x (U0.substWk secA WSub WSub_x rfl ≫ s0WSup A B)
          (by rw [Category.assoc, s0WSup_tp, hsecA_cod4])),
        P00.app cod4_x f hf fTm hfTm = secF ≫ U0.substWk secA WSub WSub_x rfl ≫ s0WSup A B := by
      rintro _ hf rfl; exact P00.app_lam ..
    exact haux app3 happ3_tp happ3_eq
  rw [← happ4_eq]
  exact happ4_mem

/-! ## Shared Context Tower `WRecCtx` for `W.rec₀` and `W.rec₀_sup` -/

namespace WRecCtx

abbrev W3P : S.CObj := W2.snoc h1len (famPiTy WTy2)
abbrev WA3P : W3P.1 ⟶ U0.Ty := U1.disp (famPiTy WTy2) ≫ WA2
abbrev WB3P : (W3P.snoc h0len WA3P).1 ⟶ U0.Ty :=
  U0.substWk (U1.disp (famPiTy WTy2)) WA2 WA3P rfl ≫ WB2
abbrev WTy3P : W3P.1 ⟶ U0.Ty := s0WTy WA3P WB3P
lemma disp_WTy2_eq : U1.disp (famPiTy WTy2) ≫ WTy2 = WTy3P :=
  s0Comp_wTy (U1.disp (famPiTy WTy2)) WA2 WB2 WA3P rfl WB3P rfl
abbrev WP3P : (W3P.snoc h0len WTy3P).1 ⟶ U0.Ty :=
  famTyOfTm WTy3P (U1.var (famPiTy WTy2))
    ((U1.var_tp _).trans (comp_famPiTy (U1.disp (famPiTy WTy2)) WTy2 WTy3P disp_WTy2_eq))

/-- `U0`-typed aliases for `wSubApp`, `wSubAppSubst`, `wIhPiTy`, `wStepTargetTy`. -/
def s0WSubApp {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U0.Ty) :
    U0.ext (U0.disp (s0WSubPiTy A B) ≫ B) ⟶ U0.Tm :=
  P00.unLam (U0.disp (U0.disp (s0WSubPiTy A B) ≫ B) ≫ U0.disp (s0WSubPiTy A B) ≫ U0.disp A ≫ s0WTy A B)
    (U0.var (s0WSubPiTy A B))
    ((U0.var_tp (s0WSubPiTy A B)).trans (by
      have hpi : U0.disp (s0WSubPiTy A B) ≫ s0WSubPiTy A B =
          P00.Pi (U0.substWk (U0.disp (s0WSubPiTy A B)) B (U0.disp (s0WSubPiTy A B) ≫ B) rfl ≫
            U0.disp B ≫ U0.disp A ≫ s0WTy A B) :=
        (P00.Pi_comp (U0.disp (s0WSubPiTy A B)) (A := B) (σA := U0.disp (s0WSubPiTy A B) ≫ B)
          (B := U0.disp B ≫ U0.disp A ≫ s0WTy A B) (eq := rfl)).symm
      refine hpi.trans (congrArg P00.Pi ?_)
      rw [← Category.assoc, substWk_disp, Category.assoc]))

lemma s0WSubApp_tp {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U0.Ty) :
    s0WSubApp A B ≫ U0.tp =
      U0.disp (U0.disp (s0WSubPiTy A B) ≫ B) ≫ U0.disp (s0WSubPiTy A B) ≫ U0.disp A ≫ s0WTy A B :=
  P00.unLam_tp ..

def s0WSubAppSubst {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U0.Ty) :
    U0.ext (U0.disp (s0WSubPiTy A B) ≫ B) ⟶ U0.ext (s0WTy A B) :=
  U0.substCons
    (U0.disp (U0.disp (s0WSubPiTy A B) ≫ B) ≫ U0.disp (s0WSubPiTy A B) ≫ U0.disp A)
    (s0WTy A B) (s0WSubApp A B) (by rw [s0WSubApp_tp, Category.assoc, Category.assoc])

def s0WIhCodTy {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U0.Ty)
    (P : U0.ext (s0WTy A B) ⟶ U0.Ty) :
    U0.ext (U0.disp (s0WSubPiTy A B) ≫ B) ⟶ U0.Ty :=
  s0WSubAppSubst A B ≫ P

def s0WIhPiTy {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U0.Ty)
    (P : U0.ext (s0WTy A B) ⟶ U0.Ty) :
    U0.ext (s0WSubPiTy A B) ⟶ U0.Ty :=
  P00.Pi (s0WIhCodTy A B P)

def s0WSupSubst {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U0.Ty)
    (P : U0.ext (s0WTy A B) ⟶ U0.Ty) :
    U0.ext (s0WIhPiTy A B P) ⟶ U0.ext (s0WTy A B) :=
  U0.substCons
    (U0.disp (s0WIhPiTy A B P) ≫ U0.disp (s0WSubPiTy A B) ≫ U0.disp A)
    (s0WTy A B)
    (U0.disp (s0WIhPiTy A B P) ≫ s0WSup A B)
    (by rw [Category.assoc, s0WSup_tp, Category.assoc, Category.assoc])

def s0WStepTargetTy {Γ : Ctx.{4}} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U0.Ty)
    (P : U0.ext (s0WTy A B) ⟶ U0.Ty) :
    U0.ext (s0WIhPiTy A B P) ⟶ U0.Ty :=
  s0WSupSubst A B P ≫ P

/-- Step type `∀ (a : A) (f : B a → W A B), (∀ b, P (f b)) → P (W.sup a f)` over `W3P`. -/
abbrev WStep3P : W3P.1 ⟶ U0.Ty :=
  P00.Pi (P00.Pi (P00.Pi (s0WStepTargetTy WA3P WB3P WP3P)))

abbrev W4S : S.CObj := W3P.snoc h0len WStep3P
abbrev WA4S : W4S.1 ⟶ U0.Ty := U0.disp WStep3P ≫ WA3P
abbrev WB4S : (W4S.snoc h0len WA4S).1 ⟶ U0.Ty :=
  U0.substWk (U0.disp WStep3P) WA3P WA4S rfl ≫ WB3P
abbrev WTy4S : W4S.1 ⟶ U0.Ty := s0WTy WA4S WB4S
lemma disp_WTy3P_eq : U0.disp WStep3P ≫ WTy3P = WTy4S :=
  s0Comp_wTy (U0.disp WStep3P) WA3P WB3P WA4S rfl WB4S rfl
abbrev WP4S : (W4S.snoc h0len WTy4S).1 ⟶ U0.Ty :=
  U0.substWk (U0.disp WStep3P) WTy3P WTy4S disp_WTy3P_eq ≫ WP3P

/-- Naturality of `s0WSubAppSubst`, `s0WIhPiTy`, `s0WStepTargetTy`, and `WStep` along any `σ`. -/
lemma s0Comp_wSubAppSubst {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U0.Ty)
    (A' : Δ ⟶ U0.Ty) (hA : σ ≫ A = A')
    (B' : U0.ext A' ⟶ U0.Ty) (hB : U0.substWk σ A A' hA ≫ B = B') :
    let σA := U0.substWk σ A A' hA
    let σF := U0.substWk σA (s0WSubPiTy A B) (s0WSubPiTy A' B') (s0Comp_wSubPiTy σ A B A' hA B' hB)
    let σB := U0.substWk σF (U0.disp (s0WSubPiTy A B) ≫ B) (U0.disp (s0WSubPiTy A' B') ≫ B')
      (by rw [← Category.assoc, substWk_disp, Category.assoc, hB])
    σB ≫ s0WSubAppSubst A B = s0WSubAppSubst A' B' ≫ U0.substWk σ (s0WTy A B) (s0WTy A' B') (s0Comp_wTy σ A B A' hA B' hB) := by
  subst hA; subst hB
  dsimp only [s0WSubAppSubst]
  apply (U0.disp_pullback (s0WTy A B)).hom_ext
  · rw [Category.assoc, substCons_var, Category.assoc, substWk_var, substCons_var]
    dsimp only [s0WSubApp]
    rw [← P00.unLam_comp (σ := U0.substWk (U0.substWk σ A (σ ≫ A) rfl) (s0WSubPiTy A B)
        (s0WSubPiTy (σ ≫ A) (U0.substWk σ A (σ ≫ A) rfl ≫ B))
        (s0Comp_wSubPiTy σ A B (σ ≫ A) rfl (U0.substWk σ A (σ ≫ A) rfl ≫ B) rfl))
      (σA := U0.disp (s0WSubPiTy (σ ≫ A) (U0.substWk σ A (σ ≫ A) rfl ≫ B)) ≫ U0.substWk σ A (σ ≫ A) rfl ≫ B)
      (eq := by rw [← Category.assoc, substWk_disp, Category.assoc])]
    have haux : ∀ (C₁ C₂ : U0.ext (U0.disp (s0WSubPiTy (σ ≫ A) (U0.substWk σ A (σ ≫ A) rfl ≫ B)) ≫
          U0.substWk σ A (σ ≫ A) rfl ≫ B) ⟶ U0.Ty) (hC : C₁ = C₂)
        (f₁ f₂ : U0.ext (s0WSubPiTy (σ ≫ A) (U0.substWk σ A (σ ≫ A) rfl ≫ B)) ⟶ U0.Tm) (hf : f₁ = f₂)
        (hf₁ : f₁ ≫ U0.tp = P00.Pi C₁) (hf₂ : f₂ ≫ U0.tp = P00.Pi C₂),
        P00.unLam C₁ f₁ hf₁ = P00.unLam C₂ f₂ hf₂ := by rintro _ _ rfl _ _ rfl _ _; rfl
    refine haux _ _ ?_ _ _ (substWk_var ..) _ _
    refine (Category.assoc ..).symm.trans ?_
    rw [substWk_disp, Category.assoc]
    congr 1
    refine (Category.assoc ..).symm.trans ?_
    rw [substWk_disp, Category.assoc]
    congr 1
    refine (Category.assoc ..).symm.trans ?_
    rw [substWk_disp, Category.assoc, s0Comp_wTy σ A B (σ ≫ A) rfl (U0.substWk σ A (σ ≫ A) rfl ≫ B) rfl]
  · rw [Category.assoc, substCons_disp]
    symm
    refine (Category.assoc (obj := Ctx) ..).trans ((congrArg (_ ≫ ·) (substWk_disp ..)).trans ?_)
    refine (Category.assoc (obj := Ctx) ..).symm.trans ((congrArg (· ≫ σ) (substCons_disp ..)).trans ?_)
    symm
    refine (Category.assoc (obj := Ctx) ..).symm.trans ?_
    rw [substWk_disp, Category.assoc]
    refine Eq.trans ?_ (Category.assoc (obj := Ctx) ..).symm
    refine congrArg (U0.disp _ ≫ ·) ?_
    refine (Category.assoc (obj := Ctx) ..).symm.trans ?_
    rw [substWk_disp, Category.assoc]
    refine Eq.trans ?_ (Category.assoc (obj := Ctx) ..).symm
    refine congrArg (U0.disp _ ≫ ·) ?_
    exact substWk_disp ..

lemma s0Comp_wIhPiTy {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U0.Ty)
    (P : U0.ext (s0WTy A B) ⟶ U0.Ty)
    (A' : Δ ⟶ U0.Ty) (hA : σ ≫ A = A')
    (B' : U0.ext A' ⟶ U0.Ty) (hB : U0.substWk σ A A' hA ≫ B = B')
    (P' : U0.ext (s0WTy A' B') ⟶ U0.Ty)
    (hP : U0.substWk σ (s0WTy A B) (s0WTy A' B') (s0Comp_wTy σ A B A' hA B' hB) ≫ P = P') :
    U0.substWk (U0.substWk σ A A' hA) (s0WSubPiTy A B) (s0WSubPiTy A' B')
        (s0Comp_wSubPiTy σ A B A' hA B' hB) ≫ s0WIhPiTy A B P =
      s0WIhPiTy A' B' P' := by
  subst hA; subst hB; subst hP
  dsimp only [s0WIhPiTy, s0WIhCodTy]
  rw [← P00.Pi_comp (U0.substWk (U0.substWk σ A (σ ≫ A) rfl) (s0WSubPiTy A B) _
      (s0Comp_wSubPiTy σ A B (σ ≫ A) rfl _ rfl))
    (σA := U0.disp (s0WSubPiTy (σ ≫ A) _) ≫ U0.substWk σ A (σ ≫ A) rfl ≫ B)
    (eq := by rw [← Category.assoc, substWk_disp, Category.assoc])]
  congr 1
  exact (Category.assoc ..).symm.trans
    ((congrArg (· ≫ P) (s0Comp_wSubAppSubst σ A B (σ ≫ A) rfl _ rfl)).trans (Category.assoc ..))

lemma s0Comp_wStepTargetTy {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U0.Ty)
    (P : U0.ext (s0WTy A B) ⟶ U0.Ty)
    (A' : Δ ⟶ U0.Ty) (hA : σ ≫ A = A')
    (B' : U0.ext A' ⟶ U0.Ty) (hB : U0.substWk σ A A' hA ≫ B = B')
    (P' : U0.ext (s0WTy A' B') ⟶ U0.Ty)
    (hP : U0.substWk σ (s0WTy A B) (s0WTy A' B') (s0Comp_wTy σ A B A' hA B' hB) ≫ P = P') :
    let σA := U0.substWk σ A A' hA
    let σF := U0.substWk σA (s0WSubPiTy A B) (s0WSubPiTy A' B') (s0Comp_wSubPiTy σ A B A' hA B' hB)
    let σIh := U0.substWk σF (s0WIhPiTy A B P) (s0WIhPiTy A' B' P') (s0Comp_wIhPiTy σ A B P A' hA B' hB P' hP)
    σIh ≫ s0WStepTargetTy A B P = s0WStepTargetTy A' B' P' := by
  subst hA; subst hB; subst hP
  intro σA σF σIh
  dsimp only [s0WStepTargetTy, s0WSupSubst]
  refine (Category.assoc σIh _ P).symm.trans ((congrArg (· ≫ P) ?_).trans (Category.assoc _ _ P))
  apply (U0.disp_pullback (s0WTy A B)).hom_ext
  · rw [Category.assoc, substCons_var, Category.assoc, substWk_var, substCons_var,
      ← Category.assoc, substWk_disp, Category.assoc, s0Comp_wSup σ A B (σ ≫ A) rfl _ rfl]
  · rw [Category.assoc, substCons_disp]
    symm
    refine (Category.assoc (obj := Ctx) ..).trans ((congrArg (_ ≫ ·) (substWk_disp ..)).trans ?_)
    refine (Category.assoc (obj := Ctx) ..).symm.trans ((congrArg (· ≫ σ) (substCons_disp ..)).trans ?_)
    symm
    refine (Category.assoc (obj := Ctx) ..).symm.trans ?_
    rw [substWk_disp, Category.assoc]
    refine Eq.trans ?_ (Category.assoc (obj := Ctx) ..).symm
    refine congrArg (U0.disp _ ≫ ·) ?_
    refine (Category.assoc (obj := Ctx) ..).symm.trans ?_
    rw [substWk_disp, Category.assoc]
    refine Eq.trans ?_ (Category.assoc (obj := Ctx) ..).symm
    refine congrArg (U0.disp _ ≫ ·) ?_
    exact substWk_disp ..

lemma disp_WStep3P_eq :
    U0.disp WStep3P ≫ WStep3P = P00.Pi (P00.Pi (P00.Pi (s0WStepTargetTy WA4S WB4S WP4S))) := by
  dsimp only [WStep3P]
  rw [← P00.Pi_comp (U0.disp WStep3P) (σA := WA4S) (eq := rfl)]
  congr 1
  rw [← P00.Pi_comp (U0.substWk (U0.disp WStep3P) WA3P WA4S rfl)
    (σA := s0WSubPiTy WA4S WB4S) (eq := s0Comp_wSubPiTy (U0.disp WStep3P) WA3P WB3P WA4S rfl WB4S rfl)]
  congr 1
  rw [← P00.Pi_comp
    (U0.substWk (U0.substWk (U0.disp WStep3P) WA3P WA4S rfl) (s0WSubPiTy WA3P WB3P) (s0WSubPiTy WA4S WB4S)
      (s0Comp_wSubPiTy (U0.disp WStep3P) WA3P WB3P WA4S rfl WB4S rfl))
    (σA := s0WIhPiTy WA4S WB4S WP4S)
    (eq := s0Comp_wIhPiTy (U0.disp WStep3P) WA3P WB3P WP3P WA4S rfl WB4S rfl WP4S rfl)]
  congr 1
  exact s0Comp_wStepTargetTy (U0.disp WStep3P) WA3P WB3P WP3P WA4S rfl WB4S rfl WP4S rfl

/-- Uncurried step term `s a f ih : P (W.sup a f)` over `U0.ext (s0WIhPiTy WA4S WB4S WP4S)`. -/
def sUncurry : U0.ext (s0WIhPiTy WA4S WB4S WP4S) ⟶ U0.Tm :=
  let s1 := P00.unLam (P00.Pi (P00.Pi (s0WStepTargetTy WA4S WB4S WP4S)))
    (U0.var WStep3P) ((U0.var_tp WStep3P).trans disp_WStep3P_eq)
  let s2 := P00.unLam (P00.Pi (s0WStepTargetTy WA4S WB4S WP4S)) s1 (P00.unLam_tp ..)
  P00.unLam (s0WStepTargetTy WA4S WB4S WP4S) s2 (P00.unLam_tp ..)

lemma sUncurry_tp : sUncurry ≫ U0.tp = s0WStepTargetTy WA4S WB4S WP4S :=
  P00.unLam_tp ..

end WRecCtx

/-! ## 3. `W.rec₀` Witness & `Interpretation.ofType` Bridge -/

/-- Closed semantic witness for `HoTT0.W.rec₀` in `SetModel.uHomSeq`. -/
def wRecWitness : W0.1 ⟶ U1.Tm :=
  P11.lam (P11.Pi (P10.Pi (P00.Pi (P00.Pi WRecCtx.WP4S))))
    (P11.lam (P10.Pi (P00.Pi (P00.Pi WRecCtx.WP4S)))
      (P10.lam (P00.Pi (P00.Pi WRecCtx.WP4S))
        (P00.lam (P00.Pi WRecCtx.WP4S)
          (P00.lam WRecCtx.WP4S
            (wRec WRecCtx.WA4S WRecCtx.WB4S WRecCtx.WP4S WRecCtx.sUncurry WRecCtx.sUncurry_tp)
            (wRec_tp WRecCtx.WA4S WRecCtx.WB4S WRecCtx.WP4S WRecCtx.sUncurry WRecCtx.sUncurry_tp))
          (P00.lam_tp ..))
        (P00.lam_tp ..))
      (P10.lam_tp ..))
    (P11.lam_tp ..)

lemma wRecWitness_tp :
    wRecWitness ≫ U1.tp = P11.Pi (P11.Pi (P10.Pi (P00.Pi (P00.Pi WRecCtx.WP4S)))) :=
  P11.lam_tp ..

/-- Syntactic normal-form type of `HoTT0.W.rec₀`. -/
def wRecExpr {χ : Type*} (cW cSup : χ) : SynthLean.Expr χ :=
  -- Context indices inside `s`:
  -- W1: A=0
  -- W2: A=1, B=0
  -- W3P: A=2, B=1, P=0
  -- W3P.a: A=3, B=2, P=1, a=0
  -- W3P.a.f: A=4, B=3, P=2, a=1, f=0
  -- W3P.a.f.b: A=5, B=4, P=3, a=2, f=1, b=0
  -- W3P.a.f.ih: A=5, B=4, P=3, a=2, f=1, ih=0
  -- W4S: A=3, B=2, P=1, s=0
  -- W4S.w: A=4, B=3, P=2, s=1, w=0
  let eSubPi : SynthLean.Expr χ :=
    .pi 0 0 (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0))) (eWApp cW 4 3)
  let eIhPi : SynthLean.Expr χ :=
    .pi 0 0 (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 1)))
      (.el (.app 0 (.univ 0) (.bvar 3) (.app 0 (eWApp cW 6 5) (.bvar 1) (.bvar 0))))
  let eStepTarget : SynthLean.Expr χ :=
    .el (.app 0 (.univ 0) (.bvar 3)
      (eWSup cW cSup (.bvar 5) (.bvar 4) (.bvar 2) (.bvar 1)))
  let eStep : SynthLean.Expr χ :=
    .pi 0 0 (.el (.bvar 2)) (.pi 0 0 eSubPi (.pi 0 0 eIhPi eStepTarget))
  .pi 1 1 (.univ 0)
    (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0))
      (.pi 1 0 (.pi 0 1 (eWApp cW 1 0) (.univ 0))
        (.pi 0 0 eStep
          (.pi 0 0 (eWApp cW 3 2) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0)))))))

set_option backward.isDefEq.respectTransparency false in
lemma wStep3P_codomains_mem {χ : Type*} (I : Interpretation χ S)
    {cW cSup : χ}
    (hW : I.ax cW 1 h1len = some wWitness)
    (hSup : I.ax cSup 1 h1len = some wSupWitness) :
    let eSubPi : SynthLean.Expr χ :=
      .pi 0 0 (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0))) (eWApp cW 4 3)
    let eIhPi : SynthLean.Expr χ :=
      .pi 0 0 (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 1)))
        (.el (.app 0 (.univ 0) (.bvar 3) (.app 0 (eWApp cW 6 5) (.bvar 1) (.bvar 0))))
    let eStepTarget : SynthLean.Expr χ :=
      .el (.app 0 (.univ 0) (.bvar 3)
        (eWSup cW cSup (.bvar 5) (.bvar 4) (.bvar 2) (.bvar 1)))
    let W3P_a : S.CObj := WRecCtx.W3P.snoc h0len WRecCtx.WA3P
    let WSub3P : W3P_a.1 ⟶ U0.Ty := s0WSubPiTy WRecCtx.WA3P WRecCtx.WB3P
    let W3P_f : S.CObj := W3P_a.snoc h0len WSub3P
    let WIh3P : W3P_f.1 ⟶ U0.Ty := WRecCtx.s0WIhPiTy WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P
    let W3P_ih : S.CObj := W3P_f.snoc h0len WIh3P
    (WRecCtx.WStep3P ∈
      I.ofType WRecCtx.W3P 0
        (.pi 0 0 (.el (.bvar 2)) (.pi 0 0 eSubPi (.pi 0 0 eIhPi eStepTarget))) h0len) ∧
    (P00.Pi (P00.Pi (WRecCtx.s0WStepTargetTy WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P)) ∈
      I.ofType W3P_a 0 (.pi 0 0 eSubPi (.pi 0 0 eIhPi eStepTarget)) h0len) ∧
    (P00.Pi (WRecCtx.s0WStepTargetTy WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P) ∈
      I.ofType W3P_f 0 (.pi 0 0 eIhPi eStepTarget) h0len) ∧
    (WRecCtx.s0WStepTargetTy WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P ∈
      I.ofType W3P_ih 0 eStepTarget h0len) := by
  intro eSubPi eIhPi eStepTarget W3P_a WSub3P W3P_f WIh3P W3P_ih
  -- Variables in W3P (A=2, B=1, P=0)
  have hvA1 : U1.var (wkU0 W0.1) ∈ I.ofTerm W1 1 (.bvar 0) h1len := bvar_zero_mem I h1len (wkU0 W0.1)
  have hvA2 : U1.disp WFam1 ≫ U1.var (wkU0 W0.1) ∈ I.ofTerm W2 1 (.bvar 1) h1len :=
    bvar_succ_mem I h1len h1len WFam1 hvA1
  have hvB2 : U1.var WFam1 ∈ I.ofTerm W2 1 (.bvar 0) h1len := bvar_zero_mem I h1len WFam1
  have hvA3 : U1.disp (famPiTy WTy2) ≫ U1.disp WFam1 ≫ U1.var (wkU0 W0.1) ∈
      I.ofTerm WRecCtx.W3P 1 (.bvar 2) h1len :=
    bvar_succ_mem I h1len h1len (famPiTy WTy2) hvA2
  have hvB3 : U1.disp (famPiTy WTy2) ≫ U1.var WFam1 ∈
      I.ofTerm WRecCtx.W3P 1 (.bvar 1) h1len :=
    bvar_succ_mem I h1len h1len (famPiTy WTy2) hvB2
  have hvP3 : U1.var (famPiTy WTy2) ∈ I.ofTerm WRecCtx.W3P 1 (.bvar 0) h1len :=
    bvar_zero_mem I h1len (famPiTy WTy2)
  have hvA3_tp : (U1.disp (famPiTy WTy2) ≫ U1.disp WFam1 ≫ U1.var (wkU0 W0.1)) ≫ U1.tp =
      wkU0 WRecCtx.W3P.1 :=
    (Category.assoc ..).trans <|
      (congrArg (U1.disp (famPiTy WTy2) ≫ ·)
        ((Category.assoc ..).trans <|
          (congrArg (U1.disp WFam1 ≫ ·) ((U1.var_tp _).trans ((S.homSucc 0 h0lt).comp_wkU _))).trans
            ((S.homSucc 0 h0lt).comp_wkU _))).trans
        ((S.homSucc 0 h0lt).comp_wkU _)
  have hWA3P_el : S.el h0lt (U1.disp (famPiTy WTy2) ≫ U1.disp WFam1 ≫ U1.var (wkU0 W0.1)) hvA3_tp =
      WRecCtx.WA3P := by
    rw [← S.comp_el h0lt (U1.disp (famPiTy WTy2)), ← S.comp_el h0lt (U1.disp WFam1)]; rfl
  have hvB3_tp : (U1.disp (famPiTy WTy2) ≫ U1.var WFam1) ≫ U1.tp = famPiTy WRecCtx.WA3P := by
    rw [Category.assoc, U1.var_tp, comp_famPiTy (U1.disp WFam1) WA1 WA2 rfl,
      comp_famPiTy (U1.disp (famPiTy WTy2)) WA2 WRecCtx.WA3P rfl]
  have hWB3P_eq : famTyOfTm WRecCtx.WA3P (U1.disp (famPiTy WTy2) ≫ U1.var WFam1) hvB3_tp =
      WRecCtx.WB3P :=
    (comp_famTyOfTm (U1.disp (famPiTy WTy2)) WA2 WRecCtx.WA3P rfl (U1.var WFam1) _).symm
  have hA3_mem : WRecCtx.WA3P ∈ I.ofType WRecCtx.W3P 0 (.el (.bvar 2)) h0len :=
    hWA3P_el ▸ el_mem_ofType I hvA3_tp hvA3
  -- Context W3P_a = W3P.snoc WA3P (A=3, B=2, P=1, a=0)
  have hSub3P_mem : WSub3P ∈ I.ofType W3P_a 0 eSubPi h0len := by
    have haux : ∀ (A' : WRecCtx.W3P.1 ⟶ U0.Ty) (hA' : A' = WRecCtx.WA3P)
        (hb' : (U1.disp (famPiTy WTy2) ≫ U1.var WFam1) ≫ U1.tp = famPiTy A')
        (hB' : famTyOfTm A' (U1.disp (famPiTy WTy2) ≫ U1.var WFam1) hb' =
          U0.substWk (U1.disp (famPiTy WTy2)) WA2 A' (by rw [hA']) ≫ WB2),
        (s0WSubPiTy A' (famTyOfTm A' (U1.disp (famPiTy WTy2) ≫ U1.var WFam1) hb') ∈
          I.ofType (WRecCtx.W3P.snoc h0len A') 0 eSubPi h0len) →
        (WSub3P ∈ I.ofType W3P_a 0 eSubPi h0len) := by
      rintro _ rfl _ hB' h; dsimp only [WSub3P, WRecCtx.WB3P]; rwa [← hB']
    refine haux _ hWA3P_el (by rw [hWA3P_el]; exact hvB3_tp)
      (by
        have h : ∀ (A' : WRecCtx.W3P.1 ⟶ U0.Ty) (hA' : A' = WRecCtx.WA3P)
            (hb' : (U1.disp (famPiTy WTy2) ≫ U1.var WFam1) ≫ U1.tp = famPiTy A'),
            famTyOfTm A' (U1.disp (famPiTy WTy2) ≫ U1.var WFam1) hb' =
              U0.substWk (U1.disp (famPiTy WTy2)) WA2 A' (by rw [hA']) ≫ WB2 := by
          rintro _ rfl _; exact hWB3P_eq
        exact h _ hWA3P_el _) ?_
    exact wSubPiTy_mem_ofType I hW hvA3_tp hvA3 _ hvB3 rfl rfl rfl rfl
  -- Context W3P_f = W3P_a.snoc WSub3P (A=4, B=3, P=2, a=1, f=0)
  let WBa_f : W3P_f.1 ⟶ U0.Ty := U0.disp WSub3P ≫ WRecCtx.WB3P
  -- Membership of `WBa_f` in `W3P_f`
  have hB3_mem : WRecCtx.WB3P ∈ I.ofType W3P_a 0 (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0))) h0len := by
    have hmb1 : U0.disp WRecCtx.WA3P ≫ U1.disp (famPiTy WTy2) ≫ U1.var WFam1 ∈
        I.ofTerm W3P_a 1 (.bvar 2) h1len :=
      mem_ofTerm_wk I h0len (X := WRecCtx.WA3P) hvB3
    have hb1_tp : (U0.disp WRecCtx.WA3P ≫ U1.disp (famPiTy WTy2) ≫ U1.var WFam1) ≫ U1.tp =
        famPiTy (U0.disp WRecCtx.WA3P ≫ WRecCtx.WA3P) :=
      (Category.assoc ..).trans ((congrArg (U0.disp WRecCtx.WA3P ≫ ·) hvB3_tp).trans
        (comp_famPiTy (U0.disp WRecCtx.WA3P) WRecCtx.WA3P _ rfl))
    have hB_eq : U0.sec (U0.disp WRecCtx.WA3P ≫ WRecCtx.WA3P) (U0.var WRecCtx.WA3P) (U0.var_tp WRecCtx.WA3P) ≫
        famTyOfTm (U0.disp WRecCtx.WA3P ≫ WRecCtx.WA3P)
          (U0.disp WRecCtx.WA3P ≫ U1.disp (famPiTy WTy2) ≫ U1.var WFam1) hb1_tp = WRecCtx.WB3P := by
      have hcomp := comp_famTyOfTm (U0.disp WRecCtx.WA3P) WRecCtx.WA3P
        (U0.disp WRecCtx.WA3P ≫ WRecCtx.WA3P) rfl (U1.disp (famPiTy WTy2) ≫ U1.var WFam1) hvB3_tp
      have hsec_wk : U0.sec (U0.disp WRecCtx.WA3P ≫ WRecCtx.WA3P) (U0.var WRecCtx.WA3P) (U0.var_tp WRecCtx.WA3P) ≫
          U0.substWk (U0.disp WRecCtx.WA3P) WRecCtx.WA3P (U0.disp WRecCtx.WA3P ≫ WRecCtx.WA3P) rfl =
          𝟙 W3P_a.1 := by
        apply (U0.disp_pullback WRecCtx.WA3P).hom_ext
        · rw [Category.assoc, substWk_var, sec_var]; exact (Category.id_comp _).symm
        · rw [Category.assoc, substWk_disp, ← Category.assoc, sec_disp]; rfl
      rw [← hcomp, ← Category.assoc, hsec_wk]
      exact (Category.id_comp _).trans hWB3P_eq
    exact hB_eq ▸ famApp_mem_ofType I (Γ := W3P_a) (U0.disp WRecCtx.WA3P ≫ WRecCtx.WA3P)
      hb1_tp hmb1 (U0.var_tp WRecCtx.WA3P) (bvar_zero_mem I h0len WRecCtx.WA3P)
  have hWBa_f_mem : WBa_f ∈ I.ofType W3P_f 0 (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 1))) h0len :=
    mem_ofType_wk_eq I h0len h0len WSub3P hB3_mem rfl
  -- Context W3P_b = W3P_f.snoc WBa_f (A=5, B=4, P=3, a=2, f=1, b=0)
  let W3P_b : S.CObj := W3P_f.snoc h0len WBa_f
  have hW3_mem : WRecCtx.WTy3P ∈ I.ofType WRecCtx.W3P 0 (eWApp cW 2 1) h0len := by
    have haux : ∀ (A' : WRecCtx.W3P.1 ⟶ U0.Ty) (hA' : A' = WRecCtx.WA3P)
        (hb' : (U1.disp (famPiTy WTy2) ≫ U1.var WFam1) ≫ U1.tp = famPiTy A')
        (hB' : famTyOfTm A' (U1.disp (famPiTy WTy2) ≫ U1.var WFam1) hb' =
          U0.substWk (U1.disp (famPiTy WTy2)) WA2 A' (by rw [hA']) ≫ WB2),
        s0WTy A' (famTyOfTm A' (U1.disp (famPiTy WTy2) ≫ U1.var WFam1) hb') = WRecCtx.WTy3P := by
      rintro _ rfl _ hB'; dsimp only [WRecCtx.WTy3P, WRecCtx.WB3P]; rw [hB']
    rw [← haux _ hWA3P_el (by rw [hWA3P_el]; exact hvB3_tp) (by
      have h : ∀ (A' : WRecCtx.W3P.1 ⟶ U0.Ty) (hA' : A' = WRecCtx.WA3P)
          (hb' : (U1.disp (famPiTy WTy2) ≫ U1.var WFam1) ≫ U1.tp = famPiTy A'),
          famTyOfTm A' (U1.disp (famPiTy WTy2) ≫ U1.var WFam1) hb' =
            U0.substWk (U1.disp (famPiTy WTy2)) WA2 A' (by rw [hA']) ≫ WB2 := by
        rintro _ rfl _; exact hWB3P_eq
      exact h _ hWA3P_el _)]
    exact wTy_mem_ofType I hW hvA3_tp hvA3 _ hvB3
  have hW_a_mem : U0.disp WRecCtx.WA3P ≫ WRecCtx.WTy3P ∈ I.ofType W3P_a 0 (eWApp cW 3 2) h0len :=
    mem_ofType_wk_eq I h0len h0len WRecCtx.WA3P hW3_mem (eWApp_subst_wk cW 2 1)
  have hW_f_mem : U0.disp WSub3P ≫ U0.disp WRecCtx.WA3P ≫ WRecCtx.WTy3P ∈ I.ofType W3P_f 0 (eWApp cW 4 3) h0len :=
    mem_ofType_wk_eq I h0len h0len WSub3P hW_a_mem (eWApp_subst_wk cW 3 2)
  have hW_b_mem : U0.disp WBa_f ≫ U0.disp WSub3P ≫ U0.disp WRecCtx.WA3P ≫ WRecCtx.WTy3P ∈
      I.ofType W3P_b 0 (eWApp cW 5 4) h0len :=
    mem_ofType_wk_eq I h0len h0len WBa_f hW_f_mem (eWApp_subst_wk cW 4 3)
  -- Membership of `s0WSubApp WA3P WB3P` (`f b`) in `W3P_b`
  have hfb_mem : WRecCtx.s0WSubApp WRecCtx.WA3P WRecCtx.WB3P ∈
      I.ofTerm W3P_b 0 (.app 0 (eWApp cW 6 5) (.bvar 1) (.bvar 0)) h0len := by
    have hf_b : U0.disp WBa_f ≫ U0.var WSub3P ∈ I.ofTerm W3P_b 0 (.bvar 1) h0len :=
      bvar_succ_mem I h0len h0len WBa_f (bvar_zero_mem I h0len WSub3P)
    have hb_b : U0.var WBa_f ∈ I.ofTerm W3P_b 0 (.bvar 0) h0len := bvar_zero_mem I h0len WBa_f
    let WBa_b : W3P_b.1 ⟶ U0.Ty := U0.disp WBa_f ≫ WBa_f
    have hcod_b_mem : U0.disp WBa_b ≫ U0.disp WBa_f ≫ U0.disp WSub3P ≫
        U0.disp WRecCtx.WA3P ≫ WRecCtx.WTy3P ∈
        I.ofType (W3P_b.snoc h0len WBa_b) 0 (eWApp cW 6 5) h0len :=
      mem_ofType_wk_eq I h0len h0len WBa_b hW_b_mem (eWApp_subst_wk cW 5 4)
    have hfb_tp : (U0.disp WBa_f ≫ U0.var WSub3P) ≫ U0.tp =
        P00.Pi (U0.disp WBa_b ≫ U0.disp WBa_f ≫ U0.disp WSub3P ≫
          U0.disp WRecCtx.WA3P ≫ WRecCtx.WTy3P) := by
      rw [Category.assoc, U0.var_tp, ← Category.assoc]
      have hpi := (P00.Pi_comp (U0.disp WBa_f ≫ U0.disp WSub3P) (A := WRecCtx.WB3P) (σA := WBa_b)
        (B := U0.disp WRecCtx.WB3P ≫ U0.disp WRecCtx.WA3P ≫ WRecCtx.WTy3P)
        (eq := by dsimp only [WBa_b, WBa_f]; rw [Category.assoc])).symm
      refine hpi.trans (congrArg P00.Pi ?_)
      rw [← Category.assoc, substWk_disp, Category.assoc, Category.assoc]
    have happ_eq : P00.app
        (U0.disp WBa_b ≫ U0.disp WBa_f ≫ U0.disp WSub3P ≫
          U0.disp WRecCtx.WA3P ≫ WRecCtx.WTy3P)
        (U0.disp WBa_f ≫ U0.var WSub3P) hfb_tp (U0.var WBa_f) (U0.var_tp WBa_f) =
        WRecCtx.s0WSubApp WRecCtx.WA3P WRecCtx.WB3P := by
      dsimp only [WRecCtx.s0WSubApp, PolymorphicPi.app]
      have hu := P00.unLam_comp (σ := U0.disp WBa_f)
        (B := U0.disp WBa_f ≫ U0.disp WSub3P ≫ U0.disp WRecCtx.WA3P ≫ WRecCtx.WTy3P)
        (f := U0.var WSub3P)
        (f_tp := (U0.var_tp WSub3P).trans (by
          have hpi := (P00.Pi_comp (U0.disp WSub3P) (A := WRecCtx.WB3P) (σA := WBa_f)
            (B := U0.disp WRecCtx.WB3P ≫ U0.disp WRecCtx.WA3P ≫ WRecCtx.WTy3P) (eq := rfl)).symm
          refine hpi.trans (congrArg P00.Pi ?_)
          rw [← Category.assoc, substWk_disp, Category.assoc]))
        (σA := WBa_b) (eq := rfl)
      have hsec_wk : U0.sec WBa_b (U0.var WBa_f) (U0.var_tp WBa_f) ≫
          U0.substWk (U0.disp WBa_f) WBa_f WBa_b rfl = 𝟙 W3P_b.1 := by
        apply (U0.disp_pullback WBa_f).hom_ext
        · rw [Category.assoc, substWk_var, sec_var]; exact (Category.id_comp _).symm
        · rw [Category.assoc, substWk_disp, ← Category.assoc, sec_disp]
      have haux : ∀ (C₁ C₂ : (W3P_b.snoc h0len WBa_b).1 ⟶ U0.Ty) (hC : C₁ = C₂)
          (f : W3P_b.1 ⟶ U0.Tm) (hf₁ : f ≫ U0.tp = P00.Pi C₁) (hf₂ : f ≫ U0.tp = P00.Pi C₂),
          P00.unLam C₁ f hf₁ = P00.unLam C₂ f hf₂ := by rintro _ _ rfl _ _ _; rfl
      have hC_eq : U0.substWk (U0.disp WBa_f) WBa_f WBa_b rfl ≫
          U0.disp WBa_f ≫ U0.disp WSub3P ≫ U0.disp WRecCtx.WA3P ≫ WRecCtx.WTy3P =
          U0.disp WBa_b ≫ U0.disp WBa_f ≫ U0.disp WSub3P ≫
            U0.disp WRecCtx.WA3P ≫ WRecCtx.WTy3P := by
        rw [← Category.assoc, substWk_disp, Category.assoc]
      have hun := (haux _ _ hC_eq.symm (U0.disp WBa_f ≫ U0.var WSub3P) hfb_tp _).trans hu
      rw [hun, ← Category.assoc, hsec_wk, Category.id_comp]
    rw [← happ_eq]
    exact app_mem_ofTerm I h0len h0len hfb_tp (U0.var_tp WBa_f) hcod_b_mem hf_b hb_b
  -- Membership of `s0WIhCodTy` (`P (f b)`) in `W3P_b`
  have hvP_b : U0.disp WBa_f ≫ U0.disp WSub3P ≫ U0.disp WRecCtx.WA3P ≫ U1.var (famPiTy WTy2) ∈
      I.ofTerm W3P_b 1 (.bvar 3) h1len :=
    mem_ofTerm_wk I h0len (X := WBa_f)
      (mem_ofTerm_wk I h0len (X := WSub3P)
        (mem_ofTerm_wk I h0len (X := WRecCtx.WA3P) hvP3))
  let W_b : W3P_b.1 ⟶ U0.Ty := U0.disp WBa_f ≫ U0.disp WSub3P ≫ U0.disp WRecCtx.WA3P ≫ WRecCtx.WTy3P
  have hvP_b_tp : (U0.disp WBa_f ≫ U0.disp WSub3P ≫ U0.disp WRecCtx.WA3P ≫ U1.var (famPiTy WTy2)) ≫
      U1.tp = famPiTy W_b := by
    rw [Category.assoc, Category.assoc, Category.assoc, U1.var_tp,
      comp_famPiTy (U1.disp (famPiTy WTy2)) WTy2 WRecCtx.WTy3P WRecCtx.disp_WTy2_eq,
      comp_famPiTy (U0.disp WRecCtx.WA3P) WRecCtx.WTy3P _ rfl,
      comp_famPiTy (U0.disp WSub3P) _ _ rfl,
      comp_famPiTy (U0.disp WBa_f) _ W_b rfl]
  have hIhCod_eq : U0.sec W_b (WRecCtx.s0WSubApp WRecCtx.WA3P WRecCtx.WB3P) (wSubApp_tp ..) ≫
      famTyOfTm W_b (U0.disp WBa_f ≫ U0.disp WSub3P ≫ U0.disp WRecCtx.WA3P ≫ U1.var (famPiTy WTy2)) hvP_b_tp =
      WRecCtx.s0WIhCodTy WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P := by
    let π : W3P_b.1 ⟶ WRecCtx.W3P.1 := U0.disp WBa_f ≫ U0.disp WSub3P ≫ U0.disp WRecCtx.WA3P
    have hcomp := comp_famTyOfTm π WRecCtx.WTy3P W_b (by dsimp only [π, W_b]; rw [Category.assoc, Category.assoc])
      (U1.var (famPiTy WTy2))
      ((U1.var_tp _).trans (comp_famPiTy (U1.disp (famPiTy WTy2)) WTy2 WRecCtx.WTy3P WRecCtx.disp_WTy2_eq))
    have haux : ∀ (t₁ t₂ : W3P_b.1 ⟶ U1.Tm) (ht : t₁ = t₂)
        (ht₁ : t₁ ≫ U1.tp = famPiTy W_b) (ht₂ : t₂ ≫ U1.tp = famPiTy W_b),
        famTyOfTm W_b t₁ ht₁ = famTyOfTm W_b t₂ ht₂ := by rintro _ _ rfl _ _; rfl
    have hf_eq : famTyOfTm W_b (U0.disp WBa_f ≫ U0.disp WSub3P ≫ U0.disp WRecCtx.WA3P ≫ U1.var (famPiTy WTy2)) hvP_b_tp =
        U0.substWk π WRecCtx.WTy3P W_b (by dsimp only [π, W_b]; rw [Category.assoc, Category.assoc]) ≫ WRecCtx.WP3P :=
      (haux _ _ (by dsimp only [π]; rw [Category.assoc, Category.assoc]) _ _).trans hcomp.symm
    rw [hf_eq, ← Category.assoc]
    dsimp only [WRecCtx.s0WIhCodTy, WRecCtx.s0WSubAppSubst, wSubAppSubst]
    congr 1
    apply (U0.disp_pullback WRecCtx.WTy3P).hom_ext
    · rw [Category.assoc, substWk_var, sec_var, substCons_var]
    · rw [Category.assoc, substWk_disp, ← Category.assoc, sec_disp, Category.id_comp, substCons_disp]
  have hIhCod_mem : WRecCtx.s0WIhCodTy WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P ∈
      I.ofType W3P_b 0 (.el (.app 0 (.univ 0) (.bvar 3) (.app 0 (eWApp cW 6 5) (.bvar 1) (.bvar 0)))) h0len :=
    hIhCod_eq ▸ famApp_mem_ofType I (Γ := W3P_b) W_b hvP_b_tp hvP_b (wSubApp_tp ..) hfb_mem
  have hIh3P_mem : WIh3P ∈ I.ofType W3P_f 0 eIhPi h0len :=
    pi_mem_ofType I h0len h0len WBa_f (WRecCtx.s0WIhCodTy WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P)
      hWBa_f_mem hIhCod_mem
  -- Context W3P_ih = W3P_f.snoc WIh3P (A=5, B=4, P=3, a=2, f=1, ih=0)
  let π_ih : W3P_ih.1 ⟶ WRecCtx.W3P.1 := U0.disp WIh3P ≫ U0.disp WSub3P ≫ U0.disp WRecCtx.WA3P
  have hvA_ih : π_ih ≫ U1.disp (famPiTy WTy2) ≫ U1.disp WFam1 ≫ U1.var (wkU0 W0.1) ∈
      I.ofTerm W3P_ih 1 (.bvar 5) h1len := by
    have h := bvar_succ_mem I h0len h1len WIh3P
      (bvar_succ_mem I h0len h1len WSub3P
        (bvar_succ_mem I h0len h1len WRecCtx.WA3P hvA3))
    have heq : U0.disp WIh3P ≫ U0.disp WSub3P ≫ U0.disp WRecCtx.WA3P ≫
        U1.disp (famPiTy WTy2) ≫ U1.disp WFam1 ≫ U1.var (wkU0 W0.1) =
        π_ih ≫ U1.disp (famPiTy WTy2) ≫ U1.disp WFam1 ≫ U1.var (wkU0 W0.1) := by
      dsimp only [π_ih]; rw [Category.assoc, Category.assoc]
    exact heq ▸ h
  have hvB_ih : π_ih ≫ U1.disp (famPiTy WTy2) ≫ U1.var WFam1 ∈
      I.ofTerm W3P_ih 1 (.bvar 4) h1len := by
    have h := bvar_succ_mem I h0len h1len WIh3P
      (bvar_succ_mem I h0len h1len WSub3P
        (bvar_succ_mem I h0len h1len WRecCtx.WA3P hvB3))
    have heq : U0.disp WIh3P ≫ U0.disp WSub3P ≫ U0.disp WRecCtx.WA3P ≫
        U1.disp (famPiTy WTy2) ≫ U1.var WFam1 =
        π_ih ≫ U1.disp (famPiTy WTy2) ≫ U1.var WFam1 := by
      dsimp only [π_ih]; rw [Category.assoc, Category.assoc]
    exact heq ▸ h
  have hvP_ih : π_ih ≫ U1.var (famPiTy WTy2) ∈ I.ofTerm W3P_ih 1 (.bvar 3) h1len := by
    have h := bvar_succ_mem I h0len h1len WIh3P
      (bvar_succ_mem I h0len h1len WSub3P
        (bvar_succ_mem I h0len h1len WRecCtx.WA3P hvP3))
    have heq : U0.disp WIh3P ≫ U0.disp WSub3P ≫ U0.disp WRecCtx.WA3P ≫
        U1.var (famPiTy WTy2) = π_ih ≫ U1.var (famPiTy WTy2) := by
      dsimp only [π_ih]; rw [Category.assoc, Category.assoc]
    exact heq ▸ h
  have hva_ih : U0.disp WIh3P ≫ U0.disp WSub3P ≫ U0.var WRecCtx.WA3P ∈
      I.ofTerm W3P_ih 0 (.bvar 2) h0len :=
    bvar_succ_mem I h0len h0len WIh3P (bvar_succ_mem I h0len h0len WSub3P (bvar_zero_mem I h0len WRecCtx.WA3P))
  have hvf_ih : U0.disp WIh3P ≫ U0.var WSub3P ∈ I.ofTerm W3P_ih 0 (.bvar 1) h0len :=
    bvar_succ_mem I h0len h0len WIh3P (bvar_zero_mem I h0len WSub3P)
  -- Evaluate `W.sup A B a f` in `W3P_ih` using `wSupApp_mem_ofTerm`
  have hvA_ih_tp : (π_ih ≫ U1.disp (famPiTy WTy2) ≫ U1.disp WFam1 ≫ U1.var (wkU0 W0.1)) ≫ U1.tp =
      wkU0 W3P_ih.1 := by
    rw [Category.assoc, hvA3_tp, (S.homSucc 0 h0lt).comp_wkU]
  have hA_ih_el : S.el h0lt (π_ih ≫ U1.disp (famPiTy WTy2) ≫ U1.disp WFam1 ≫ U1.var (wkU0 W0.1)) hvA_ih_tp =
      π_ih ≫ WRecCtx.WA3P := by
    rw [← S.comp_el h0lt π_ih _ hvA3_tp, hWA3P_el]
  let A_ih : W3P_ih.1 ⟶ U0.Ty := S.el h0lt (π_ih ≫ U1.disp (famPiTy WTy2) ≫ U1.disp WFam1 ≫ U1.var (wkU0 W0.1)) hvA_ih_tp
  have hvB_ih_tp : (π_ih ≫ U1.disp (famPiTy WTy2) ≫ U1.var WFam1) ≫ U1.tp = famPiTy A_ih := by
    rw [Category.assoc, hvB3_tp, comp_famPiTy π_ih WRecCtx.WA3P A_ih hA_ih_el.symm]
  let B_ih : (W3P_ih.snoc h0len A_ih).1 ⟶ U0.Ty := famTyOfTm A_ih (π_ih ≫ U1.disp (famPiTy WTy2) ≫ U1.var WFam1) hvB_ih_tp
  have hB_ih_eq : U0.substWk π_ih WRecCtx.WA3P A_ih hA_ih_el.symm ≫ WRecCtx.WB3P = B_ih := by
    rw [← hWB3P_eq]; exact comp_famTyOfTm π_ih WRecCtx.WA3P A_ih hA_ih_el.symm _ hvB3_tp
  have hva_ih_tp : (U0.disp WIh3P ≫ U0.disp WSub3P ≫ U0.var WRecCtx.WA3P) ≫ U0.tp = A_ih := by
    refine (Category.assoc ..).trans ((congrArg (U0.disp WIh3P ≫ ·)
      ((Category.assoc ..).trans (congrArg (U0.disp WSub3P ≫ ·) (U0.var_tp WRecCtx.WA3P)))).trans ?_)
    refine Eq.trans ?_ hA_ih_el.symm
    dsimp only [π_ih]
    exact (Category.assoc ..).symm.trans ((Category.assoc ..).symm.trans
      (congrArg (· ≫ WRecCtx.WA3P) (Category.assoc ..)))
  have hsec_a_wk : U0.sec A_ih (U0.disp WIh3P ≫ U0.disp WSub3P ≫ U0.var WRecCtx.WA3P) hva_ih_tp ≫
      U0.substWk π_ih WRecCtx.WA3P A_ih hA_ih_el.symm = U0.disp WIh3P ≫ U0.disp WSub3P := by
    apply (U0.disp_pullback WRecCtx.WA3P).hom_ext
    · rw [Category.assoc, substWk_var, sec_var]; exact (Category.assoc ..).symm
    · rw [Category.assoc, substWk_disp, ← Category.assoc, sec_disp]
      exact (Category.id_comp _).trans (Category.assoc ..).symm
  have hvf_ih_tp : (U0.disp WIh3P ≫ U0.var WSub3P) ≫ U0.tp =
      U0.sec A_ih (U0.disp WIh3P ≫ U0.disp WSub3P ≫ U0.var WRecCtx.WA3P) hva_ih_tp ≫ s0WSubPiTy A_ih B_ih := by
    refine (Category.assoc ..).trans ((congrArg (U0.disp WIh3P ≫ ·) (U0.var_tp WSub3P)).trans ?_)
    rw [← s0Comp_wSubPiTy π_ih WRecCtx.WA3P WRecCtx.WB3P A_ih hA_ih_el.symm B_ih hB_ih_eq]
    exact ((Category.assoc ..).symm.trans (congrArg (· ≫ WSub3P) hsec_a_wk.symm)).trans (Category.assoc ..)
  have hsup_ih_mem := wSupApp_mem_ofTerm I hW hSup hvA_ih_tp hvA_ih hvB_ih_tp hvB_ih hva_ih_tp hva_ih hvf_ih_tp hvf_ih
  have hsup_ih_eq :
      U0.sec (U0.sec A_ih (U0.disp WIh3P ≫ U0.disp WSub3P ≫ U0.var WRecCtx.WA3P) hva_ih_tp ≫ s0WSubPiTy A_ih B_ih)
          (U0.disp WIh3P ≫ U0.var WSub3P) hvf_ih_tp ≫
        U0.substWk (U0.sec A_ih (U0.disp WIh3P ≫ U0.disp WSub3P ≫ U0.var WRecCtx.WA3P) hva_ih_tp)
          (s0WSubPiTy A_ih B_ih) _ rfl ≫ s0WSup A_ih B_ih =
      U0.disp WIh3P ≫ s0WSup WRecCtx.WA3P WRecCtx.WB3P := by
    rw [← s0Comp_wSup π_ih WRecCtx.WA3P WRecCtx.WB3P A_ih hA_ih_el.symm B_ih hB_ih_eq,
      ← Category.assoc, ← Category.assoc]
    congr 1
    apply (U0.disp_pullback WSub3P).hom_ext
    · rw [Category.assoc, Category.assoc, substWk_var, substWk_var, sec_var]
    · rw [Category.assoc, Category.assoc, substWk_disp]
      have h1 : U0.substWk (U0.sec A_ih (U0.disp WIh3P ≫ U0.disp WSub3P ≫ U0.var WRecCtx.WA3P) hva_ih_tp)
            (s0WSubPiTy A_ih B_ih) _ rfl ≫ U0.disp (s0WSubPiTy A_ih B_ih) =
          U0.disp _ ≫ U0.sec A_ih (U0.disp WIh3P ≫ U0.disp WSub3P ≫ U0.var WRecCtx.WA3P) hva_ih_tp :=
        substWk_disp ..
      have h2 : U0.sec (U0.sec A_ih (U0.disp WIh3P ≫ U0.disp WSub3P ≫ U0.var WRecCtx.WA3P) hva_ih_tp ≫
            s0WSubPiTy A_ih B_ih) (U0.disp WIh3P ≫ U0.var WSub3P) hvf_ih_tp ≫ U0.disp _ = 𝟙 W3P_ih.1 :=
        sec_disp ..
      refine (congrArg (_ ≫ ·) ((Category.assoc ..).symm.trans (congrArg (· ≫ _) h1))).trans ?_
      refine (congrArg (_ ≫ ·) (Category.assoc ..)).trans ?_
      refine (Category.assoc ..).symm.trans ?_
      exact (congrArg (· ≫ _) h2).trans ((Category.id_comp _).trans hsec_a_wk)
  have hsup_ih_mem' : U0.disp WIh3P ≫ s0WSup WRecCtx.WA3P WRecCtx.WB3P ∈
      I.ofTerm W3P_ih 0 (eWSup cW cSup (.bvar 5) (.bvar 4) (.bvar 2) (.bvar 1)) h0len :=
    hsup_ih_eq ▸ hsup_ih_mem
  -- Apply `P` to `W.sup A B a f` in `W3P_ih`
  let W_ih : W3P_ih.1 ⟶ U0.Ty := π_ih ≫ WRecCtx.WTy3P
  have hvP_ih_tp : (π_ih ≫ U1.var (famPiTy WTy2)) ≫ U1.tp = famPiTy W_ih := by
    rw [Category.assoc, U1.var_tp,
      comp_famPiTy (U1.disp (famPiTy WTy2)) WTy2 WRecCtx.WTy3P WRecCtx.disp_WTy2_eq,
      comp_famPiTy π_ih WRecCtx.WTy3P W_ih rfl]
  have hsup_tp_ih : (U0.disp WIh3P ≫ s0WSup WRecCtx.WA3P WRecCtx.WB3P) ≫ U0.tp = W_ih := by
    rw [Category.assoc, s0WSup_tp]; dsimp only [W_ih, π_ih]; rw [Category.assoc, Category.assoc]
  have hStepTarget_eq : U0.sec W_ih (U0.disp WIh3P ≫ s0WSup WRecCtx.WA3P WRecCtx.WB3P) hsup_tp_ih ≫
      famTyOfTm W_ih (π_ih ≫ U1.var (famPiTy WTy2)) hvP_ih_tp =
      WRecCtx.s0WStepTargetTy WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P := by
    have hcomp := comp_famTyOfTm π_ih WRecCtx.WTy3P W_ih rfl (U1.var (famPiTy WTy2))
      ((U1.var_tp _).trans (comp_famPiTy (U1.disp (famPiTy WTy2)) WTy2 WRecCtx.WTy3P WRecCtx.disp_WTy2_eq))
    rw [← hcomp, ← Category.assoc]
    dsimp only [WRecCtx.s0WStepTargetTy, WRecCtx.s0WSupSubst]
    congr 1
    apply (U0.disp_pullback WRecCtx.WTy3P).hom_ext
    · rw [Category.assoc, substWk_var, sec_var, substCons_var]
    · rw [Category.assoc, substWk_disp, ← Category.assoc, sec_disp, Category.id_comp, substCons_disp]
  have hStepTarget_mem : WRecCtx.s0WStepTargetTy WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P ∈
      I.ofType W3P_ih 0 eStepTarget h0len :=
    hStepTarget_eq ▸ famApp_mem_ofType I (Γ := W3P_ih) W_ih hvP_ih_tp hvP_ih hsup_tp_ih hsup_ih_mem'
  have hC3 := pi_mem_ofType I h0len h0len WIh3P
    (WRecCtx.s0WStepTargetTy WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P) hIh3P_mem hStepTarget_mem
  have hC2 := pi_mem_ofType I h0len h0len WSub3P
    (P00.Pi (WRecCtx.s0WStepTargetTy WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P)) hSub3P_mem hC3
  have hC1 := pi_mem_ofType I h0len h0len WRecCtx.WA3P
    (P00.Pi (P00.Pi (WRecCtx.s0WStepTargetTy WRecCtx.WA3P WRecCtx.WB3P WRecCtx.WP3P))) hA3_mem hC2
  exact ⟨hC1, hC2, hC3, hStepTarget_mem⟩

lemma wStep3P_mem_ofType {χ : Type*} (I : Interpretation χ S)
    {cW cSup : χ}
    (hW : I.ax cW 1 h1len = some wWitness)
    (hSup : I.ax cSup 1 h1len = some wSupWitness) :
    let eSubPi : SynthLean.Expr χ :=
      .pi 0 0 (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0))) (eWApp cW 4 3)
    let eIhPi : SynthLean.Expr χ :=
      .pi 0 0 (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 1)))
        (.el (.app 0 (.univ 0) (.bvar 3) (.app 0 (eWApp cW 6 5) (.bvar 1) (.bvar 0))))
    let eStepTarget : SynthLean.Expr χ :=
      .el (.app 0 (.univ 0) (.bvar 3)
        (eWSup cW cSup (.bvar 5) (.bvar 4) (.bvar 2) (.bvar 1)))
    WRecCtx.WStep3P ∈
      I.ofType WRecCtx.W3P 0
        (.pi 0 0 (.el (.bvar 2)) (.pi 0 0 eSubPi (.pi 0 0 eIhPi eStepTarget))) h0len :=
  (wStep3P_codomains_mem I hW hSup).1

set_option backward.isDefEq.respectTransparency false in
lemma wRecWitness_mem_ofType {χ : Type*} (I : Interpretation χ S)
    {cW cSup : χ}
    (hW : I.ax cW 1 h1len = some wWitness)
    (hSup : I.ax cSup 1 h1len = some wSupWitness) :
    wRecWitness ≫ U1.tp ∈ I.ofType S.nilCObj 1 (wRecExpr cW cSup) h1len := by
  rw [wRecWitness_tp]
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
  -- Membership of `WP4S` (`P w`) in `W4S.snoc WTy4S`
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
  have hWP4S_mem : WRecCtx.WP4S ∈ I.ofType W5W 0 (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0))) h0len :=
    hWP4S_eq ▸ famApp_mem_ofType I (Γ := W5W) (U0.disp WRecCtx.WTy4S ≫ WRecCtx.WTy4S)
      hvP5_tp hvP5 (U0.var_tp WRecCtx.WTy4S) (bvar_zero_mem I h0len WRecCtx.WTy4S)
  exact pi_mem_ofType I h1len h1len (wkU0 W0.1)
    (P11.Pi (P10.Pi (P00.Pi (P00.Pi WRecCtx.WP4S)))) (wkU0_mem_ofType I)
    (pi_mem_ofType I h1len h1len WFam1
      (P10.Pi (P00.Pi (P00.Pi WRecCtx.WP4S))) hFam1
      (pi_mem_ofType I h1len h0len (famPiTy WTy2)
        (P00.Pi (P00.Pi WRecCtx.WP4S)) hFamW2
        (pi_mem_ofType I h0len h0len WRecCtx.WStep3P
          (P00.Pi WRecCtx.WP4S) hStep3P
          (pi_mem_ofType I h0len h0len WRecCtx.WTy4S WRecCtx.WP4S hW4 hWP4S_mem))))

end

end GroupoidModel.SetModel.WTypeBridge

end

