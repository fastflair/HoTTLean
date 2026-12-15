module

public import HoTTLean.Cubical.Univalence
public import HoTTLean.Cubical.CubicalFunext

/-!
# Strict Cubical Univalence Line & Computational Transport β-Path

Combines M4.3 (`uaGlueData`, `uaCoe_path`) with M4.5 (`strictGlueFam`, `univFibFam`, `SwanIdElem`)
to produce:
1. `strictUaFam e : FibFam.{u} (I × 1)`: strictified univalence line (`strictGlueFam (uaGlueData e)`)
   satisfying **strict** endpoint equalities:
   - `strictUaFam_face0 : (strictUaFam e).pull (CubeCat.face0 I) = A`
   - `strictUaFam_face1 : (strictUaFam e).pull (CubeCat.face1 I) = B`
   and **strict** pullback naturality:
   - `strictUaFam_pull : (strictUaFam e).pull (cubeLift σ) = strictUaFam (e.pull σ)`
2. `strictUaPath e` and `strictUaSwan e : SwanIdElem (univFibFam.{u} I).fam A B (𝟙 I)`:
   untruncated Swan-Id path in the fibrant universe `univFibFam.{u} I` for ANY fibrant
   `A B : FibFam.{u} I` and `e : CubicalEquiv A B` (no truncation hypothesis).
3. `strictUaCoe e a` and `strictUaCoe_betaPath e a`:
   computational transport along `strictUaFam e` together with a cubical path in `B`
   from `strictUaCoe e a` to `e.toMap.map (𝟙 I) a` for every fibrant `A, B`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace Cubical

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe u

/-! ## 1. Strictified Univalence Line `strictUaFam` -/

/-- Strictified univalence fibrant family `strictUaFam e : FibFam.{u} (I × 1)` connecting
    `A` (strictly at `i = 0`) to `B` (strictly at `i = 1`). -/
def strictUaFam {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B) :
    FibFam.{u} (CubeCat.prod I CubeCat.one) :=
  strictGlueFam (uaGlueData e)

private theorem strictFibFam_ext {I : CubeCat} {X Y : FibFam.{u} I}
    (hfam : X.fam = Y.fam)
    (hcomp : HEq X.comp Y.comp) : X = Y := by
  cases X; cases Y; cases hfam; cases eq_of_heq hcomp; rfl

private theorem transportComp_heq {J : CubeCat} {F₁ F₂ : HSFam.{u} J} (hF : F₁ = F₂)
    (c : CompStruct F₁) : HEq (transportComp hF c) c := by
  subst hF; rfl

private theorem fibFam_comp_heq {I : CubeCat} {X Y : FibFam.{u} I} (h : X = Y) :
    HEq X.comp Y.comp := by
  subst h; rfl

/-- **Strict left endpoint**: `(strictUaFam e).pull (CubeCat.face0 I) = A` on the nose! -/
theorem strictUaFam_face0 {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B) :
    (strictUaFam e).pull (CubeCat.face0 I) = A := by
  rw [strictUaFam, strictGlueFam_pull_of_holds (uaGlueData e) (CubeCat.face0 I) (bdryCube_holds_face0 I)]
  have h0 : isAt0 (CubeCat.face0 I) = true := isAt0_face0 I
  have hfam0 : (uaGlueData e).toHSFam (CubeCat.face0 I) (bdryCube_holds_face0 I) =
      A.fam.pull (CubeCat.face0 I ≫ CubeCat.wk I) :=
    uaBranchFam_eq_A A B (CubeCat.face0 I) (bdryCube_holds_face0 I) h0
  have hfamA : A.fam.pull (CubeCat.face0 I ≫ CubeCat.wk I) = A.fam := by
    rw [CubeCat.face0_wk]; exact HSFam.pull_id A.fam
  refine strictFibFam_ext (hfam0.trans hfamA) ?_
  dsimp only [uaGlueData]
  simp only [h0, ↓reduceDIte]
  refine (transportComp_heq (uaBranchFam_eq_A A B (CubeCat.face0 I) (bdryCube_holds_face0 I) h0).symm
    (A.comp.pull (CubeCat.face0 I ≫ CubeCat.wk I))).trans ?_
  have hpull_id : ∀ (g : I ⟶ I) (_ : g = 𝟙 I), HEq (A.comp.pull g) A.comp := by
    rintro _ rfl; exact fibFam_comp_heq (FibFam.pull_id A)
  exact hpull_id (CubeCat.face0 I ≫ CubeCat.wk I) (CubeCat.face0_wk I)

/-- **Strict right endpoint**: `(strictUaFam e).pull (CubeCat.face1 I) = B` on the nose! -/
theorem strictUaFam_face1 {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B) :
    (strictUaFam e).pull (CubeCat.face1 I) = B := by
  rw [strictUaFam, strictGlueFam_pull_of_holds (uaGlueData e) (CubeCat.face1 I) (bdryCube_holds_face1 I)]
  have h1 : isAt0 (CubeCat.face1 I) = false := isAt0_face1 I
  have h1' : ¬ isAt0 (CubeCat.face1 I) = true := by rw [h1]; decide
  have hfam1 : (uaGlueData e).toHSFam (CubeCat.face1 I) (bdryCube_holds_face1 I) =
      B.fam.pull (CubeCat.face1 I ≫ CubeCat.wk I) :=
    uaBranchFam_eq_B A B (CubeCat.face1 I) (bdryCube_holds_face1 I) h1
  have hfamB : B.fam.pull (CubeCat.face1 I ≫ CubeCat.wk I) = B.fam := by
    rw [CubeCat.face1_wk]; exact HSFam.pull_id B.fam
  refine strictFibFam_ext (hfam1.trans hfamB) ?_
  dsimp only [uaGlueData]
  simp only [h1']
  refine (transportComp_heq (uaBranchFam_eq_B A B (CubeCat.face1 I) (bdryCube_holds_face1 I) h1).symm
    (B.comp.pull (CubeCat.face1 I ≫ CubeCat.wk I))).trans ?_
  have hpull_id : ∀ (g : I ⟶ I) (_ : g = 𝟙 I), HEq (B.comp.pull g) B.comp := by
    rintro _ rfl; exact fibFam_comp_heq (FibFam.pull_id B)
  exact hpull_id (CubeCat.face1 I ≫ CubeCat.wk I) (CubeCat.face1_wk I)

/-! ## 2. Strict Pullback Naturality of `strictUaFam` -/

theorem bdryCube_subst_cubeLift {K I : CubeCat} (σ : K ⟶ I) :
    Face.subst (cubeLift σ) (bdryCube I) = bdryCube K := by
  dsimp only [bdryCube]
  have h1 : Face.subst (cubeLift σ) (Face.or (Face.eq0 (CubeCat.snd I CubeCat.one 0))
      (Face.eq1 (CubeCat.snd I CubeCat.one 0))) =
      Face.or (Face.subst (cubeLift σ) (Face.eq0 (CubeCat.snd I CubeCat.one 0)))
        (Face.subst (cubeLift σ) (Face.eq1 (CubeCat.snd I CubeCat.one 0))) := rfl
  rw [h1, face_subst_eq0]
  have heq1 : Face.subst (cubeLift σ) (Face.eq1 (CubeCat.snd I CubeCat.one 0)) =
      Face.eq1 (FreeDM.subst (cubeLift σ) (CubeCat.snd I CubeCat.one 0)) := by
    ext ρ; simp [Face.subst, Face.eq1, K3.eval_subst]
  rw [heq1]
  have hsnd : FreeDM.subst (cubeLift σ) (CubeCat.snd I CubeCat.one 0) = CubeCat.snd K CubeCat.one 0 :=
    congrFun (CubeCat.pair_snd (CubeCat.wk K ≫ σ) (CubeCat.snd K CubeCat.one)) 0
  rw [hsnd]

theorem isAt0_comp_cubeLift {K I J : CubeCat} (σ : K ⟶ I) (g : J ⟶ CubeCat.prod K CubeCat.one) :
    isAt0 (g ≫ cubeLift σ) = isAt0 g := by
  dsimp only [isAt0]
  rw [← face_subst_comp, face_subst_eq0]
  have hsnd : FreeDM.subst (cubeLift σ) (CubeCat.snd I CubeCat.one 0) = CubeCat.snd K CubeCat.one 0 :=
    congrFun (CubeCat.pair_snd (CubeCat.wk K ≫ σ) (CubeCat.snd K CubeCat.one)) 0
  rw [hsnd]

theorem uaGlueData_pull_heq {K I : CubeCat} (σ : K ⟶ I) {A B : FibFam.{u} I} (e : CubicalEquiv A B) :
    HEq ((uaGlueData e).pull (cubeLift σ)) (uaGlueData (e.pull σ)) := by
  have hbase : (B.pull (CubeCat.wk I)).pull (cubeLift σ) = (B.pull σ).pull (CubeCat.wk K) := by
    rw [← FibFam.pull_comp, ← FibFam.pull_comp, cubeLift_wk]
  have hface : Face.subst (cubeLift σ) (bdryCube I) = bdryCube K := bdryCube_subst_cubeLift σ
  have hgen : ∀ (B₁ B₂ : FibFam.{u} (CubeCat.prod K CubeCat.one)) (_ : B₁ = B₂)
      (φ₁ φ₂ : Face (CubeCat.prod K CubeCat.one).dim) (_ : φ₁ = φ₂)
      (D₁ : GlueData B₁ φ₁) (D₂ : GlueData B₂ φ₂),
      (∀ {J : CubeCat} (g : J ⟶ CubeCat.prod K CubeCat.one) (h₁ : φ₁.holds g) (h₂ : φ₂.holds g),
        D₁.tfiber g h₁ = D₂.tfiber g h₂) →
      (∀ {L J : CubeCat} (r : L ⟶ J) (g : J ⟶ CubeCat.prod K CubeCat.one)
        (h₁ : φ₁.holds g) (h₂ : φ₂.holds g) (x₁ : D₁.tfiber g h₁) (x₂ : D₂.tfiber g h₂),
        HEq x₁ x₂ → HEq (D₁.trestr r g h₁ x₁) (D₂.trestr r g h₂ x₂)) →
      (∀ {J : CubeCat} (g : J ⟶ CubeCat.prod K CubeCat.one) (h₁ : φ₁.holds g) (h₂ : φ₂.holds g),
        HEq (D₁.tcomp g h₁) (D₂.tcomp g h₂)) →
      (∀ {J : CubeCat} (g : J ⟶ CubeCat.prod K CubeCat.one) (h₁ : φ₁.holds g) (h₂ : φ₂.holds g)
        (x₁ : D₁.tfiber g h₁) (x₂ : D₂.tfiber g h₂),
        HEq x₁ x₂ → HEq (D₁.emap g h₁ x₁) (D₂.emap g h₂ x₂)) →
      (∀ {J : CubeCat} (g : J ⟶ CubeCat.prod K CubeCat.one) (h₁ : φ₁.holds g) (h₂ : φ₂.holds g)
        (b₁ : B₁.fam.fiber g) (b₂ : B₂.fam.fiber g) (_ : HEq b₁ b₂) (ψ : Face J.dim)
        (u₁ : PartialFiber (D₁.toHSFam g h₁) (B₁.fam.pull g) (D₁.toFamMap g h₁) (𝟙 J) b₁ ψ)
        (u₂ : PartialFiber (D₂.toHSFam g h₂) (B₂.fam.pull g) (D₂.toFamMap g h₂) (𝟙 J) b₂ ψ),
        HEq u₁ u₂ → HEq (D₁.eextend g h₁ b₁ ψ u₁) (D₂.eextend g h₂ b₂ ψ u₂)) →
      HEq D₁ D₂ := by
    rintro B₁ _ rfl φ₁ _ rfl D₁ D₂ htf htr htc hem hex
    refine heq_of_eq ?_
    cases D₁ with
    | mk tf1 tr1 trid1 trc1 tc1 tcn1 em1 emr1 ex1 exf1 exn1 =>
    cases D₂ with
    | mk tf2 tr2 trid2 trc2 tc2 tcn2 em2 emr2 ex2 exf2 exn2 =>
    have htf' : @tf1 = @tf2 := funext fun J => funext fun g => funext fun h => htf g h h
    subst htf'
    have htr' : @tr1 = @tr2 := funext fun L => funext fun J => funext fun r =>
      funext fun g => funext fun h => funext fun x => eq_of_heq (htr r g h h x x HEq.rfl)
    subst htr'
    have htc' : @tc1 = @tc2 := funext fun J => funext fun g => funext fun h => eq_of_heq (htc g h h)
    subst htc'
    have hem' : @em1 = @em2 := funext fun J => funext fun g => funext fun h =>
      funext fun x => eq_of_heq (hem g h h x x HEq.rfl)
    subst hem'
    have hex' : @ex1 = @ex2 := funext fun J => funext fun g => funext fun h =>
      funext fun b => funext fun ψ => funext fun u => eq_of_heq (hex g h h b b HEq.rfl ψ u u HEq.rfl)
    subst hex'
    rfl
  refine hgen _ _ hbase _ _ hface _ _ ?_ ?_ ?_ ?_ ?_
  · intro J g _ _
    dsimp only [GlueData.pull, uaGlueData, uaTFiber, uaBranchType, FibFam.pull, HSFam.pull]
    rw [isAt0_comp_cubeLift, Category.assoc, cubeLift_wk, Category.assoc]
  · intro L J r g h₁ h₂ x₁ x₂ hx
    dsimp only [GlueData.pull, uaGlueData, uaTRestr]
    have h0 := isAt0_comp_cubeLift σ g
    by_cases hg0 : isAt0 g = true
    · have hg0' : isAt0 (g ≫ cubeLift σ) = true := h0.trans hg0
      have hrg0 : isAt0 (r ≫ g) = true := isAt0_comp_of_true r g hg0
      have hrg0' : isAt0 (r ≫ g ≫ cubeLift σ) = true := by
        rw [← Category.assoc]; exact isAt0_comp_of_true r (g ≫ cubeLift σ) hg0'
      simp only [hg0, hg0']
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have haux : ∀ (g₁ g₂ : J ⟶ I) (_ : g₁ = g₂) (y₁ : A.fam.fiber g₁) (y₂ : A.fam.fiber g₂),
          HEq y₁ y₂ → HEq (A.fam.restr r g₁ y₁) (A.fam.restr r g₂ y₂) := by
        rintro _ _ rfl _ _ hy; cases eq_of_heq hy; rfl
      exact haux _ _ (by rw [Category.assoc, cubeLift_wk, Category.assoc]) _ _ ((cast_heq _ _).trans (hx.trans (cast_heq _ _).symm))
    · have hgf : isAt0 g = false := Bool.eq_false_iff.mpr hg0
      have hgf' : isAt0 (g ≫ cubeLift σ) = false := h0.trans hgf
      have hg0' : ¬ isAt0 (g ≫ cubeLift σ) = true := by rw [hgf']; decide
      have hrgf : isAt0 (r ≫ g) = false := isAt0_comp_of_false r g h₂ hgf
      have hrg0 : ¬ isAt0 (r ≫ g) = true := by rw [hrgf]; decide
      have hrg0' : ¬ isAt0 (r ≫ g ≫ cubeLift σ) = true := by
        rw [← Category.assoc, isAt0_comp_cubeLift]; exact hrg0
      simp only [hg0, hg0']
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have haux : ∀ (g₁ g₂ : J ⟶ I) (_ : g₁ = g₂) (y₁ : B.fam.fiber g₁) (y₂ : B.fam.fiber g₂),
          HEq y₁ y₂ → HEq (B.fam.restr r g₁ y₁) (B.fam.restr r g₂ y₂) := by
        rintro _ _ rfl _ _ hy; cases eq_of_heq hy; rfl
      exact haux _ _ (by rw [Category.assoc, cubeLift_wk, Category.assoc]) _ _ ((cast_heq _ _).trans (hx.trans (cast_heq _ _).symm))
  · intro J g h₁ h₂
    dsimp only [GlueData.pull, uaGlueData]
    have h0 := isAt0_comp_cubeLift σ g
    by_cases hg0 : isAt0 g = true
    · have hg0' : isAt0 (g ≫ cubeLift σ) = true := h0.trans hg0
      simp only [hg0, hg0']
      refine (transportComp_heq _ _).trans ((?_ : HEq _ _).trans (transportComp_heq _ _).symm)
      have hpull : ∀ (f₁ f₂ : J ⟶ I) (_ : f₁ = f₂), HEq (A.comp.pull f₁) (A.comp.pull f₂) := by
        rintro _ _ rfl; rfl
      have hpull_comp : HEq (A.comp.pull ((g ≫ CubeCat.wk K) ≫ σ)) ((A.pull σ).comp.pull (g ≫ CubeCat.wk K)) :=
        fibFam_comp_heq (FibFam.pull_comp (g ≫ CubeCat.wk K) σ A)
      exact (hpull _ _ (by rw [Category.assoc, cubeLift_wk, ← Category.assoc])).trans hpull_comp
    · have hgf : isAt0 g = false := Bool.eq_false_iff.mpr hg0
      have hgf' : isAt0 (g ≫ cubeLift σ) = false := h0.trans hgf
      have hg0' : ¬ isAt0 (g ≫ cubeLift σ) = true := by rw [hgf']; decide
      simp only [hg0, hg0']
      refine (transportComp_heq _ _).trans ((?_ : HEq _ _).trans (transportComp_heq _ _).symm)
      have hpull : ∀ (f₁ f₂ : J ⟶ I) (_ : f₁ = f₂), HEq (B.comp.pull f₁) (B.comp.pull f₂) := by
        rintro _ _ rfl; rfl
      have hpull_comp : HEq (B.comp.pull ((g ≫ CubeCat.wk K) ≫ σ)) ((B.pull σ).comp.pull (g ≫ CubeCat.wk K)) :=
        fibFam_comp_heq (FibFam.pull_comp (g ≫ CubeCat.wk K) σ B)
      exact (hpull _ _ (by rw [Category.assoc, cubeLift_wk, ← Category.assoc])).trans hpull_comp
  · intro J g _ _ x₁ x₂ hx
    dsimp only [GlueData.pull, uaGlueData, uaEMap]
    have h0 := isAt0_comp_cubeLift σ g
    by_cases hg0 : isAt0 g = true
    · have hg0' : isAt0 (g ≫ cubeLift σ) = true := h0.trans hg0
      simp only [hg0, hg0']
      have haux : ∀ (f₁ f₂ : J ⟶ I) (_ : f₁ = f₂) (y₁ : A.fam.fiber f₁) (y₂ : A.fam.fiber f₂),
          HEq y₁ y₂ → HEq (e.toMap.map f₁ y₁) (e.toMap.map f₂ y₂) := by
        rintro _ _ rfl _ _ hy; cases eq_of_heq hy; rfl
      exact haux _ _ (by rw [Category.assoc, cubeLift_wk, Category.assoc]) _ _ ((cast_heq _ _).trans (hx.trans (cast_heq _ _).symm))
    · have hgf : isAt0 g = false := Bool.eq_false_iff.mpr hg0
      have hgf' : isAt0 (g ≫ cubeLift σ) = false := h0.trans hgf
      have hg0' : ¬ isAt0 (g ≫ cubeLift σ) = true := by rw [hgf']; decide
      simp only [hg0, hg0']
      exact (cast_heq _ _).trans (hx.trans (cast_heq _ _).symm)
  · intro J g h₁ h₂ b₁ b₂ hb ψ u₁ u₂ hu
    dsimp only [GlueData.pull, uaGlueData]
    have h0 := isAt0_comp_cubeLift σ g
    by_cases hg0 : isAt0 g = true
    · have hg0' : isAt0 (g ≫ cubeLift σ) = true := h0.trans hg0
      simp only [hg0, hg0']
      -- Both sides use `transportExtend` over `e.pull ((g ≫ cubeLift σ) ≫ wk I)` vs `(e.pull σ).pull (g ≫ wk K)`!
      have hcomp_wk : (g ≫ cubeLift σ) ≫ CubeCat.wk I = (g ≫ CubeCat.wk K) ≫ σ := by
        rw [Category.assoc, cubeLift_wk, ← Category.assoc]
      have haux_tr : ∀ (F₁ F₂ : HSFam.{u} J) (_ : F₁ = F₂)
          (B₁' B₂' : HSFam.{u} J) (_ : B₁' = B₂')
          (f₁ : FamMap F₁ B₁') (f₂ : FamMap F₂ B₂') (_ : HEq f₁ f₂)
          (G₁ G₂ : HSFam.{u} J) (_ : G₁ = G₂)
          (hFG₁ : F₁ = G₁) (hFG₂ : F₂ = G₂)
          (m₁ : FamMap G₁ B₁') (m₂ : FamMap G₂ B₂') (_ : HEq m₁ m₂)
          (hm₁ : HEq f₁ m₁) (hm₂ : HEq f₂ m₂)
          (ext₁ : ∀ (b : B₁'.fiber (𝟙 J)) (ψ : Face J.dim), PartialFiber F₁ B₁' f₁ (𝟙 J) b ψ → FiberElem F₁ B₁' f₁ (𝟙 J) b)
          (ext₂ : ∀ (b : B₂'.fiber (𝟙 J)) (ψ : Face J.dim), PartialFiber F₂ B₂' f₂ (𝟙 J) b ψ → FiberElem F₂ B₂' f₂ (𝟙 J) b)
          (_ : HEq ext₁ ext₂)
          (b₁' : B₁'.fiber (𝟙 J)) (b₂' : B₂'.fiber (𝟙 J)) (_ : HEq b₁' b₂')
          (u₁' : PartialFiber G₁ B₁' m₁ (𝟙 J) b₁' ψ) (u₂' : PartialFiber G₂ B₂' m₂ (𝟙 J) b₂' ψ) (_ : HEq u₁' u₂'),
          HEq (transportExtend hFG₁ hm₁ ext₁ b₁' ψ u₁') (transportExtend hFG₂ hm₂ ext₂ b₂' ψ u₂') := by
        rintro _ _ rfl _ _ rfl _ _ hf _ _ rfl _ _ _ _ hm _ _ _ _ hext _ _ hb' _ _ hu'
        cases eq_of_heq hf; cases eq_of_heq hm; cases eq_of_heq hext
        cases eq_of_heq hb'; cases eq_of_heq hu'; rfl
      have he_eq : HEq (e.pull ((g ≫ cubeLift σ) ≫ CubeCat.wk I)) ((e.pull σ).pull (g ≫ CubeCat.wk K)) := by
        have h1 : ∀ (f₁ f₂ : J ⟶ I) (_ : f₁ = f₂), HEq (e.pull f₁) (e.pull f₂) := by rintro _ _ rfl; rfl
        refine (h1 _ _ hcomp_wk).trans ?_
        -- `e.pull ((g ≫ wk K) ≫ σ)` vs `(e.pull σ).pull (g ≫ wk K)` have the exact same fields up to `rfl`!
        have hpull_comp : ∀ {L K I : CubeCat} (τ : L ⟶ K) (ρ : K ⟶ I) {X Y : FibFam.{u} I} (eqv : CubicalEquiv X Y),
            HEq (eqv.pull (τ ≫ ρ)) ((eqv.pull ρ).pull τ) := by
          intro L K I τ ρ X Y eqv
          have hA : X.pull (τ ≫ ρ) = (X.pull ρ).pull τ := FibFam.pull_comp τ ρ X
          have hB : Y.pull (τ ≫ ρ) = (Y.pull ρ).pull τ := FibFam.pull_comp τ ρ Y
          have hgen_e : ∀ (X₁ X₂ : FibFam.{u} L) (_ : X₁ = X₂) (Y₁ Y₂ : FibFam.{u} L) (_ : Y₁ = Y₂)
              (e₁ : CubicalEquiv X₁ Y₁) (e₂ : CubicalEquiv X₂ Y₂),
              HEq e₁.toMap e₂.toMap →
              (∀ {M : CubeCat} (k : M ⟶ L) (y₁ : Y₁.fam.fiber k) (y₂ : Y₂.fam.fiber k) (_ : HEq y₁ y₂)
                (χ : Face M.dim) (v₁ : PartialFiber X₁.fam Y₁.fam e₁.toMap k y₁ χ)
                (v₂ : PartialFiber X₂.fam Y₂.fam e₂.toMap k y₂ χ),
                HEq v₁ v₂ → HEq (e₁.extend k y₁ χ v₁) (e₂.extend k y₂ χ v₂)) →
              HEq e₁ e₂ := by
            rintro _ _ rfl _ _ rfl e₁ e₂ hm he
            cases e₁; cases e₂; cases eq_of_heq hm
            refine heq_of_eq (by
              congr 1
              funext M k y χ v
              exact eq_of_heq (he k y y HEq.rfl χ v v HEq.rfl))
          refine hgen_e _ _ hA _ _ hB _ _ (heq_of_eq (FamMap.ext fun k x => rfl)) ?_
          intro M k y₁ y₂ hy χ v₁ v₂ hv
          dsimp only [CubicalEquiv.pull]
          -- Both sides call `eqv.extend (k ≫ τ ≫ ρ) y χ ...`!
          have hfib : ∀ (k₁ k₂ : M ⟶ I) (_ : k₁ = k₂)
              (z₁ : Y.fam.fiber k₁) (z₂ : Y.fam.fiber k₂) (_ : HEq z₁ z₂)
              (w₁ : PartialFiber X.fam Y.fam eqv.toMap k₁ z₁ χ)
              (w₂ : PartialFiber X.fam Y.fam eqv.toMap k₂ z₂ χ) (_ : HEq w₁ w₂),
              HEq (eqv.extend k₁ z₁ χ w₁) (eqv.extend k₂ z₂ χ w₂) := by
            rintro _ _ rfl _ _ hz _ _ hw; cases eq_of_heq hz; cases eq_of_heq hw; rfl
          have hrep : ∀ (z₁ : Y.fam.fiber (k ≫ τ ≫ ρ)) (z₂ : Y.fam.fiber ((k ≫ τ) ≫ ρ)) (_ : HEq z₁ z₂)
              (fe₁ : FiberElem X.fam Y.fam eqv.toMap (k ≫ τ ≫ ρ) z₁)
              (fe₂ : FiberElem X.fam Y.fam eqv.toMap ((k ≫ τ) ≫ ρ) z₂),
              HEq fe₁ fe₂ →
              HEq (CubicalEquiv.FiberElem.repull (τ ≫ ρ) fe₁)
                  (CubicalEquiv.FiberElem.repull τ (CubicalEquiv.FiberElem.repull ρ fe₂)) := by
            intro z₁ z₂ hz fe₁ fe₂ hfe
            have hstep : ∀ (f₁ f₂ : M ⟶ I) (_ : f₁ = f₂) (w₁ : Y.fam.fiber f₁) (w₂ : Y.fam.fiber f₂) (_ : HEq w₁ w₂)
                (a₁ : FiberElem X.fam Y.fam eqv.toMap f₁ w₁) (a₂ : FiberElem X.fam Y.fam eqv.toMap f₂ w₂),
                HEq a₁ a₂ → HEq a₁.val a₂.val ∧ HEq a₁.path a₂.path := by
              rintro _ _ rfl _ _ hw _ _ ha; cases eq_of_heq hw; cases eq_of_heq ha; exact ⟨HEq.rfl, HEq.rfl⟩
            have ⟨hv', hp'⟩ := hstep _ _ (Category.assoc k τ ρ).symm z₁ z₂ hz fe₁ fe₂ hfe
            have hfe_ext : ∀ (X₁ X₂ : HSFam.{u} L) (_ : X₁ = X₂) (Y₁ Y₂ : HSFam.{u} L) (_ : Y₁ = Y₂)
                (m₁ : FamMap X₁ Y₁) (m₂ : FamMap X₂ Y₂) (_ : HEq m₁ m₂)
                (w₁ : Y₁.fiber k) (w₂ : Y₂.fiber k) (_ : HEq w₁ w₂)
                (a₁ : FiberElem X₁ Y₁ m₁ k w₁) (a₂ : FiberElem X₂ Y₂ m₂ k w₂),
                HEq a₁.val a₂.val → HEq a₁.path a₂.path → HEq a₁ a₂ := by
              rintro _ _ rfl _ _ rfl _ _ hm _ _ hw _ _ hvv hpp
              cases eq_of_heq hm; cases eq_of_heq hw
              exact heq_of_eq (FiberElem.ext (eq_of_heq hvv) (eq_of_heq hpp))
            refine hfe_ext _ _ (congrArg FibFam.fam hA) _ _ (congrArg FibFam.fam hB)
              _ _ (heq_of_eq (FamMap.ext fun _ _ => rfl)) _ _ hz
              (CubicalEquiv.FiberElem.repull (τ ≫ ρ) fe₁)
              (CubicalEquiv.FiberElem.repull τ (CubicalEquiv.FiberElem.repull ρ fe₂)) hv' ?_
            dsimp only [CubicalEquiv.FiberElem.repull]
            exact (cast_heq _ _).trans (hp'.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
          refine hrep _ _ hy _ _ (hfib _ _ (Category.assoc k τ ρ).symm _ _ hy _ _ ?_)
          dsimp only [CubicalEquiv.PartialFiber.unpull]
          have hpf : ∀ (k₁ k₂ : M ⟶ I) (_ : k₁ = k₂)
              (z₁ : Y.fam.fiber k₁) (z₂ : Y.fam.fiber k₂) (_ : HEq z₁ z₂)
              (p₁ : PartialFiber X.fam Y.fam eqv.toMap k₁ z₁ χ)
              (p₂ : PartialFiber X.fam Y.fam eqv.toMap k₂ z₂ χ),
              (∀ {N : CubeCat} (q : N ⟶ M) (hq : χ.holds q), HEq (p₁.val q hq) (p₂.val q hq)) →
              HEq p₁ p₂ := by
            rintro _ _ rfl _ _ hz p₁ p₂ hp; cases eq_of_heq hz
            exact heq_of_eq (CubicalEquiv.PartialFiber.ext fun q hq => eq_of_heq (hp q hq))
          refine hpf _ _ (Category.assoc k τ ρ) _ _ hy _ _ fun {N} q hq => ?_
          have hfv : HEq (v₁.val q hq) (v₂.val q hq) := by
            have hstep : ∀ (X₁ X₂ : FibFam.{u} L) (_ : X₁ = X₂) (Y₁ Y₂ : FibFam.{u} L) (_ : Y₁ = Y₂)
                (m₁ : FamMap X₁.fam Y₁.fam) (m₂ : FamMap X₂.fam Y₂.fam) (_ : HEq m₁ m₂)
                (z₁ : Y₁.fam.fiber k) (z₂ : Y₂.fam.fiber k) (_ : HEq z₁ z₂)
                (w₁ : PartialFiber X₁.fam Y₁.fam m₁ k z₁ χ) (w₂ : PartialFiber X₂.fam Y₂.fam m₂ k z₂ χ),
                HEq w₁ w₂ → HEq (w₁.val q hq) (w₂.val q hq) := by
              rintro _ _ rfl _ _ rfl _ _ hm _ _ hz _ _ hw
              cases eq_of_heq hm; cases eq_of_heq hz; cases eq_of_heq hw; rfl
            exact hstep _ _ hA _ _ hB _ _ (heq_of_eq (FamMap.ext fun _ _ => rfl)) _ _ hy v₁ v₂ hv
          dsimp only [CubicalEquiv.FiberElem.unpull]
          have hfe_ext : ∀ (k₁ k₂ : N ⟶ I) (_ : k₁ = k₂)
              (z₁ : Y.fam.fiber k₁) (z₂ : Y.fam.fiber k₂) (_ : HEq z₁ z₂)
              (a₁ : FiberElem X.fam Y.fam eqv.toMap k₁ z₁) (a₂ : FiberElem X.fam Y.fam eqv.toMap k₂ z₂),
              HEq a₁.val a₂.val → HEq a₁.path a₂.path → HEq a₁ a₂ := by
            rintro _ _ rfl _ _ hz _ _ hv' hp'; cases eq_of_heq hz
            exact heq_of_eq (FiberElem.ext (eq_of_heq hv') (eq_of_heq hp'))
          have hval_p : ∀ (X₁ X₂ : HSFam.{u} L) (_ : X₁ = X₂) (Y₁ Y₂ : HSFam.{u} L) (_ : Y₁ = Y₂)
              (m₁ : FamMap X₁ Y₁) (m₂ : FamMap X₂ Y₂) (_ : HEq m₁ m₂)
              (z₁ : Y₁.fiber (q ≫ k)) (z₂ : Y₂.fiber (q ≫ k)) (_ : HEq z₁ z₂)
              (a₁ : FiberElem X₁ Y₁ m₁ (q ≫ k) z₁) (a₂ : FiberElem X₂ Y₂ m₂ (q ≫ k) z₂),
              HEq a₁ a₂ → HEq a₁.val a₂.val ∧ HEq a₁.path a₂.path := by
            rintro _ _ rfl _ _ rfl _ _ hm _ _ hz _ _ ha
            cases eq_of_heq hm; cases eq_of_heq hz; cases eq_of_heq ha; exact ⟨HEq.rfl, HEq.rfl⟩
          have ⟨hvv, hvp⟩ := hval_p _ _ (congrArg FibFam.fam hA) _ _ (congrArg FibFam.fam hB)
            _ _ (heq_of_eq (FamMap.ext fun _ _ => rfl)) _ _ (by
              have haux_r : ∀ (Y₁ Y₂ : HSFam.{u} L) (_ : Y₁ = Y₂) (z₁ : Y₁.fiber k) (z₂ : Y₂.fiber k),
                  HEq z₁ z₂ → HEq (Y₁.restr q k z₁) (Y₂.restr q k z₂) := by
                rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
              exact haux_r _ _ (congrArg FibFam.fam hB) _ _ hy) _ _ hfv
          refine hfe_ext _ _ (by simp [Category.assoc]) _ _ (by
            have haux_r : ∀ (Y₁ Y₂ : HSFam.{u} L) (_ : Y₁ = Y₂) (z₁ : Y₁.fiber k) (z₂ : Y₂.fiber k),
                HEq z₁ z₂ → HEq (Y₁.restr q k z₁) (Y₂.restr q k z₂) := by
              rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
            exact haux_r _ _ (congrArg FibFam.fam hB) _ _ hy) _ _ hvv ?_
          dsimp only
          exact (cast_heq _ _).trans (hvp.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
        exact hpull_comp (g ≫ CubeCat.wk K) σ e
      have h₁' : (bdryCube I).holds (g ≫ cubeLift σ) := (Face.holds_subst_iff (bdryCube I) (cubeLift σ) g).mp h₁
      have hA_eq : A.fam.pull ((g ≫ cubeLift σ) ≫ CubeCat.wk I) = (A.pull σ).fam.pull (g ≫ CubeCat.wk K) := by
        rw [hcomp_wk, HSFam.pull_comp]; rfl
      have hB_eq : ((B.pull (CubeCat.wk I)).pull (cubeLift σ)).fam.pull g = ((B.pull σ).pull (CubeCat.wk K)).fam.pull g :=
        congrArg (fun X : FibFam.{u} (CubeCat.prod K CubeCat.one) => X.fam.pull g) hbase
      have hG_eq : uaBranchFam A B (g ≫ cubeLift σ) h₁' = uaBranchFam (A.pull σ) (B.pull σ) g h₂ :=
        (uaBranchFam_eq_A A B (g ≫ cubeLift σ) h₁' hg0').trans
          (hA_eq.trans (uaBranchFam_eq_A (A.pull σ) (B.pull σ) g h₂ hg0).symm)
      refine haux_tr _ _ hA_eq _ _ hB_eq _ _ ?_ _ _ hG_eq _ _ _ _ ?_ _ _ _ _ ?_ _ _ hb _ _ hu
      · have h1 : ∀ (X₁ X₂ : FibFam.{u} J) (_ : X₁ = X₂) (Y₁ Y₂ : FibFam.{u} J) (_ : Y₁ = Y₂)
            (e₁ : CubicalEquiv X₁ Y₁) (e₂ : CubicalEquiv X₂ Y₂), HEq e₁ e₂ → HEq e₁.toMap e₂.toMap := by
          rintro _ _ rfl _ _ rfl _ _ he; cases eq_of_heq he; rfl
        exact h1 _ _ (FibFam.pull_comp (g ≫ CubeCat.wk K) σ A |>.symm.trans (congrArg A.pull hcomp_wk).symm |>.symm)
          _ _ (FibFam.pull_comp (g ≫ CubeCat.wk K) σ B |>.symm.trans (congrArg B.pull hcomp_wk).symm |>.symm) _ _ he_eq
      · exact (uaBranchMap_heq_A e (g ≫ cubeLift σ) h₁' hg0').trans (by
          have h1 : ∀ (X₁ X₂ : FibFam.{u} J) (_ : X₁ = X₂) (Y₁ Y₂ : FibFam.{u} J) (_ : Y₁ = Y₂)
              (e₁ : CubicalEquiv X₁ Y₁) (e₂ : CubicalEquiv X₂ Y₂), HEq e₁ e₂ → HEq e₁.toMap e₂.toMap := by
            rintro _ _ rfl _ _ rfl _ _ he; cases eq_of_heq he; rfl
          exact (h1 _ _ (FibFam.pull_comp (g ≫ CubeCat.wk K) σ A |>.symm.trans (congrArg A.pull hcomp_wk).symm |>.symm)
            _ _ (FibFam.pull_comp (g ≫ CubeCat.wk K) σ B |>.symm.trans (congrArg B.pull hcomp_wk).symm |>.symm) _ _ he_eq).trans
            (uaBranchMap_heq_A (e.pull σ) g h₂ hg0).symm)
      · have h1 : ∀ (X₁ X₂ : FibFam.{u} J) (_ : X₁ = X₂) (Y₁ Y₂ : FibFam.{u} J) (_ : Y₁ = Y₂)
            (e₁ : CubicalEquiv X₁ Y₁) (e₂ : CubicalEquiv X₂ Y₂), HEq e₁ e₂ →
            HEq (fun b' ψ' v => e₁.extend (𝟙 J) b' ψ' v) (fun b' ψ' v => e₂.extend (𝟙 J) b' ψ' v) := by
          rintro _ _ rfl _ _ rfl _ _ he; cases eq_of_heq he; rfl
        exact h1 _ _ (FibFam.pull_comp (g ≫ CubeCat.wk K) σ A |>.symm.trans (congrArg A.pull hcomp_wk).symm |>.symm)
          _ _ (FibFam.pull_comp (g ≫ CubeCat.wk K) σ B |>.symm.trans (congrArg B.pull hcomp_wk).symm |>.symm) _ _ he_eq
    · have hgf : isAt0 g = false := Bool.eq_false_iff.mpr hg0
      have hgf' : isAt0 (g ≫ cubeLift σ) = false := h0.trans hgf
      have hg0' : ¬ isAt0 (g ≫ cubeLift σ) = true := by rw [hgf']; decide
      simp only [hg0, hg0']
      have h₁' : (bdryCube I).holds (g ≫ cubeLift σ) := (Face.holds_subst_iff (bdryCube I) (cubeLift σ) g).mp h₁
      have hcomp_wk : (g ≫ cubeLift σ) ≫ CubeCat.wk I = (g ≫ CubeCat.wk K) ≫ σ := by
        rw [Category.assoc, cubeLift_wk, ← Category.assoc]
      have haux_tr : ∀ (F₁ F₂ : HSFam.{u} J) (_ : F₁ = F₂)
          (B₁' B₂' : HSFam.{u} J) (_ : B₁' = B₂')
          (f₁ : FamMap F₁ B₁') (f₂ : FamMap F₂ B₂') (_ : HEq f₁ f₂)
          (G₁ G₂ : HSFam.{u} J) (_ : G₁ = G₂)
          (hFG₁ : F₁ = G₁) (hFG₂ : F₂ = G₂)
          (m₁ : FamMap G₁ B₁') (m₂ : FamMap G₂ B₂') (_ : HEq m₁ m₂)
          (hm₁ : HEq f₁ m₁) (hm₂ : HEq f₂ m₂)
          (ext₁ : ∀ (b : B₁'.fiber (𝟙 J)) (ψ : Face J.dim), PartialFiber F₁ B₁' f₁ (𝟙 J) b ψ → FiberElem F₁ B₁' f₁ (𝟙 J) b)
          (ext₂ : ∀ (b : B₂'.fiber (𝟙 J)) (ψ : Face J.dim), PartialFiber F₂ B₂' f₂ (𝟙 J) b ψ → FiberElem F₂ B₂' f₂ (𝟙 J) b)
          (_ : HEq ext₁ ext₂)
          (b₁' : B₁'.fiber (𝟙 J)) (b₂' : B₂'.fiber (𝟙 J)) (_ : HEq b₁' b₂')
          (u₁' : PartialFiber G₁ B₁' m₁ (𝟙 J) b₁' ψ) (u₂' : PartialFiber G₂ B₂' m₂ (𝟙 J) b₂' ψ) (_ : HEq u₁' u₂'),
          HEq (transportExtend hFG₁ hm₁ ext₁ b₁' ψ u₁') (transportExtend hFG₂ hm₂ ext₂ b₂' ψ u₂') := by
        rintro _ _ rfl _ _ rfl _ _ hf _ _ rfl _ _ _ _ hm _ _ _ _ hext _ _ hb' _ _ hu'
        cases eq_of_heq hf; cases eq_of_heq hm; cases eq_of_heq hext
        cases eq_of_heq hb'; cases eq_of_heq hu'; rfl
      have hB_eq : B.fam.pull ((g ≫ cubeLift σ) ≫ CubeCat.wk I) = (B.pull σ).fam.pull (g ≫ CubeCat.wk K) := by
        rw [hcomp_wk, HSFam.pull_comp]; rfl
      have hG_eq : uaBranchFam A B (g ≫ cubeLift σ) h₁' = uaBranchFam (A.pull σ) (B.pull σ) g h₂ :=
        (uaBranchFam_eq_B A B (g ≫ cubeLift σ) h₁' hgf').trans
          (hB_eq.trans (uaBranchFam_eq_B (A.pull σ) (B.pull σ) g h₂ hgf).symm)
      have hid_pull : ∀ {L : CubeCat} (X : FibFam.{u} L) (f : J ⟶ L),
          HEq ((CubicalEquiv.id X).pull f) (CubicalEquiv.id (X.pull f)) := by
        intro L X f
        refine heq_of_eq (by
          cases X with | mk Xf Xc =>
          dsimp only [CubicalEquiv.pull, CubicalEquiv.id]
          congr 1)
      have hBfib : B.pull ((g ≫ CubeCat.wk K) ≫ σ) = (B.pull σ).pull (g ≫ CubeCat.wk K) :=
        FibFam.pull_comp (g ≫ CubeCat.wk K) σ B
      have hid_eq : HEq ((CubicalEquiv.id B).pull ((g ≫ cubeLift σ) ≫ CubeCat.wk I))
          ((CubicalEquiv.id (B.pull σ)).pull (g ≫ CubeCat.wk K)) := by
        have h1 : ∀ (f₁ f₂ : J ⟶ I) (_ : f₁ = f₂), HEq ((CubicalEquiv.id B).pull f₁) ((CubicalEquiv.id B).pull f₂) := by
          rintro _ _ rfl; rfl
        have h3 : ∀ (X₁ X₂ : FibFam.{u} J) (_ : X₁ = X₂),
            HEq (CubicalEquiv.id X₁) (CubicalEquiv.id X₂) := by rintro _ _ rfl; rfl
        exact (h1 _ _ hcomp_wk).trans
          ((hid_pull B ((g ≫ CubeCat.wk K) ≫ σ)).trans ((h3 _ _ hBfib).trans (hid_pull (B.pull σ) (g ≫ CubeCat.wk K)).symm))
      have hmid : HEq (FamMap.id (B.fam.pull ((g ≫ cubeLift σ) ≫ CubeCat.wk I)))
          (FamMap.id ((B.pull σ).fam.pull (g ≫ CubeCat.wk K))) := by
        have h1 : ∀ (X₁ X₂ : HSFam.{u} J) (_ : X₁ = X₂), HEq (FamMap.id X₁) (FamMap.id X₂) := by rintro _ _ rfl; rfl
        exact h1 _ _ hB_eq
      refine haux_tr _ _ hB_eq _ _ hB_eq _ _ hmid _ _ hG_eq _ _ _ _
        ((uaBranchMap_heq_B e (g ≫ cubeLift σ) h₁' hgf').trans (hmid.trans (uaBranchMap_heq_B (e.pull σ) g h₂ hgf).symm))
        _ _ _ _ ?_ _ _ hb _ _ hu
      · have h1 : ∀ (X₁ X₂ : FibFam.{u} J) (_ : X₁ = X₂)
            (e₁ : CubicalEquiv X₁ X₁) (e₂ : CubicalEquiv X₂ X₂), HEq e₁ e₂ →
            HEq (fun b' ψ' v => e₁.extend (𝟙 J) b' ψ' v) (fun b' ψ' v => e₂.extend (𝟙 J) b' ψ' v) := by
          rintro _ _ rfl _ _ he; cases eq_of_heq he; rfl
        exact h1 _ _ (FibFam.pull_comp (g ≫ CubeCat.wk K) σ B |>.symm.trans (congrArg B.pull hcomp_wk).symm |>.symm) _ _ hid_eq

/-- **Strict Pullback Naturality of `strictUaFam`**:
    `(strictUaFam e).pull (cubeLift σ) = strictUaFam (e.pull σ)` on the nose! -/
theorem strictUaFam_pull {K I : CubeCat} (σ : K ⟶ I) {A B : FibFam.{u} I} (e : CubicalEquiv A B) :
    (strictUaFam e).pull (cubeLift σ) = strictUaFam (e.pull σ) := by
  rw [strictUaFam, strictGlueFam_pull (cubeLift σ) (uaGlueData e)]
  have hbase : (B.pull (CubeCat.wk I)).pull (cubeLift σ) = (B.pull σ).pull (CubeCat.wk K) := by
    rw [← FibFam.pull_comp, ← FibFam.pull_comp, cubeLift_wk]
  have hface : Face.subst (cubeLift σ) (bdryCube I) = bdryCube K := bdryCube_subst_cubeLift σ
  have hcong : ∀ (B₁ B₂ : FibFam.{u} (CubeCat.prod K CubeCat.one)) (_ : B₁ = B₂)
      (φ₁ φ₂ : Face (CubeCat.prod K CubeCat.one).dim) (_ : φ₁ = φ₂)
      (D₁ : GlueData B₁ φ₁) (D₂ : GlueData B₂ φ₂),
      HEq D₁ D₂ → strictGlueFam D₁ = strictGlueFam D₂ := by
    rintro _ _ rfl _ _ rfl _ _ hD; cases eq_of_heq hD; rfl
  exact hcong _ _ hbase _ _ hface _ _ (uaGlueData_pull_heq σ e)

/-! ## 3. Untruncated Univalence Path & Swan-Id Element in `univFibFam` -/

/-- Untruncated cubical path in `univFibFam.{u} I` from `A` to `B` induced by `e : CubicalEquiv A B`. -/
def strictUaPath {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B) :
    (pshPathFam (univFibFam.{u} I).fam A B).fiber (𝟙 I) :=
  ⟨strictUaFam e, ⟨by
    change HEq ((strictUaFam e).pull (CubeCat.face0 I)) (A.pull (𝟙 I))
    rw [strictUaFam_face0 e, FibFam.pull_id],
  by
    change HEq ((strictUaFam e).pull (CubeCat.face1 I)) (B.pull (𝟙 I))
    rw [strictUaFam_face1 e, FibFam.pull_id]⟩⟩

/-- Untruncated Swan-Id element `strictUaSwan e : SwanIdElem (univFibFam.{u} I).fam A B (𝟙 I)`
    (with trivial cofibration `Face.bot`, strictly natural under cube pullbacks!). -/
def strictUaSwan {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B) :
    SwanIdElem (univFibFam.{u} I).fam A B (𝟙 I) :=
  pathToSwan (strictUaPath e)

theorem strictUaSwan_pull {K I : CubeCat} (σ : K ⟶ I) {A B : FibFam.{u} I} (e : CubicalEquiv A B) :
    HEq ((pshSwanIdFam (univFibFam.{u} I).fam A B).restr σ (𝟙 I) (strictUaSwan e))
        (strictUaSwan (e.pull σ)) := by
  let rhs : SwanIdElem ((univFibFam.{u} I).fam.pull σ)
      ((univFibFam.{u} I).fam.restr σ (𝟙 I) A) ((univFibFam.{u} I).fam.restr σ (𝟙 I) B) (𝟙 K) :=
    cast (congrArg (fun F : HSFam.{u + 1} K => F.fiber (𝟙 K))
        (pull_pshSwanIdFam σ (univFibFam.{u} I).fam A B).symm)
      ((pshSwanIdFam (univFibFam.{u} I).fam A B).restr σ (𝟙 I) (strictUaSwan e))
  have h1 : HEq ((pshSwanIdFam (univFibFam.{u} I).fam A B).restr σ (𝟙 I) (strictUaSwan e)) rhs :=
    (cast_heq _ _).symm
  refine h1.trans ?_
  have hpair := (swanIdElem_pull_heq_iff σ (univFibFam.{u} I).fam A B (𝟙 K)
    ((pshSwanIdFam (univFibFam.{u} I).fam A B).restr σ (𝟙 I) (strictUaSwan e)) rhs).mp (cast_heq _ _).symm
  refine heq_of_eq (SwanIdElem.ext ?_ ?_)
  · have hval := pshPathFam_restr_val_heq σ rfl HEq.rfl HEq.rfl (strictUaPath e) rhs.1.1 hpair.1
    exact eq_of_heq (hval.symm.trans (heq_of_eq (strictUaFam_pull σ e)))
  · rw [← hpair.2]; ext ρ; rfl

/-! ## 4. Computational Transport along `strictUaFam e` & General β-Path -/

/-- Direct transport `strictUaCoe e a : B.fam.fiber (𝟙 I)` along `strictUaFam e`. -/
def strictUaCoe {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B)
    (a : A.fam.fiber (𝟙 I)) : B.fam.fiber (𝟙 I) :=
  cast (congrArg (fun X : FibFam.{u} I => X.fam.fiber (𝟙 I)) (strictUaFam_face1 e))
    ((strictUaFam e).comp.coe (𝟙 (CubeCat.prod I CubeCat.one))
      (cast (congrArg (fun X : FibFam.{u} I => X.fam.fiber (𝟙 I)) (strictUaFam_face0 e).symm) a))

/-- `strictUaCoe e a` agrees with `uaCoe e a` on the nose! -/
theorem strictUaCoe_eq_uaCoe {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B)
    (a : A.fam.fiber (𝟙 I)) :
    strictUaCoe e a = uaCoe e a := by
  dsimp only [strictUaCoe, uaCoe, strictUaFam, strictGlueFam, strictGlueComp, CompStruct.coe]
  have h1 : (strictToGlue (uaGlueData e) (CubeCat.face0 I ≫ 𝟙 (CubeCat.prod I CubeCat.one))
      (cast (congrArg (fun X : FibFam.{u} I => X.fam.fiber (𝟙 I)) (strictUaFam_face0 e).symm) a)) =
      uaIn0 e a := by
    have hf0 : CubeCat.face0 I ≫ 𝟙 (CubeCat.prod I CubeCat.one) = CubeCat.face0 I := Category.comp_id _
    have hholds : (Face.subst (CubeCat.face0 I ≫ 𝟙 (CubeCat.prod I CubeCat.one)) (bdryCube I)).1 (fun _ => .mid) = true :=
      (Face.eq_top_iff_mid _).mp (by rw [hf0]; exact bdryCube_holds_face0 I)
    dsimp only [strictToGlue, uaIn0]
    simp only [hholds, ↓reduceDIte]
    -- Both are `glueOfFace` on `face0 I` with the same `a : A(𝟙 I)`!
    refine GlueElem.ext ?_ (fun {K} σ hσ => ?_)
    · refine eq_of_heq ((?_ : HEq _ _).trans (uaIn0_base_heq e a).symm)
      dsimp only [glueOfFace, uaGlueData, uaEMap]
      have h0 : isAt0 (CubeCat.face0 I ≫ 𝟙 (CubeCat.prod I CubeCat.one)) = true := by
        rw [hf0]; exact isAt0_face0 I
      simp only [h0, ↓reduceDIte]
      have haux : ∀ (f₁ f₂ : I ⟶ I) (_ : f₁ = f₂) (x₁ : A.fam.fiber f₁) (x₂ : A.fam.fiber f₂),
          HEq x₁ x₂ → HEq (e.toMap.map f₁ x₁) (e.toMap.map f₂ x₂) := by
        rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      exact haux _ _ (by rw [hf0, CubeCat.face0_wk]) _ _ ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)))
    · dsimp only [glueOfFace, uaGlueData]
      have haux : ∀ (f₁ f₂ : I ⟶ CubeCat.prod I CubeCat.one) (_ : f₁ = f₂)
          (h₁ : (bdryCube I).holds f₁) (h₂ : (bdryCube I).holds f₂)
          (x₁ : uaTFiber A B f₁) (x₂ : uaTFiber A B f₂),
          HEq x₁ x₂ → HEq (uaTRestr A B σ f₁ h₁ x₁) (uaTRestr A B σ f₂ h₂ x₂) := by
        rintro _ _ rfl _ _ _ _ hx; cases eq_of_heq hx; rfl
      exact eq_of_heq (haux _ _ hf0 _ _ _ _ ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)))
  have hbase_eq : ∀ (t₁ t₂ : Tube (pshGlueFam (uaGlueData e)) (𝟙 (CubeCat.prod I CubeCat.one)) Face.bot)
      (x₁ x₂ : (uaFam e).fam.fiber (CubeCat.face0 I ≫ 𝟙 (CubeCat.prod I CubeCat.one)))
      (_ : x₁ = x₂) (ha₁ ha₂),
      (pshGlueFam_comp (uaGlueData e)).comp (𝟙 (CubeCat.prod I CubeCat.one)) Face.bot t₁ x₁ ha₁ =
      (pshGlueFam_comp (uaGlueData e)).comp (𝟙 (CubeCat.prod I CubeCat.one)) Face.bot t₂ x₂ ha₂ := by
    intro t₁ t₂ _ _ hxeq ha₁ ha₂
    have ht : t₁ = t₂ := PartialElem.ext fun _ h => False.elim (Face.not_holds_bot ((Face.holds_subst_iff Face.bot _ _).mp h))
    subst ht; subst hxeq; rfl
  have hcomp_eq : ∀ (t₁ : Tube (pshGlueFam (uaGlueData e)) (𝟙 (CubeCat.prod I CubeCat.one)) Face.bot) (ha₁),
      (pshGlueFam_comp (uaGlueData e)).comp (𝟙 (CubeCat.prod I CubeCat.one)) Face.bot
        t₁ (strictToGlue (uaGlueData e) (CubeCat.face0 I ≫ 𝟙 (CubeCat.prod I CubeCat.one))
          (cast (congrArg (fun X : FibFam.{u} I => X.fam.fiber (𝟙 I)) (strictUaFam_face0 e).symm) a)) ha₁ =
      (uaFam e).comp.coe (𝟙 (CubeCat.prod I CubeCat.one)) (uaIn0 e a) := fun t₁ ha₁ =>
    hbase_eq t₁ _ _ _ h1 ha₁ _
  -- Now apply `glueToStrict` on `face1 I`:
  have hf1 : CubeCat.face1 I ≫ 𝟙 (CubeCat.prod I CubeCat.one) = CubeCat.face1 I := Category.comp_id _
  have hholds1 : (Face.subst (CubeCat.face1 I ≫ 𝟙 (CubeCat.prod I CubeCat.one)) (bdryCube I)).1 (fun _ => .mid) = true :=
    (Face.eq_top_iff_mid _).mp (by rw [hf1]; exact bdryCube_holds_face1 I)
  refine eq_of_heq ((cast_heq _ _).trans ?_)
  dsimp only [glueToStrict]
  simp only [hholds1, ↓reduceDIte]
  refine (cast_heq _ _).trans ?_
  rw [hcomp_eq]
  -- `((uaFam e).comp.coe ...).face (𝟙 I) _` vs `uaOut1 e ((uaFam e).comp.coe ...)`:
  dsimp only [uaOut1]
  exact (cast_heq _ _).symm

/-- **General computational univalence β-path**: for ANY fibrant families `A B : FibFam.{u} I`,
    equivalence `e : CubicalEquiv A B`, and element `a : A.fam.fiber (𝟙 I)`, there is a
    cubical path in `B` from `strictUaCoe e a` (at `0`) to `e.toMap.map (𝟙 I) a` (at `1`)! -/
private theorem freeDM_mid_ext {n : Nat} (f : (Fin n → DM4) → DM4) (hf : IsDeMorgan n f) :
    (K3.eval ⟨f, hf⟩ (fun _ => .mid) = .bot → (⟨f, hf⟩ : FreeDM n) = FreeDM.bot) ∧
    (K3.eval ⟨f, hf⟩ (fun _ => .mid) = .top → (⟨f, hf⟩ : FreeDM n) = FreeDM.top) := by
  induction hf with
  | bot => exact ⟨fun _ => rfl, fun h => by cases h⟩
  | top => exact ⟨fun h => (by cases h), fun _ => rfl⟩
  | var i =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · change K3.eval (FreeDM.var i) _ = .bot at h
      rw [K3.eval_var] at h; cases h
    · change K3.eval (FreeDM.var i) _ = .top at h
      rw [K3.eval_var] at h; cases h
  | @inf f₁ f₂ hf₁ hf₂ ih₁ ih₂ =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have he := K3.eval_inf ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ (fun _ => .mid)
      change K3.eval (FreeDM.inf ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩) _ = .bot at h
      rw [he] at h
      cases h₁ : K3.eval ⟨f₁, hf₁⟩ (fun _ => .mid) <;> cases h₂ : K3.eval ⟨f₂, hf₂⟩ (fun _ => .mid) <;>
        simp [h₁, h₂, K3.inf] at h
      · have e₁ := ih₁.1 h₁; apply Subtype.ext; funext ρ; change DM4.inf (f₁ ρ) (f₂ ρ) = DM4.bot
        have h' : f₁ ρ = DM4.bot := congrFun (congrArg Subtype.val e₁) ρ; rw [h']; exact DM4.bot_inf _
      · have e₁ := ih₁.1 h₁; apply Subtype.ext; funext ρ; change DM4.inf (f₁ ρ) (f₂ ρ) = DM4.bot
        have h' : f₁ ρ = DM4.bot := congrFun (congrArg Subtype.val e₁) ρ; rw [h']; exact DM4.bot_inf _
      · have e₁ := ih₁.1 h₁; apply Subtype.ext; funext ρ; change DM4.inf (f₁ ρ) (f₂ ρ) = DM4.bot
        have h' : f₁ ρ = DM4.bot := congrFun (congrArg Subtype.val e₁) ρ; rw [h']; exact DM4.bot_inf _
      · have e₂ := ih₂.1 h₂; apply Subtype.ext; funext ρ; change DM4.inf (f₁ ρ) (f₂ ρ) = DM4.bot
        have h' : f₂ ρ = DM4.bot := congrFun (congrArg Subtype.val e₂) ρ; rw [h']; exact DM4.inf_bot _
      · have e₂ := ih₂.1 h₂; apply Subtype.ext; funext ρ; change DM4.inf (f₁ ρ) (f₂ ρ) = DM4.bot
        have h' : f₂ ρ = DM4.bot := congrFun (congrArg Subtype.val e₂) ρ; rw [h']; exact DM4.inf_bot _
    · have he := K3.eval_inf ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ (fun _ => .mid)
      change K3.eval (FreeDM.inf ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩) _ = .top at h
      rw [he] at h
      cases h₁ : K3.eval ⟨f₁, hf₁⟩ (fun _ => .mid) <;> cases h₂ : K3.eval ⟨f₂, hf₂⟩ (fun _ => .mid) <;>
        simp [h₁, h₂, K3.inf] at h
      have e₁ := ih₁.2 h₁; have e₂ := ih₂.2 h₂
      apply Subtype.ext; funext ρ; change DM4.inf (f₁ ρ) (f₂ ρ) = DM4.top
      have h1' : f₁ ρ = DM4.top := congrFun (congrArg Subtype.val e₁) ρ
      have h2' : f₂ ρ = DM4.top := congrFun (congrArg Subtype.val e₂) ρ
      rw [h1', h2']; rfl
  | @sup f₁ f₂ hf₁ hf₂ ih₁ ih₂ =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have he := K3.eval_sup ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ (fun _ => .mid)
      change K3.eval (FreeDM.sup ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩) _ = .bot at h
      rw [he] at h
      cases h₁ : K3.eval ⟨f₁, hf₁⟩ (fun _ => .mid) <;> cases h₂ : K3.eval ⟨f₂, hf₂⟩ (fun _ => .mid) <;>
        simp [h₁, h₂, K3.sup] at h
      have e₁ := ih₁.1 h₁; have e₂ := ih₂.1 h₂
      apply Subtype.ext; funext ρ; change DM4.sup (f₁ ρ) (f₂ ρ) = DM4.bot
      have h1' : f₁ ρ = DM4.bot := congrFun (congrArg Subtype.val e₁) ρ
      have h2' : f₂ ρ = DM4.bot := congrFun (congrArg Subtype.val e₂) ρ
      rw [h1', h2']; rfl
    · have he := K3.eval_sup ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ (fun _ => .mid)
      change K3.eval (FreeDM.sup ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩) _ = .top at h
      rw [he] at h
      cases h₁ : K3.eval ⟨f₁, hf₁⟩ (fun _ => .mid) <;> cases h₂ : K3.eval ⟨f₂, hf₂⟩ (fun _ => .mid) <;>
        simp [h₁, h₂, K3.sup] at h
      · have e₂ := ih₂.2 h₂; apply Subtype.ext; funext ρ; change DM4.sup (f₁ ρ) (f₂ ρ) = DM4.top
        have h' : f₂ ρ = DM4.top := congrFun (congrArg Subtype.val e₂) ρ; rw [h']; exact DM4.sup_top _
      · have e₂ := ih₂.2 h₂; apply Subtype.ext; funext ρ; change DM4.sup (f₁ ρ) (f₂ ρ) = DM4.top
        have h' : f₂ ρ = DM4.top := congrFun (congrArg Subtype.val e₂) ρ; rw [h']; exact DM4.sup_top _
      · have e₁ := ih₁.2 h₁; apply Subtype.ext; funext ρ; change DM4.sup (f₁ ρ) (f₂ ρ) = DM4.top
        have h' : f₁ ρ = DM4.top := congrFun (congrArg Subtype.val e₁) ρ; rw [h']; exact DM4.top_sup _
      · have e₁ := ih₁.2 h₁; apply Subtype.ext; funext ρ; change DM4.sup (f₁ ρ) (f₂ ρ) = DM4.top
        have h' : f₁ ρ = DM4.top := congrFun (congrArg Subtype.val e₁) ρ; rw [h']; exact DM4.top_sup _
      · have e₁ := ih₁.2 h₁; apply Subtype.ext; funext ρ; change DM4.sup (f₁ ρ) (f₂ ρ) = DM4.top
        have h' : f₁ ρ = DM4.top := congrFun (congrArg Subtype.val e₁) ρ; rw [h']; exact DM4.top_sup _
  | @inv f₁ hf₁ ih₁ =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have he := K3.eval_inv ⟨f₁, hf₁⟩ (fun _ => .mid)
      change K3.eval (FreeDM.inv ⟨f₁, hf₁⟩) _ = .bot at h
      rw [he] at h
      cases h₁ : K3.eval ⟨f₁, hf₁⟩ (fun _ => .mid) <;> simp [h₁, K3.inv] at h
      have e₁ := ih₁.2 h₁; apply Subtype.ext; funext ρ; change DM4.inv (f₁ ρ) = DM4.bot
      have h' : f₁ ρ = DM4.top := congrFun (congrArg Subtype.val e₁) ρ; rw [h']; rfl
    · have he := K3.eval_inv ⟨f₁, hf₁⟩ (fun _ => .mid)
      change K3.eval (FreeDM.inv ⟨f₁, hf₁⟩) _ = .top at h
      rw [he] at h
      cases h₁ : K3.eval ⟨f₁, hf₁⟩ (fun _ => .mid) <;> simp [h₁, K3.inv] at h
      have e₁ := ih₁.1 h₁; apply Subtype.ext; funext ρ; change DM4.inv (f₁ ρ) = DM4.top
      have h' : f₁ ρ = DM4.bot := congrFun (congrArg Subtype.val e₁) ρ; rw [h']; rfl

def strictUaCoe_betaPath {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B)
    (a : A.fam.fiber (𝟙 I)) :
    (pshPathFam B.fam (strictUaCoe e a) (e.toMap.map (𝟙 I) a)).fiber (𝟙 I) :=
  -- `uaCoe_path e a` connects `uaCoe e a` (at 0) to `B.comp.coe (wk I) (uaIn0 e a).base` (at 1).
  -- `B.comp.fill (wk I) Face.bot empty (uaIn0 e a).base` connects `(uaIn0 e a).base ≈ e(a)` (at 0)
  -- to `B.comp.coe (wk I) (uaIn0 e a).base` (at 1).
  -- Composing `uaCoe_path e a` (base) with `[i=0 ↦ refl (uaCoe e a), i=1 ↦ rev(fill)]` via `B.comp.comp`
  -- connects `uaCoe e a = strictUaCoe e a` (at 0) to `e(a)` (at 1)!
  let b_base := (uaIn0 e a).base
  let p1 : B.fam.fiber (CubeCat.wk I ≫ 𝟙 I) :=
    cast (congrArg B.fam.fiber (by rw [Category.comp_id, CubeCat.face1_wk, Category.comp_id])) (uaCoe_path e a)
  let fill_rev : B.fam.fiber (CubeCat.wk I ≫ 𝟙 I) :=
    cast (congrArg B.fam.fiber (by
      have h1 : CompStruct.cubeRev I ≫ CubeCat.wk I = CubeCat.wk I := CubeCat.pair_fst ..
      rw [Category.comp_id, h1]))
      (B.fam.restr (CompStruct.cubeRev I) (CubeCat.wk I)
        (B.comp.fill (CubeCat.wk I) Face.bot (PartialElem.bot B.fam (CubeCat.wk I)) b_base
          (fun _ h => False.elim (Face.not_holds_bot h))))
  let tube : Tube B.fam (CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I ≫ 𝟙 I) (bdryCube I) :=
    { val := fun {K} σ hσ =>
        if h0 : isAt0 (σ ≫ CubeCat.wk (CubeCat.prod I CubeCat.one)) = true then
          cast (congrArg B.fam.fiber (by simp))
            (B.fam.restr (σ ≫ CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I ≫ 𝟙 I) (𝟙 I) (uaCoe e a))
        else
          let sec : K ⟶ CubeCat.prod K CubeCat.one :=
            CubeCat.pair (𝟙 K) (σ ≫ CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one)
          let base_map : K ⟶ I := σ ≫ CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I ≫ 𝟙 I
          have hsec : sec ≫ cubeLift base_map ≫ CubeCat.wk I ≫ 𝟙 I =
              σ ≫ CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I ≫ 𝟙 I := by
            have h1 : sec ≫ cubeLift base_map ≫ CubeCat.wk I = base_map := by
              rw [cubeLift_wk, ← Category.assoc]
              have hpf : sec ≫ CubeCat.wk K = 𝟙 K := CubeCat.pair_fst ..
              rw [hpf, Category.id_comp]
            rw [← Category.assoc, ← Category.assoc, Category.assoc sec (cubeLift base_map) (CubeCat.wk I), h1, Category.comp_id]
          cast (congrArg B.fam.fiber hsec)
            (B.fam.restr (sec ≫ cubeLift base_map) (CubeCat.wk I ≫ 𝟙 I) fill_rev)
      nat := fun {L K} r σ hσ => by
        have hσ' : (bdryCube I).holds (σ ≫ CubeCat.wk (CubeCat.prod I CubeCat.one)) :=
          (Face.holds_subst_iff (bdryCube I) (CubeCat.wk (CubeCat.prod I CubeCat.one)) σ).mp hσ
        by_cases h0 : isAt0 (σ ≫ CubeCat.wk (CubeCat.prod I CubeCat.one)) = true
        · have hr0 : isAt0 ((r ≫ σ) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one)) = true := by
            rw [Category.assoc]; exact isAt0_comp_of_true r _ h0
          simp only [h0, hr0, ↓reduceDIte]
          refine eq_of_heq ((?_ : HEq _ _).trans (cast_heq _ _).symm)
          have hcast : ∀ (g' : K ⟶ I) (_ : σ ≫ CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I ≫ 𝟙 I = g')
              (z : B.fam.fiber (σ ≫ CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I ≫ 𝟙 I)),
              HEq (B.fam.restr r g' (cast (congrArg B.fam.fiber ‹_›) z)) (B.fam.restr r _ z) := by
            rintro _ rfl _; rfl
          refine (hcast _ rfl _).trans ?_
          exact (heq_of_eq (B.fam.restr_comp r _ (𝟙 I) (uaCoe e a)).symm).trans
            (B.fam.restr_heq_of_eq (by funext _; rfl) (𝟙 I) (uaCoe e a))
        · have hf : isAt0 (σ ≫ CubeCat.wk (CubeCat.prod I CubeCat.one)) = false := Bool.eq_false_iff.mpr h0
          have hrf : isAt0 ((r ≫ σ) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one)) = false := by
            rw [Category.assoc]; exact isAt0_comp_of_false r _ hσ' hf
          have hr0 : ¬ isAt0 ((r ≫ σ) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one)) = true := by rw [hrf]; decide
          simp only [h0, hr0]
          refine eq_of_heq ((?_ : HEq _ _).trans (cast_heq _ _).symm)
          have hcast : ∀ (g₁ g₂ : K ⟶ I) (_ : g₁ = g₂) (z : B.fam.fiber g₁),
              HEq (B.fam.restr r g₂ (cast (congrArg B.fam.fiber ‹g₁ = g₂›) z)) (B.fam.restr r g₁ z) := by
            rintro _ _ rfl _; rfl
          refine (hcast _ _ (by
            have hpf : CubeCat.pair (𝟙 K) (σ ≫ (I.prod CubeCat.one).snd CubeCat.one) ≫ K.wk = 𝟙 K := CubeCat.pair_fst ..
            rw [Category.assoc, ← Category.assoc (cubeLift _), cubeLift_wk, Category.comp_id, ← Category.assoc, hpf, Category.id_comp]) _).trans ?_
          refine (heq_of_eq (B.fam.restr_comp r _ (CubeCat.wk I ≫ 𝟙 I) fill_rev).symm).trans ?_
          apply B.fam.restr_heq_of_eq
          apply CubeCat.prod_hom_ext
          · show _ ≫ CubeCat.wk I = _ ≫ CubeCat.wk I
            have hpfK : CubeCat.pair (𝟙 K) (σ ≫ (I.prod CubeCat.one).snd CubeCat.one) ≫ K.wk = 𝟙 K := CubeCat.pair_fst ..
            have hpfL : CubeCat.pair (𝟙 L) ((r ≫ σ) ≫ (I.prod CubeCat.one).snd CubeCat.one) ≫ L.wk = 𝟙 L := CubeCat.pair_fst ..
            rw [Category.assoc, Category.assoc, cubeLift_wk, ← Category.assoc (CubeCat.pair (𝟙 K) _), hpfK, Category.id_comp,
              Category.assoc, cubeLift_wk, ← Category.assoc (CubeCat.pair (𝟙 L) _), hpfL, Category.id_comp, Category.assoc]
          · simp only [Category.assoc, cubeLift, CubeCat.pair_snd] }
  let base : B.fam.fiber (CubeCat.face0 (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I ≫ 𝟙 I) :=
    cast (congrArg B.fam.fiber (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp])) p1
  have hagree : ∀ {K : CubeCat} (σ : K ⟶ CubeCat.prod I CubeCat.one) (hσ : (bdryCube I).holds σ),
      B.fam.restr σ (CubeCat.face0 (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I ≫ 𝟙 I) base =
        tube.at0.val σ hσ := fun {K} σ hσ => by
    dsimp only [Tube.at0, tube, base]
    have hfwk : (σ ≫ CubeCat.face0 (CubeCat.prod I CubeCat.one)) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one) = σ := by
      rw [Category.assoc, CubeCat.face0_wk, Category.comp_id]
    by_cases h0 : isAt0 σ = true
    · have h0' : isAt0 ((σ ≫ CubeCat.face0 (CubeCat.prod I CubeCat.one)) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one)) = true := by
        rw [hfwk]; exact h0
      simp only [h0', ↓reduceDIte]
      refine eq_of_heq ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have hcast : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I) (_ : CubeCat.wk I ≫ 𝟙 I = g')
          (z : B.fam.fiber (CubeCat.wk I ≫ 𝟙 I)),
          HEq (B.fam.restr σ g' (cast (congrArg B.fam.fiber ‹_›) z)) (B.fam.restr σ _ z) := by
        rintro _ rfl _; rfl
      refine (hcast _ (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp]) p1).trans ?_
      -- Since `isAt0 σ = true`, `σ = (σ ≫ wk I) ≫ face0 I`!
      have hσ_eq : σ = (σ ≫ CubeCat.wk I) ≫ CubeCat.face0 I := by
        apply CubeCat.prod_hom_ext
        · change σ ≫ CubeCat.wk I = ((σ ≫ CubeCat.wk I) ≫ CubeCat.face0 I) ≫ CubeCat.wk I
          rw [Category.assoc, CubeCat.face0_wk, Category.comp_id]
        · rw [Category.assoc]
          have hf0 : CubeCat.face0 I ≫ CubeCat.snd I CubeCat.one = CubeCat.toZero I ≫ CubeCat.i0 := CubeCat.pair_snd ..
          rw [hf0]
          have hbot : FreeDM.subst σ (CubeCat.snd I CubeCat.one 0) = FreeDM.bot := by
            have h2 : (Face.subst σ (Face.eq0 (CubeCat.snd I CubeCat.one 0))).1 (fun _ => .mid) = true := h0
            simp only [Face.subst, Face.eq0] at h2
            rw [← K3.eval_subst] at h2
            exact (freeDM_mid_ext _ (FreeDM.subst σ (CubeCat.snd I CubeCat.one 0)).2).1 (of_decide_eq_true h2)
          funext i; have hi : i = 0 := Fin.eq_zero i; subst hi; exact hbot
      refine (B.fam.restr_heq_of_eq hσ_eq _ p1).trans ?_
      refine (heq_of_eq (B.fam.restr_comp (σ ≫ CubeCat.wk I) (CubeCat.face0 I) (CubeCat.wk I ≫ 𝟙 I) p1)).trans ?_
      have hp0 : HEq (B.fam.restr (CubeCat.face0 I) (CubeCat.wk I ≫ 𝟙 I) p1) (uaCoe e a) := by
        dsimp only [p1]
        have hcast2 : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I) (_ : CubeCat.wk I ≫ CubeCat.face1 I ≫ CubeCat.wk I = g')
            (z : B.fam.fiber (CubeCat.wk I ≫ CubeCat.face1 I ≫ CubeCat.wk I)),
            HEq (B.fam.restr (CubeCat.face0 I) g' (cast (congrArg B.fam.fiber ‹_›) z))
                (B.fam.restr (CubeCat.face0 I) _ z) := by rintro _ rfl _; rfl
        exact (hcast2 _ (by rw [CubeCat.face1_wk]) (uaCoe_path e a)).trans (uaCoe_path_face0 e a)
      have haux_r : ∀ (g₁ g₂ : I ⟶ I) (_ : g₁ = g₂) (x₁ : B.fam.fiber g₁) (x₂ : B.fam.fiber g₂),
          HEq x₁ x₂ → HEq (B.fam.restr (σ ≫ CubeCat.wk I) g₁ x₁) (B.fam.restr (σ ≫ CubeCat.wk I) g₂ x₂) := by
        rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      refine (haux_r _ _ (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp]) _ _ hp0).trans ?_
      exact B.fam.restr_heq_of_eq (by rw [Category.comp_id, ← Category.assoc, hfwk]) (𝟙 I) (uaCoe e a)
    · have hf : isAt0 σ = false := Bool.eq_false_iff.mpr h0
      have h0' : ¬ isAt0 ((σ ≫ CubeCat.face0 (CubeCat.prod I CubeCat.one)) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one)) = true := by
        rw [hfwk, hf]; decide
      simp only [h0']
      refine eq_of_heq ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have hcast : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I) (_ : CubeCat.wk I ≫ 𝟙 I = g')
          (z : B.fam.fiber (CubeCat.wk I ≫ 𝟙 I)),
          HEq (B.fam.restr σ g' (cast (congrArg B.fam.fiber ‹_›) z)) (B.fam.restr σ _ z) := by
        rintro _ rfl _; rfl
      refine (hcast _ (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp]) p1).trans ?_
      -- Since `isAt0 σ = false` and `(bdryCube I).holds σ`, `σ = (σ ≫ wk I) ≫ face1 I`!
      have hσ_eq : σ = (σ ≫ CubeCat.wk I) ≫ CubeCat.face1 I := by
        apply CubeCat.prod_hom_ext
        · change σ ≫ CubeCat.wk I = ((σ ≫ CubeCat.wk I) ≫ CubeCat.face1 I) ≫ CubeCat.wk I
          rw [Category.assoc, CubeCat.face1_wk, Category.comp_id]
        · rw [Category.assoc]
          have hf1 : CubeCat.face1 I ≫ CubeCat.snd I CubeCat.one = CubeCat.toZero I ≫ CubeCat.i1 := CubeCat.pair_snd ..
          rw [hf1]
          have htop : FreeDM.subst σ (CubeCat.snd I CubeCat.one 0) = FreeDM.top := by
            have hh1 := holds_eq1_of_isAt0_false σ hσ hf
            have h2 : (Face.subst σ (Face.eq1 (CubeCat.snd I CubeCat.one 0))).1 (fun _ => .mid) = true :=
              (Face.eq_top_iff_mid _).mp hh1
            simp only [Face.subst, Face.eq1] at h2
            rw [← K3.eval_subst] at h2
            exact (freeDM_mid_ext _ (FreeDM.subst σ (CubeCat.snd I CubeCat.one 0)).2).2 (of_decide_eq_true h2)
          funext i; have hi : i = 0 := Fin.eq_zero i; subst hi; exact htop
      refine (B.fam.restr_heq_of_eq hσ_eq _ p1).trans ?_
      refine (heq_of_eq (B.fam.restr_comp (σ ≫ CubeCat.wk I) (CubeCat.face1 I) (CubeCat.wk I ≫ 𝟙 I) p1)).trans ?_
      have hp1 : HEq (B.fam.restr (CubeCat.face1 I) (CubeCat.wk I ≫ 𝟙 I) p1) (B.comp.coe (CubeCat.wk I) b_base) := by
        dsimp only [p1]
        have hcast2 : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I) (_ : CubeCat.wk I ≫ CubeCat.face1 I ≫ CubeCat.wk I = g')
            (z : B.fam.fiber (CubeCat.wk I ≫ CubeCat.face1 I ≫ CubeCat.wk I)),
            HEq (B.fam.restr (CubeCat.face1 I) g' (cast (congrArg B.fam.fiber ‹_›) z))
                (B.fam.restr (CubeCat.face1 I) _ z) := by rintro _ rfl _; rfl
        exact (hcast2 _ (by rw [CubeCat.face1_wk]) (uaCoe_path e a)).trans (uaCoe_path_face1 e a)
      -- On the RHS: `sec ≫ cubeLift base_map = (σ ≫ wk I) ≫ face0 I` because `snd(σ ≫ face0) = i0`!
      have hrhs_m : CubeCat.pair (𝟙 K) ((σ ≫ CubeCat.face0 (CubeCat.prod I CubeCat.one)) ≫
            CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one) ≫
            cubeLift ((σ ≫ CubeCat.face0 (CubeCat.prod I CubeCat.one)) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I ≫ 𝟙 I) =
          (σ ≫ CubeCat.wk I) ≫ CubeCat.face0 I := by
        apply CubeCat.prod_hom_ext
        · show _ ≫ CubeCat.wk I = _ ≫ CubeCat.wk I
          have hpfK : CubeCat.pair (𝟙 K) ((σ ≫ CubeCat.face0 (CubeCat.prod I CubeCat.one)) ≫
              CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one) ≫ K.wk = 𝟙 K := CubeCat.pair_fst ..
          rw [Category.assoc, cubeLift_wk, ← Category.assoc (CubeCat.pair (𝟙 K) _), hpfK, Category.id_comp,
            Category.comp_id, ← Category.assoc, hfwk, Category.assoc, CubeCat.face0_wk, Category.comp_id]
        · rw [Category.assoc]
          have hsndL : cubeLift ((σ ≫ CubeCat.face0 (CubeCat.prod I CubeCat.one)) ≫
              CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I ≫ 𝟙 I) ≫
              CubeCat.snd I CubeCat.one = CubeCat.snd K CubeCat.one := CubeCat.pair_snd ..
          rw [hsndL, CubeCat.pair_snd, Category.assoc, Category.assoc]
          have hf0 : CubeCat.face0 (CubeCat.prod I CubeCat.one) ≫ CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one =
              CubeCat.toZero (CubeCat.prod I CubeCat.one) ≫ CubeCat.i0 := CubeCat.pair_snd ..
          have hf0I : CubeCat.face0 I ≫ CubeCat.snd I CubeCat.one = CubeCat.toZero I ≫ CubeCat.i0 := CubeCat.pair_snd ..
          rw [hf0, hf0I]; funext _; rfl
      refine (?_ : HEq _ _).trans (B.fam.restr_heq_of_eq hrhs_m.symm _ fill_rev)
      refine (?_ : HEq _ _).trans (heq_of_eq (B.fam.restr_comp (σ ≫ CubeCat.wk I) (CubeCat.face0 I) (CubeCat.wk I ≫ 𝟙 I) fill_rev)).symm
      have hfill0 : HEq (B.fam.restr (CubeCat.face0 I) (CubeCat.wk I ≫ 𝟙 I) fill_rev)
          (B.comp.coe (CubeCat.wk I) b_base) := by
        dsimp only [fill_rev]
        have hcast2 : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I) (_ : CompStruct.cubeRev I ≫ CubeCat.wk I = g')
            (z : B.fam.fiber (CompStruct.cubeRev I ≫ CubeCat.wk I)),
            HEq (B.fam.restr (CubeCat.face0 I) g' (cast (congrArg B.fam.fiber ‹_›) z))
                (B.fam.restr (CubeCat.face0 I) _ z) := by rintro _ rfl _; rfl
        refine (hcast2 _ (by
          have h1 : CompStruct.cubeRev I ≫ CubeCat.wk I = CubeCat.wk I := CubeCat.pair_fst ..
          rw [Category.comp_id, h1]) _).trans ?_
        refine (heq_of_eq (B.fam.restr_comp (CubeCat.face0 I) (CompStruct.cubeRev I) (CubeCat.wk I) _).symm).trans ?_
        refine (B.fam.restr_heq_of_eq (CompStruct.face0_cubeRev I) (CubeCat.wk I) _).trans ?_
        exact heq_of_eq (B.comp.fill_face1 (CubeCat.wk I) Face.bot _ b_base _)
      have haux_r : ∀ (g₁ g₂ : I ⟶ I) (_ : g₁ = g₂) (x₁ : B.fam.fiber g₁) (x₂ : B.fam.fiber g₂),
          HEq x₁ x₂ → HEq (B.fam.restr (σ ≫ CubeCat.wk I) g₁ x₁) (B.fam.restr (σ ≫ CubeCat.wk I) g₂ x₂) := by
        rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      exact haux_r _ _ (by rw [← Category.assoc, CubeCat.face1_wk, ← Category.assoc, CubeCat.face0_wk]) _ _
        (hp1.trans hfill0.symm)
  let res : B.fam.fiber (CubeCat.wk I ≫ 𝟙 I) :=
    cast (congrArg B.fam.fiber (by rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp]))
      (B.comp.comp (CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I ≫ 𝟙 I) (bdryCube I) tube base hagree)
  ⟨res, ⟨by
    -- At `i = 0`, `comp_face` gives `tube` at `face0 I` = `uaCoe e a = strictUaCoe e a`!
    dsimp only [res]
    have hcast : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I)
        (_ : CubeCat.face1 (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I ≫ 𝟙 I = g')
        (z : B.fam.fiber _),
        HEq (B.fam.restr (CubeCat.face0 I) g' (cast (congrArg B.fam.fiber ‹_›) z))
            (B.fam.restr (CubeCat.face0 I) _ z) := by rintro _ rfl _; rfl
    refine (hcast _ (by rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp]) _).trans ?_
    have hcf := B.comp.comp_face (CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I ≫ 𝟙 I)
      (bdryCube I) tube base hagree (CubeCat.face0 I) (bdryCube_holds_face0 I)
    refine (heq_of_eq hcf).trans ?_
    dsimp only [Tube.at1, tube]
    have h0' : isAt0 ((CubeCat.face0 I ≫ CubeCat.face1 (CubeCat.prod I CubeCat.one)) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one)) = true := by
      rw [Category.assoc, CubeCat.face1_wk, Category.comp_id]; exact isAt0_face0 I
    simp only [h0', ↓reduceDIte]
    refine (cast_heq _ _).trans ?_
    rw [strictUaCoe_eq_uaCoe]
    exact B.fam.restr_heq_of_eq (by
      rw [Category.assoc, ← Category.assoc (CubeCat.face1 _), CubeCat.face1_wk, Category.id_comp, ← Category.assoc, CubeCat.face0_wk, Category.id_comp]) (𝟙 I) (uaCoe e a),
  by
    -- At `i = 1`, `comp_face` gives `tube` at `face1 I` = `fill_rev(1) = b_base = e(a)`!
    dsimp only [res]
    have hcast : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I)
        (_ : CubeCat.face1 (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I ≫ 𝟙 I = g')
        (z : B.fam.fiber _),
        HEq (B.fam.restr (CubeCat.face1 I) g' (cast (congrArg B.fam.fiber ‹_›) z))
            (B.fam.restr (CubeCat.face1 I) _ z) := by rintro _ rfl _; rfl
    refine (hcast _ (by rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp]) _).trans ?_
    have hcf := B.comp.comp_face (CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I ≫ 𝟙 I)
      (bdryCube I) tube base hagree (CubeCat.face1 I) (bdryCube_holds_face1 I)
    refine (heq_of_eq hcf).trans ?_
    dsimp only [Tube.at1, tube]
    have h1' : ¬ isAt0 ((CubeCat.face1 I ≫ CubeCat.face1 (CubeCat.prod I CubeCat.one)) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one)) = true := by
      rw [Category.assoc, CubeCat.face1_wk, Category.comp_id, isAt0_face1 I]; decide
    simp only [h1']
    refine (cast_heq _ _).trans ?_
    have hm1 : CubeCat.pair (𝟙 I) ((CubeCat.face1 I ≫ CubeCat.face1 (CubeCat.prod I CubeCat.one)) ≫
          CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one) ≫
          cubeLift ((CubeCat.face1 I ≫ CubeCat.face1 (CubeCat.prod I CubeCat.one)) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I ≫ 𝟙 I) =
        CubeCat.face1 I := by
      apply CubeCat.prod_hom_ext
      · change (CubeCat.pair (𝟙 I) _ ≫ cubeLift _) ≫ CubeCat.wk I = CubeCat.face1 I ≫ CubeCat.wk I
        rw [Category.assoc, cubeLift_wk, ← Category.assoc]
        have hpf : CubeCat.pair (𝟙 I) ((CubeCat.face1 I ≫ CubeCat.face1 (CubeCat.prod I CubeCat.one)) ≫
            CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one) ≫ CubeCat.wk I = 𝟙 I := CubeCat.pair_fst ..
        rw [hpf, Category.id_comp, Category.comp_id, Category.assoc,
          ← Category.assoc ((I.prod CubeCat.one).face1), CubeCat.face1_wk,
          Category.id_comp, CubeCat.face1_wk]
      · rw [Category.assoc]
        have hsndL : cubeLift ((CubeCat.face1 I ≫ CubeCat.face1 (CubeCat.prod I CubeCat.one)) ≫
            CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I ≫ 𝟙 I) ≫
            CubeCat.snd I CubeCat.one = CubeCat.snd I CubeCat.one := CubeCat.pair_snd ..
        rw [hsndL, CubeCat.pair_snd, Category.assoc]
        have hf1 : CubeCat.face1 (CubeCat.prod I CubeCat.one) ≫ CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one =
            CubeCat.toZero (CubeCat.prod I CubeCat.one) ≫ CubeCat.i1 := CubeCat.pair_snd ..
        have hf1I : CubeCat.face1 I ≫ CubeCat.snd I CubeCat.one = CubeCat.toZero I ≫ CubeCat.i1 := CubeCat.pair_snd ..
        rw [hf1, hf1I]; funext _; rfl
    refine (B.fam.restr_heq_of_eq hm1 _ fill_rev).trans ?_
    dsimp only [fill_rev]
    have hcast2 : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I) (_ : CompStruct.cubeRev I ≫ CubeCat.wk I = g')
        (z : B.fam.fiber (CompStruct.cubeRev I ≫ CubeCat.wk I)),
        HEq (B.fam.restr (CubeCat.face1 I) g' (cast (congrArg B.fam.fiber ‹_›) z))
            (B.fam.restr (CubeCat.face1 I) _ z) := by rintro _ rfl _; rfl
    refine (hcast2 _ (by
      have h1 : CompStruct.cubeRev I ≫ CubeCat.wk I = CubeCat.wk I := CubeCat.pair_fst ..
      rw [Category.comp_id, h1]) _).trans ?_
    refine (heq_of_eq (B.fam.restr_comp (CubeCat.face1 I) (CompStruct.cubeRev I) (CubeCat.wk I) _).symm).trans ?_
    refine (B.fam.restr_heq_of_eq (CompStruct.face1_cubeRev I) (CubeCat.wk I) _).trans ?_
    refine (heq_of_eq (B.comp.fill_face0 (CubeCat.wk I) Face.bot _ b_base _)).trans ?_
    exact (uaIn0_base_heq e a).trans (heq_of_eq (B.fam.restr_id (𝟙 I) (e.toMap.map (𝟙 I) a))).symm⟩⟩

end

end Cubical
