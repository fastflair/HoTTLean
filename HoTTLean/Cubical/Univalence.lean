module

public import HoTTLean.Cubical.Glue

/-!
# Cubical Univalence (`ua`) & Computational Transport for `fibU`

Using the fibrant CCHM `Glue` construction (`HoTTLean.Cubical.Glue`), constructs:
1. **Univalence Glue family `uaFam e : FibFam.{u} (CubeCat.prod I CubeCat.one)`**:
   For any context cube `I : CubeCat` and cubical equivalence `e : CubicalEquiv A B`
   between `A B : FibFam.{u} I`, `uaFam e` glues `(A, e)` at `i = 0` and `(B, id)` at `i = 1`
   over the boundary face `∂𝕀 = (i = 0) ∨ (i = 1)` with base `B.pull (CubeCat.wk I)`.
2. **Endpoint identifications** `uaAt0Equiv` (`(uaFam e).fam.fiber (face0 I) ≃ A.fam.fiber (𝟙 I)`)
   and `uaAt1Equiv` (`(uaFam e).fam.fiber (face1 I) ≃ B.fam.fiber (𝟙 I)`).
3. **Univalent transport `uaCoe e : A.fam.fiber (𝟙 I) → B.fam.fiber (𝟙 I)`** via Kan coercion
   `(uaFam e).comp.coe (𝟙 (I × 1))`.
4. **Computational β-rules**:
   - **General cubical β-path** (`uaCoe_path`, `uaCoe_path_face0`, `uaCoe_path_face1`):
     a cubical path in `B` connecting `uaCoe e a` (at `0`) to `B.comp.coe (CubeCat.wk I) (e(a))` (at `1`).
   - **Exact discrete β-rule** (`uaCoe_ofDiscrete`): for any Lean equivalence `e : X ≃ Y`,
     `uaCoe (CubicalEquiv.ofDiscreteEquiv e I) a = e a` on the nose!
5. **Univalence path in the fibrant universe `fibU`** (`uaPath`, `uaPath_at_i0`, `uaPath_at_i1`):
   for closed fibrant types `A B : FibFam.{u} CubeCat.zero` and `e : CubicalEquiv A B`,
   `uaPath e : II ⟶ fibU.Ty` is a morphism in `cSet` witnessing a line in `fibU`
   whose endpoints at `i0` and `i1` are canonically equivalent to `A` and `B`.
-/

noncomputable section

open CategoryTheory Opposite

namespace Cubical

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe u

/-! ## 1. Boundary Face `∂𝕀` on `I × 1` -/

/-- The boundary face `∂𝕀 = (i = 0) ∨ (i = 1)` on `I × 1`. -/
def bdryCube (I : CubeCat) : Face (CubeCat.prod I CubeCat.one).dim :=
  Face.or (Face.eq0 (CubeCat.snd I CubeCat.one 0)) (Face.eq1 (CubeCat.snd I CubeCat.one 0))

/-- Decidable check for whether `g : J ⟶ I × 1` lies on the `i = 0` face. -/
def isAt0 {I J : CubeCat} (g : J ⟶ CubeCat.prod I CubeCat.one) : Bool :=
  (Face.subst g (Face.eq0 (CubeCat.snd I CubeCat.one 0))).1 (fun _ => .mid)

theorem isAt0_eq_true_iff {I J : CubeCat} (g : J ⟶ CubeCat.prod I CubeCat.one) :
    isAt0 g = true ↔ (Face.eq0 (CubeCat.snd I CubeCat.one 0)).holds g :=
  (Face.eq_top_iff_mid _).symm

theorem holds_eq1_of_isAt0_false {I J : CubeCat} (g : J ⟶ CubeCat.prod I CubeCat.one)
    (h : (bdryCube I).holds g) (h0 : isAt0 g = false) :
    (Face.eq1 (CubeCat.snd I CubeCat.one 0)).holds g := by
  rcases (Face.holds_or_iff _ _ g).mp h with h' | h1
  · have ht : isAt0 g = true := (isAt0_eq_true_iff g).mpr h'
    exact Bool.noConfusion (h0.symm.trans ht)
  · exact h1

theorem isAt0_comp_of_true {I K J : CubeCat} (σ : K ⟶ J)
    (g : J ⟶ CubeCat.prod I CubeCat.one) (h0 : isAt0 g = true) :
    isAt0 (σ ≫ g) = true :=
  (isAt0_eq_true_iff (σ ≫ g)).mpr (Face.holds_comp σ ((isAt0_eq_true_iff g).mp h0))

theorem isAt0_false_of_holds_eq1 {I J : CubeCat} (g : J ⟶ CubeCat.prod I CubeCat.one)
    (h1 : (Face.eq1 (CubeCat.snd I CubeCat.one 0)).holds g) :
    isAt0 g = false := by
  cases h0 : isAt0 g with
  | false => rfl
  | true =>
    have he0 : FreeDM.subst g (CubeCat.snd I CubeCat.one 0) = FreeDM.bot :=
      (Face.holds_eq0_iff _ g).mp ((isAt0_eq_true_iff g).mp h0)
    have he1 : FreeDM.subst g (CubeCat.snd I CubeCat.one 0) = FreeDM.top :=
      (Face.holds_eq1_iff _ g).mp h1
    exact False.elim (FreeDM.bot_ne_top (he0.symm.trans he1))

theorem isAt0_comp_of_false {I K J : CubeCat} (σ : K ⟶ J)
    (g : J ⟶ CubeCat.prod I CubeCat.one) (h : (bdryCube I).holds g) (h0 : isAt0 g = false) :
    isAt0 (σ ≫ g) = false :=
  isAt0_false_of_holds_eq1 (σ ≫ g) (Face.holds_comp σ (holds_eq1_of_isAt0_false g h h0))

theorem isAt0_face0 (I : CubeCat) : isAt0 (CubeCat.face0 I) = true := by
  rw [isAt0_eq_true_iff, Face.holds_eq0_iff]
  exact congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i0)) 0

theorem holds_eq1_face1 (I : CubeCat) :
    (Face.eq1 (CubeCat.snd I CubeCat.one 0)).holds (CubeCat.face1 I) := by
  rw [Face.holds_eq1_iff]
  exact congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i1)) 0

theorem isAt0_face1 (I : CubeCat) : isAt0 (CubeCat.face1 I) = false :=
  isAt0_false_of_holds_eq1 (CubeCat.face1 I) (holds_eq1_face1 I)

theorem bdryCube_holds_face0 (I : CubeCat) : (bdryCube I).holds (CubeCat.face0 I) :=
  (Face.holds_or_iff _ _ _).mpr (Or.inl ((isAt0_eq_true_iff _).mp (isAt0_face0 I)))

theorem bdryCube_holds_face1 (I : CubeCat) : (bdryCube I).holds (CubeCat.face1 I) :=
  (Face.holds_or_iff _ _ _).mpr (Or.inr (holds_eq1_face1 I))

/-! ## 2. `GlueData` for Univalence (`uaGlueData`) -/

/-- Branch-indexed fiber: `A(g ≫ wk)` for `true` (`i = 0`), `B(g ≫ wk)` for `false` (`i = 1`). -/
def uaBranchType {I : CubeCat} (A B : FibFam.{u} I) {J : CubeCat}
    (g : J ⟶ CubeCat.prod I CubeCat.one) : Bool → Type u
  | true => A.fam.fiber (g ≫ CubeCat.wk I)
  | false => B.fam.fiber (g ≫ CubeCat.wk I)

/-- The fiber of `uaGlueData e` at `g : J ⟶ I × 1` (with `∂𝕀` holding on `g`). -/
def uaTFiber {I : CubeCat} (A B : FibFam.{u} I) {J : CubeCat}
    (g : J ⟶ CubeCat.prod I CubeCat.one) : Type u :=
  uaBranchType A B g (isAt0 g)

/-- Restriction on `uaTFiber` along `σ : K ⟶ J`. -/
def uaTRestr {I : CubeCat} (A B : FibFam.{u} I) {K J : CubeCat}
    (σ : K ⟶ J) (g : J ⟶ CubeCat.prod I CubeCat.one) (h : (bdryCube I).holds g)
    (x : uaTFiber A B g) : uaTFiber A B (σ ≫ g) :=
  if h0 : isAt0 g = true then
    cast (congrArg (uaBranchType A B (σ ≫ g)) (isAt0_comp_of_true σ g h0).symm)
      (A.fam.restr σ (g ≫ CubeCat.wk I) (cast (congrArg (uaBranchType A B g) h0) x))
  else
    have hf : isAt0 g = false := Bool.eq_false_iff.mpr h0
    cast (congrArg (uaBranchType A B (σ ≫ g)) (isAt0_comp_of_false σ g h hf).symm)
      (B.fam.restr σ (g ≫ CubeCat.wk I) (cast (congrArg (uaBranchType A B g) hf) x))

theorem uaTRestr_id {I : CubeCat} (A B : FibFam.{u} I) {J : CubeCat}
    (g : J ⟶ CubeCat.prod I CubeCat.one) (h : (bdryCube I).holds g)
    (x : uaTFiber A B g) : uaTRestr A B (𝟙 J) g h x = x := by
  dsimp only [uaTRestr]
  by_cases h0 : isAt0 g = true
  · simp only [h0, ↓reduceDIte]
    exact eq_of_heq ((cast_heq _ _).trans
      ((heq_of_eq (A.fam.restr_id (g ≫ CubeCat.wk I) _)).trans (cast_heq _ _)))
  · simp only [h0, Bool.false_eq_true, ↓reduceDIte]
    exact eq_of_heq ((cast_heq _ _).trans
      ((heq_of_eq (B.fam.restr_id (g ≫ CubeCat.wk I) _)).trans (cast_heq _ _)))

theorem uaTRestr_comp {I : CubeCat} (A B : FibFam.{u} I) {L K J : CubeCat}
    (τ : L ⟶ K) (σ : K ⟶ J) (g : J ⟶ CubeCat.prod I CubeCat.one) (h : (bdryCube I).holds g)
    (x : uaTFiber A B g) :
    uaTRestr A B (τ ≫ σ) g h x =
      uaTRestr A B τ (σ ≫ g) (Face.holds_comp σ h) (uaTRestr A B σ g h x) := by
  dsimp only [uaTRestr]
  by_cases h0 : isAt0 g = true
  · have h0σ : isAt0 (σ ≫ g) = true := isAt0_comp_of_true σ g h0
    simp only [h0, h0σ, ↓reduceDIte]
    refine eq_of_heq ((cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm))
    rw [cast_cast, cast_eq]
    exact heq_of_eq (A.fam.restr_comp τ σ (g ≫ CubeCat.wk I) _)
  · have hf : isAt0 g = false := Bool.eq_false_iff.mpr h0
    have h0σ : ¬ isAt0 (σ ≫ g) = true := by
      rw [isAt0_comp_of_false σ g h hf]; decide
    simp only [h0, h0σ, Bool.false_eq_true, ↓reduceDIte]
    refine eq_of_heq ((cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm))
    rw [cast_cast, cast_eq]
    exact heq_of_eq (B.fam.restr_comp τ σ (g ≫ CubeCat.wk I) _)

/-- Equivalence map on `uaTFiber`: `e.toMap` at `i = 0` and `id` at `i = 1`. -/
def uaEMap {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B) {J : CubeCat}
    (g : J ⟶ CubeCat.prod I CubeCat.one) (x : uaTFiber A B g) :
    B.fam.fiber (g ≫ CubeCat.wk I) :=
  if h0 : isAt0 g = true then
    e.toMap.map (g ≫ CubeCat.wk I) (cast (congrArg (uaBranchType A B g) h0) x)
  else
    cast (congrArg (uaBranchType A B g) (Bool.eq_false_iff.mpr h0)) x

theorem uaEMap_restr {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B) {K J : CubeCat}
    (σ : K ⟶ J) (g : J ⟶ CubeCat.prod I CubeCat.one) (h : (bdryCube I).holds g)
    (x : uaTFiber A B g) :
    B.fam.restr σ (g ≫ CubeCat.wk I) (uaEMap e g x) =
      uaEMap e (σ ≫ g) (uaTRestr A B σ g h x) := by
  dsimp only [uaEMap, uaTRestr]
  by_cases h0 : isAt0 g = true
  · have h0' : isAt0 (σ ≫ g) = true := isAt0_comp_of_true σ g h0
    simp only [h0, h0', ↓reduceDIte, cast_cast, cast_eq]
    exact e.toMap.map_restr σ (g ≫ CubeCat.wk I) _
  · have hf : isAt0 g = false := Bool.eq_false_iff.mpr h0
    have h0' : ¬ isAt0 (σ ≫ g) = true := by
      rw [isAt0_comp_of_false σ g h hf]; decide
    simp only [h0, h0', Bool.false_eq_true, ↓reduceDIte, cast_cast, cast_eq]

/-- Local `HSFam` on `J` for `uaGlueData` at `g : J ⟶ I × 1`. -/
def uaBranchFam {I : CubeCat} (A B : FibFam.{u} I) {J : CubeCat}
    (g : J ⟶ CubeCat.prod I CubeCat.one) (h : (bdryCube I).holds g) : HSFam.{u} J where
  fiber σ := uaTFiber A B (σ ≫ g)
  restr τ σ x := uaTRestr A B τ (σ ≫ g) (Face.holds_comp σ h) x
  restr_id σ x := uaTRestr_id A B (σ ≫ g) (Face.holds_comp σ h) x
  restr_comp τ₁ τ₂ σ x := uaTRestr_comp A B τ₁ τ₂ (σ ≫ g) (Face.holds_comp σ h) x

/-- Local `FamMap` on `J` for `uaGlueData` at `g : J ⟶ I × 1`. -/
def uaBranchMap {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B) {J : CubeCat}
    (g : J ⟶ CubeCat.prod I CubeCat.one) (h : (bdryCube I).holds g) :
    FamMap (uaBranchFam A B g h) ((B.pull (CubeCat.wk I)).fam.pull g) where
  map σ x := uaEMap e (σ ≫ g) x
  map_restr τ σ x := uaEMap_restr e τ (σ ≫ g) (Face.holds_comp σ h) x

theorem uaBranchFam_eq_A {I : CubeCat} (A B : FibFam.{u} I) {J : CubeCat}
    (g : J ⟶ CubeCat.prod I CubeCat.one) (h : (bdryCube I).holds g) (h0 : isAt0 g = true) :
    uaBranchFam A B g h = A.fam.pull (g ≫ CubeCat.wk I) := by
  apply HSFam.ext
  · intro K σ
    exact congrArg (uaBranchType A B (σ ≫ g)) (isAt0_comp_of_true σ g h0)
  · intro L K τ σ x₁ x₂ hx
    dsimp only [uaBranchFam, uaTRestr, HSFam.pull]
    have h0σ : isAt0 (σ ≫ g) = true := isAt0_comp_of_true σ g h0
    simp only [h0σ, ↓reduceDIte]
    refine (cast_heq _ _).trans ?_
    have hEq : cast (congrArg (uaBranchType A B (σ ≫ g)) h0σ) x₁ = x₂ :=
      eq_of_heq ((cast_heq _ _).trans hx)
    rw [hEq]; rfl

theorem uaBranchFam_eq_B {I : CubeCat} (A B : FibFam.{u} I) {J : CubeCat}
    (g : J ⟶ CubeCat.prod I CubeCat.one) (h : (bdryCube I).holds g) (h0 : isAt0 g = false) :
    uaBranchFam A B g h = B.fam.pull (g ≫ CubeCat.wk I) := by
  apply HSFam.ext
  · intro K σ
    exact congrArg (uaBranchType A B (σ ≫ g)) (isAt0_comp_of_false σ g h h0)
  · intro L K τ σ x₁ x₂ hx
    dsimp only [uaBranchFam, uaTRestr, HSFam.pull]
    have h0σ : ¬ isAt0 (σ ≫ g) = true := by
      rw [isAt0_comp_of_false σ g h h0]; decide
    simp only [h0σ]
    refine (cast_heq _ _).trans ?_
    have hEq : cast (congrArg (uaBranchType A B (σ ≫ g)) (Bool.eq_false_iff.mpr h0σ)) x₁ = x₂ :=
      eq_of_heq ((cast_heq _ _).trans hx)
    rw [hEq]; rfl

theorem uaBranchMap_heq_A {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B) {J : CubeCat}
    (g : J ⟶ CubeCat.prod I CubeCat.one) (h : (bdryCube I).holds g) (h0 : isAt0 g = true) :
    HEq (uaBranchMap e g h) (e.toMap.pull (g ≫ CubeCat.wk I)) := by
  have hfam : uaBranchFam A B g h = A.fam.pull (g ≫ CubeCat.wk I) := uaBranchFam_eq_A A B g h h0
  have hmk : ∀ (F₁ F₂ : HSFam.{u} J) (hF : F₁ = F₂)
      (m₁ : FamMap F₁ (B.fam.pull (g ≫ CubeCat.wk I)))
      (m₂ : FamMap F₂ (B.fam.pull (g ≫ CubeCat.wk I))),
      (∀ {K : CubeCat} (σ : K ⟶ J) (x₁ : F₁.fiber σ) (x₂ : F₂.fiber σ),
        HEq x₁ x₂ → m₁.map σ x₁ = m₂.map σ x₂) →
      HEq m₁ m₂ := by
    rintro _ _ rfl m₁ m₂ hm
    refine heq_of_eq ?_
    cases m₁; cases m₂; congr
    funext K σ x; exact hm σ x x HEq.rfl
  refine hmk _ _ hfam _ _ fun {K} σ x₁ x₂ hx => ?_
  dsimp only [uaBranchMap, uaEMap, FamMap.pull]
  have h0σ : isAt0 (σ ≫ g) = true := isAt0_comp_of_true σ g h0
  simp only [h0σ, ↓reduceDIte]
  exact congrArg (e.toMap.map (σ ≫ g ≫ CubeCat.wk I)) (eq_of_heq ((cast_heq _ _).trans hx))

theorem uaBranchMap_heq_B {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B) {J : CubeCat}
    (g : J ⟶ CubeCat.prod I CubeCat.one) (h : (bdryCube I).holds g) (h0 : isAt0 g = false) :
    HEq (uaBranchMap e g h) (FamMap.id (B.fam.pull (g ≫ CubeCat.wk I))) := by
  have hfam : uaBranchFam A B g h = B.fam.pull (g ≫ CubeCat.wk I) := uaBranchFam_eq_B A B g h h0
  have hmk : ∀ (F₁ F₂ : HSFam.{u} J) (hF : F₁ = F₂)
      (m₁ : FamMap F₁ (B.fam.pull (g ≫ CubeCat.wk I)))
      (m₂ : FamMap F₂ (B.fam.pull (g ≫ CubeCat.wk I))),
      (∀ {K : CubeCat} (σ : K ⟶ J) (x₁ : F₁.fiber σ) (x₂ : F₂.fiber σ),
        HEq x₁ x₂ → m₁.map σ x₁ = m₂.map σ x₂) →
      HEq m₁ m₂ := by
    rintro _ _ rfl m₁ m₂ hm
    refine heq_of_eq ?_
    cases m₁; cases m₂; congr
    funext K σ x; exact hm σ x x HEq.rfl
  refine hmk _ _ hfam _ _ fun {K} σ x₁ x₂ hx => ?_
  dsimp only [uaBranchMap, uaEMap, FamMap.id]
  have h0σ : ¬ isAt0 (σ ≫ g) = true := by
    rw [isAt0_comp_of_false σ g h h0]; decide
  simp only [h0σ]
  exact eq_of_heq ((cast_heq _ _).trans hx)

def transportComp {J : CubeCat} {F₁ F₂ : HSFam.{u} J} (hF : F₁ = F₂) (c : CompStruct F₁) :
    CompStruct F₂ :=
  hF ▸ c

theorem transportComp_pull {K J : CubeCat} (σ : K ⟶ J) {F₁ F₂ : HSFam.{u} J}
    (hF : F₁ = F₂) (c : CompStruct F₁) :
    (transportComp hF c).pull σ = transportComp (congrArg (HSFam.pull σ) hF) (c.pull σ) := by
  subst hF; rfl

def transportExtend {J : CubeCat} {F₁ F₂ B' : HSFam.{u} J}
    {m₁ : FamMap F₁ B'} {m₂ : FamMap F₂ B'}
    (hF : F₁ = F₂) (hm : HEq m₁ m₂)
    (ext₁ : ∀ (b : B'.fiber (𝟙 J)) (ψ : Face J.dim),
      PartialFiber F₁ B' m₁ (𝟙 J) b ψ → FiberElem F₁ B' m₁ (𝟙 J) b)
    (b : B'.fiber (𝟙 J)) (ψ : Face J.dim) (u : PartialFiber F₂ B' m₂ (𝟙 J) b ψ) :
    FiberElem F₂ B' m₂ (𝟙 J) b := by
  subst hF
  cases eq_of_heq hm
  exact ext₁ b ψ u

theorem transportExtend_face {J : CubeCat} {F₁ F₂ B' : HSFam.{u} J}
    {m₁ : FamMap F₁ B'} {m₂ : FamMap F₂ B'}
    (hF : F₁ = F₂) (hm : HEq m₁ m₂)
    (ext₁ : ∀ (b : B'.fiber (𝟙 J)) (ψ : Face J.dim),
      PartialFiber F₁ B' m₁ (𝟙 J) b ψ → FiberElem F₁ B' m₁ (𝟙 J) b)
    (hface₁ : ∀ (b : B'.fiber (𝟙 J)) (ψ : Face J.dim) (u : PartialFiber F₁ B' m₁ (𝟙 J) b ψ)
      {K : CubeCat} (σ : K ⟶ J) (hσ : ψ.holds σ), (ext₁ b ψ u).restr σ = u.val σ hσ)
    (b : B'.fiber (𝟙 J)) (ψ : Face J.dim) (u : PartialFiber F₂ B' m₂ (𝟙 J) b ψ)
    {K : CubeCat} (σ : K ⟶ J) (hσ : ψ.holds σ) :
    (transportExtend hF hm ext₁ b ψ u).restr σ = u.val σ hσ := by
  subst hF
  cases eq_of_heq hm
  exact hface₁ b ψ u σ hσ

theorem transportExtend_nat_core {I K J : CubeCat} {A B : FibFam.{u} I}
    (e : CubicalEquiv A B) (σ : K ⟶ J) (g : J ⟶ CubeCat.prod I CubeCat.one)
    (F₁ : HSFam.{u} J) (m₁ : FamMap F₁ (B.fam.pull (g ≫ CubeCat.wk I)))
    (hF₁ : A.fam.pull (g ≫ CubeCat.wk I) = F₁) (hm₁ : HEq (e.toMap.pull (g ≫ CubeCat.wk I)) m₁)
    (hF₂ : A.fam.pull ((σ ≫ g) ≫ CubeCat.wk I) = F₁.pull σ)
    (hm₂ : HEq (e.toMap.pull ((σ ≫ g) ≫ CubeCat.wk I)) (m₁.pull σ))
    (b : B.fam.fiber (g ≫ CubeCat.wk I)) (ψ : Face J.dim)
    (u : PartialFiber F₁ (B.fam.pull (g ≫ CubeCat.wk I)) m₁ (𝟙 J) b ψ)
    (u' : PartialFiber (F₁.pull σ) (B.fam.pull ((σ ≫ g) ≫ CubeCat.wk I)) (m₁.pull σ) (𝟙 K)
      (B.fam.restr σ (g ≫ CubeCat.wk I) b) (Face.subst σ ψ))
    (hu : ∀ {M : CubeCat} (τ : M ⟶ K) (hτ : (Face.subst σ ψ).holds τ),
      HEq (u'.val τ hτ).val (u.val (τ ≫ σ) ((Face.holds_subst_iff ψ σ τ).mp hτ)).val ∧
      HEq (u'.val τ hτ).path (u.val (τ ≫ σ) ((Face.holds_subst_iff ψ σ τ).mp hτ)).path) :
    (FiberElem.restr σ
        (transportExtend hF₁ hm₁ (fun b' ψ' v => (e.pull (g ≫ CubeCat.wk I)).extend (𝟙 J) b' ψ' v) b ψ u)).val =
        (transportExtend hF₂ hm₂ (fun b' ψ' v => (e.pull ((σ ≫ g) ≫ CubeCat.wk I)).extend (𝟙 K) b' ψ' v)
          (B.fam.restr σ (g ≫ CubeCat.wk I) b) (Face.subst σ ψ) u').val ∧
      (FiberElem.restr σ
        (transportExtend hF₁ hm₁ (fun b' ψ' v => (e.pull (g ≫ CubeCat.wk I)).extend (𝟙 J) b' ψ' v) b ψ u)).path =
        (transportExtend hF₂ hm₂ (fun b' ψ' v => (e.pull ((σ ≫ g) ≫ CubeCat.wk I)).extend (𝟙 K) b' ψ' v)
          (B.fam.restr σ (g ≫ CubeCat.wk I) b) (Face.subst σ ψ) u').path := by
  subst hF₁
  cases eq_of_heq hm₁
  dsimp only [transportExtend]
  have hnat := e.extend_natural σ (g ≫ CubeCat.wk I) b ψ (CubicalEquiv.PartialFiber.unpull (g ≫ CubeCat.wk I) u)
  have hu'_eq : CubicalEquiv.PartialFiber.unpull ((σ ≫ g) ≫ CubeCat.wk I) u' =
      (CubicalEquiv.PartialFiber.unpull (g ≫ CubeCat.wk I) u).pull σ := by
    apply CubicalEquiv.PartialFiber.ext
    intro M τ hτ
    have ⟨hv, hp⟩ := hu τ hτ
    exact FiberElem.ext (eq_of_heq hv) (eq_of_heq hp)
  have hval : ((e.extend (g ≫ CubeCat.wk I) b ψ (CubicalEquiv.PartialFiber.unpull (g ≫ CubeCat.wk I) u)).restr σ).val =
      (e.extend (σ ≫ g ≫ CubeCat.wk I) (B.fam.restr σ (g ≫ CubeCat.wk I) b) (Face.subst σ ψ)
        (CubicalEquiv.PartialFiber.unpull ((σ ≫ g) ≫ CubeCat.wk I) u')).val := by
    rw [hu'_eq]; exact congrArg FiberElem.val hnat
  have hpath : ((e.extend (g ≫ CubeCat.wk I) b ψ (CubicalEquiv.PartialFiber.unpull (g ≫ CubeCat.wk I) u)).restr σ).path =
      (e.extend (σ ≫ g ≫ CubeCat.wk I) (B.fam.restr σ (g ≫ CubeCat.wk I) b) (Face.subst σ ψ)
        (CubicalEquiv.PartialFiber.unpull ((σ ≫ g) ≫ CubeCat.wk I) u')).path := by
    rw [hu'_eq]; exact congrArg FiberElem.path hnat
  exact ⟨hval, hpath⟩

/-- The `GlueData` for univalence: `(A, e)` at `i = 0` and `(B, id)` at `i = 1` over `B.pull (wk I)`. -/
def uaGlueData {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B) :
    GlueData (B.pull (CubeCat.wk I)) (bdryCube I) where
  tfiber g _ := uaTFiber A B g
  trestr σ g h x := uaTRestr A B σ g h x
  trestr_id g h x := uaTRestr_id A B g h x
  trestr_comp τ σ g h x := uaTRestr_comp A B τ σ g h x
  tcomp g h :=
    if h0 : isAt0 g = true then
      transportComp (uaBranchFam_eq_A A B g h h0).symm (A.comp.pull (g ≫ CubeCat.wk I))
    else
      transportComp (uaBranchFam_eq_B A B g h (Bool.eq_false_iff.mpr h0)).symm (B.comp.pull (g ≫ CubeCat.wk I))
  tcomp_natural σ g h := by
    by_cases h0 : isAt0 g = true
    · have h0' : isAt0 (σ ≫ g) = true := isAt0_comp_of_true σ g h0
      simp only [h0, h0', ↓reduceDIte]
      exact transportComp_pull σ (uaBranchFam_eq_A A B g h h0).symm (A.comp.pull (g ≫ CubeCat.wk I))
    · have hf : isAt0 g = false := Bool.eq_false_iff.mpr h0
      have h0' : ¬ isAt0 (σ ≫ g) = true := by rw [isAt0_comp_of_false σ g h hf]; decide
      simp only [h0, h0', Bool.false_eq_true]
      exact transportComp_pull σ (uaBranchFam_eq_B A B g h hf).symm (B.comp.pull (g ≫ CubeCat.wk I))
  emap g _ x := uaEMap e g x
  emap_restr σ g h x := uaEMap_restr e σ g h x
  eextend {J} g h b ψ u :=
    if h0 : isAt0 g = true then
      transportExtend (uaBranchFam_eq_A A B g h h0).symm (uaBranchMap_heq_A e g h h0).symm
        (fun b' ψ' v => (e.pull (g ≫ CubeCat.wk I)).extend (𝟙 J) b' ψ' v) b ψ u
    else
      have hf : isAt0 g = false := Bool.eq_false_iff.mpr h0
      transportExtend (uaBranchFam_eq_B A B g h hf).symm (uaBranchMap_heq_B e g h hf).symm
        (fun b' ψ' v => ((CubicalEquiv.id B).pull (g ≫ CubeCat.wk I)).extend (𝟙 J) b' ψ' v) b ψ u
  eextend_face {J} g h b ψ u {K} σ hσ := by
    by_cases h0 : isAt0 g = true
    · simp only [h0, ↓reduceDIte]
      exact transportExtend_face (uaBranchFam_eq_A A B g h h0).symm (uaBranchMap_heq_A e g h h0).symm
        (fun b' ψ' v => (e.pull (g ≫ CubeCat.wk I)).extend (𝟙 J) b' ψ' v)
        (fun b' ψ' v {_} τ hτ => (e.pull (g ≫ CubeCat.wk I)).extend_face (𝟙 J) b' ψ' v τ hτ)
        b ψ u σ hσ
    · have hf : isAt0 g = false := Bool.eq_false_iff.mpr h0
      simp only [h0, Bool.false_eq_true]
      exact transportExtend_face (uaBranchFam_eq_B A B g h hf).symm (uaBranchMap_heq_B e g h hf).symm
        (fun b' ψ' v => ((CubicalEquiv.id B).pull (g ≫ CubeCat.wk I)).extend (𝟙 J) b' ψ' v)
        (fun b' ψ' v {_} τ hτ => ((CubicalEquiv.id B).pull (g ≫ CubeCat.wk I)).extend_face (𝟙 J) b' ψ' v τ hτ)
        b ψ u σ hσ
  eextend_natural {K J} σ g h b ψ u := by
    by_cases h0 : isAt0 g = true
    · have h0' : isAt0 (σ ≫ g) = true := isAt0_comp_of_true σ g h0
      simp only [h0, h0', ↓reduceDIte]
      refine transportExtend_nat_core e σ g
        (uaBranchFam A B g h) (uaBranchMap e g h)
        (uaBranchFam_eq_A A B g h h0).symm (uaBranchMap_heq_A e g h h0).symm
        (uaBranchFam_eq_A A B (σ ≫ g) (Face.holds_comp σ h) h0').symm
        (uaBranchMap_heq_A e (σ ≫ g) (Face.holds_comp σ h) h0').symm
        b ψ u _ ?_
      intro M τ hτ; exact ⟨HEq.rfl, HEq.rfl⟩
    · have hf : isAt0 g = false := Bool.eq_false_iff.mpr h0
      have hf' : isAt0 (σ ≫ g) = false := isAt0_comp_of_false σ g h hf
      have h0' : ¬ isAt0 (σ ≫ g) = true := by rw [hf']; decide
      simp only [h0, h0', Bool.false_eq_true, ↓reduceDIte]
      refine transportExtend_nat_core (CubicalEquiv.id B) σ g
        (uaBranchFam A B g h) (uaBranchMap e g h)
        (uaBranchFam_eq_B A B g h hf).symm (uaBranchMap_heq_B e g h hf).symm
        (uaBranchFam_eq_B A B (σ ≫ g) (Face.holds_comp σ h) hf').symm
        (uaBranchMap_heq_B e (σ ≫ g) (Face.holds_comp σ h) hf').symm
        b ψ u _ ?_
      intro M τ hτ; exact ⟨HEq.rfl, HEq.rfl⟩

/-! ## 3. The Univalence Line `uaFam`, Endpoints, Transport & β-Rules -/

/-- The univalence fibrant family `uaFam e : FibFam.{u} (I × 1)` connecting `A` (at `0`) to `B` (at `1`). -/
def uaFam {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B) :
    FibFam.{u} (CubeCat.prod I CubeCat.one) :=
  fibGlueFam (uaGlueData e)

/-- At `i = 0`, `uaTFiber A B (face0 I)` is canonically equal to `A.fam.fiber (𝟙 I)`. -/
theorem uaTFiber_face0 {I : CubeCat} (A B : FibFam.{u} I) :
    uaTFiber A B (CubeCat.face0 I) = A.fam.fiber (𝟙 I) := by
  dsimp only [uaTFiber]
  rw [isAt0_face0 I]
  dsimp only [uaBranchType]
  rw [CubeCat.face0_wk]

/-- At `i = 1`, `uaTFiber A B (face1 I)` is canonically equal to `B.fam.fiber (𝟙 I)`. -/
theorem uaTFiber_face1 {I : CubeCat} (A B : FibFam.{u} I) :
    uaTFiber A B (CubeCat.face1 I) = B.fam.fiber (𝟙 I) := by
  dsimp only [uaTFiber]
  rw [isAt0_face1 I]
  dsimp only [uaBranchType]
  rw [CubeCat.face1_wk]

/-- Embed `a : A(𝟙 I)` into the `i = 0` fiber of `uaFam e`. -/
def uaIn0 {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B)
    (a : A.fam.fiber (𝟙 I)) : (uaFam e).fam.fiber (CubeCat.face0 I) :=
  glueOfFace (uaGlueData e) (CubeCat.face0 I) (bdryCube_holds_face0 I)
    (cast (uaTFiber_face0 A B).symm a)

/-- Extract `A(𝟙 I)` from the `i = 0` fiber of `uaFam e`. -/
def uaOut0 {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B)
    (x : (uaFam e).fam.fiber (CubeCat.face0 I)) : A.fam.fiber (𝟙 I) :=
  cast (uaTFiber_face0 A B) (x.face (𝟙 I) (bdryCube_holds_face0 I))

/-- Exact equivalence between the `i = 0` fiber of `uaFam e` and `A(𝟙 I)`. -/
def uaAt0Equiv {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B) :
    (uaFam e).fam.fiber (CubeCat.face0 I) ≃ A.fam.fiber (𝟙 I) where
  toFun := uaOut0 e
  invFun := uaIn0 e
  left_inv x := by
    dsimp only [uaIn0, uaOut0]
    rw [cast_cast, cast_eq]
    exact glueOfFace_eta (uaGlueData e) (CubeCat.face0 I) (bdryCube_holds_face0 I) x
  right_inv a := by
    dsimp only [uaIn0, uaOut0]
    rw [glueOfFace_face, cast_cast, cast_eq]

/-- Embed `b : B(𝟙 I)` into the `i = 1` fiber of `uaFam e`. -/
def uaIn1 {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B)
    (b : B.fam.fiber (𝟙 I)) : (uaFam e).fam.fiber (CubeCat.face1 I) :=
  glueOfFace (uaGlueData e) (CubeCat.face1 I) (bdryCube_holds_face1 I)
    (cast (uaTFiber_face1 A B).symm b)

/-- Extract `B(𝟙 I)` from the `i = 1` fiber of `uaFam e`. -/
def uaOut1 {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B)
    (x : (uaFam e).fam.fiber (CubeCat.face1 I)) : B.fam.fiber (𝟙 I) :=
  cast (uaTFiber_face1 A B) (x.face (𝟙 I) (bdryCube_holds_face1 I))

/-- Exact equivalence between the `i = 1` fiber of `uaFam e` and `B(𝟙 I)`. -/
def uaAt1Equiv {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B) :
    (uaFam e).fam.fiber (CubeCat.face1 I) ≃ B.fam.fiber (𝟙 I) where
  toFun := uaOut1 e
  invFun := uaIn1 e
  left_inv x := by
    dsimp only [uaIn1, uaOut1]
    rw [cast_cast, cast_eq]
    exact glueOfFace_eta (uaGlueData e) (CubeCat.face1 I) (bdryCube_holds_face1 I) x
  right_inv b := by
    dsimp only [uaIn1, uaOut1]
    rw [glueOfFace_face, cast_cast, cast_eq]

/-- For `uaGlueData e`, `uaOut1 e x` agrees with `x.base` (up to `face1_wk`). -/
theorem uaOut1_heq_base {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B)
    (x : (uaFam e).fam.fiber (CubeCat.face1 I)) :
    HEq (uaOut1 e x) x.base := by
  have hcoh := x.coh (𝟙 I) (bdryCube_holds_face1 I)
  have hid := B.fam.restr_id (CubeCat.face1 I ≫ CubeCat.wk I) x.base
  have hbase : uaEMap e (CubeCat.face1 I) (x.face (𝟙 I) (bdryCube_holds_face1 I)) = x.base :=
    hcoh.trans hid
  dsimp only [uaOut1]
  refine (cast_heq _ _).trans ?_
  rw [← hbase]
  dsimp only [uaEMap]
  have h1 : ¬ isAt0 (CubeCat.face1 I) = true := by rw [isAt0_face1 I]; decide
  simp only [h1]
  exact (cast_heq _ _).symm

/-- For `uaGlueData e`, `(uaIn0 e a).base` equals `e.toMap.map (𝟙 I) a` (up to `face0_wk`). -/
theorem uaIn0_base_heq {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B)
    (a : A.fam.fiber (𝟙 I)) :
    HEq (uaIn0 e a).base (e.toMap.map (𝟙 I) a) := by
  dsimp only [uaIn0, glueOfFace, uaGlueData, uaEMap]
  have h0 : isAt0 (CubeCat.face0 I) = true := isAt0_face0 I
  simp only [h0, ↓reduceDIte]
  have haux : ∀ (g : I ⟶ I) (hg : g = 𝟙 I) (y : A.fam.fiber g),
      HEq y a → HEq (e.toMap.map g y) (e.toMap.map (𝟙 I) a) := by
    rintro _ rfl _ hy; cases eq_of_heq hy; rfl
  exact haux (CubeCat.face0 I ≫ CubeCat.wk I) (CubeCat.face0_wk I) _
    ((cast_heq _ _).trans (cast_heq _ _))

/-- Univalent transport `uaCoe e : A(𝟙 I) → B(𝟙 I)` along `uaFam e`. -/
def uaCoe {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B)
    (a : A.fam.fiber (𝟙 I)) : B.fam.fiber (𝟙 I) :=
  uaOut1 e ((uaFam e).comp.coe (𝟙 (CubeCat.prod I CubeCat.one)) (uaIn0 e a))

/-- General cubical univalence β-path: a path in `B` over `I × 1` connecting
    `uaCoe e a` (at `0`) to `B.comp.coe (wk I) (e(a))` (at `1`)! -/
def uaCoe_path {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B)
    (a : A.fam.fiber (𝟙 I)) :
    B.fam.fiber (CubeCat.wk I ≫ CubeCat.face1 I ≫ CubeCat.wk I) :=
  pshGlueFam_coe_base_path (uaGlueData e) (𝟙 (CubeCat.prod I CubeCat.one))
    (uaIn0 e a) (bdryCube_holds_face1 I)

theorem uaCoe_path_face0 {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B)
    (a : A.fam.fiber (𝟙 I)) :
    HEq (B.fam.restr (CubeCat.face0 I) (CubeCat.wk I ≫ CubeCat.face1 I ≫ CubeCat.wk I)
      (uaCoe_path e a)) (uaCoe e a) :=
  (pshGlueFam_coe_base_path_face0 (uaGlueData e) (𝟙 (CubeCat.prod I CubeCat.one))
    (uaIn0 e a) (bdryCube_holds_face1 I)).trans (uaOut1_heq_base e _).symm

theorem uaCoe_path_face1 {I : CubeCat} {A B : FibFam.{u} I} (e : CubicalEquiv A B)
    (a : A.fam.fiber (𝟙 I)) :
    HEq (B.fam.restr (CubeCat.face1 I) (CubeCat.wk I ≫ CubeCat.face1 I ≫ CubeCat.wk I)
      (uaCoe_path e a))
      (B.comp.coe (CubeCat.wk I) (uaIn0 e a).base) :=
  pshGlueFam_coe_base_path_face1 (uaGlueData e) (𝟙 (CubeCat.prod I CubeCat.one))
    (uaIn0 e a) (bdryCube_holds_face1 I)

/-- **Exact computational β-rule for discrete equivalences**:
    transporting `a : X` along `uaFam (CubicalEquiv.ofDiscreteEquiv e I)` computes `e a` on the nose! -/
theorem uaCoe_ofDiscrete {X Y : Type u} (e : X ≃ Y) (I : CubeCat) (a : X) :
    uaCoe (CubicalEquiv.ofDiscreteEquiv e I) a = e a := by
  have h1 := uaOut1_heq_base (CubicalEquiv.ofDiscreteEquiv e I)
    ((uaFam (CubicalEquiv.ofDiscreteEquiv e I)).comp.coe (𝟙 (CubeCat.prod I CubeCat.one))
      (uaIn0 (CubicalEquiv.ofDiscreteEquiv e I) a))
  have h2 : ((uaFam (CubicalEquiv.ofDiscreteEquiv e I)).comp.coe (𝟙 (CubeCat.prod I CubeCat.one))
      (uaIn0 (CubicalEquiv.ofDiscreteEquiv e I) a)).base =
      (uaIn0 (CubicalEquiv.ofDiscreteEquiv e I) a).base :=
    pshGlueFam_comp_base_ofDiscrete (uaGlueData (CubicalEquiv.ofDiscreteEquiv e I))
      (𝟙 (CubeCat.prod I CubeCat.one)) Face.bot
      (PartialElem.bot (pshGlueFam (uaGlueData (CubicalEquiv.ofDiscreteEquiv e I)))
        (𝟙 (CubeCat.prod I CubeCat.one)))
      (uaIn0 (CubicalEquiv.ofDiscreteEquiv e I) a)
      (fun _ h => False.elim (Face.not_holds_bot h))
  have h3 := uaIn0_base_heq (CubicalEquiv.ofDiscreteEquiv e I) a
  exact eq_of_heq (h1.trans ((heq_of_eq h2).trans h3))

/-! ## 4. Univalence Path in the Fibrant Universe `fibU` -/

/-- A closed cubical equivalence `e : CubicalEquiv A B` between `A B : FibFam.{u} CubeCat.zero`
    induces a line `uaPath e : II ⟶ fibU.Ty` in the fibrant universe `fibU`! -/
def uaPath {A B : FibFam.{u} CubeCat.zero} (e : CubicalEquiv A B) :
    II.{u + 1} ⟶ fibU.{u}.Ty where
  app I := TypeCat.ofHom (fun f =>
    (uaFam e).pull (fun _ => f.down : I.unop ⟶ CubeCat.prod CubeCat.zero CubeCat.one))
  naturality _ _ _ := rfl

/-- Evaluating `uaPath e` at endpoint `0 : II(0)` yields `(uaFam e).pull (face0 zero)`,
    whose fiber at `𝟙 zero` is canonically equivalent to `A` via `uaAt0Equiv`. -/
theorem uaPath_at_i0 {A B : FibFam.{u} CubeCat.zero} (e : CubicalEquiv A B) :
    (uaPath e).app (op CubeCat.zero) (ULift.up FreeDM.bot) =
      (uaFam e).pull (CubeCat.face0 CubeCat.zero) := by
  change (uaFam e).pull (fun _ => FreeDM.bot) = (uaFam e).pull (CubeCat.face0 CubeCat.zero)
  have h : (fun _ => FreeDM.bot : CubeCat.zero ⟶ CubeCat.prod CubeCat.zero CubeCat.one) =
      CubeCat.face0 CubeCat.zero := by
    funext i; rcases i with ⟨i, hi⟩; match i, hi with | 0, _ => rfl
  rw [h]

/-- Evaluating `uaPath e` at endpoint `1 : II(0)` yields `(uaFam e).pull (face1 zero)`,
    whose fiber at `𝟙 zero` is canonically equivalent to `B` via `uaAt1Equiv`. -/
theorem uaPath_at_i1 {A B : FibFam.{u} CubeCat.zero} (e : CubicalEquiv A B) :
    (uaPath e).app (op CubeCat.zero) (ULift.up FreeDM.top) =
      (uaFam e).pull (CubeCat.face1 CubeCat.zero) := by
  change (uaFam e).pull (fun _ => FreeDM.top) = (uaFam e).pull (CubeCat.face1 CubeCat.zero)
  have h : (fun _ => FreeDM.top : CubeCat.zero ⟶ CubeCat.prod CubeCat.zero CubeCat.one) =
      CubeCat.face1 CubeCat.zero := by
    funext i; rcases i with ⟨i, hi⟩; match i, hi with | 0, _ => rfl
  rw [h]

/-- Global closed fibrant type `1 ⟶ fibU.Ty` induced by a closed `FibFam.{u} CubeCat.zero`. -/
def constFibTy (A : FibFam.{u} CubeCat.zero) :
    ChosenTerminal.terminal ⟶ fibU.{u}.Ty where
  app I := TypeCat.ofHom (fun _ => A.pull (CubeCat.toZero I.unop))
  naturality _ _ _ := type_hom_ext fun _ => by
    change A.pull (CubeCat.toZero _) = A.pull (_ ≫ CubeCat.toZero _)
    rw [CubeCat.hom_zero_ext (CubeCat.toZero _) (_ ≫ CubeCat.toZero _)]

/-- Global `cSet` endpoint equation at `i0`: `II.i0 ≫ uaPath e = constFibTy ((uaFam e).pull (face0 zero))`. -/
theorem i0_comp_uaPath {A B : FibFam.{u} CubeCat.zero} (e : CubicalEquiv A B) :
    II.i0.{u + 1} ≫ uaPath e = constFibTy ((uaFam e).pull (CubeCat.face0 CubeCat.zero)) := by
  refine NatTrans.ext (funext fun I => type_hom_ext fun _ => ?_)
  change (uaFam e).pull (fun _ => FreeDM.bot) =
    (uaFam e).pull (CubeCat.toZero I.unop ≫ CubeCat.face0 CubeCat.zero)
  have h : (fun _ => FreeDM.bot : I.unop ⟶ CubeCat.prod CubeCat.zero CubeCat.one) =
      CubeCat.toZero I.unop ≫ CubeCat.face0 CubeCat.zero := by
    funext i; rcases i with ⟨i, hi⟩; match i, hi with | 0, _ => rfl
  rw [h]

/-- Global `cSet` endpoint equation at `i1`: `II.i1 ≫ uaPath e = constFibTy ((uaFam e).pull (face1 zero))`. -/
theorem i1_comp_uaPath {A B : FibFam.{u} CubeCat.zero} (e : CubicalEquiv A B) :
    II.i1.{u + 1} ≫ uaPath e = constFibTy ((uaFam e).pull (CubeCat.face1 CubeCat.zero)) := by
  refine NatTrans.ext (funext fun I => type_hom_ext fun _ => ?_)
  change (uaFam e).pull (fun _ => FreeDM.top) =
    (uaFam e).pull (CubeCat.toZero I.unop ≫ CubeCat.face1 CubeCat.zero)
  have h : (fun _ => FreeDM.top : I.unop ⟶ CubeCat.prod CubeCat.zero CubeCat.one) =
      CubeCat.toZero I.unop ≫ CubeCat.face1 CubeCat.zero := by
    funext i; rcases i with ⟨i, hi⟩; match i, hi with | 0, _ => rfl
  rw [h]

end

end Cubical
