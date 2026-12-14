module

public import Poly.Type.Univariate
public import HoTTLean.Groupoids.SetModelTruncQuot

/-!
# Polynomial W-Types (`W`, `W.sup`, `W.rec₀`, `W.rec₀_sup`) in `SetModel` (`DiscreteU`)

Constructs the categorical level-0 semantics of well-founded trees `W A B` in
`GroupoidModel.SetModel.DiscreteU` (`SetModel.uHomSeq[0]`), backed by `Poly.{0}`
from `witt3rd/Poly`:
- `PolyW P` with Lambek fixed-point isomorphism `polyWLambek : P.Obj (PolyW P) ≃ PolyW P`
- `wTy A B : Γ ⟶ DiscreteU.Ty` (fiberwise `PolyW ⟨A x, fun a => B (x, a)⟩`)
- `wSup A B` (constructor `W.sup a f : W A B`)
- `wRec A B P s hs` (dependent recursion/induction into any small motive `P : W A B → Type`)
- `wRecSup A B P s hs` (propositional β-computation witness `W.rec₀ P s (W.sup a f) = s a f (fun b => W.rec₀ P s (f b))`)
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory ChosenTerminal
open Model.UnstructuredUniverse Functor.Groupoidal GroupoidModel
open GroupoidModel.SetModel.TruncQuot

namespace GroupoidModel.SetModel.WType

/-! ## Section 1: Polynomial Initial Algebra `PolyW` -/

/-- Well-founded trees (initial algebra) of a univariate set polynomial `P : Poly.{0}`. -/
inductive PolyW (P : Poly.{0}) : Type 0 where
  | sup (a : P.B) (f : P.E a → PolyW P) : PolyW P

/-- Lambek's isomorphism: `PolyW P` is a fixed point of the polynomial functor `P.Obj`. -/
def polyWLambek (P : Poly.{0}) : P.Obj (PolyW P) ≃ PolyW P where
  toFun p := PolyW.sup p.1 p.2
  invFun
    | .sup a f => ⟨a, f⟩
  left_inv
    | ⟨_, _⟩ => rfl
  right_inv
    | .sup _ _ => rfl

lemma functor_congr_hom_apply {C : Type*} [Category C] {F G : C ⥤ Type 0}
    (h : F = G) {x y : C} (f : x ⟶ y) (a : F.obj x) :
    F.map f a =
      (eqToHom (CategoryTheory.Functor.congr_obj h y).symm : G.obj y ⟶ F.obj y)
        (G.map f ((eqToHom (CategoryTheory.Functor.congr_obj h x) : F.obj x ⟶ G.obj x) a)) := by
  subst h; rfl

lemma functor_map_comp_apply {C : Type*} [Category C] (F : C ⥤ Type 0)
    {x y z : C} (f : x ⟶ y) (g : y ⟶ z) (a : F.obj x) :
    F.map (f ≫ g) a = F.map g (F.map f a) := by
  rw [F.map_comp]; rfl

lemma eqToHom_symm_apply {α β : Type 0} (h : α = β) (v : β) :
    (eqToHom h : α ⟶ β) ((eqToHom h.symm : β ⟶ α) v) = v := by
  subst h; rfl

lemma eqToHom_apply_symm {α β : Type 0} (h : α = β) (v : α) :
    (eqToHom h.symm : β ⟶ α) ((eqToHom h : α ⟶ β) v) = v := by
  subst h; rfl

/-! ## Section 2: Fiberwise Polynomial `fiberPoly` and Functor `wFunctor` -/

/-- Fiberwise univariate polynomial `P(x) = ⟨A x, fun a => B (x, a)⟩ : Poly.{0}`. -/
def fiberPoly {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty)
    (x : Γ) : Poly.{0} where
  B := (toCoreAsSmallEquiv A).obj x
  E a := (toCoreAsSmallEquiv B).obj ⟨x, Discrete.mk a⟩

/-- Backward lift of a morphism `g : x ⟶ y` in `Γ` into `DiscreteU.ext A`. -/
def discreteExtHomBwd {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    {x y : Γ} (g : x ⟶ y) (a : (toCoreAsSmallEquiv A).obj x) :
    (⟨y, Discrete.mk ((toCoreAsSmallEquiv A).map g a)⟩ : DiscreteU.ext A) ⟶
      (⟨x, Discrete.mk a⟩ : DiscreteU.ext A) :=
  homMk (Groupoid.inv g) ⟨by
    change ((toCoreAsSmallEquiv A).map g ≫ (toCoreAsSmallEquiv A).map (Groupoid.inv g)) a = a
    rw [← CategoryTheory.Functor.map_comp, Groupoid.comp_inv, CategoryTheory.Functor.map_id]
    rfl⟩

private lemma discreteExtHomBwd_id {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (x : Γ) (a : (toCoreAsSmallEquiv A).obj x) :
    let h1 : (toCoreAsSmallEquiv A).map (𝟙 x) a = a := by
      rw [CategoryTheory.Functor.map_id]; rfl
    let hobj : (⟨x, Discrete.mk ((toCoreAsSmallEquiv A).map (𝟙 x) a)⟩ : DiscreteU.ext A) =
        ⟨x, Discrete.mk a⟩ := by
      rw [h1]
    discreteExtHomBwd A (𝟙 x) a = eqToHom hobj := by
  intro h1 hobj
  apply Functor.Grothendieck.Hom.ext
  · exact (fun (u v : Discrete.Hom _ _) => by cases u; cases v; rfl) _ _
  · change Groupoid.inv (𝟙 x) = (eqToHom hobj).base
    rw [grothendieck_eqToHom_base hobj]
    exact (Category.comp_id _).symm.trans (Groupoid.inv_comp (𝟙 x))

private lemma discreteExtHomBwd_comp {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    {x y z : Γ} (g₁ : x ⟶ y) (g₂ : y ⟶ z) (a : (toCoreAsSmallEquiv A).obj x) :
    let hcomp : (toCoreAsSmallEquiv A).map (g₁ ≫ g₂) a =
        (toCoreAsSmallEquiv A).map g₂ ((toCoreAsSmallEquiv A).map g₁ a) := by
      rw [CategoryTheory.Functor.map_comp]; rfl
    let hobj : (⟨z, Discrete.mk ((toCoreAsSmallEquiv A).map (g₁ ≫ g₂) a)⟩ : DiscreteU.ext A) =
        ⟨z, Discrete.mk ((toCoreAsSmallEquiv A).map g₂ ((toCoreAsSmallEquiv A).map g₁ a))⟩ := by
      rw [hcomp]
    discreteExtHomBwd A (g₁ ≫ g₂) a =
      eqToHom hobj ≫
        discreteExtHomBwd A g₂ ((toCoreAsSmallEquiv A).map g₁ a) ≫
        discreteExtHomBwd A g₁ a := by
  intro hcomp hobj
  apply Functor.Grothendieck.Hom.ext
  · exact (fun (u v : Discrete.Hom _ _) => by cases u; cases v; rfl) _ _
  · change Groupoid.inv (g₁ ≫ g₂) =
      (eqToHom hobj).base ≫ Groupoid.inv g₂ ≫ Groupoid.inv g₁
    rw [grothendieck_eqToHom_base hobj, Category.id_comp]
    calc Groupoid.inv (g₁ ≫ g₂)
        = Groupoid.inv (g₁ ≫ g₂) ≫ (g₁ ≫ g₂) ≫ (Groupoid.inv g₂ ≫ Groupoid.inv g₁) := by
            have h1 : (g₁ ≫ g₂) ≫ (Groupoid.inv g₂ ≫ Groupoid.inv g₁) = 𝟙 x := by
              rw [Category.assoc, ← Category.assoc g₂, Groupoid.comp_inv, Category.id_comp, Groupoid.comp_inv]
            rw [h1, Category.comp_id]
      _ = (Groupoid.inv (g₁ ≫ g₂) ≫ (g₁ ≫ g₂)) ≫ (Groupoid.inv g₂ ≫ Groupoid.inv g₁) :=
            (Category.assoc (Groupoid.inv (g₁ ≫ g₂)) (g₁ ≫ g₂) (Groupoid.inv g₂ ≫ Groupoid.inv g₁)).symm
      _ = Groupoid.inv g₂ ≫ Groupoid.inv g₁ := by
            rw [Groupoid.inv_comp, Category.id_comp]

/-- Functorial action on `PolyW` along a morphism `g : x ⟶ y` in `Γ`. -/
def polyWMap {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty)
    {x y : Γ} (g : x ⟶ y) :
    PolyW (fiberPoly A B x) → PolyW (fiberPoly A B y)
  | .sup a f =>
    .sup ((toCoreAsSmallEquiv A).map g a)
      (fun b' => polyWMap A B g (f ((toCoreAsSmallEquiv B).map (discreteExtHomBwd A g a) b')))

private lemma polyW_sup_eq_of_eq {P : Poly.{0}} {a₁ a₂ : P.B} (ha : a₁ = a₂)
    {f₁ : P.E a₁ → PolyW P} {f₂ : P.E a₂ → PolyW P}
    (hf : ∀ b, f₁ b = f₂ (ha ▸ b)) :
    PolyW.sup a₁ f₁ = PolyW.sup a₂ f₂ := by
  subst ha
  congr 1
  funext b
  exact hf b

lemma polyWMap_id {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty)
    (x : Γ) (w : PolyW (fiberPoly A B x)) :
    polyWMap A B (𝟙 x) w = w := by
  induction w with
  | sup a f ih =>
    dsimp only [polyWMap]
    have h1 : (toCoreAsSmallEquiv A).map (𝟙 x) a = a := by
      rw [CategoryTheory.Functor.map_id]; rfl
    refine polyW_sup_eq_of_eq h1 (fun b' => ?_)
    refine (ih _).trans (congrArg f ?_)
    have hobj : (⟨x, Discrete.mk ((toCoreAsSmallEquiv A).map (𝟙 x) a)⟩ : DiscreteU.ext A) =
        ⟨x, Discrete.mk a⟩ := by
      rw [h1]
    have hinv : discreteExtHomBwd A (𝟙 x) a = eqToHom hobj :=
      discreteExtHomBwd_id A x a
    have hstep := congrArg (fun φ => (toCoreAsSmallEquiv B).map φ b') hinv
    refine hstep.trans ?_
    have aux : ∀ (a' : (toCoreAsSmallEquiv A).obj x) (ha : a' = a)
        (ho : (⟨x, Discrete.mk a'⟩ : DiscreteU.ext A) = ⟨x, Discrete.mk a⟩)
        (b : (toCoreAsSmallEquiv B).obj ⟨x, Discrete.mk a'⟩),
        (toCoreAsSmallEquiv B).map (eqToHom ho) b = ha ▸ b := by
      rintro _ rfl ho b
      erw [eqToHom_refl, CategoryTheory.Functor.map_id]; rfl
    exact aux _ h1 hobj b'

lemma polyWMap_comp {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty)
    {x y z : Γ} (g₁ : x ⟶ y) (g₂ : y ⟶ z) (w : PolyW (fiberPoly A B x)) :
    polyWMap A B (g₁ ≫ g₂) w = polyWMap A B g₂ (polyWMap A B g₁ w) := by
  induction w with
  | sup a f ih =>
    dsimp only [polyWMap]
    have hcomp : (toCoreAsSmallEquiv A).map (g₁ ≫ g₂) a =
        (toCoreAsSmallEquiv A).map g₂ ((toCoreAsSmallEquiv A).map g₁ a) := by
      rw [CategoryTheory.Functor.map_comp]; rfl
    refine polyW_sup_eq_of_eq hcomp (fun b'' => ?_)
    refine (ih _).trans (congrArg (fun b => polyWMap A B g₂ (polyWMap A B g₁ (f b))) ?_)
    have hobj : (⟨z, Discrete.mk ((toCoreAsSmallEquiv A).map (g₁ ≫ g₂) a)⟩ : DiscreteU.ext A) =
        ⟨z, Discrete.mk ((toCoreAsSmallEquiv A).map g₂ ((toCoreAsSmallEquiv A).map g₁ a))⟩ := by
      rw [hcomp]
    have hinv : discreteExtHomBwd A (g₁ ≫ g₂) a =
        eqToHom hobj ≫
          discreteExtHomBwd A g₂ ((toCoreAsSmallEquiv A).map g₁ a) ≫
          discreteExtHomBwd A g₁ a :=
      discreteExtHomBwd_comp A g₁ g₂ a
    have hstep := congrArg (fun φ => (toCoreAsSmallEquiv B).map φ b'') hinv
    have hmc1 := functor_map_comp_apply (toCoreAsSmallEquiv B) (eqToHom hobj)
      (discreteExtHomBwd A g₂ ((toCoreAsSmallEquiv A).map g₁ a) ≫ discreteExtHomBwd A g₁ a) b''
    have hmc2 := functor_map_comp_apply (toCoreAsSmallEquiv B)
      (discreteExtHomBwd A g₂ ((toCoreAsSmallEquiv A).map g₁ a))
      (discreteExtHomBwd A g₁ a)
      ((toCoreAsSmallEquiv B).map (eqToHom hobj) b'')
    refine hstep.trans (hmc1.trans (hmc2.trans ?_))
    refine congrArg ((toCoreAsSmallEquiv B).map (discreteExtHomBwd A g₁ a))
      (congrArg ((toCoreAsSmallEquiv B).map (discreteExtHomBwd A g₂ ((toCoreAsSmallEquiv A).map g₁ a))) ?_)
    have aux : ∀ (a' : (toCoreAsSmallEquiv A).obj z)
        (ha : a' = (toCoreAsSmallEquiv A).map g₂ ((toCoreAsSmallEquiv A).map g₁ a))
        (ho : (⟨z, Discrete.mk a'⟩ : DiscreteU.ext A) =
          ⟨z, Discrete.mk ((toCoreAsSmallEquiv A).map g₂ ((toCoreAsSmallEquiv A).map g₁ a))⟩)
        (b : (toCoreAsSmallEquiv B).obj ⟨z, Discrete.mk a'⟩),
        (toCoreAsSmallEquiv B).map (eqToHom ho) b = ha ▸ b := by
      rintro _ rfl ho b
      erw [eqToHom_refl, CategoryTheory.Functor.map_id]; rfl
    exact aux _ hcomp hobj b''

/-- Fiberwise W-type functor `Γ ⥤ Type 0`, sending `x ↦ PolyW (fiberPoly A B x)`. -/
def wFunctor {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty) :
    Γ ⥤ Type 0 where
  obj x := PolyW (fiberPoly A B x)
  map g := TypeCat.ofHom (polyWMap A B g)
  map_id x := by ext w; exact polyWMap_id A B x w
  map_comp g₁ g₂ := by ext w; exact polyWMap_comp A B g₁ g₂ w

/-- W-type `W A B : Γ ⟶ DiscreteU.Ty`. -/
def wTy {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty) :
    Γ ⟶ DiscreteU.Ty :=
  toCoreAsSmallEquiv.symm (wFunctor A B)

lemma toCoreAsSmallEquiv_wTy {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (B : DiscreteU.ext A ⟶ DiscreteU.Ty) :
    toCoreAsSmallEquiv (wTy A B) = wFunctor A B :=
  Equiv.apply_symm_apply toCoreAsSmallEquiv (wFunctor A B)

lemma wTy_obj_eq {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (B : DiscreteU.ext A ⟶ DiscreteU.Ty) (x : Γ) :
    (toCoreAsSmallEquiv (wTy A B)).obj x = PolyW (fiberPoly A B x) :=
  CategoryTheory.Functor.congr_obj (toCoreAsSmallEquiv_wTy A B) x

lemma comp_wTy {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (A : Γ ⟶ DiscreteU.Ty)
    (B : DiscreteU.ext A ⟶ DiscreteU.Ty)
    (A' : Δ ⟶ DiscreteU.Ty) (hA : σ ≫ A = A')
    (B' : DiscreteU.ext A' ⟶ DiscreteU.Ty)
    (hB : DiscreteU.substWk σ A A' hA ≫ B = B') :
    σ ≫ wTy A B = wTy A' B' := by
  subst hA; subst hB
  apply toCoreAsSmallEquiv.injective
  have h1 : toCoreAsSmallEquiv (σ ≫ wTy A B) = σ ⋙ wFunctor A B :=
    (toCoreAsSmallEquiv_apply_comp_left σ (wTy A B)).trans
      (congrArg (σ ⋙ ·) (toCoreAsSmallEquiv_wTy A B))
  refine h1.trans (Eq.trans ?_ (toCoreAsSmallEquiv_wTy _ _).symm)
  have hpoly : ∀ x : Δ, fiberPoly (σ ≫ A) (DiscreteU.substWk σ A (σ ≫ A) rfl ≫ B) x =
      fiberPoly A B (σ.obj x) := by
    intro x
    have hAobj : (toCoreAsSmallEquiv (σ ≫ A)).obj x = (toCoreAsSmallEquiv A).obj (σ.obj x) :=
      CategoryTheory.Functor.congr_obj (toCoreAsSmallEquiv_apply_comp_left σ A) x
    have hBobj : ∀ a, (toCoreAsSmallEquiv (DiscreteU.substWk σ A (σ ≫ A) rfl ≫ B)).obj ⟨x, Discrete.mk a⟩ =
        (toCoreAsSmallEquiv B).obj ⟨σ.obj x, Discrete.mk (cast hAobj a)⟩ := by
      intro a
      have hb := CategoryTheory.Functor.congr_obj
        (toCoreAsSmallEquiv_apply_comp_left (DiscreteU.substWk σ A (σ ≫ A) rfl) B) ⟨x, Discrete.mk a⟩
      have hsw : (DiscreteU.substWk σ A (σ ≫ A) rfl).obj ⟨x, Discrete.mk a⟩ =
          ⟨σ.obj x, Discrete.mk (cast hAobj a)⟩ := by
        rw [DiscreteU_substWk_eq_pre]; rfl
      exact hb.trans (congrArg (toCoreAsSmallEquiv B).obj hsw)
    cases hAobj
    dsimp only [fiberPoly]
    congr 1
    funext a
    exact hBobj a
  refine CategoryTheory.Functor.ext (fun x => (congrArg PolyW (hpoly x)).symm) (fun x y g => ?_)
  ext w
  dsimp only [Functor.comp_obj, Functor.comp_map, wFunctor, TypeCat.Fun.coe_mk]
  have haux : ∀ (P₁ P₂ : Poly.{0}) (hP : P₁ = P₂) (w₁ : PolyW P₁),
      (eqToHom (congrArg PolyW hP) : PolyW P₁ ⟶ PolyW P₂) w₁ = hP ▸ w₁ := by
    rintro _ _ rfl _; rfl
  -- Both sides apply the exact same fiberwise action on `PolyW (fiberPoly A B (σ.obj x))`.
  have hsub : ∀ (w : PolyW (fiberPoly (σ ≫ A) (DiscreteU.substWk σ A (σ ≫ A) rfl ≫ B) x)),
      (eqToHom (congrArg PolyW (hpoly y)) : PolyW _ ⟶ PolyW _)
        (polyWMap (σ ≫ A) (DiscreteU.substWk σ A (σ ≫ A) rfl ≫ B) g w) =
      polyWMap A B (σ.map g)
        ((eqToHom (congrArg PolyW (hpoly x)) : PolyW _ ⟶ PolyW _) w) := by
    intro w'
    induction w' with
    | sup a f ih =>
      have hA_eq : toCoreAsSmallEquiv (σ ≫ A) = σ ⋙ toCoreAsSmallEquiv A :=
        toCoreAsSmallEquiv_apply_comp_left σ A
      have hB_eq : toCoreAsSmallEquiv (DiscreteU.substWk σ A (σ ≫ A) rfl ≫ B) =
          DiscreteU.substWk σ A (σ ≫ A) rfl ⋙ toCoreAsSmallEquiv B :=
        toCoreAsSmallEquiv_apply_comp_left (DiscreteU.substWk σ A (σ ≫ A) rfl) B
      rw [haux _ _ (hpoly y), haux _ _ (hpoly x)]
      let hb_inv : ∀ (P₁ P₂ : Poly.{0}) (hP : P₁ = P₂) (a₁ : P₁.B),
          P₂.E (cast (congrArg Poly.B hP) a₁) → P₁.E a₁ := by
        rintro _ _ rfl _ b; exact b
      have hsup : ∀ (P₁ P₂ : Poly.{0}) (hP : P₁ = P₂) (a₁ : P₁.B) (f₁ : P₁.E a₁ → PolyW P₁),
          hP ▸ PolyW.sup a₁ f₁ =
            PolyW.sup (cast (congrArg Poly.B hP) a₁)
              (fun b₂ => hP ▸ f₁ (hb_inv P₁ P₂ hP a₁ b₂)) := by
        rintro _ _ rfl _ _; rfl
      dsimp only [polyWMap]
      erw [hsup _ _ (hpoly y), hsup _ _ (hpoly x)]
      dsimp only [polyWMap]
      have hmapA : cast (congrArg Poly.B (hpoly y)) ((toCoreAsSmallEquiv (σ ≫ A)).map g a) =
          (toCoreAsSmallEquiv A).map (σ.map g) (cast (congrArg Poly.B (hpoly x)) a) := rfl
      refine polyW_sup_eq_of_eq hmapA (fun b' => ?_)
      have ih_b := ih ((toCoreAsSmallEquiv (DiscreteU.substWk σ A (σ ≫ A) rfl ≫ B)).map
        (discreteExtHomBwd (σ ≫ A) g a) (hb_inv _ _ (hpoly y) _ b'))
      rw [haux _ _ (hpoly y), haux _ _ (hpoly x)] at ih_b
      have hsw_obj : ∀ (z : Δ) (a_z : (toCoreAsSmallEquiv (σ ≫ A)).obj z),
          (DiscreteU.substWk σ A (σ ≫ A) rfl).obj ⟨z, Discrete.mk a_z⟩ =
            ⟨σ.obj z, Discrete.mk (cast (congrArg Poly.B (hpoly z)) a_z)⟩ := by
        intro z a_z
        exact (congrArg (fun F : _ ⥤ _ => F.obj ⟨z, Discrete.mk a_z⟩) (DiscreteU_substWk_eq_pre σ A))
      have hE_eq : (fiberPoly (σ ≫ A) (DiscreteU.substWk σ A (σ ≫ A) rfl ≫ B) x).E a =
          (fiberPoly A B (σ.obj x)).E (cast (congrArg Poly.B (hpoly x)) a) :=
        (CategoryTheory.Functor.congr_obj hB_eq ⟨x, Discrete.mk a⟩).trans
          (congrArg (toCoreAsSmallEquiv B).obj (hsw_obj x a))
      have hmapB : ∀ (b₁ : (fiberPoly A B (σ.obj y)).E
            ((toCoreAsSmallEquiv A).map (σ.map g) (cast (congrArg Poly.B (hpoly x)) a))),
          (eqToHom hE_eq : _ ⟶ _)
            ((toCoreAsSmallEquiv (DiscreteU.substWk σ A (σ ≫ A) rfl ≫ B)).map
              (discreteExtHomBwd (σ ≫ A) g a)
              (hb_inv _ _ (hpoly y) _ (hmapA.symm ▸ b₁))) =
          (toCoreAsSmallEquiv B).map
            (discreteExtHomBwd A (σ.map g) (cast (congrArg Poly.B (hpoly x)) a)) b₁ := by
        intro b₁
        have hsw_y : (DiscreteU.substWk σ A (σ ≫ A) rfl).obj
            ⟨y, Discrete.mk ((toCoreAsSmallEquiv (σ ≫ A)).map g a)⟩ =
            ⟨σ.obj y, Discrete.mk ((toCoreAsSmallEquiv A).map (σ.map g) (cast (congrArg Poly.B (hpoly x)) a))⟩ :=
          (hsw_obj y ((toCoreAsSmallEquiv (σ ≫ A)).map g a)).trans
            (congrArg (fun a' => (⟨σ.obj y, Discrete.mk a'⟩ : DiscreteU.ext A)) hmapA)
        have hsw_x : ⟨σ.obj x, Discrete.mk (cast (congrArg Poly.B (hpoly x)) a)⟩ =
            (DiscreteU.substWk σ A (σ ≫ A) rfl).obj ⟨x, Discrete.mk a⟩ :=
          (hsw_obj x a).symm
        have hsw_hom : (DiscreteU.substWk σ A (σ ≫ A) rfl).map
            (discreteExtHomBwd (σ ≫ A) g a) =
            eqToHom hsw_y ≫
            discreteExtHomBwd A (σ.map g) (cast (congrArg Poly.B (hpoly x)) a) ≫
            eqToHom hsw_x := by
          apply Functor.Grothendieck.Hom.ext
          · exact (fun (u v : Discrete.Hom _ _) => by cases u; cases v; rfl) _ _
          · have hpre := DiscreteU_substWk_eq_pre σ A
            have hbase : ∀ (F : DiscreteU.ext (σ ≫ A) ⥤ DiscreteU.ext A)
                (hF : F = Functor.Groupoidal.pre (toCoreAsSmallEquiv (A ≫ embed.mapTy)) σ)
                (hy : F.obj ⟨y, Discrete.mk ((toCoreAsSmallEquiv (σ ≫ A)).map g a)⟩ =
                  ⟨σ.obj y, Discrete.mk ((toCoreAsSmallEquiv A).map (σ.map g) (cast (congrArg Poly.B (hpoly x)) a))⟩)
                (hx : ⟨σ.obj x, Discrete.mk (cast (congrArg Poly.B (hpoly x)) a)⟩ = F.obj ⟨x, Discrete.mk a⟩),
                (F.map (discreteExtHomBwd (σ ≫ A) g a)).base =
                  (eqToHom hy).base ≫ Groupoid.inv (σ.map g) ≫ (eqToHom hx).base := by
              rintro _ rfl hy hx
              change σ.map (Groupoid.inv g) =
                (eqToHom hy).base ≫ Groupoid.inv (σ.map g) ≫ (eqToHom hx).base
              have hy_b : (eqToHom hy).base = 𝟙 (σ.obj y) := grothendieck_eqToHom_base hy
              have hx_b : (eqToHom hx).base = 𝟙 (σ.obj x) := grothendieck_eqToHom_base hx
              have hinv_map : σ.map (Groupoid.inv g) = Groupoid.inv (σ.map g) := by
                calc σ.map (Groupoid.inv g)
                    = σ.map (Groupoid.inv g) ≫ (σ.map g ≫ Groupoid.inv (σ.map g)) := by
                        rw [Groupoid.comp_inv, Category.comp_id]
                  _ = (σ.map (Groupoid.inv g) ≫ σ.map g) ≫ Groupoid.inv (σ.map g) := by
                        rw [Category.assoc]
                  _ = Groupoid.inv (σ.map g) := by
                        rw [← σ.map_comp, Groupoid.inv_comp, σ.map_id, Category.id_comp]
              have h1 : σ.map (Groupoid.inv g) =
                  𝟙 (σ.obj y) ≫ Groupoid.inv (σ.map g) ≫ 𝟙 (σ.obj x) := by
                rw [hinv_map, Category.id_comp, Category.comp_id]
              exact h1.trans <|
                (congrArg (· ≫ Groupoid.inv (σ.map g) ≫ 𝟙 (σ.obj x)) hy_b.symm).trans
                  (congrArg ((eqToHom hy).base ≫ Groupoid.inv (σ.map g) ≫ ·) hx_b.symm)
            exact hbase _ hpre hsw_y hsw_x
        have hstep : (toCoreAsSmallEquiv B).map
            ((DiscreteU.substWk σ A (σ ≫ A) rfl).map (discreteExtHomBwd (σ ≫ A) g a))
            (hb_inv _ _ (hpoly y) _ (hmapA.symm ▸ b₁)) =
          (toCoreAsSmallEquiv B).map
            (eqToHom hsw_y ≫ discreteExtHomBwd A (σ.map g) (cast (congrArg Poly.B (hpoly x)) a) ≫ eqToHom hsw_x)
            (hb_inv _ _ (hpoly y) _ (hmapA.symm ▸ b₁)) :=
          congrArg (fun φ => (toCoreAsSmallEquiv B).map φ (hb_inv _ _ (hpoly y) _ (hmapA.symm ▸ b₁))) hsw_hom
        have htot := hstep.trans <|
          (functor_map_comp_apply (toCoreAsSmallEquiv B) (eqToHom hsw_y)
            (discreteExtHomBwd A (σ.map g) (cast (congrArg Poly.B (hpoly x)) a) ≫ eqToHom hsw_x) _).trans
          (functor_map_comp_apply (toCoreAsSmallEquiv B)
            (discreteExtHomBwd A (σ.map g) (cast (congrArg Poly.B (hpoly x)) a))
            (eqToHom hsw_x) _)
        have hleft : ∀ (p₁ p₂ : DiscreteU.ext A) (hp : p₁ = p₂) (v : (toCoreAsSmallEquiv B).obj p₁),
            (toCoreAsSmallEquiv B).map (eqToHom hp) v ≍ v := by
          rintro _ _ rfl v; erw [eqToHom_refl, CategoryTheory.Functor.map_id]; exact HEq.rfl
        apply eq_of_heq
        have h1 : ∀ {α β : Type 0} (h : α = β) (v : α), (eqToHom h : α ⟶ β) v ≍ v := by
          rintro _ _ rfl _; exact HEq.rfl
        refine (h1 _ _).trans ((heq_of_eq htot).trans ?_)
        refine (hleft _ _ _ _).trans ?_
        have harg : (toCoreAsSmallEquiv B).map (eqToHom hsw_y)
            (hb_inv _ _ (hpoly y) _ (hmapA.symm ▸ b₁)) = b₁ := by
          apply eq_of_heq
          refine (hleft _ _ _ _).trans ?_
          have h2 : ∀ (P₁ P₂ : Poly.{0}) (hP : P₁ = P₂) (a₁ : P₁.B) (v : P₂.E (cast (congrArg Poly.B hP) a₁)),
              hb_inv P₁ P₂ hP a₁ v ≍ v := by
            rintro _ _ rfl _ _; exact HEq.rfl
          refine (h2 _ _ _ _ _).trans ?_
          cases hmapA; exact HEq.rfl
        rw [harg]
        exact HEq.rfl
      have h1_heq : ∀ {α β : Type 0} (h : α = β) (v : α), (eqToHom h : α ⟶ β) v ≍ v := by
        rintro _ _ rfl _; exact HEq.rfl
      have h2_heq : ∀ (P₁ P₂ : Poly.{0}) (hP : P₁ = P₂) (a₁ : P₁.B) (v : P₂.E (cast (congrArg Poly.B hP) a₁)),
          hb_inv P₁ P₂ hP a₁ v ≍ v := by
        rintro _ _ rfl _ _; exact HEq.rfl
      have hres := hmapB (hmapA ▸ b')
      have hsymm : ∀ {α : Type 0} {P : α → Type 0} {u v : α} (h : u = v) (z : P u),
          h.symm ▸ (h ▸ z) = z := by rintro _ _ _ _ rfl _; rfl
      have hres' : (eqToHom hE_eq : _ ⟶ _)
            ((toCoreAsSmallEquiv (DiscreteU.substWk σ A (σ ≫ A) rfl ≫ B)).map
              (discreteExtHomBwd (σ ≫ A) g a) (hb_inv _ _ (hpoly y) _ b')) =
          (toCoreAsSmallEquiv B).map
            (discreteExtHomBwd A (σ.map g) (cast (congrArg Poly.B (hpoly x)) a)) (hmapA ▸ b') :=
        (congrArg (fun z => (eqToHom hE_eq : _ ⟶ _)
          ((toCoreAsSmallEquiv (DiscreteU.substWk σ A (σ ≫ A) rfl ≫ B)).map
            (discreteExtHomBwd (σ ≫ A) g a) (hb_inv _ _ (hpoly y) _ z)))
          (hsymm hmapA b')).symm.trans hres
      have h_b_eq : (toCoreAsSmallEquiv (DiscreteU.substWk σ A (σ ≫ A) rfl ≫ B)).map
            (discreteExtHomBwd (σ ≫ A) g a) (hb_inv _ _ (hpoly y) _ b') =
          hb_inv _ _ (hpoly x) a
            ((toCoreAsSmallEquiv B).map (discreteExtHomBwd A (σ.map g) (cast (congrArg Poly.B (hpoly x)) a))
              (hmapA ▸ b')) := by
        apply eq_of_heq
        exact (h1_heq _ _).symm.trans ((heq_of_eq hres').trans (h2_heq _ _ (hpoly x) a _).symm)
      exact ih_b.trans (congrArg (fun b => polyWMap A B (σ.map g) (hpoly x ▸ f b)) h_b_eq)
  have hres := hsub ((eqToHom (congrArg PolyW (hpoly x)).symm : PolyW _ ⟶ PolyW _) w)
  have hcancel : (eqToHom (congrArg PolyW (hpoly x)) : PolyW _ ⟶ PolyW _)
      ((eqToHom (congrArg PolyW (hpoly x)).symm : PolyW _ ⟶ PolyW _) w) = w := by
    change ((eqToHom (congrArg PolyW (hpoly x)).symm ≫ eqToHom (congrArg PolyW (hpoly x))) :
      PolyW _ ⟶ PolyW _) w = w
    rw [eqToHom_trans, eqToHom_refl]; rfl
  rw [hcancel] at hres
  exact hres.symm

/-! ## Section 3: Constructor `wSup` in `DiscreteU` -/

/-- Subtree function type `B a → W A B` over `DiscreteU.ext A`. -/
def wSubPiTy {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty) :
    DiscreteU.ext A ⟶ DiscreteU.Ty :=
  discretePi (DiscreteU.disp B ≫ DiscreteU.disp A ≫ wTy A B)

lemma wSubPiTy_obj_eq {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty)
    (p : DiscreteU.ext A) :
    (toCoreAsSmallEquiv (wSubPiTy A B)).obj p =
      (∀ b : (toCoreAsSmallEquiv B).obj p,
        (toCoreAsSmallEquiv (DiscreteU.disp B ≫ DiscreteU.disp A ≫ wTy A B)).obj
          ⟨p, Discrete.mk b⟩) := by
  unfold wSubPiTy discretePi
  rw [Equiv.apply_symm_apply]
  rfl

/-- Decode a fiber element `f` of `wSubPiTy A B` at `⟨x, a⟩` into a subtree map `P(x).E a → PolyW P(x)`. -/
def decodeSubFn {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty)
    (x : Γ) (a : (toCoreAsSmallEquiv A).obj x)
    (f : (toCoreAsSmallEquiv (wSubPiTy A B)).obj ⟨x, Discrete.mk a⟩) :
    (fiberPoly A B x).E a → PolyW (fiberPoly A B x) :=
  fun b =>
    let f' := (eqToHom (wSubPiTy_obj_eq A B ⟨x, Discrete.mk a⟩) : _ ⟶ _) f
    (eqToHom (wTy_obj_eq A B x) : _ ⟶ _)
      ((eqToHom (CategoryTheory.Functor.congr_obj
        (toCoreAsSmallEquiv_apply_comp_left (DiscreteU.disp B ≫ DiscreteU.disp A) (wTy A B))
        ⟨⟨x, Discrete.mk a⟩, Discrete.mk b⟩) : _ ⟶ _) (f' b))

/-- Encode a subtree map `f : P(x).E a → PolyW P(x)` into a fiber element of `wSubPiTy A B` at `⟨x, a⟩`. -/
def encodeSubFn {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty)
    (x : Γ) (a : (toCoreAsSmallEquiv A).obj x)
    (f : (fiberPoly A B x).E a → PolyW (fiberPoly A B x)) :
    (toCoreAsSmallEquiv (wSubPiTy A B)).obj ⟨x, Discrete.mk a⟩ :=
  (eqToHom (wSubPiTy_obj_eq A B ⟨x, Discrete.mk a⟩).symm : _ ⟶ _) fun b =>
    (eqToHom (CategoryTheory.Functor.congr_obj
      (toCoreAsSmallEquiv_apply_comp_left (DiscreteU.disp B ≫ DiscreteU.disp A) (wTy A B))
      ⟨⟨x, Discrete.mk a⟩, Discrete.mk b⟩).symm : _ ⟶ _)
      ((eqToHom (wTy_obj_eq A B x).symm : _ ⟶ _) (f b))

lemma decodeSubFn_encodeSubFn {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (B : DiscreteU.ext A ⟶ DiscreteU.Ty) (x : Γ) (a : (toCoreAsSmallEquiv A).obj x)
    (f : (fiberPoly A B x).E a → PolyW (fiberPoly A B x)) :
    decodeSubFn A B x a (encodeSubFn A B x a f) = f := by
  funext b
  dsimp only [decodeSubFn, encodeSubFn]
  have h1 : ∀ {α β : Type 0} (h : α = β) (v : β),
      (eqToHom h : α ⟶ β) ((eqToHom h.symm : β ⟶ α) v) = v := by
    rintro _ _ rfl _; rfl
  erw [h1, h1, h1]

lemma encodeSubFn_decodeSubFn {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (B : DiscreteU.ext A ⟶ DiscreteU.Ty) (x : Γ) (a : (toCoreAsSmallEquiv A).obj x)
    (f : (toCoreAsSmallEquiv (wSubPiTy A B)).obj ⟨x, Discrete.mk a⟩) :
    encodeSubFn A B x a (decodeSubFn A B x a f) = f := by
  dsimp only [encodeSubFn, decodeSubFn]
  have h1 : ∀ {α β : Type 0} (h : α = β) (v : α),
      (eqToHom h.symm : β ⟶ α) ((eqToHom h : α ⟶ β) v) = v := by
    rintro _ _ rfl _; rfl
  have hfun : (fun b =>
      (eqToHom (CategoryTheory.Functor.congr_obj
        (toCoreAsSmallEquiv_apply_comp_left (DiscreteU.disp B ≫ DiscreteU.disp A) (wTy A B))
        ⟨⟨x, Discrete.mk a⟩, Discrete.mk b⟩).symm : _ ⟶ _)
        ((eqToHom (wTy_obj_eq A B x).symm : _ ⟶ _)
          ((eqToHom (wTy_obj_eq A B x) : _ ⟶ _)
            ((eqToHom (CategoryTheory.Functor.congr_obj
              (toCoreAsSmallEquiv_apply_comp_left (DiscreteU.disp B ≫ DiscreteU.disp A) (wTy A B))
              ⟨⟨x, Discrete.mk a⟩, Discrete.mk b⟩) : _ ⟶ _)
              ((eqToHom (wSubPiTy_obj_eq A B ⟨x, Discrete.mk a⟩) : _ ⟶ _) f b))))) =
      (eqToHom (wSubPiTy_obj_eq A B ⟨x, Discrete.mk a⟩) : _ ⟶ _) f := by
    funext b
    erw [h1, h1]
  erw [hfun, h1]

/-- Naturality of `decodeSubFn` along any morphism `u : p₁ ⟶ p₂` in `DiscreteU.ext (wSubPiTy A B)`. -/
private lemma decodeSubFn_map {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (B : DiscreteU.ext A ⟶ DiscreteU.Ty)
    {p₁ p₂ : DiscreteU.ext (wSubPiTy A B)} (u : p₁ ⟶ p₂) :
    let g : p₁.base.base ⟶ p₂.base.base := u.base.base
    let a₁ := p₁.base.fiber.as
    let a₂ := p₂.base.fiber.as
    let ha : (toCoreAsSmallEquiv A).map g a₁ = a₂ := u.base.fiber.eq
    ∀ (b₂ : (fiberPoly A B p₂.base.base).E a₂),
      polyWMap A B g
        (decodeSubFn A B p₁.base.base a₁ p₁.fiber.as
          ((toCoreAsSmallEquiv B).map (discreteExtHomBwd A g a₁) (ha.symm ▸ b₂))) =
      decodeSubFn A B p₂.base.base a₂ p₂.fiber.as b₂ := by
  intro g a₁ a₂ ha b₂
  have hfib : (toCoreAsSmallEquiv (wSubPiTy A B)).map u.base p₁.fiber.as = p₂.fiber.as :=
    u.fiber.eq
  have hpi : toCoreAsSmallEquiv (wSubPiTy A B) =
      discretePiFunctor (DiscreteU.disp B ≫ DiscreteU.disp A ≫ wTy A B) :=
    Equiv.apply_symm_apply _ _
  have hmap_pi := functor_congr_hom_apply hpi u.base p₁.fiber.as
  have hpi_at : (discretePiFunctor (DiscreteU.disp B ≫ DiscreteU.disp A ≫ wTy A B)).map u.base
      ((eqToHom (wSubPiTy_obj_eq A B p₁.base) : _ ⟶ _) p₁.fiber.as) b₂ =
      (eqToHom (wSubPiTy_obj_eq A B p₂.base) : _ ⟶ _) p₂.fiber.as b₂ := by
    have h := congrArg (fun v => (eqToHom (wSubPiTy_obj_eq A B p₂.base) : _ ⟶ _) v b₂)
      (hmap_pi.symm.trans hfib)
    exact (eqToHom_symm_apply (wSubPiTy_obj_eq A B p₂.base) _ ▸ h)
  dsimp only [discretePiFunctor, TypeCat.Fun.coe_mk] at hpi_at
  -- Unpack `hpi_at` into `polyWMap` via `toCoreAsSmallEquiv_wTy`
  have hw := toCoreAsSmallEquiv_wTy A B
  have hcomp := toCoreAsSmallEquiv_apply_comp_left (DiscreteU.disp B ≫ DiscreteU.disp A) (wTy A B)
  have hinv_b : (toCoreAsSmallEquiv B).map (CategoryTheory.inv u.base) b₂ =
      (toCoreAsSmallEquiv B).map (discreteExtHomBwd A g a₁) (ha.symm ▸ b₂) := by
    have hp2 : p₂.base = ⟨p₂.base.base, Discrete.mk ((toCoreAsSmallEquiv A).map g a₁)⟩ := by
      rcases p₂ with ⟨⟨y, ⟨a₂'⟩⟩, f₂⟩
      exact congrArg (fun a => (⟨y, Discrete.mk a⟩ : DiscreteU.ext A)) ha.symm
    have hinv_eq : CategoryTheory.inv u.base = eqToHom hp2 ≫ discreteExtHomBwd A g a₁ := by
      apply Functor.Grothendieck.Hom.ext
      · exact (fun (u v : Discrete.Hom _ _) => by cases u; cases v; rfl) _ _
      · change (CategoryTheory.inv u.base).base = (eqToHom hp2).base ≫ (discreteExtHomBwd A g a₁).base
        have hcomp_inv : (CategoryTheory.inv u.base).base ≫ g = 𝟙 p₂.base.base :=
          congrArg Functor.Grothendieck.Hom.base (IsIso.inv_hom_id u.base)
        have hg_inv : g ≫ (discreteExtHomBwd A g a₁).base = 𝟙 p₁.base.base :=
          Groupoid.comp_inv g
        have hbase_eq : (eqToHom hp2).base = 𝟙 p₂.base.base := grothendieck_eqToHom_base hp2
        calc (CategoryTheory.inv u.base).base
            = (CategoryTheory.inv u.base).base ≫ g ≫ (discreteExtHomBwd A g a₁).base := by
                rw [hg_inv, Category.comp_id]
          _ = ((CategoryTheory.inv u.base).base ≫ g) ≫ (discreteExtHomBwd A g a₁).base := by
                rw [Category.assoc]
          _ = 𝟙 p₂.base.base ≫ (discreteExtHomBwd A g a₁).base := by rw [hcomp_inv]
          _ = (eqToHom hp2).base ≫ (discreteExtHomBwd A g a₁).base := congrArg (· ≫ _) hbase_eq.symm
    refine (congrArg (fun φ => (toCoreAsSmallEquiv B).map φ b₂) hinv_eq).trans ?_
    erw [CategoryTheory.Functor.map_comp]
    dsimp only [types_comp_apply]
    have aux : ∀ (a₂' : (toCoreAsSmallEquiv A).obj p₂.base.base)
        (ha' : (toCoreAsSmallEquiv A).map g a₁ = a₂')
        (hp : (⟨p₂.base.base, Discrete.mk a₂'⟩ : DiscreteU.ext A) =
          ⟨p₂.base.base, Discrete.mk ((toCoreAsSmallEquiv A).map g a₁)⟩)
        (b : (toCoreAsSmallEquiv B).obj ⟨p₂.base.base, Discrete.mk a₂'⟩),
        (toCoreAsSmallEquiv B).map (eqToHom hp) b = ha'.symm ▸ b := by
      rintro _ rfl hp b
      erw [eqToHom_refl, CategoryTheory.Functor.map_id]; rfl
    exact congrArg ((toCoreAsSmallEquiv B).map (discreteExtHomBwd A g a₁)) (aux a₂ ha hp2 b₂)
  dsimp only [decodeSubFn]
  have hstep := congrArg (eqToHom (wTy_obj_eq A B p₂.base.base) : _ ⟶ _)
    (congrArg (eqToHom (CategoryTheory.Functor.congr_obj hcomp ⟨p₂.base, Discrete.mk b₂⟩) : _ ⟶ _) hpi_at)
  refine Eq.trans ?_ hstep
  have happ1 := functor_congr_hom_apply hcomp (discreteExtHom B u.base b₂)
    ((eqToHom (wSubPiTy_obj_eq A B p₁.base) : _ ⟶ _) p₁.fiber.as ((toCoreAsSmallEquiv B).map (CategoryTheory.inv u.base) b₂))
  have happ2 := functor_congr_hom_apply hw g
    ((eqToHom (CategoryTheory.Functor.congr_obj hcomp
      ⟨p₁.base, Discrete.mk ((toCoreAsSmallEquiv B).map (CategoryTheory.inv u.base) b₂)⟩) : _ ⟶ _)
      ((eqToHom (wSubPiTy_obj_eq A B p₁.base) : _ ⟶ _) p₁.fiber.as ((toCoreAsSmallEquiv B).map (CategoryTheory.inv u.base) b₂)))
  dsimp only [Functor.comp_map, wFunctor, TypeCat.Fun.coe_mk] at happ1 happ2
  have hrew := (congrArg (fun b =>
    polyWMap A B g
      ((eqToHom (wTy_obj_eq A B p₁.base.base) : _ ⟶ _)
        ((eqToHom (CategoryTheory.Functor.congr_obj hcomp ⟨p₁.base, Discrete.mk b⟩) : _ ⟶ _)
          ((eqToHom (wSubPiTy_obj_eq A B p₁.base) : _ ⟶ _) p₁.fiber.as b)))) hinv_b).symm
  refine hrew.trans ?_
  have h1 := congrArg (eqToHom (CategoryTheory.Functor.congr_obj hcomp ⟨p₂.base, Discrete.mk b₂⟩) : _ ⟶ _) happ1
  erw [eqToHom_symm_apply] at h1
  have h2 := congrArg (eqToHom (wTy_obj_eq A B p₂.base.base) : _ ⟶ _) (h1.trans happ2)
  erw [eqToHom_symm_apply] at h2
  exact h2.symm

/-- Constructor `W.sup : (a : A) → (B a → W A B) → W A B` as a term in `DiscreteU.ext (wSubPiTy A B)`. -/
def wSup {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty) :
    DiscreteU.ext (wSubPiTy A B) ⟶ DiscreteU.Tm :=
  let W_ext := DiscreteU.disp (wSubPiTy A B) ≫ DiscreteU.disp A ≫ wTy A B
  tmOfSec W_ext
    (fun p =>
      (eqToHom (CategoryTheory.Functor.congr_obj
        (toCoreAsSmallEquiv_apply_comp_left (DiscreteU.disp (wSubPiTy A B) ≫ DiscreteU.disp A) (wTy A B)) p).symm : _ ⟶ _)
        ((eqToHom (wTy_obj_eq A B p.base.base).symm : _ ⟶ _)
          (PolyW.sup p.base.fiber.as (decodeSubFn A B p.base.base p.base.fiber.as p.fiber.as))))
    (fun {p₁ p₂} u => by
      have hcomp := toCoreAsSmallEquiv_apply_comp_left (DiscreteU.disp (wSubPiTy A B) ≫ DiscreteU.disp A) (wTy A B)
      have hw := toCoreAsSmallEquiv_wTy A B
      have h1 := functor_congr_hom_apply hcomp u
        ((eqToHom (CategoryTheory.Functor.congr_obj hcomp p₁).symm : _ ⟶ _)
          ((eqToHom (wTy_obj_eq A B p₁.base.base).symm : _ ⟶ _)
            (PolyW.sup p₁.base.fiber.as (decodeSubFn A B p₁.base.base p₁.base.fiber.as p₁.fiber.as))))
      have h2 := functor_congr_hom_apply hw u.base.base
        ((eqToHom (wTy_obj_eq A B p₁.base.base).symm : _ ⟶ _)
          (PolyW.sup p₁.base.fiber.as (decodeSubFn A B p₁.base.base p₁.base.fiber.as p₁.fiber.as)))
      dsimp only [Functor.comp_map, wFunctor, TypeCat.Fun.coe_mk] at h1 h2
      refine h1.trans ?_
      erw [eqToHom_symm_apply]
      refine congrArg (eqToHom (CategoryTheory.Functor.congr_obj hcomp p₂).symm : _ ⟶ _) (h2.trans ?_)
      erw [eqToHom_symm_apply]
      refine congrArg (eqToHom (wTy_obj_eq A B p₂.base.base).symm : _ ⟶ _) ?_
      dsimp only [polyWMap]
      have ha : (toCoreAsSmallEquiv A).map u.base.base p₁.base.fiber.as = p₂.base.fiber.as :=
        u.base.fiber.eq
      exact polyW_sup_eq_of_eq ha (fun b => by
        have h := decodeSubFn_map A B u (ha ▸ b)
        have hsymm : ∀ {α : Type 0} {P : α → Type 0} {x y : α} (h1 : x = y) (v : P x),
            h1.symm ▸ (h1 ▸ v) = v := by
          rintro _ _ _ _ rfl _; rfl
        have hb : ha.symm ▸ (ha ▸ b) = b := hsymm ha b
        exact (congrArg (fun b' =>
          polyWMap A B u.base.base
            (decodeSubFn A B p₁.base.base p₁.base.fiber.as p₁.fiber.as
              ((toCoreAsSmallEquiv B).map (discreteExtHomBwd A u.base.base p₁.base.fiber.as) b'))) hb).symm.trans h))

@[simp]
lemma wSup_tp {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty) :
    wSup A B ≫ DiscreteU.tp =
      DiscreteU.disp (wSubPiTy A B) ≫ DiscreteU.disp A ≫ wTy A B := by
  unfold wSup
  exact tmOfSec_tp ..

end GroupoidModel.SetModel.WType

end
