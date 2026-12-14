module

public import HoTTLean.Groupoids.SetModelWType

/-!
# Dependent Recursion (`wRec`) and β-Rule (`wRecSup`) for W-Types in `SetModel` (`DiscreteU`)

Constructs the dependent eliminator `wRec` and propositional β-computation witness
`wRecSup` for `wTy A B` into any small motive `P : DiscreteU.ext (wTy A B) ⟶ DiscreteU.Ty`,
using plain structural recursion on `PolyW (fiberPoly A B x)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory ChosenTerminal
open Model.UnstructuredUniverse Functor.Groupoidal GroupoidModel
open GroupoidModel.SetModel.TruncQuot GroupoidModel.SetModel.WType

namespace GroupoidModel.SetModel.WType

/-! ## Section 1: Application `f b : W A B` and IH Type `wIhPiTy` -/

lemma wSubPiTy_disp_eq {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (B : DiscreteU.ext A ⟶ DiscreteU.Ty) :
    DiscreteU.disp (wSubPiTy A B) ≫ wSubPiTy A B =
      discretePi (DiscreteU.disp (DiscreteU.disp (wSubPiTy A B) ≫ B) ≫
        DiscreteU.disp (wSubPiTy A B) ≫ DiscreteU.disp A ≫ wTy A B) := by
  refine (discretePi_comp (DiscreteU.disp (wSubPiTy A B)) B rfl
    (DiscreteU.disp B ≫ DiscreteU.disp A ≫ wTy A B)).symm.trans ?_
  congr 1
  rw [← Category.assoc, substWk_disp, Category.assoc]

/-- The term `f b : W A B` in context `DiscreteU.ext (DiscreteU.disp (wSubPiTy A B) ≫ B)`. -/
def wSubApp {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty) :
    DiscreteU.ext (DiscreteU.disp (wSubPiTy A B) ≫ B) ⟶ DiscreteU.Tm :=
  let dF := DiscreteU.disp (wSubPiTy A B)
  let Bf := dF ≫ B
  let W_fb := DiscreteU.disp Bf ≫ dF ≫ DiscreteU.disp A ≫ wTy A B
  let f_tm := DiscreteU.var (wSubPiTy A B)
  have hf_tp : f_tm ≫ DiscreteU.tp = discretePi W_fb :=
    (DiscreteU.var_tp (wSubPiTy A B)).trans (wSubPiTy_disp_eq A B)
  discreteMonomorphicPi.unLam W_fb f_tm hf_tp

@[simp]
lemma wSubApp_tp {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty) :
    wSubApp A B ≫ DiscreteU.tp =
      DiscreteU.disp (DiscreteU.disp (wSubPiTy A B) ≫ B) ≫
        DiscreteU.disp (wSubPiTy A B) ≫ DiscreteU.disp A ≫ wTy A B := by
  unfold wSubApp
  exact discreteMonomorphicPi.unLam_tp ..

/-- Fiberwise readout of `wSubApp A B` at `⟨⟨⟨x, a⟩, f⟩, b⟩`: it equals `decodeSubFn A B x a f b`. -/
lemma secOfTm_wSubApp {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty)
    (q : DiscreteU.ext (DiscreteU.disp (wSubPiTy A B) ≫ B)) :
    (eqToHom (wTy_obj_eq A B q.base.base.base) : _ ⟶ _)
      ((eqToHom (CategoryTheory.Functor.congr_obj
        (toCoreAsSmallEquiv_apply_comp_left
          (DiscreteU.disp (DiscreteU.disp (wSubPiTy A B) ≫ B) ≫
            DiscreteU.disp (wSubPiTy A B) ≫ DiscreteU.disp A) (wTy A B)) q) : _ ⟶ _)
        (secOfTm (wSubApp A B) (wSubApp_tp A B) q)) =
    decodeSubFn A B q.base.base.base q.base.base.fiber.as q.base.fiber.as q.fiber.as := by
  have h1 : secOfTm (wSubApp A B) (wSubApp_tp A B) q =
      piSecOfTm (DiscreteU.var (wSubPiTy A B))
        ((DiscreteU.var_tp (wSubPiTy A B)).trans (wSubPiTy_disp_eq A B)) q.base q.fiber.as := by
    dsimp only [wSubApp, discreteMonomorphicPi]
    exact secOfTm_tmOfSec ..
  have hvar := secOfTm_var (wSubPiTy A B) q.base.base q.base.fiber.as
  dsimp only [decodeSubFn]
  dsimp only [piSecOfTm] at h1
  have hcast : ∀ {α β : Type 0} (h : α = β) (v : α), (eqToHom h : α ⟶ β) v ≍ v := by
    rintro _ _ rfl _; exact HEq.rfl
  apply eq_of_heq
  refine (hcast _ _).trans ((hcast _ _).trans ((heq_of_eq h1).trans ?_))
  have hsec_eq : secOfTm (DiscreteU.var (wSubPiTy A B))
      ((DiscreteU.var_tp (wSubPiTy A B)).trans (wSubPiTy_disp_eq A B)) q.base ≍ q.base.fiber.as := by
    have hc := secOfTm_cast (t := DiscreteU.var (wSubPiTy A B))
      (hA := wSubPiTy_disp_eq A B)
      (h₁ := DiscreteU.var_tp (wSubPiTy A B))
      (h₂ := (DiscreteU.var_tp (wSubPiTy A B)).trans (wSubPiTy_disp_eq A B)) q.base
    exact hc.symm.trans (heq_of_eq hvar)
  have hpi_eq : (eqToHom (by rw [discretePi, Equiv.apply_symm_apply]) :
      (toCoreAsSmallEquiv (discretePi _)).obj q.base ⟶ _)
      (secOfTm (DiscreteU.var (wSubPiTy A B))
        ((DiscreteU.var_tp (wSubPiTy A B)).trans (wSubPiTy_disp_eq A B)) q.base) ≍
      (eqToHom (wSubPiTy_obj_eq A B q.base.base) : _ ⟶ _) q.base.fiber.as := by
    exact (hcast _ _).trans (hsec_eq.trans (hcast _ _).symm)
  have happ_heq : ∀ {α : Type 0} {F₁ F₂ : α → Type 0} (hF : F₁ = F₂)
      (g₁ : ∀ x, F₁ x) (g₂ : ∀ x, F₂ x) (hg : g₁ ≍ g₂) (x : α), g₁ x ≍ g₂ x := by
    rintro _ _ _ rfl _ _ hg _; cases hg; exact HEq.rfl
  have hcod : (fun b : (toCoreAsSmallEquiv (DiscreteU.disp (wSubPiTy A B) ≫ B)).obj q.base =>
      (toCoreAsSmallEquiv (DiscreteU.disp (DiscreteU.disp (wSubPiTy A B) ≫ B) ≫
        DiscreteU.disp (wSubPiTy A B) ≫ DiscreteU.disp A ≫ wTy A B)).obj ⟨q.base, Discrete.mk b⟩) =
      (fun b : (toCoreAsSmallEquiv B).obj q.base.base =>
      (toCoreAsSmallEquiv (DiscreteU.disp B ≫ DiscreteU.disp A ≫ wTy A B)).obj
        ⟨q.base.base, Discrete.mk b⟩) := by
    funext b; rfl
  exact (happ_heq hcod _ _ hpi_eq q.fiber.as).trans ((hcast _ _).symm.trans (hcast _ _).symm)

/-- Substitution into `DiscreteU.ext (wTy A B)` mapping `⟨⟨⟨x, a⟩, f⟩, b⟩ ↦ ⟨x, f b⟩`. -/
def wSubAppSubst {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty) :
    DiscreteU.ext (DiscreteU.disp (wSubPiTy A B) ≫ B) ⟶ DiscreteU.ext (wTy A B) :=
  DiscreteU.substCons
    (DiscreteU.disp (DiscreteU.disp (wSubPiTy A B) ≫ B) ≫
      DiscreteU.disp (wSubPiTy A B) ≫ DiscreteU.disp A)
    (wTy A B)
    (wSubApp A B)
    (wSubApp_tp A B)

/-- Codomain `P (f b)` of the induction hypothesis in context `Γ.a.f.b`. -/
def wIhCodTy {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty)
    (P : DiscreteU.ext (wTy A B) ⟶ DiscreteU.Ty) :
    DiscreteU.ext (DiscreteU.disp (wSubPiTy A B) ≫ B) ⟶ DiscreteU.Ty :=
  wSubAppSubst A B ≫ P

/-- Induction hypothesis type `∀ (b : B a), P (f b)` in context `Γ.a.f`. -/
def wIhPiTy {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty)
    (P : DiscreteU.ext (wTy A B) ⟶ DiscreteU.Ty) :
    DiscreteU.ext (wSubPiTy A B) ⟶ DiscreteU.Ty :=
  discretePi (wIhCodTy A B P)

/-- Substitution into `DiscreteU.ext (wTy A B)` mapping `⟨⟨⟨x, a⟩, f⟩, ih⟩ ↦ ⟨x, sup a f⟩`. -/
def wSupSubst {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty)
    (P : DiscreteU.ext (wTy A B) ⟶ DiscreteU.Ty) :
    DiscreteU.ext (wIhPiTy A B P) ⟶ DiscreteU.ext (wTy A B) :=
  DiscreteU.substCons
    (DiscreteU.disp (wIhPiTy A B P) ≫ DiscreteU.disp (wSubPiTy A B) ≫ DiscreteU.disp A)
    (wTy A B)
    (DiscreteU.disp (wIhPiTy A B P) ≫ wSup A B)
    (by rw [Category.assoc, wSup_tp, Category.assoc, Category.assoc])

/-- Target type `P (W.sup a f)` of the step algebra `s` in context `Γ.a.f.ih`. -/
def wStepTargetTy {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty)
    (P : DiscreteU.ext (wTy A B) ⟶ DiscreteU.Ty) :
    DiscreteU.ext (wIhPiTy A B P) ⟶ DiscreteU.Ty :=
  wSupSubst A B P ≫ P

/-! ## Section 2: Fiberwise Structural Recursion `wRecAt` and Naturality `wRecAt_map` -/

lemma wIhPiTy_obj_eq {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (B : DiscreteU.ext A ⟶ DiscreteU.Ty) (P : DiscreteU.ext (wTy A B) ⟶ DiscreteU.Ty)
    (p : DiscreteU.ext (wSubPiTy A B)) :
    (toCoreAsSmallEquiv (wIhPiTy A B P)).obj p =
      (∀ b : (toCoreAsSmallEquiv (DiscreteU.disp (wSubPiTy A B) ≫ B)).obj p,
        (toCoreAsSmallEquiv (wIhCodTy A B P)).obj ⟨p, Discrete.mk b⟩) := by
  unfold wIhPiTy discretePi
  rw [Equiv.apply_symm_apply]
  rfl

/-- Fiberwise point equality `(wSubAppSubst A B).obj ⟨⟨⟨x, a⟩, encodeSubFn f⟩, b⟩ = ⟨x, f b⟩`. -/
lemma wSubAppSubst_obj_encode {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (B : DiscreteU.ext A ⟶ DiscreteU.Ty) (x : Γ) (a : (toCoreAsSmallEquiv A).obj x)
    (f : (fiberPoly A B x).E a → PolyW (fiberPoly A B x)) (b : (fiberPoly A B x).E a) :
    (wSubAppSubst A B).obj ⟨⟨⟨x, Discrete.mk a⟩, Discrete.mk (encodeSubFn A B x a f)⟩, Discrete.mk b⟩ =
      ⟨x, Discrete.mk ((eqToHom (wTy_obj_eq A B x).symm : _ ⟶ _) (f b))⟩ := by
  unfold wSubAppSubst
  refine (DiscreteU_substCons_obj ..).trans ?_
  refine congrArg (fun w => (⟨x, Discrete.mk w⟩ : DiscreteU.ext (wTy A B))) ?_
  have h := (secOfTm_wSubApp A B
    ⟨⟨⟨x, Discrete.mk a⟩, Discrete.mk (encodeSubFn A B x a f)⟩, Discrete.mk b⟩).trans
    (congrFun (decodeSubFn_encodeSubFn A B x a f) b)
  have h1 := congrArg (eqToHom (wTy_obj_eq A B x).symm : _ ⟶ _) h
  erw [eqToHom_apply_symm] at h1
  exact h1

/-- Fiberwise point equality `(wSupSubst A B P).obj ⟨⟨⟨x, a⟩, encodeSubFn f⟩, ih⟩ = ⟨x, sup a f⟩`. -/
lemma wSupSubst_obj_encode {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (B : DiscreteU.ext A ⟶ DiscreteU.Ty) (P : DiscreteU.ext (wTy A B) ⟶ DiscreteU.Ty)
    (x : Γ) (a : (toCoreAsSmallEquiv A).obj x)
    (f : (fiberPoly A B x).E a → PolyW (fiberPoly A B x))
    (ih : (toCoreAsSmallEquiv (wIhPiTy A B P)).obj ⟨⟨x, Discrete.mk a⟩, Discrete.mk (encodeSubFn A B x a f)⟩) :
    (wSupSubst A B P).obj ⟨⟨⟨x, Discrete.mk a⟩, Discrete.mk (encodeSubFn A B x a f)⟩, Discrete.mk ih⟩ =
      ⟨x, Discrete.mk ((eqToHom (wTy_obj_eq A B x).symm : _ ⟶ _) (PolyW.sup a f))⟩ := by
  unfold wSupSubst
  refine (DiscreteU_substCons_obj ..).trans ?_
  refine congrArg (fun w => (⟨x, Discrete.mk w⟩ : DiscreteU.ext (wTy A B))) ?_
  have hcomp := secOfTm_comp (DiscreteU.disp (wIhPiTy A B P)) (wSup A B) (wSup_tp A B)
    ⟨⟨⟨x, Discrete.mk a⟩, Discrete.mk (encodeSubFn A B x a f)⟩, Discrete.mk ih⟩
  have hsup : secOfTm (wSup A B) (wSup_tp A B)
      ⟨⟨x, Discrete.mk a⟩, Discrete.mk (encodeSubFn A B x a f)⟩ =
      (eqToHom (wTy_obj_eq A B x).symm : _ ⟶ _) (PolyW.sup a f) := by
    have h : secOfTm (wSup A B) (wSup_tp A B)
        ⟨⟨x, Discrete.mk a⟩, Discrete.mk (encodeSubFn A B x a f)⟩ =
        (eqToHom (wTy_obj_eq A B x).symm : _ ⟶ _)
          (PolyW.sup a (decodeSubFn A B x a (encodeSubFn A B x a f))) := by
      unfold wSup
      exact secOfTm_tmOfSec ..
    exact h.trans (congrArg (fun f' => (eqToHom (wTy_obj_eq A B x).symm : _ ⟶ _) (PolyW.sup a f'))
      (decodeSubFn_encodeSubFn A B x a f))
  exact hcomp.trans hsup

/-- Dependent structural recursion on `PolyW (fiberPoly A B x)` into the fiber of `P`. -/
def wRecAt {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty)
    (P : DiscreteU.ext (wTy A B) ⟶ DiscreteU.Ty)
    (s : DiscreteU.ext (wIhPiTy A B P) ⟶ DiscreteU.Tm)
    (hs : s ≫ DiscreteU.tp = wStepTargetTy A B P) (x : Γ) :
    ∀ (w : PolyW (fiberPoly A B x)),
      (toCoreAsSmallEquiv P).obj ⟨x, Discrete.mk ((eqToHom (wTy_obj_eq A B x).symm : _ ⟶ _) w)⟩
  | .sup a f =>
    let f_enc := encodeSubFn A B x a f
    let ih_enc : (toCoreAsSmallEquiv (wIhPiTy A B P)).obj ⟨⟨x, Discrete.mk a⟩, Discrete.mk f_enc⟩ :=
      (eqToHom (wIhPiTy_obj_eq A B P ⟨⟨x, Discrete.mk a⟩, Discrete.mk f_enc⟩).symm : _ ⟶ _) fun b =>
        (eqToHom (congrArg (toCoreAsSmallEquiv P).obj (wSubAppSubst_obj_encode A B x a f b)).symm : _ ⟶ _)
          (wRecAt A B P s hs x (f b))
    let pt : DiscreteU.ext (wIhPiTy A B P) :=
      ⟨⟨⟨x, Discrete.mk a⟩, Discrete.mk f_enc⟩, Discrete.mk ih_enc⟩
    (eqToHom (congrArg (toCoreAsSmallEquiv P).obj (wSupSubst_obj_encode A B P x a f ih_enc)) : _ ⟶ _)
      (secOfTm s hs pt)

/-- Lift of `g : x ⟶ y` in `Γ` to `DiscreteU.ext (wTy A B)` on `PolyW`. -/
def wExtHom {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty)
    {x y : Γ} (g : x ⟶ y) (w : PolyW (fiberPoly A B x)) :
    (⟨x, Discrete.mk ((eqToHom (wTy_obj_eq A B x).symm : _ ⟶ _) w)⟩ : DiscreteU.ext (wTy A B)) ⟶
      (⟨y, Discrete.mk ((eqToHom (wTy_obj_eq A B y).symm : _ ⟶ _) (polyWMap A B g w))⟩ :
        DiscreteU.ext (wTy A B)) :=
  homMk g ⟨by
    have hw := toCoreAsSmallEquiv_wTy A B
    have h := functor_congr_hom_apply hw g ((eqToHom (wTy_obj_eq A B x).symm : _ ⟶ _) w)
    dsimp only [wFunctor, TypeCat.Fun.coe_mk] at h
    refine h.trans (congrArg (eqToHom (wTy_obj_eq A B y).symm : _ ⟶ _) ?_)
    exact congrArg (polyWMap A B g) (eqToHom_symm_apply (wTy_obj_eq A B x) w)⟩

private lemma discreteExt_isIso {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    {p₁ p₂ : DiscreteU.ext A} (f : p₁ ⟶ p₂) : IsIso f := by
  let g : p₂ ⟶ p₁ := ⟨Groupoid.inv f.base,
    ⟨by
      have h1 : (toCoreAsSmallEquiv A).map f.base p₁.fiber.as = p₂.fiber.as := f.fiber.eq
      have h2 := congrArg ((toCoreAsSmallEquiv A).map (Groupoid.inv f.base)) h1
      have h3 := functor_map_comp_apply (toCoreAsSmallEquiv A) f.base (Groupoid.inv f.base) p₁.fiber.as
      have h4 : (toCoreAsSmallEquiv A).map (f.base ≫ Groupoid.inv f.base) p₁.fiber.as = p₁.fiber.as := by
        rw [Groupoid.comp_inv, CategoryTheory.Functor.map_id]; rfl
      exact h2.symm.trans (h3.symm.trans h4)⟩⟩
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply Functor.Grothendieck.Hom.ext
    · exact (fun (u v : Discrete.Hom _ _) => by cases u; cases v; rfl) _ _
    · exact Groupoid.comp_inv f.base
  · apply Functor.Grothendieck.Hom.ext
    · exact (fun (u v : Discrete.Hom _ _) => by cases u; cases v; rfl) _ _
    · exact Groupoid.inv_comp f.base

/-- Naturality of `wRecAt` along any morphism `g : x ⟶ y` in `Γ`, proved by structural induction on `w`. -/
lemma wRecAt_map {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty)
    (P : DiscreteU.ext (wTy A B) ⟶ DiscreteU.Ty)
    (s : DiscreteU.ext (wIhPiTy A B P) ⟶ DiscreteU.Tm)
    (hs : s ≫ DiscreteU.tp = wStepTargetTy A B P)
    {x y : Γ} (g : x ⟶ y) (w : PolyW (fiberPoly A B x)) :
    (toCoreAsSmallEquiv P).map (wExtHom A B g w) (wRecAt A B P s hs x w) =
      wRecAt A B P s hs y (polyWMap A B g w) := by
  induction w with
  | sup a f ih =>
    let a' := (toCoreAsSmallEquiv A).map g a
    let f' : (fiberPoly A B y).E a' → PolyW (fiberPoly A B y) :=
      fun b' => polyWMap A B g (f ((toCoreAsSmallEquiv B).map (discreteExtHomBwd A g a) b'))
    let f_enc := encodeSubFn A B x a f
    let f'_enc := encodeSubFn A B y a' f'
    let p_a : (⟨x, Discrete.mk a⟩ : DiscreteU.ext A) ⟶ ⟨y, Discrete.mk a'⟩ :=
      discreteExtHomFwd A g a
    have : IsIso p_a := discreteExt_isIso A p_a
    -- Step 1: lift `p_a` to `DiscreteU.ext (wSubPiTy A B)` sending `f_enc ↦ f'_enc`
    have hf_map : (toCoreAsSmallEquiv (wSubPiTy A B)).map p_a f_enc = f'_enc := by
      have hpi : toCoreAsSmallEquiv (wSubPiTy A B) =
          discretePiFunctor (DiscreteU.disp B ≫ DiscreteU.disp A ≫ wTy A B) :=
        Equiv.apply_symm_apply _ _
      have h1 := functor_congr_hom_apply hpi p_a f_enc
      refine h1.trans ?_
      dsimp only [f'_enc, encodeSubFn, discretePiFunctor, TypeCat.Fun.coe_mk]
      congr 1
      funext b'
      have h2 := eqToHom_symm_apply (wSubPiTy_obj_eq A B ⟨x, Discrete.mk a⟩)
        (fun b => (eqToHom (CategoryTheory.Functor.congr_obj
          (toCoreAsSmallEquiv_apply_comp_left (DiscreteU.disp B ≫ DiscreteU.disp A) (wTy A B))
          ⟨⟨x, Discrete.mk a⟩, Discrete.mk b⟩).symm : _ ⟶ _)
          ((eqToHom (wTy_obj_eq A B x).symm : _ ⟶ _) (f b)))
      erw [h2]
      have hinv_pa : CategoryTheory.inv p_a = discreteExtHomBwd A g a := by
        apply Functor.Grothendieck.Hom.ext
        · exact (fun (u v : Discrete.Hom _ _) => by cases u; cases v; rfl) _ _
        · have hcomp_inv : (CategoryTheory.inv p_a).base ≫ g = 𝟙 y :=
            congrArg Functor.Grothendieck.Hom.base (IsIso.inv_hom_id p_a)
          calc (CategoryTheory.inv p_a).base
              = (CategoryTheory.inv p_a).base ≫ g ≫ Groupoid.inv g := by
                  rw [Groupoid.comp_inv, Category.comp_id]
            _ = ((CategoryTheory.inv p_a).base ≫ g) ≫ Groupoid.inv g := by rw [Category.assoc]
            _ = Groupoid.inv g := by rw [hcomp_inv, Category.id_comp]
      have hb_eq : (toCoreAsSmallEquiv B).map (@CategoryTheory.inv _ _ _ _ p_a ‹IsIso p_a›) b' =
          (toCoreAsSmallEquiv B).map (discreteExtHomBwd A g a) b' :=
        congrArg (fun φ => (toCoreAsSmallEquiv B).map φ b') hinv_pa
      have hcomp := toCoreAsSmallEquiv_apply_comp_left (DiscreteU.disp B ≫ DiscreteU.disp A) (wTy A B)
      have hw := toCoreAsSmallEquiv_wTy A B
      have hm1 := functor_congr_hom_apply hcomp (discreteExtHom B p_a b')
        ((eqToHom (CategoryTheory.Functor.congr_obj hcomp
          ⟨⟨x, Discrete.mk a⟩, Discrete.mk ((toCoreAsSmallEquiv B).map (@CategoryTheory.inv _ _ _ _ p_a ‹IsIso p_a›) b')⟩).symm : _ ⟶ _)
          ((eqToHom (wTy_obj_eq A B x).symm : _ ⟶ _)
            (f ((toCoreAsSmallEquiv B).map (@CategoryTheory.inv _ _ _ _ p_a ‹IsIso p_a›) b'))))
      refine hm1.trans ?_
      erw [eqToHom_symm_apply]
      dsimp only [Functor.comp_map]
      have hm2 := functor_congr_hom_apply hw g
        ((eqToHom (wTy_obj_eq A B x).symm : _ ⟶ _)
          (f ((toCoreAsSmallEquiv B).map (@CategoryTheory.inv _ _ _ _ p_a ‹IsIso p_a›) b')))
      refine congrArg (eqToHom (CategoryTheory.Functor.congr_obj hcomp ⟨⟨y, Discrete.mk a'⟩, Discrete.mk b'⟩).symm : _ ⟶ _)
        (hm2.trans ?_)
      erw [eqToHom_symm_apply]
      dsimp only [wFunctor, TypeCat.Fun.coe_mk]
      exact congrArg (eqToHom (wTy_obj_eq A B y).symm : _ ⟶ _)
        (congrArg (fun b => polyWMap A B g (f b)) hb_eq)
    let p_f : (⟨⟨x, Discrete.mk a⟩, Discrete.mk f_enc⟩ : DiscreteU.ext (wSubPiTy A B)) ⟶
        ⟨⟨y, Discrete.mk a'⟩, Discrete.mk f'_enc⟩ :=
      homMk p_a ⟨hf_map⟩
    have : IsIso p_f := discreteExt_isIso (wSubPiTy A B) p_f
    -- Step 2: lift `p_f` to `DiscreteU.ext (wIhPiTy A B P)` sending `ih_enc ↦ ih'_enc`
    let ih_enc : (toCoreAsSmallEquiv (wIhPiTy A B P)).obj ⟨⟨x, Discrete.mk a⟩, Discrete.mk f_enc⟩ :=
      (eqToHom (wIhPiTy_obj_eq A B P ⟨⟨x, Discrete.mk a⟩, Discrete.mk f_enc⟩).symm : _ ⟶ _) fun b =>
        (eqToHom (congrArg (toCoreAsSmallEquiv P).obj (wSubAppSubst_obj_encode A B x a f b)).symm : _ ⟶ _)
          (wRecAt A B P s hs x (f b))
    let ih'_enc : (toCoreAsSmallEquiv (wIhPiTy A B P)).obj ⟨⟨y, Discrete.mk a'⟩, Discrete.mk f'_enc⟩ :=
      (eqToHom (wIhPiTy_obj_eq A B P ⟨⟨y, Discrete.mk a'⟩, Discrete.mk f'_enc⟩).symm : _ ⟶ _) fun b' =>
        (eqToHom (congrArg (toCoreAsSmallEquiv P).obj (wSubAppSubst_obj_encode A B y a' f' b')).symm : _ ⟶ _)
          (wRecAt A B P s hs y (f' b'))
    have hih_map : (toCoreAsSmallEquiv (wIhPiTy A B P)).map p_f ih_enc = ih'_enc := by
      have hpi : toCoreAsSmallEquiv (wIhPiTy A B P) = discretePiFunctor (wIhCodTy A B P) :=
        Equiv.apply_symm_apply _ _
      have h1 := functor_congr_hom_apply hpi p_f ih_enc
      refine h1.trans ?_
      dsimp only [ih'_enc, discretePiFunctor, TypeCat.Fun.coe_mk]
      congr 1
      funext b'
      have h2 := eqToHom_symm_apply (wIhPiTy_obj_eq A B P ⟨⟨x, Discrete.mk a⟩, Discrete.mk f_enc⟩)
        (fun b => (eqToHom (congrArg (toCoreAsSmallEquiv P).obj
          (wSubAppSubst_obj_encode A B x a f b)).symm : _ ⟶ _) (wRecAt A B P s hs x (f b)))
      erw [h2]
      have hinv_pf : (CategoryTheory.inv p_f).base = discreteExtHomBwd A g a := by
        apply Functor.Grothendieck.Hom.ext
        · exact (fun (u v : Discrete.Hom _ _) => by cases u; cases v; rfl) _ _
        · have hcomp_inv : (CategoryTheory.inv p_f).base.base ≫ g = 𝟙 y :=
            congrArg (fun φ => φ.base.base) (IsIso.inv_hom_id p_f)
          have h1 : (CategoryTheory.inv p_f).base.base =
              (CategoryTheory.inv p_f).base.base ≫ (g ≫ Groupoid.inv g) :=
            (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (Groupoid.comp_inv g).symm)
          exact h1.trans ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ Groupoid.inv g) hcomp_inv).trans (Category.id_comp _)))
      let b0 := (toCoreAsSmallEquiv (DiscreteU.disp (wSubPiTy A B) ≫ B)).map
        (@CategoryTheory.inv _ _ _ _ p_f ‹IsIso p_f›) b'
      have hb0_eq : b0 = (toCoreAsSmallEquiv B).map (discreteExtHomBwd A g a) b' :=
        congrArg (fun φ => (toCoreAsSmallEquiv B).map φ b') hinv_pf
      -- Connect `wIhCodTy` map along `discreteExtHom` to `P.map (wExtHom A B g (f b0))`
      let q_hom := discreteExtHom (DiscreteU.disp (wSubPiTy A B) ≫ B) p_f b'
      have h_ih_b0 := ih b0
      have hq_y : (⟨y, Discrete.mk ((eqToHom (wTy_obj_eq A B y).symm : _ ⟶ _) (polyWMap A B g (f b0)))⟩ :
            DiscreteU.ext (wTy A B)) =
          (wSubAppSubst A B).obj ⟨⟨⟨y, Discrete.mk a'⟩, Discrete.mk f'_enc⟩, Discrete.mk b'⟩ :=
        (congrArg (fun b => (⟨y, Discrete.mk ((eqToHom (wTy_obj_eq A B y).symm : _ ⟶ _) (polyWMap A B g (f b)))⟩ :
          DiscreteU.ext (wTy A B))) hb0_eq).trans (wSubAppSubst_obj_encode A B y a' f' b').symm
      have h_sub_hom : (wSubAppSubst A B).map q_hom =
          eqToHom (wSubAppSubst_obj_encode A B x a f b0) ≫
            wExtHom A B g (f b0) ≫
            eqToHom hq_y := by
        apply Functor.Grothendieck.Hom.ext
        · exact (fun (u v : Discrete.Hom _ _) => by cases u; cases v; rfl) _ _
        · have hd := DiscreteU.substCons_disp
            (DiscreteU.disp (DiscreteU.disp (wSubPiTy A B) ≫ B) ≫
              DiscreteU.disp (wSubPiTy A B) ≫ DiscreteU.disp A)
            (wTy A B) (wSubApp A B) (wSubApp_tp A B)
          have hh := CategoryTheory.Functor.congr_hom hd q_hom
          have hbase_eq : ∀ {u v : DiscreteU.ext (wTy A B)} (h : u = v),
              (eqToHom h).base = eqToHom (congrArg (fun q => q.base) h) := by
            rintro _ _ rfl; rfl
          have he1 := hbase_eq (wSubAppSubst_obj_encode A B x a f b0)
          have he2 := hbase_eq hq_y
          exact hh.trans (by
            refine (congrArg (· ≫ g ≫ _) he1.symm).trans (congrArg (_ ≫ g ≫ ·) he2.symm))
      have hstep_b : (toCoreAsSmallEquiv P).map ((wSubAppSubst A B).map q_hom)
          ((eqToHom (congrArg (toCoreAsSmallEquiv P).obj (wSubAppSubst_obj_encode A B x a f b0)).symm : _ ⟶ _)
            (wRecAt A B P s hs x (f b0))) =
          (eqToHom (congrArg (toCoreAsSmallEquiv P).obj (wSubAppSubst_obj_encode A B y a' f' b')).symm : _ ⟶ _)
            (wRecAt A B P s hs y (f' b')) := by
        refine (congrArg (fun φ => (toCoreAsSmallEquiv P).map φ _) h_sub_hom).trans ?_
        have heq_map : ∀ (u v : DiscreteU.ext (wTy A B)) (h : u = v) (val : (toCoreAsSmallEquiv P).obj u),
            (toCoreAsSmallEquiv P).map (eqToHom h) val = (eqToHom (congrArg (toCoreAsSmallEquiv P).obj h) : _ ⟶ _) val := by
          rintro _ _ rfl val; erw [eqToHom_refl, CategoryTheory.Functor.map_id]; rfl
        refine (functor_map_comp_apply (toCoreAsSmallEquiv P) _ _ _).trans ?_
        refine (congrArg ((toCoreAsSmallEquiv P).map _) (heq_map _ _ _ _)).trans ?_
        refine (functor_map_comp_apply (toCoreAsSmallEquiv P) _ _ _).trans ?_
        refine (heq_map _ _ _ _).trans ?_
        refine (congrArg (fun v => (eqToHom (congrArg (toCoreAsSmallEquiv P).obj hq_y) : _ ⟶ _) v)
          (congrArg ((toCoreAsSmallEquiv P).map (wExtHom A B g (f b0)))
            (eqToHom_symm_apply _ _))).trans ?_
        refine (congrArg (fun v => (eqToHom (congrArg (toCoreAsSmallEquiv P).obj hq_y) : _ ⟶ _) v) h_ih_b0).trans ?_
        apply eq_of_heq
        have hcast : ∀ {α β : Type 0} (h : α = β) (v : α), (eqToHom h : α ⟶ β) v ≍ v := by
          rintro _ _ rfl _; exact HEq.rfl
        refine (hcast _ _).trans (HEq.trans ?_ (hcast _ _).symm)
        dsimp only [f']
        have haux_b : ∀ b₁ b₂ : (fiberPoly A B x).E a, b₁ = b₂ →
            wRecAt A B P s hs y (polyWMap A B g (f b₁)) ≍
            wRecAt A B P s hs y (polyWMap A B g (f b₂)) := by
          rintro _ _ rfl; exact HEq.rfl
        exact haux_b _ _ hb0_eq
      exact hstep_b
    let p_ih : (⟨⟨⟨x, Discrete.mk a⟩, Discrete.mk f_enc⟩, Discrete.mk ih_enc⟩ :
          DiscreteU.ext (wIhPiTy A B P)) ⟶
        ⟨⟨⟨y, Discrete.mk a'⟩, Discrete.mk f'_enc⟩, Discrete.mk ih'_enc⟩ :=
      homMk p_f ⟨hih_map⟩
    -- Step 3: apply `secOfTm_natural s hs p_ih`
    have hs_map := secOfTm_natural s hs p_ih
    have h_sup_hom : (wSupSubst A B P).map p_ih =
        eqToHom (wSupSubst_obj_encode A B P x a f ih_enc) ≫
          wExtHom A B g (PolyW.sup a f) ≫
          eqToHom (wSupSubst_obj_encode A B P y a' f' ih'_enc).symm := by
      apply Functor.Grothendieck.Hom.ext
      · exact (fun (u v : Discrete.Hom _ _) => by cases u; cases v; rfl) _ _
      · have hbase_x : ((wSupSubst A B P).obj ⟨⟨⟨x, Discrete.mk a⟩, Discrete.mk f_enc⟩, Discrete.mk ih_enc⟩).base = x :=
          congrArg (fun q => q.base) (wSupSubst_obj_encode A B P x a f ih_enc)
        have hbase_y : ((wSupSubst A B P).obj ⟨⟨⟨y, Discrete.mk a'⟩, Discrete.mk f'_enc⟩, Discrete.mk ih'_enc⟩).base = y :=
          congrArg (fun q => q.base) (wSupSubst_obj_encode A B P y a' f' ih'_enc)
        change ((wSupSubst A B P).map p_ih).base =
          (eqToHom (wSupSubst_obj_encode A B P x a f ih_enc)).base ≫
            g ≫ (eqToHom (wSupSubst_obj_encode A B P y a' f' ih'_enc).symm).base
        have hd := DiscreteU.substCons_disp
          (DiscreteU.disp (wIhPiTy A B P) ≫ DiscreteU.disp (wSubPiTy A B) ≫ DiscreteU.disp A)
          (wTy A B) (DiscreteU.disp (wIhPiTy A B P) ≫ wSup A B)
          (by rw [Category.assoc, wSup_tp, Category.assoc, Category.assoc])
        have hh := CategoryTheory.Functor.congr_hom hd p_ih
        have hbase_eq : ∀ {u v : DiscreteU.ext (wTy A B)} (h : u = v),
            (eqToHom h).base = eqToHom (congrArg (fun q => q.base) h) := by
          rintro _ _ rfl; rfl
        have he1 := hbase_eq (wSupSubst_obj_encode A B P x a f ih_enc)
        have he2 := hbase_eq (wSupSubst_obj_encode A B P y a' f' ih'_enc).symm
        exact hh.trans (by rw [he1, he2]; rfl)
    dsimp only [wRecAt]
    have heq_map : ∀ (u v : DiscreteU.ext (wTy A B)) (h : u = v) (val : (toCoreAsSmallEquiv P).obj u),
        (toCoreAsSmallEquiv P).map (eqToHom h) val = (eqToHom (congrArg (toCoreAsSmallEquiv P).obj h) : _ ⟶ _) val := by
      rintro _ _ rfl val; erw [eqToHom_refl, CategoryTheory.Functor.map_id]; rfl
    let s_val := secOfTm s hs ⟨⟨⟨x, Discrete.mk a⟩, Discrete.mk f_enc⟩, Discrete.mk ih_enc⟩
    have hstep1 := congrArg (fun φ => (toCoreAsSmallEquiv P).map φ s_val) h_sup_hom
    have hstep2 : (toCoreAsSmallEquiv P).map ((wSupSubst A B P).map p_ih) s_val =
        (eqToHom (congrArg (toCoreAsSmallEquiv P).obj (wSupSubst_obj_encode A B P y a' f' ih'_enc).symm) : _ ⟶ _)
          ((toCoreAsSmallEquiv P).map (wExtHom A B g (PolyW.sup a f))
            ((eqToHom (congrArg (toCoreAsSmallEquiv P).obj (wSupSubst_obj_encode A B P x a f ih_enc)) : _ ⟶ _) s_val)) := by
      refine hstep1.trans ?_
      refine (functor_map_comp_apply (toCoreAsSmallEquiv P) _ _ _).trans ?_
      refine (congrArg ((toCoreAsSmallEquiv P).map _) (heq_map _ _ _ _)).trans ?_
      refine (functor_map_comp_apply (toCoreAsSmallEquiv P) _ _ _).trans ?_
      exact heq_map _ _ _ _
    have hcomp_s := toCoreAsSmallEquiv_apply_comp_left (wSupSubst A B P) P
    have hs_eq : (toCoreAsSmallEquiv P).map ((wSupSubst A B P).map p_ih) s_val =
        secOfTm s hs ⟨⟨⟨y, Discrete.mk a'⟩, Discrete.mk f'_enc⟩, Discrete.mk ih'_enc⟩ := by
      exact hs_map
    have htot := congrArg (fun v => (eqToHom (congrArg (toCoreAsSmallEquiv P).obj
      (wSupSubst_obj_encode A B P y a' f' ih'_enc)) : _ ⟶ _) v) (hstep2.symm.trans hs_eq)
    exact (eqToHom_symm_apply _ _).symm.trans htot

/-! ## Section 3: Dependent Eliminator `wRec` and β-Computation Witness `wRecSup` -/

/-- Dependent eliminator `W.rec₀ : (w : W A B) → P w` in context `DiscreteU.ext (wTy A B)`. -/
def wRec {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty)
    (P : DiscreteU.ext (wTy A B) ⟶ DiscreteU.Ty)
    (s : DiscreteU.ext (wIhPiTy A B P) ⟶ DiscreteU.Tm)
    (hs : s ≫ DiscreteU.tp = wStepTargetTy A B P) :
    DiscreteU.ext (wTy A B) ⟶ DiscreteU.Tm :=
  tmOfSec P
    (fun p =>
      (eqToHom (congrArg (toCoreAsSmallEquiv P).obj (show
        (⟨p.base, Discrete.mk ((eqToHom (wTy_obj_eq A B p.base).symm : _ ⟶ _)
          ((eqToHom (wTy_obj_eq A B p.base) : _ ⟶ _) p.fiber.as))⟩ : DiscreteU.ext (wTy A B)) = p from by
        rcases p with ⟨x, ⟨w⟩⟩
        exact congrArg (fun w' => (⟨x, Discrete.mk w'⟩ : DiscreteU.ext (wTy A B)))
          (eqToHom_apply_symm (wTy_obj_eq A B x) w))) : _ ⟶ _)
        (wRecAt A B P s hs p.base ((eqToHom (wTy_obj_eq A B p.base) : _ ⟶ _) p.fiber.as)))
    (fun {p₁ p₂} u => by
      have hw := toCoreAsSmallEquiv_wTy A B
      have hu_w : polyWMap A B u.base ((eqToHom (wTy_obj_eq A B p₁.base) : _ ⟶ _) p₁.fiber.as) =
          (eqToHom (wTy_obj_eq A B p₂.base) : _ ⟶ _) p₂.fiber.as := by
        have h := functor_congr_hom_apply hw u.base p₁.fiber.as
        have h1 := congrArg (eqToHom (wTy_obj_eq A B p₂.base) : _ ⟶ _) (h.symm.trans u.fiber.eq)
        erw [eqToHom_symm_apply] at h1
        exact h1
      have hp1 : (⟨p₁.base, Discrete.mk ((eqToHom (wTy_obj_eq A B p₁.base).symm : _ ⟶ _)
          ((eqToHom (wTy_obj_eq A B p₁.base) : _ ⟶ _) p₁.fiber.as))⟩ : DiscreteU.ext (wTy A B)) = p₁ := by
        rcases p₁ with ⟨x, ⟨w⟩⟩
        exact congrArg (fun w' => (⟨x, Discrete.mk w'⟩ : DiscreteU.ext (wTy A B)))
          (eqToHom_apply_symm (wTy_obj_eq A B x) w)
      have hp2 : (⟨p₂.base, Discrete.mk ((eqToHom (wTy_obj_eq A B p₂.base).symm : _ ⟶ _)
          ((eqToHom (wTy_obj_eq A B p₂.base) : _ ⟶ _) p₂.fiber.as))⟩ : DiscreteU.ext (wTy A B)) = p₂ := by
        rcases p₂ with ⟨x, ⟨w⟩⟩
        exact congrArg (fun w' => (⟨x, Discrete.mk w'⟩ : DiscreteU.ext (wTy A B)))
          (eqToHom_apply_symm (wTy_obj_eq A B x) w)
      have hp2_w : (⟨p₂.base, Discrete.mk ((eqToHom (wTy_obj_eq A B p₂.base).symm : _ ⟶ _)
          (polyWMap A B u.base ((eqToHom (wTy_obj_eq A B p₁.base) : _ ⟶ _) p₁.fiber.as)))⟩ :
            DiscreteU.ext (wTy A B)) = p₂ :=
        (congrArg (fun w => (⟨p₂.base, Discrete.mk ((eqToHom (wTy_obj_eq A B p₂.base).symm : _ ⟶ _) w)⟩ :
          DiscreteU.ext (wTy A B))) hu_w).trans hp2
      have hu_eq : eqToHom hp1 ≫ u =
          wExtHom A B u.base ((eqToHom (wTy_obj_eq A B p₁.base) : _ ⟶ _) p₁.fiber.as) ≫
            eqToHom hp2_w := by
        apply Functor.Grothendieck.Hom.ext
        · exact (fun (u v : Discrete.Hom _ _) => by cases u; cases v; rfl) _ _
        · change (eqToHom hp1).base ≫ u.base = u.base ≫ (eqToHom hp2_w).base
          have h1 : (eqToHom hp1).base = 𝟙 p₁.base := grothendieck_eqToHom_base hp1
          have h2 : (eqToHom hp2_w).base = 𝟙 p₂.base := grothendieck_eqToHom_base hp2_w
          exact (congrArg (· ≫ u.base) h1).trans
            ((Category.id_comp u.base).trans
              ((Category.comp_id u.base).symm.trans (congrArg (u.base ≫ ·) h2.symm)))
      have heq_map : ∀ (a b : DiscreteU.ext (wTy A B)) (h : a = b) (val : (toCoreAsSmallEquiv P).obj a),
          (toCoreAsSmallEquiv P).map (eqToHom h) val = (eqToHom (congrArg (toCoreAsSmallEquiv P).obj h) : _ ⟶ _) val := by
        rintro _ _ rfl val; erw [eqToHom_refl, CategoryTheory.Functor.map_id]; rfl
      have hnat := wRecAt_map A B P s hs u.base ((eqToHom (wTy_obj_eq A B p₁.base) : _ ⟶ _) p₁.fiber.as)
      let val₁ := wRecAt A B P s hs p₁.base ((eqToHom (wTy_obj_eq A B p₁.base) : _ ⟶ _) p₁.fiber.as)
      have hcomp := congrArg (fun φ => (toCoreAsSmallEquiv P).map φ val₁) hu_eq
      have hL := (functor_map_comp_apply (toCoreAsSmallEquiv P) (eqToHom hp1) u val₁).trans
        (congrArg ((toCoreAsSmallEquiv P).map u) (heq_map _ _ hp1 val₁))
      have hR := (functor_map_comp_apply (toCoreAsSmallEquiv P)
          (wExtHom A B u.base ((eqToHom (wTy_obj_eq A B p₁.base) : _ ⟶ _) p₁.fiber.as))
          (eqToHom hp2_w) val₁).trans
        ((heq_map _ _ hp2_w _).trans (congrArg (eqToHom (congrArg (toCoreAsSmallEquiv P).obj hp2_w) : _ ⟶ _) hnat))
      refine (hL.symm.trans (hcomp.trans hR)).trans ?_
      apply eq_of_heq
      have hcast : ∀ {α β : Type 0} (h : α = β) (v : α), (eqToHom h : α ⟶ β) v ≍ v := by
        rintro _ _ rfl _; exact HEq.rfl
      refine (hcast _ _).trans (HEq.trans ?_ (hcast _ _).symm)
      rw [hu_w])

@[simp]
lemma wRec_tp {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty)
    (P : DiscreteU.ext (wTy A B) ⟶ DiscreteU.Ty)
    (s : DiscreteU.ext (wIhPiTy A B P) ⟶ DiscreteU.Tm)
    (hs : s ≫ DiscreteU.tp = wStepTargetTy A B P) :
    wRec A B P s hs ≫ DiscreteU.tp = P := by
  unfold wRec
  exact tmOfSec_tp ..

/-- The recursive IH term `fun b => wRec A B P s hs (f b)` in context `DiscreteU.ext (wSubPiTy A B)`. -/
def wRecIhTm {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty)
    (P : DiscreteU.ext (wTy A B) ⟶ DiscreteU.Ty)
    (s : DiscreteU.ext (wIhPiTy A B P) ⟶ DiscreteU.Tm)
    (hs : s ≫ DiscreteU.tp = wStepTargetTy A B P) :
    DiscreteU.ext (wSubPiTy A B) ⟶ DiscreteU.Tm :=
  discreteMonomorphicPi.lam (wIhCodTy A B P)
    (wSubAppSubst A B ≫ wRec A B P s hs)
    (by rw [Category.assoc, wRec_tp]; rfl)

@[simp]
lemma wRecIhTm_tp {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty)
    (P : DiscreteU.ext (wTy A B) ⟶ DiscreteU.Ty)
    (s : DiscreteU.ext (wIhPiTy A B P) ⟶ DiscreteU.Tm)
    (hs : s ≫ DiscreteU.tp = wStepTargetTy A B P) :
    wRecIhTm A B P s hs ≫ DiscreteU.tp = wIhPiTy A B P := by
  unfold wRecIhTm wIhPiTy
  exact discreteMonomorphicPi.lam_tp ..

/-- Propositional β-computation witness:
    `W.rec₀ P s (W.sup a f) = s a f (fun b => W.rec₀ P s (f b))` in context `Γ.a.f`. -/
def wRecSup {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty)
    (P : DiscreteU.ext (wTy A B) ⟶ DiscreteU.Ty)
    (s : DiscreteU.ext (wIhPiTy A B P) ⟶ DiscreteU.Tm)
    (hs : s ≫ DiscreteU.tp = wStepTargetTy A B P) :
    DiscreteU.ext (wSubPiTy A B) ⟶ DiscreteU.Tm :=
  let sup_sec := DiscreteU.substCons
    (DiscreteU.disp (wSubPiTy A B) ≫ DiscreteU.disp A) (wTy A B) (wSup A B) (wSup_tp A B)
  let lhs := sup_sec ≫ wRec A B P s hs
  let rhs := DiscreteU.sec (wIhPiTy A B P) (wRecIhTm A B P s hs) (wRecIhTm_tp A B P s hs) ≫ s
  have hlhs_tp : lhs ≫ DiscreteU.tp = sup_sec ≫ P := by
    rw [Category.assoc, wRec_tp]
  have hrhs_tp : rhs ≫ DiscreteU.tp = sup_sec ≫ P := by
    rw [Category.assoc, hs]
    unfold wStepTargetTy wSupSubst
    rw [← Category.assoc]
    congr 1
    apply (DiscreteU.disp_pullback (wTy A B)).hom_ext
    · rw [Category.assoc, substCons_var, ← Category.assoc, sec_disp, Category.id_comp, substCons_var]
    · rw [Category.assoc, substCons_disp, ← Category.assoc, ← Category.assoc, sec_disp,
        Category.id_comp, substCons_disp]
  discreteIdInh hlhs_tp hrhs_tp (fun p => by
    rcases p with ⟨⟨x, ⟨a⟩⟩, ⟨f_tm⟩⟩
    let p : DiscreteU.ext (wSubPiTy A B) := ⟨⟨x, Discrete.mk a⟩, Discrete.mk f_tm⟩
    -- Both sides evaluate to `secOfTm s hs ⟨p, ih_enc⟩` at `p = ⟨⟨x, a⟩, f_tm⟩`!
    have h_lhs := secOfTm_comp sup_sec (wRec A B P s hs) (wRec_tp A B P s hs) p
    have h_rhs := secOfTm_comp
      (DiscreteU.sec (wIhPiTy A B P) (wRecIhTm A B P s hs) (wRecIhTm_tp A B P s hs)) s hs p
    have h_sup_obj : sup_sec.obj p =
        ⟨x, Discrete.mk ((eqToHom (wTy_obj_eq A B x).symm : _ ⟶ _)
          (PolyW.sup a (decodeSubFn A B x a f_tm)))⟩ := by
      dsimp only [sup_sec]
      refine (DiscreteU_substCons_obj ..).trans ?_
      refine congrArg (fun w => (⟨x, Discrete.mk w⟩ : DiscreteU.ext (wTy A B))) ?_
      unfold wSup
      exact secOfTm_tmOfSec ..
    have hq_sub : ∀ b, (wSubAppSubst A B).obj ⟨p, Discrete.mk b⟩ =
        ⟨x, Discrete.mk ((eqToHom (wTy_obj_eq A B x).symm : _ ⟶ _)
          (decodeSubFn A B x a f_tm b))⟩ := fun b => by
      have h := wSubAppSubst_obj_encode A B x a (decodeSubFn A B x a f_tm) b
      have hf := encodeSubFn_decodeSubFn A B x a f_tm
      exact (congrArg (fun f' => (wSubAppSubst A B).obj ⟨⟨⟨x, Discrete.mk a⟩, Discrete.mk f'⟩, Discrete.mk b⟩) hf.symm).trans h
    have h_ih_sec : secOfTm (wRecIhTm A B P s hs) (wRecIhTm_tp A B P s hs) p =
        (eqToHom (wIhPiTy_obj_eq A B P p).symm : _ ⟶ _) fun b =>
          (eqToHom (congrArg (toCoreAsSmallEquiv P).obj (hq_sub b)).symm : _ ⟶ _)
            (wRecAt A B P s hs x (decodeSubFn A B x a f_tm b)) := by
      have h1 : secOfTm (wRecIhTm A B P s hs) (wRecIhTm_tp A B P s hs) p =
          (eqToHom (wIhPiTy_obj_eq A B P p).symm : _ ⟶ _) fun b =>
            secOfTm (wSubAppSubst A B ≫ wRec A B P s hs) (by rw [Category.assoc, wRec_tp]; rfl) ⟨p, Discrete.mk b⟩ := by
        dsimp only [wRecIhTm, discreteMonomorphicPi]
        exact secOfTm_tmOfSec ..
      refine h1.trans (congrArg (eqToHom (wIhPiTy_obj_eq A B P p).symm : _ ⟶ _) ?_)
      funext b
      have h2 := secOfTm_comp (wSubAppSubst A B) (wRec A B P s hs) (wRec_tp A B P s hs) ⟨p, Discrete.mk b⟩
      refine h2.trans ?_
      have h3 : secOfTm (wRec A B P s hs) (wRec_tp A B P s hs) ((wSubAppSubst A B).obj ⟨p, Discrete.mk b⟩) =
          (eqToHom (congrArg (toCoreAsSmallEquiv P).obj (show
              (⟨((wSubAppSubst A B).obj ⟨p, Discrete.mk b⟩).base,
                Discrete.mk ((eqToHom (wTy_obj_eq A B ((wSubAppSubst A B).obj ⟨p, Discrete.mk b⟩).base).symm : _ ⟶ _)
                  ((eqToHom (wTy_obj_eq A B ((wSubAppSubst A B).obj ⟨p, Discrete.mk b⟩).base) : _ ⟶ _)
                    ((wSubAppSubst A B).obj ⟨p, Discrete.mk b⟩).fiber.as))⟩ : DiscreteU.ext (wTy A B)) =
              (wSubAppSubst A B).obj ⟨p, Discrete.mk b⟩ by
            rcases (wSubAppSubst A B).obj ⟨p, Discrete.mk b⟩ with ⟨xb, ⟨wb⟩⟩
            exact congrArg (fun v => (⟨xb, Discrete.mk v⟩ : DiscreteU.ext (wTy A B)))
              (eqToHom_apply_symm (wTy_obj_eq A B xb) wb))) : _ ⟶ _)
            (wRecAt A B P s hs ((wSubAppSubst A B).obj ⟨p, Discrete.mk b⟩).base
              ((eqToHom (wTy_obj_eq A B ((wSubAppSubst A B).obj ⟨p, Discrete.mk b⟩).base) : _ ⟶ _)
                ((wSubAppSubst A B).obj ⟨p, Discrete.mk b⟩).fiber.as)) := by
        unfold wRec
        exact secOfTm_tmOfSec ..
      refine h3.trans ?_
      apply eq_of_heq
      have hcast : ∀ {α β : Type 0} (h : α = β) (v : α), (eqToHom h : α ⟶ β) v ≍ v := by
        rintro _ _ rfl _; exact HEq.rfl
      refine (hcast _ _).trans (HEq.trans ?_ (hcast _ _).symm)
      have haux : ∀ (q₁ q₂ : DiscreteU.ext (wTy A B)) (h : q₁ = q₂),
          wRecAt A B P s hs q₁.base ((eqToHom (wTy_obj_eq A B q₁.base) : _ ⟶ _) q₁.fiber.as) ≍
          wRecAt A B P s hs q₂.base ((eqToHom (wTy_obj_eq A B q₂.base) : _ ⟶ _) q₂.fiber.as) := by
        rintro _ _ rfl; exact HEq.rfl
      refine (haux _ _ (hq_sub b)).trans ?_
      have haux2 : ∀ w₁ w₂ : PolyW (fiberPoly A B x), w₁ = w₂ →
          wRecAt A B P s hs x w₁ ≍ wRecAt A B P s hs x w₂ := by
        rintro _ _ rfl; exact HEq.rfl
      exact haux2 _ _ (eqToHom_symm_apply (wTy_obj_eq A B x) (decodeSubFn A B x a f_tm b))
    -- Now equate LHS and RHS via `encodeSubFn_decodeSubFn`!
    apply eq_of_heq
    have hcast : ∀ {α β : Type 0} (h : α = β) (v : α), (eqToHom h : α ⟶ β) v ≍ v := by
      rintro _ _ rfl _; exact HEq.rfl
    have h_rhs_heq : secOfTm rhs hrhs_tp p ≍
        secOfTm s hs ⟨p, Discrete.mk (secOfTm (wRecIhTm A B P s hs) (wRecIhTm_tp A B P s hs) p)⟩ := by
      have hsec_obj : (DiscreteU.sec (wIhPiTy A B P) (wRecIhTm A B P s hs) (wRecIhTm_tp A B P s hs)).obj p =
          ⟨p, Discrete.mk (secOfTm (wRecIhTm A B P s hs) (wRecIhTm_tp A B P s hs) p)⟩ :=
        DiscreteU_sec_obj ..
      have hty_eq : sup_sec ≫ P =
          DiscreteU.sec (wIhPiTy A B P) (wRecIhTm A B P s hs) (wRecIhTm_tp A B P s hs) ≫
            wStepTargetTy A B P := by
        unfold wStepTargetTy wSupSubst
        rw [← Category.assoc]
        refine congrArg (· ≫ P) ?_
        symm
        apply (DiscreteU.disp_pullback (wTy A B)).hom_ext
        · rw [Category.assoc, substCons_var, ← Category.assoc, sec_disp, Category.id_comp, substCons_var]
        · rw [Category.assoc, substCons_disp, ← Category.assoc, ← Category.assoc, sec_disp,
            Category.id_comp, substCons_disp]
      have hc := secOfTm_cast (t := rhs) (hA := hty_eq) (h₁ := hrhs_tp) (h₂ := by rw [Category.assoc, hs]) p
      have haux : ∀ (u v : DiscreteU.ext (wIhPiTy A B P)), u = v →
          secOfTm s hs u ≍ secOfTm s hs v := by rintro _ _ rfl; exact HEq.rfl
      exact hc.trans ((heq_of_eq h_rhs).trans (haux _ _ hsec_obj))
    refine (heq_of_eq h_lhs).trans ?_
    have h_lhs_sec : secOfTm (wRec A B P s hs) (wRec_tp A B P s hs) (sup_sec.obj p) =
        (eqToHom (congrArg (toCoreAsSmallEquiv P).obj (show
            (⟨(sup_sec.obj p).base,
              Discrete.mk ((eqToHom (wTy_obj_eq A B (sup_sec.obj p).base).symm : _ ⟶ _)
                ((eqToHom (wTy_obj_eq A B (sup_sec.obj p).base) : _ ⟶ _)
                  (sup_sec.obj p).fiber.as))⟩ : DiscreteU.ext (wTy A B)) =
            sup_sec.obj p by
          rcases sup_sec.obj p with ⟨xs, ⟨ws⟩⟩
          exact congrArg (fun v => (⟨xs, Discrete.mk v⟩ : DiscreteU.ext (wTy A B)))
            (eqToHom_apply_symm (wTy_obj_eq A B xs) ws))) : _ ⟶ _)
          (wRecAt A B P s hs (sup_sec.obj p).base
            ((eqToHom (wTy_obj_eq A B (sup_sec.obj p).base) : _ ⟶ _) (sup_sec.obj p).fiber.as)) := by
      unfold wRec
      exact secOfTm_tmOfSec ..
    refine (heq_of_eq h_lhs_sec).trans ((hcast _ _).trans ?_)
    have haux_w : ∀ (q₁ q₂ : DiscreteU.ext (wTy A B)), q₁ = q₂ →
        wRecAt A B P s hs q₁.base ((eqToHom (wTy_obj_eq A B q₁.base) : _ ⟶ _) q₁.fiber.as) ≍
        wRecAt A B P s hs q₂.base ((eqToHom (wTy_obj_eq A B q₂.base) : _ ⟶ _) q₂.fiber.as) := by
      rintro _ _ rfl; exact HEq.rfl
    refine (haux_w _ _ h_sup_obj).trans ?_
    have haux_w2 : ∀ w₁ w₂ : PolyW (fiberPoly A B x), w₁ = w₂ →
        wRecAt A B P s hs x w₁ ≍ wRecAt A B P s hs x w₂ := by
      rintro _ _ rfl; exact HEq.rfl
    refine (haux_w2 _ _ (eqToHom_symm_apply (wTy_obj_eq A B x)
      (PolyW.sup a (decodeSubFn A B x a f_tm)))).trans ?_
    dsimp only [wRecAt]
    refine (hcast _ _).trans ?_
    refine HEq.trans ?_ h_rhs_heq.symm
    have hpt_eq : (⟨⟨⟨x, Discrete.mk a⟩,
          Discrete.mk (encodeSubFn A B x a (decodeSubFn A B x a f_tm))⟩,
        Discrete.mk ((eqToHom (wIhPiTy_obj_eq A B P _).symm : _ ⟶ _) fun b =>
          (eqToHom (congrArg (toCoreAsSmallEquiv P).obj
            (wSubAppSubst_obj_encode A B x a (decodeSubFn A B x a f_tm) b)).symm : _ ⟶ _)
            (wRecAt A B P s hs x (decodeSubFn A B x a f_tm b)))⟩ :
          DiscreteU.ext (wIhPiTy A B P)) =
        ⟨p, Discrete.mk (secOfTm (wRecIhTm A B P s hs) (wRecIhTm_tp A B P s hs) p)⟩ := by
      rw [h_ih_sec]
      have hbase : (⟨⟨x, Discrete.mk a⟩, Discrete.mk (encodeSubFn A B x a (decodeSubFn A B x a f_tm))⟩ :
          DiscreteU.ext (wSubPiTy A B)) = p :=
        congrArg (fun f' => (⟨⟨x, Discrete.mk a⟩, Discrete.mk f'⟩ : DiscreteU.ext (wSubPiTy A B)))
          (encodeSubFn_decodeSubFn A B x a f_tm)
      have hfib : ∀ (q₁ q₂ : DiscreteU.ext (wSubPiTy A B)) (hq : q₁ = q₂)
          (v₁ : (toCoreAsSmallEquiv (wIhPiTy A B P)).obj q₁)
          (v₂ : (toCoreAsSmallEquiv (wIhPiTy A B P)).obj q₂),
          v₁ ≍ v₂ → (⟨q₁, Discrete.mk v₁⟩ : DiscreteU.ext (wIhPiTy A B P)) = ⟨q₂, Discrete.mk v₂⟩ := by
        rintro _ _ rfl _ _ hv; cases eq_of_heq hv; rfl
      refine hfib _ _ hbase _ _ ?_
      refine (hcast _ _).trans (HEq.trans ?_ (hcast _ _).symm)
      refine Function.hfunext rfl fun b₁ b₂ hb => ?_
      cases eq_of_heq hb
      exact (hcast _ _).trans (hcast _ _).symm
    have haux_pt : ∀ (u v : DiscreteU.ext (wIhPiTy A B P)), u = v →
        secOfTm s hs u ≍ secOfTm s hs v := by rintro _ _ rfl; exact HEq.rfl
    exact haux_pt _ _ hpt_eq)

@[simp]
lemma wRecSup_tp {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (B : DiscreteU.ext A ⟶ DiscreteU.Ty)
    (P : DiscreteU.ext (wTy A B) ⟶ DiscreteU.Ty)
    (s : DiscreteU.ext (wIhPiTy A B P) ⟶ DiscreteU.Tm)
    (hs : s ≫ DiscreteU.tp = wStepTargetTy A B P) :
    let sup_sec := DiscreteU.substCons
      (DiscreteU.disp (wSubPiTy A B) ≫ DiscreteU.disp A) (wTy A B) (wSup A B) (wSup_tp A B)
    wRecSup A B P s hs ≫ DiscreteU.tp =
      discreteId
        (sup_sec ≫ wRec A B P s hs)
        (DiscreteU.sec (wIhPiTy A B P) (wRecIhTm A B P s hs) (wRecIhTm_tp A B P s hs) ≫ s)
        (by rw [Category.assoc, wRec_tp])
        (show (DiscreteU.sec (wIhPiTy A B P) (wRecIhTm A B P s hs) (wRecIhTm_tp A B P s hs) ≫ s) ≫
            DiscreteU.tp = sup_sec ≫ P by
          rw [Category.assoc, hs]
          unfold wStepTargetTy wSupSubst
          rw [← Category.assoc]
          congr 1
          apply (DiscreteU.disp_pullback (wTy A B)).hom_ext
          · rw [Category.assoc, substCons_var, ← Category.assoc, sec_disp, Category.id_comp, substCons_var]
          · rw [Category.assoc, substCons_disp, ← Category.assoc, ← Category.assoc, sec_disp,
              Category.id_comp, substCons_disp]) := by
  unfold wRecSup
  exact discreteIdInh_tp ..

end GroupoidModel.SetModel.WType

end
