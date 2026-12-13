module

public import HoTTLean.Groupoids.SetModel
public import HoTTLean.Groupoids.SetModelWitnesses

/-!
# Propositional Truncation (`Trunc`) and Set Quotients (`SetQuot`) in `SetModel` (`DiscreteU`)

Constructs the categorical level-0 semantics of propositional truncation `‖A‖` and set
quotients `A / R` in `GroupoidModel.SetModel.DiscreteU` (`SetModel.uHomSeq[0]`):
- **Propositional truncation**: `truncTy`, `truncMk`, `truncIsProp`, `truncRec`
  (fiberwise `PLift (Nonempty (A x)) : Type 0`).
- **Set quotients**: `quotTy`, `quotMk`, `quotSound`, `quotIsSet`, `quotRec`, `quotRecMk`,
  `quotIndProp` (fiberwise `Quot (fun a b => Nonempty (R x a b)) : Type 0`).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory ChosenTerminal
open Model.UnstructuredUniverse Functor.Groupoidal GroupoidModel

namespace GroupoidModel.SetModel.TruncQuot

/-! ## Section 1: Fiber Helpers for `DiscreteU` -/

/-- Forward lift of a morphism `f : x ⟶ y` in `Γ` into `DiscreteU.ext A`. -/
def discreteExtHomFwd {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    {x y : Γ} (f : x ⟶ y) (a : (toCoreAsSmallEquiv A).obj x) :
    (⟨x, Discrete.mk a⟩ : DiscreteU.ext A) ⟶
      (⟨y, Discrete.mk ((toCoreAsSmallEquiv A).map f a)⟩ : DiscreteU.ext A) :=
  homMk f ⟨rfl⟩

/-- `secOfTm` of `DiscreteU.var A` at `⟨x, Discrete.mk a⟩` is `a`. -/
lemma secOfTm_var {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (x : Γ) (a : (toCoreAsSmallEquiv A).obj x) :
    secOfTm (DiscreteU.var A) (DiscreteU.var_tp A) ⟨x, Discrete.mk a⟩ = a := by
  unfold secOfTm
  have hF : toCoreAsSmallEquiv (DiscreteU.var A ≫ embed.mapTm) =
      toPGrpd (toCoreAsSmallEquiv (A ≫ embed.mapTy)) :=
    (congrArg toCoreAsSmallEquiv (DiscreteU_var_comp_embed A)).trans (Equiv.apply_symm_apply _ _)
  have hfib : PGrpd.objFiber' (tm_forget_eq (DiscreteU.var_tp A)) ⟨x, Discrete.mk a⟩ =
      Discrete.mk a := by
    have aux : ∀ (G : (DiscreteU.ext A : Type 4) ⥤ PGrpd.{0, 0})
        (hG : G = toPGrpd (toCoreAsSmallEquiv (A ≫ embed.mapTy)))
        (hfg : G ⋙ PGrpd.forgetToGrpd = toCoreAsSmallEquiv (DiscreteU.disp A ≫ A) ⋙ discreteFunctor),
        PGrpd.objFiber' hfg ⟨x, Discrete.mk a⟩ = Discrete.mk a := by
      rintro _ rfl hfg
      rfl
    exact aux _ hF _
  exact congrArg Discrete.as hfib

/-- Object action of `DiscreteU.substCons σ A t ht`. -/
lemma DiscreteU_substCons_obj {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (A : Γ ⟶ DiscreteU.Ty)
    (t : Δ ⟶ DiscreteU.Tm) (ht : t ≫ DiscreteU.tp = σ ≫ A) (x : Δ) :
    (DiscreteU.substCons σ A t ht).obj x = ⟨σ.obj x, Discrete.mk (secOfTm t ht x)⟩ := by
  have hdef : DiscreteU.substCons σ A t ht =
      DiscreteU.sec (σ ≫ A) t ht ≫ DiscreteU.substWk σ A (σ ≫ A) rfl := by
    apply (DiscreteU.disp_pullback A).hom_ext
    · rw [substCons_var, Category.assoc, substWk_var, sec_var]
    · rw [substCons_disp, Category.assoc, substWk_disp, ← Category.assoc, sec_disp, Category.id_comp]
  rw [hdef]
  change (DiscreteU.substWk σ A (σ ≫ A) rfl).obj ((DiscreteU.sec (σ ≫ A) t ht).obj x) = _
  rw [DiscreteU_sec_obj, DiscreteU_substWk_eq_pre]
  rfl

/-- Extract a pointwise equality `secOfTm a0 = secOfTm a1` from a section of `discreteId a0 a1`. -/
lemma secOfTm_eq_of_discreteId {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty}
    {a0 a1 : Γ ⟶ DiscreteU.Tm}
    (a0_tp : a0 ≫ DiscreteU.tp = A) (a1_tp : a1 ≫ DiscreteU.tp = A)
    {p : Γ ⟶ DiscreteU.Tm}
    (hp : p ≫ DiscreteU.tp = discreteId a0 a1 a0_tp a1_tp) (x : Γ) :
    secOfTm a0 a0_tp x = secOfTm a1 a1_tp x := by
  have heq : (toCoreAsSmallEquiv (discreteId a0 a1 a0_tp a1_tp)).obj x =
      (PGrpd.objFiber' (tm_forget_eq a0_tp) x ⟶ PGrpd.objFiber' (tm_forget_eq a1_tp) x) := by
    rw [discreteId, Equiv.apply_symm_apply]; rfl
  let hhom : PGrpd.objFiber' (tm_forget_eq a0_tp) x ⟶ PGrpd.objFiber' (tm_forget_eq a1_tp) x :=
    (eqToHom heq) (secOfTm p hp x)
  exact hhom.eq

/-- Extract fiberwise `Subsingleton` of `B` from a `DiscreteU` proof `hB` of `∀ b0 b1 : B, Id b0 b1`. -/
lemma subsingleton_of_isProp {Γ : Ctx.{4}} (B : Γ ⟶ DiscreteU.Ty)
    (hB : DiscreteU.ext (DiscreteU.disp B ≫ B) ⟶ DiscreteU.Tm)
    (hhB : hB ≫ DiscreteU.tp =
      discreteId
        (DiscreteU.disp (DiscreteU.disp B ≫ B) ≫ DiscreteU.var B)
        (DiscreteU.var (DiscreteU.disp B ≫ B))
        (by rw [Category.assoc, DiscreteU.var_tp])
        (DiscreteU.var_tp (DiscreteU.disp B ≫ B)))
    (x : Γ) : Subsingleton ((toCoreAsSmallEquiv B).obj x) := by
  refine ⟨fun b0 b1 => ?_⟩
  let pt : DiscreteU.ext (DiscreteU.disp B ≫ B) := ⟨⟨x, Discrete.mk b0⟩, Discrete.mk b1⟩
  have h := secOfTm_eq_of_discreteId
    (by rw [Category.assoc, DiscreteU.var_tp])
    (DiscreteU.var_tp (DiscreteU.disp B ≫ B)) hhB pt
  have h0 : secOfTm (DiscreteU.disp (DiscreteU.disp B ≫ B) ≫ DiscreteU.var B)
      (by rw [Category.assoc, DiscreteU.var_tp]) pt = b0 := by
    rw [secOfTm_comp]
    exact secOfTm_var B x b0
  have h1 : secOfTm (DiscreteU.var (DiscreteU.disp B ≫ B))
      (DiscreteU.var_tp (DiscreteU.disp B ≫ B)) pt = b1 :=
    secOfTm_var (DiscreteU.disp B ≫ B) ⟨x, Discrete.mk b0⟩ b1
  exact h0.symm.trans (h.trans h1)

/-! ## Section 2: Propositional Truncation (`Trunc`) in `DiscreteU` -/

/-- Fiberwise propositional truncation functor `Γ ⥤ Type 0`, sending `x ↦ PLift (Nonempty (A x))`. -/
def truncFunctor {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) : Γ ⥤ Type 0 where
  obj x := PLift (Nonempty ((toCoreAsSmallEquiv A).obj x))
  map f := TypeCat.ofHom fun t => ⟨t.down.map ((toCoreAsSmallEquiv A).map f)⟩
  map_id _ := by ext t; exact Subsingleton.elim _ _
  map_comp _ _ := by ext t; exact Subsingleton.elim _ _

/-- Propositional truncation type `‖A‖ : Γ ⟶ DiscreteU.Ty`. -/
def truncTy {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) : Γ ⟶ DiscreteU.Ty :=
  toCoreAsSmallEquiv.symm (truncFunctor A)

lemma toCoreAsSmallEquiv_truncTy {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) :
    toCoreAsSmallEquiv (truncTy A) = truncFunctor A :=
  Equiv.apply_symm_apply _ _

lemma truncTy_obj_eq {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) (x : Γ) :
    (toCoreAsSmallEquiv (truncTy A)).obj x = PLift (Nonempty ((toCoreAsSmallEquiv A).obj x)) :=
  CategoryTheory.Functor.congr_obj (toCoreAsSmallEquiv_truncTy A) x

lemma comp_truncTy {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (A : Γ ⟶ DiscreteU.Ty) :
    σ ≫ truncTy A = truncTy (σ ≫ A) := by
  apply toCoreAsSmallEquiv.injective
  erw [toCoreAsSmallEquiv_apply_comp_left, toCoreAsSmallEquiv_truncTy]

/-- Point constructor `Trunc.mk : A → ‖A‖` in context `Γ.A`. -/
def truncMk {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) : DiscreteU.ext A ⟶ DiscreteU.Tm :=
  tmOfSec (DiscreteU.disp A ≫ truncTy A)
    (fun p =>
      (eqToHom (truncTy_obj_eq A p.base).symm :
        PLift (Nonempty ((toCoreAsSmallEquiv A).obj p.base)) ⟶
          (toCoreAsSmallEquiv (DiscreteU.disp A ≫ truncTy A)).obj p)
        ⟨⟨p.fiber.as⟩⟩)
    (fun {p q} _ => by
      have hsub : Subsingleton ((toCoreAsSmallEquiv (DiscreteU.disp A ≫ truncTy A)).obj q) := by
        change Subsingleton ((toCoreAsSmallEquiv (truncTy A)).obj q.base)
        rw [truncTy_obj_eq]; exact inferInstance
      exact @Subsingleton.elim _ hsub _ _)

@[simp]
lemma truncMk_tp {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) :
    truncMk A ≫ DiscreteU.tp = DiscreteU.disp A ≫ truncTy A :=
  tmOfSec_tp ..

/-- Path constructor `Trunc.isProp : ∀ x y : ‖A‖, Id x y` in context `Γ.‖A‖.‖A‖`. -/
def truncIsProp {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) :
    DiscreteU.ext (DiscreteU.disp (truncTy A) ≫ truncTy A) ⟶ DiscreteU.Tm :=
  let T := truncTy A
  let T1 := DiscreteU.disp T ≫ T
  have h0 : (DiscreteU.disp T1 ≫ DiscreteU.var T) ≫ DiscreteU.tp = DiscreteU.disp T1 ≫ T1 := by
    rw [Category.assoc, DiscreteU.var_tp]
  have h1 : DiscreteU.var T1 ≫ DiscreteU.tp = DiscreteU.disp T1 ≫ T1 :=
    DiscreteU.var_tp T1
  discreteIdInh h0 h1 (fun p => by
    have hsub : Subsingleton ((toCoreAsSmallEquiv (DiscreteU.disp T1 ≫ T1)).obj p) := by
      change Subsingleton ((toCoreAsSmallEquiv (truncTy A)).obj p.base.base)
      rw [truncTy_obj_eq]; exact inferInstance
    exact @Subsingleton.elim _ hsub _ _)

@[simp]
lemma truncIsProp_tp {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty) :
    truncIsProp A ≫ DiscreteU.tp =
      discreteId
        (DiscreteU.disp (DiscreteU.disp (truncTy A) ≫ truncTy A) ≫ DiscreteU.var (truncTy A))
        (DiscreteU.var (DiscreteU.disp (truncTy A) ≫ truncTy A))
        (by rw [Category.assoc, DiscreteU.var_tp])
        (DiscreteU.var_tp (DiscreteU.disp (truncTy A) ≫ truncTy A)) :=
  discreteIdInh_tp ..

/-- Recursion `Trunc.rec₀ : ‖A‖ → B` in context `Γ.‖A‖`, given `hB : isProp₀ B` and `f : A → B`. -/
def truncRec {Γ : Ctx.{4}} (A B : Γ ⟶ DiscreteU.Ty)
    (hB : DiscreteU.ext (DiscreteU.disp B ≫ B) ⟶ DiscreteU.Tm)
    (hhB : hB ≫ DiscreteU.tp =
      discreteId
        (DiscreteU.disp (DiscreteU.disp B ≫ B) ≫ DiscreteU.var B)
        (DiscreteU.var (DiscreteU.disp B ≫ B))
        (by rw [Category.assoc, DiscreteU.var_tp])
        (DiscreteU.var_tp (DiscreteU.disp B ≫ B)))
    (f : DiscreteU.ext A ⟶ DiscreteU.Tm)
    (hf : f ≫ DiscreteU.tp = DiscreteU.disp A ≫ B) :
    DiscreteU.ext (truncTy A) ⟶ DiscreteU.Tm :=
  tmOfSec (DiscreteU.disp (truncTy A) ≫ B)
    (fun p =>
      let t : PLift (Nonempty ((toCoreAsSmallEquiv A).obj p.base)) :=
        (eqToHom (truncTy_obj_eq A p.base)) p.fiber.as
      have hne : Nonempty ((toCoreAsSmallEquiv B).obj p.base) :=
        t.down.map (fun a => secOfTm f hf ⟨p.base, Discrete.mk a⟩)
      Classical.choice hne)
    (fun {p q} _ => by
      have hsub : Subsingleton ((toCoreAsSmallEquiv (DiscreteU.disp (truncTy A) ≫ B)).obj q) :=
        subsingleton_of_isProp B hB hhB q.base
      exact @Subsingleton.elim _ hsub _ _)

@[simp]
lemma truncRec_tp {Γ : Ctx.{4}} (A B : Γ ⟶ DiscreteU.Ty)
    (hB : DiscreteU.ext (DiscreteU.disp B ≫ B) ⟶ DiscreteU.Tm)
    (hhB : hB ≫ DiscreteU.tp =
      discreteId
        (DiscreteU.disp (DiscreteU.disp B ≫ B) ≫ DiscreteU.var B)
        (DiscreteU.var (DiscreteU.disp B ≫ B))
        (by rw [Category.assoc, DiscreteU.var_tp])
        (DiscreteU.var_tp (DiscreteU.disp B ≫ B)))
    (f : DiscreteU.ext A ⟶ DiscreteU.Tm)
    (hf : f ≫ DiscreteU.tp = DiscreteU.disp A ≫ B) :
    truncRec A B hB hhB f hf ≫ DiscreteU.tp = DiscreteU.disp (truncTy A) ≫ B :=
  tmOfSec_tp ..

/-! ## Section 3: Set Quotients (`SetQuot`) in `DiscreteU` -/

/-- Fiberwise propositional relation induced by `R : Γ.A.A ⟶ DiscreteU.Ty`. -/
def quotRel {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (R : DiscreteU.ext (DiscreteU.disp A ≫ A) ⟶ DiscreteU.Ty)
    (x : Γ) (a b : (toCoreAsSmallEquiv A).obj x) : Prop :=
  Nonempty ((toCoreAsSmallEquiv R).obj ⟨⟨x, Discrete.mk a⟩, Discrete.mk b⟩)

/-- Forward lift of `f : x ⟶ y` into `DiscreteU.ext (DiscreteU.disp A ≫ A)`. -/
def discreteExt2HomFwd {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    {x y : Γ} (f : x ⟶ y) (a b : (toCoreAsSmallEquiv A).obj x) :
    (⟨⟨x, Discrete.mk a⟩, Discrete.mk b⟩ : DiscreteU.ext (DiscreteU.disp A ≫ A)) ⟶
      (⟨⟨y, Discrete.mk ((toCoreAsSmallEquiv A).map f a)⟩,
        Discrete.mk ((toCoreAsSmallEquiv A).map f b)⟩ : DiscreteU.ext (DiscreteU.disp A ≫ A)) :=
  homMk (discreteExtHomFwd A f a) ⟨rfl⟩

/-- Fiberwise set quotient functor `Γ ⥤ Type 0`, sending `x ↦ Quot (quotRel A R x)`. -/
def quotFunctor {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (R : DiscreteU.ext (DiscreteU.disp A ≫ A) ⟶ DiscreteU.Ty) : Γ ⥤ Type 0 where
  obj x := Quot (quotRel A R x)
  map {x y} f := TypeCat.ofHom <|
    Quot.lift
      (fun a => Quot.mk (quotRel A R y) ((toCoreAsSmallEquiv A).map f a))
      (fun a b ⟨r⟩ => Quot.sound ⟨(toCoreAsSmallEquiv R).map (discreteExt2HomFwd A f a b) r⟩)
  map_id x := by
    ext q
    induction q using Quot.ind with
    | _ a =>
      change Quot.mk (quotRel A R x) ((toCoreAsSmallEquiv A).map (𝟙 x) a) = Quot.mk (quotRel A R x) a
      rw [CategoryTheory.Functor.map_id]; rfl
  map_comp {x y z} f g := by
    ext q
    induction q using Quot.ind with
    | _ a =>
      change Quot.mk (quotRel A R z) ((toCoreAsSmallEquiv A).map (f ≫ g) a) =
        Quot.mk (quotRel A R z) ((toCoreAsSmallEquiv A).map g ((toCoreAsSmallEquiv A).map f a))
      rw [CategoryTheory.Functor.map_comp]; rfl

/-- Set quotient type `SetQuot A R : Γ ⟶ DiscreteU.Ty`. -/
def quotTy {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (R : DiscreteU.ext (DiscreteU.disp A ≫ A) ⟶ DiscreteU.Ty) : Γ ⟶ DiscreteU.Ty :=
  toCoreAsSmallEquiv.symm (quotFunctor A R)

lemma toCoreAsSmallEquiv_quotTy {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (R : DiscreteU.ext (DiscreteU.disp A ≫ A) ⟶ DiscreteU.Ty) :
    toCoreAsSmallEquiv (quotTy A R) = quotFunctor A R :=
  Equiv.apply_symm_apply _ _

lemma quotTy_obj_eq {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (R : DiscreteU.ext (DiscreteU.disp A ≫ A) ⟶ DiscreteU.Ty) (x : Γ) :
    (toCoreAsSmallEquiv (quotTy A R)).obj x = Quot (quotRel A R x) := by
  exact CategoryTheory.Functor.congr_obj (toCoreAsSmallEquiv_quotTy A R) x

/-- Object action of `DiscreteU.substWk σ A σA eq`. -/
lemma DiscreteU_substWk_obj {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (A : Γ ⟶ DiscreteU.Ty)
    {σA : Δ ⟶ DiscreteU.Ty} (eq : σ ≫ A = σA) (p : DiscreteU.ext σA) :
    (DiscreteU.substWk σ A σA eq).obj p =
      ⟨σ.obj p.base, Discrete.mk
        ((eqToHom (show (toCoreAsSmallEquiv σA).obj p.base = (toCoreAsSmallEquiv A).obj (σ.obj p.base) by
          subst eq; rfl)) p.fiber.as)⟩ := by
  subst eq
  rw [DiscreteU_substWk_eq_pre]; rfl

lemma quotRel_substWk {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (A : Γ ⟶ DiscreteU.Ty)
    (R : DiscreteU.ext (DiscreteU.disp A ≫ A) ⟶ DiscreteU.Ty) (x : Δ) :
    quotRel A R (σ.obj x) =
      quotRel (σ ≫ A)
        (DiscreteU.substWk (DiscreteU.substWk σ A (σ ≫ A) rfl) (DiscreteU.disp A ≫ A)
          (DiscreteU.disp (σ ≫ A) ≫ σ ≫ A)
          (by rw [← Category.assoc, substWk_disp, Category.assoc]) ≫ R) x := by
  funext a b
  have h1 : (DiscreteU.substWk (DiscreteU.substWk σ A (σ ≫ A) rfl) (DiscreteU.disp A ≫ A)
      (DiscreteU.disp (σ ≫ A) ≫ σ ≫ A)
      (by rw [← Category.assoc, substWk_disp, Category.assoc])).obj ⟨⟨x, Discrete.mk a⟩, Discrete.mk b⟩ =
      ⟨⟨σ.obj x, Discrete.mk a⟩, Discrete.mk b⟩ := by
    have h0 := DiscreteU_substWk_obj (DiscreteU.substWk σ A (σ ≫ A) rfl) (DiscreteU.disp A ≫ A)
      (σA := DiscreteU.disp (σ ≫ A) ≫ σ ≫ A)
      (by rw [← Category.assoc, substWk_disp, Category.assoc]) ⟨⟨x, Discrete.mk a⟩, Discrete.mk b⟩
    refine h0.trans ?_
    have h2 : (DiscreteU.substWk σ A (σ ≫ A) rfl).obj ⟨x, Discrete.mk a⟩ = ⟨σ.obj x, Discrete.mk a⟩ := by
      rw [DiscreteU_substWk_eq_pre]; rfl
    have haux : ∀ (u : DiscreteU.ext A) (hu : u = ⟨σ.obj x, Discrete.mk a⟩)
        (b' : (toCoreAsSmallEquiv (DiscreteU.disp A ≫ A)).obj u) (hb' : b' ≍ b),
        (⟨u, Discrete.mk b'⟩ : DiscreteU.ext (DiscreteU.disp A ≫ A)) =
          ⟨⟨σ.obj x, Discrete.mk a⟩, Discrete.mk b⟩ := by
      rintro _ rfl _ rfl; rfl
    exact haux _ h2 _ (by
      have hcast : ∀ (α β : Type 0) (h : α = β) (v : α), (eqToHom h) v ≍ v := by
        rintro _ _ rfl _; exact HEq.rfl
      exact hcast _ _ _ b)
  change Nonempty ((toCoreAsSmallEquiv R).obj ⟨⟨σ.obj x, Discrete.mk a⟩, Discrete.mk b⟩) =
    Nonempty ((toCoreAsSmallEquiv R).obj _)
  rw [h1]

lemma comp_quotTy {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (A : Γ ⟶ DiscreteU.Ty)
    (R : DiscreteU.ext (DiscreteU.disp A ≫ A) ⟶ DiscreteU.Ty)
    (A' : Δ ⟶ DiscreteU.Ty) (hA : σ ≫ A = A')
    (R' : DiscreteU.ext (DiscreteU.disp A' ≫ A') ⟶ DiscreteU.Ty)
    (hR : DiscreteU.substWk (DiscreteU.substWk σ A A' hA) (DiscreteU.disp A ≫ A)
      (DiscreteU.disp A' ≫ A') (by rw [← Category.assoc, substWk_disp, Category.assoc, hA]) ≫ R = R') :
    σ ≫ quotTy A R = quotTy A' R' := by
  subst hA; subst hR
  apply toCoreAsSmallEquiv.injective
  erw [toCoreAsSmallEquiv_apply_comp_left, toCoreAsSmallEquiv_quotTy, toCoreAsSmallEquiv_quotTy]
  refine CategoryTheory.Functor.ext (fun x => ?_) (fun {x y} f => ?_)
  · change Quot (quotRel A R (σ.obj x)) = Quot _
    rw [quotRel_substWk σ A R x]; rfl
  · ext q
    have haux : ∀ (r₁ r₂ : (toCoreAsSmallEquiv A).obj (σ.obj x) → (toCoreAsSmallEquiv A).obj (σ.obj x) → Prop)
        (hr : r₁ = r₂)
        (r₁' r₂' : (toCoreAsSmallEquiv A).obj (σ.obj y) → (toCoreAsSmallEquiv A).obj (σ.obj y) → Prop)
        (hr' : r₁' = r₂')
        (h₁ : ∀ a b, r₁ a b → Quot.mk r₁' ((toCoreAsSmallEquiv A).map (σ.map f) a) =
          Quot.mk r₁' ((toCoreAsSmallEquiv A).map (σ.map f) b))
        (h₂ : ∀ a b, r₂ a b → Quot.mk r₂' ((toCoreAsSmallEquiv A).map (σ.map f) a) =
          Quot.mk r₂' ((toCoreAsSmallEquiv A).map (σ.map f) b))
        (q : Quot r₁),
        Quot.lift (fun a => Quot.mk r₁' ((toCoreAsSmallEquiv A).map (σ.map f) a)) h₁ q =
          (eqToHom (congrArg Quot hr'.symm))
            (Quot.lift (fun a => Quot.mk r₂' ((toCoreAsSmallEquiv A).map (σ.map f) a)) h₂
              ((eqToHom (congrArg Quot hr)) q)) := by
      rintro _ _ rfl _ _ rfl _ _ q
      induction q using Quot.ind with | _ a => rfl
    exact haux _ _ (quotRel_substWk σ A R x) _ _ (quotRel_substWk σ A R y) _ _ q

/-- Quotient projection `SetQuot.mk : A → SetQuot A R` in context `Γ.A`. -/
def quotMk {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (R : DiscreteU.ext (DiscreteU.disp A ≫ A) ⟶ DiscreteU.Ty) :
    DiscreteU.ext A ⟶ DiscreteU.Tm :=
  tmOfSec (DiscreteU.disp A ≫ quotTy A R)
    (fun p =>
      (eqToHom (quotTy_obj_eq A R p.base).symm :
        Quot (quotRel A R p.base) ⟶
          (toCoreAsSmallEquiv (DiscreteU.disp A ≫ quotTy A R)).obj p)
        (Quot.mk (quotRel A R p.base) p.fiber.as))
    (fun {p q} f => by
      have hf : (toCoreAsSmallEquiv A).map f.base p.fiber.as = q.fiber.as := f.fiber.eq
      have hcast : ∀ (F : Γ ⥤ Type 0) (hF : F = quotFunctor A R),
          F.map f.base ((eqToHom (CategoryTheory.Functor.congr_obj hF p.base).symm)
            (Quot.mk (quotRel A R p.base) p.fiber.as)) =
          (eqToHom (CategoryTheory.Functor.congr_obj hF q.base).symm)
            (Quot.mk (quotRel A R q.base) q.fiber.as) := by
        rintro _ rfl
        change Quot.mk (quotRel A R q.base) ((toCoreAsSmallEquiv A).map f.base p.fiber.as) =
          Quot.mk (quotRel A R q.base) q.fiber.as
        rw [hf]
      exact hcast (toCoreAsSmallEquiv (quotTy A R)) (toCoreAsSmallEquiv_quotTy A R))

@[simp]
lemma quotMk_tp {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (R : DiscreteU.ext (DiscreteU.disp A ≫ A) ⟶ DiscreteU.Ty) :
    quotMk A R ≫ DiscreteU.tp = DiscreteU.disp A ≫ quotTy A R :=
  tmOfSec_tp ..

lemma comp_quotMk {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (A : Γ ⟶ DiscreteU.Ty)
    (R : DiscreteU.ext (DiscreteU.disp A ≫ A) ⟶ DiscreteU.Ty)
    (A' : Δ ⟶ DiscreteU.Ty) (hA : σ ≫ A = A')
    (R' : DiscreteU.ext (DiscreteU.disp A' ≫ A') ⟶ DiscreteU.Ty)
    (hR : DiscreteU.substWk (DiscreteU.substWk σ A A' hA) (DiscreteU.disp A ≫ A)
      (DiscreteU.disp A' ≫ A') (by rw [← Category.assoc, substWk_disp, Category.assoc, hA]) ≫ R = R') :
    DiscreteU.substWk σ A A' hA ≫ quotMk A R = quotMk A' R' := by
  subst hA; subst hR
  let Rσ := DiscreteU.substWk (DiscreteU.substWk σ A (σ ≫ A) rfl) (DiscreteU.disp A ≫ A)
    (DiscreteU.disp (σ ≫ A) ≫ σ ≫ A) (by rw [← Category.assoc, substWk_disp, Category.assoc]) ≫ R
  have htyEq : DiscreteU.substWk σ A (σ ≫ A) rfl ≫ DiscreteU.disp A ≫ quotTy A R =
      DiscreteU.disp (σ ≫ A) ≫ quotTy (σ ≫ A) Rσ := by
    rw [← Category.assoc, substWk_disp, Category.assoc, comp_quotTy σ A R (σ ≫ A) rfl Rσ rfl]
  have hL_tp : (DiscreteU.substWk σ A (σ ≫ A) rfl ≫ quotMk A R) ≫ DiscreteU.tp =
      DiscreteU.disp (σ ≫ A) ≫ quotTy (σ ≫ A) Rσ := by
    rw [Category.assoc, quotMk_tp, htyEq]
  rw [← tmOfSec_secOfTm (DiscreteU.substWk σ A (σ ≫ A) rfl ≫ quotMk A R) hL_tp,
    ← tmOfSec_secOfTm (quotMk (σ ≫ A) Rσ) (quotMk_tp ..)]
  apply tmOfSec_eq_of_sec_eq
  intro p
  have hcomp := secOfTm_comp (DiscreteU.substWk σ A (σ ≫ A) rfl) (quotMk A R) (quotMk_tp A R) p
  have hheq := secOfTm_cast (t := DiscreteU.substWk σ A (σ ≫ A) rfl ≫ quotMk A R)
    (hA := htyEq.symm) (h₁ := hL_tp) (h₂ := by rw [Category.assoc, quotMk_tp]) p
  have hobj : (DiscreteU.substWk σ A (σ ≫ A) rfl).obj p = ⟨σ.obj p.base, p.fiber⟩ := by
    rw [DiscreteU_substWk_eq_pre]; rfl
  have hmk1 : secOfTm (quotMk A R) (quotMk_tp A R) ((DiscreteU.substWk σ A (σ ≫ A) rfl).obj p) ≍
      (eqToHom (quotTy_obj_eq A R (σ.obj p.base)).symm)
        (Quot.mk (quotRel A R (σ.obj p.base)) p.fiber.as) := by
    have haux : ∀ (u v : DiscreteU.ext A), u = v →
        secOfTm (quotMk A R) (quotMk_tp A R) u ≍ secOfTm (quotMk A R) (quotMk_tp A R) v := by
      rintro _ _ rfl; exact HEq.rfl
    have h2 : secOfTm (quotMk A R) (quotMk_tp A R) ⟨σ.obj p.base, p.fiber⟩ =
        (eqToHom (quotTy_obj_eq A R (σ.obj p.base)).symm)
          (Quot.mk (quotRel A R (σ.obj p.base)) p.fiber.as) :=
      secOfTm_tmOfSec (DiscreteU.disp A ≫ quotTy A R) _ _ ⟨σ.obj p.base, p.fiber⟩
    exact (haux _ _ hobj).trans (heq_of_eq h2)
  have hmk2 : secOfTm (quotMk (σ ≫ A) Rσ) (quotMk_tp ..) p =
      (eqToHom (quotTy_obj_eq (σ ≫ A) Rσ p.base).symm)
        (Quot.mk (quotRel (σ ≫ A) Rσ p.base) p.fiber.as) :=
    secOfTm_tmOfSec (DiscreteU.disp (σ ≫ A) ≫ quotTy (σ ≫ A) Rσ) _ _ p
  refine eq_of_heq (hheq.trans ((heq_of_eq hcomp).trans (hmk1.trans ?_)))
  rw [hmk2]
  have hcast : ∀ (F₁ F₂ : Type 0)
      (r₁ r₂ : (toCoreAsSmallEquiv A).obj (σ.obj p.base) → (toCoreAsSmallEquiv A).obj (σ.obj p.base) → Prop)
      (hr : r₁ = r₂) (h1 : F₁ = Quot r₁) (h2 : F₂ = Quot r₂),
      (eqToHom h1.symm) (Quot.mk r₁ p.fiber.as) ≍ (eqToHom h2.symm) (Quot.mk r₂ p.fiber.as) := by
    rintro _ _ _ _ rfl rfl rfl; exact HEq.rfl
  exact hcast _ _ _ _ (quotRel_substWk σ A R p.base)
    (quotTy_obj_eq A R (σ.obj p.base)) (quotTy_obj_eq (σ ≫ A) Rσ p.base)

/-- Typing helper for `f` pulled back to the second `A` coordinate in `Γ.A.A.R`. -/
lemma quot_mkB_tp {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (R : DiscreteU.ext (DiscreteU.disp A ≫ A) ⟶ DiscreteU.Ty)
    (B : Γ ⟶ DiscreteU.Ty) (f : DiscreteU.ext A ⟶ DiscreteU.Tm)
    (hf : f ≫ DiscreteU.tp = DiscreteU.disp A ≫ B) :
    (DiscreteU.disp R ≫ DiscreteU.substWk (DiscreteU.disp A) A (DiscreteU.disp A ≫ A) rfl ≫ f) ≫
      DiscreteU.tp =
    DiscreteU.disp R ≫ DiscreteU.disp (DiscreteU.disp A ≫ A) ≫ DiscreteU.disp A ≫ B := by
  rw [Category.assoc, Category.assoc, hf, ← Category.assoc (DiscreteU.substWk ..),
    substWk_disp, Category.assoc]

/-- Typing helper for `f` pulled back to the first `A` coordinate in `Γ.A.A.R`. -/
lemma quot_mkA_tp {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (R : DiscreteU.ext (DiscreteU.disp A ≫ A) ⟶ DiscreteU.Ty)
    (B : Γ ⟶ DiscreteU.Ty) (f : DiscreteU.ext A ⟶ DiscreteU.Tm)
    (hf : f ≫ DiscreteU.tp = DiscreteU.disp A ≫ B) :
    (DiscreteU.disp R ≫ DiscreteU.disp (DiscreteU.disp A ≫ A) ≫ f) ≫ DiscreteU.tp =
    DiscreteU.disp R ≫ DiscreteU.disp (DiscreteU.disp A ≫ A) ≫ DiscreteU.disp A ≫ B := by
  rw [Category.assoc, Category.assoc, hf]

/-- Path constructor `SetQuot.sound : R a b → Id (mk a) (mk b)` in context `Γ.A.A.R`. -/
def quotSound {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (R : DiscreteU.ext (DiscreteU.disp A ≫ A) ⟶ DiscreteU.Ty) :
    DiscreteU.ext R ⟶ DiscreteU.Tm :=
  let dR := DiscreteU.disp R
  let dA2 := DiscreteU.disp (DiscreteU.disp A ≫ A)
  let mkA : DiscreteU.ext R ⟶ DiscreteU.Tm := dR ≫ dA2 ≫ quotMk A R
  let mkB : DiscreteU.ext R ⟶ DiscreteU.Tm :=
    dR ≫ DiscreteU.substWk (DiscreteU.disp A) A (DiscreteU.disp A ≫ A) rfl ≫ quotMk A R
  have hmkA := quot_mkA_tp A R (quotTy A R) (quotMk A R) (quotMk_tp A R)
  have hmkB := quot_mkB_tp A R (quotTy A R) (quotMk A R) (quotMk_tp A R)
  discreteIdInh hmkA hmkB (fun p => by
    have hA : secOfTm mkA hmkA p =
        (eqToHom (quotTy_obj_eq A R p.base.base.base).symm :
          Quot (quotRel A R p.base.base.base) ⟶ _)
          (Quot.mk (quotRel A R p.base.base.base) p.base.base.fiber.as) := by
      simp only [mkA]
      have h1 := secOfTm_comp dR (dA2 ≫ quotMk A R) (by rw [Category.assoc, quotMk_tp]) p
      have h2 := secOfTm_comp dA2 (quotMk A R) (quotMk_tp A R) p.base
      exact (h1.trans h2).trans (secOfTm_tmOfSec (DiscreteU.disp A ≫ quotTy A R) _ _ p.base.base)
    have hB : secOfTm mkB hmkB p =
        (eqToHom (quotTy_obj_eq A R p.base.base.base).symm :
          Quot (quotRel A R p.base.base.base) ⟶ _)
          (Quot.mk (quotRel A R p.base.base.base) p.base.fiber.as) := by
      let σ := dR ≫ DiscreteU.substWk (DiscreteU.disp A) A (DiscreteU.disp A ≫ A) rfl
      have h1 := secOfTm_comp σ (quotMk A R) (quotMk_tp A R) p
      have htyEq : dR ≫ dA2 ≫ DiscreteU.disp A ≫ quotTy A R = σ ≫ DiscreteU.disp A ≫ quotTy A R := by
        dsimp only [σ]
        rw [Category.assoc, ← Category.assoc (DiscreteU.substWk ..), substWk_disp, Category.assoc]
      have hheq := secOfTm_cast (t := mkB) (hA := htyEq)
        (h₁ := hmkB) (h₂ := by change (σ ≫ quotMk A R) ≫ DiscreteU.tp = _; rw [Category.assoc, quotMk_tp]) p
      have hobj : σ.obj p = ⟨p.base.base.base, p.base.fiber⟩ := by
        change (DiscreteU.substWk (DiscreteU.disp A) A (DiscreteU.disp A ≫ A) rfl).obj p.base = _
        rw [DiscreteU_substWk_eq_pre]; rfl
      have h2 : secOfTm mkB hmkB p =
          secOfTm (quotMk A R) (quotMk_tp A R) ⟨p.base.base.base, p.base.fiber⟩ := by
        have haux : ∀ (u v : DiscreteU.ext A), u = v →
            secOfTm (quotMk A R) (quotMk_tp A R) u ≍ secOfTm (quotMk A R) (quotMk_tp A R) v := by
          rintro _ _ rfl; exact HEq.rfl
        exact eq_of_heq (hheq.trans ((heq_of_eq h1).trans (haux _ _ hobj)))
      rw [h2]
      exact secOfTm_tmOfSec (DiscreteU.disp A ≫ quotTy A R) _ _ ⟨p.base.base.base, p.base.fiber⟩
    rw [hA, hB]
    exact congrArg _ (Quot.sound ⟨p.fiber.as⟩))

@[simp]
lemma quotSound_tp {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (R : DiscreteU.ext (DiscreteU.disp A ≫ A) ⟶ DiscreteU.Ty) :
    quotSound A R ≫ DiscreteU.tp =
      discreteId
        (DiscreteU.disp R ≫ DiscreteU.disp (DiscreteU.disp A ≫ A) ≫ quotMk A R)
        (DiscreteU.disp R ≫ DiscreteU.substWk (DiscreteU.disp A) A (DiscreteU.disp A ≫ A) rfl ≫ quotMk A R)
        (quot_mkA_tp A R (quotTy A R) (quotMk A R) (quotMk_tp A R))
        (quot_mkB_tp A R (quotTy A R) (quotMk A R) (quotMk_tp A R)) :=
  discreteIdInh_tp ..

private lemma discrete_hom_subsingleton' {α : Type 0} {x y : Discrete α} :
    Subsingleton (x ⟶ y) :=
  inferInstance

/-- Truncation witness `SetQuot.isSet : isSet₀ Q` — holds for any `DiscreteU` type `Q`. -/
def discreteIsSet {Γ : Ctx.{4}} (Q : Γ ⟶ DiscreteU.Ty) :
    let Q1 := DiscreteU.disp Q ≫ Q
    let d1 := DiscreteU.disp Q1
    let idQ := discreteId (d1 ≫ DiscreteU.var Q) (DiscreteU.var Q1)
      (by rw [Category.assoc, DiscreteU.var_tp]) (DiscreteU.var_tp Q1)
    let idQ1 := DiscreteU.disp idQ ≫ idQ
    DiscreteU.ext idQ1 ⟶ DiscreteU.Tm :=
  let Q1 := DiscreteU.disp Q ≫ Q
  let d1 := DiscreteU.disp Q1
  let idQ := discreteId (d1 ≫ DiscreteU.var Q) (DiscreteU.var Q1)
    (by rw [Category.assoc, DiscreteU.var_tp]) (DiscreteU.var_tp Q1)
  let idQ1 := DiscreteU.disp idQ ≫ idQ
  have h0 : (DiscreteU.disp idQ1 ≫ DiscreteU.var idQ) ≫ DiscreteU.tp = DiscreteU.disp idQ1 ≫ idQ1 := by
    rw [Category.assoc, DiscreteU.var_tp]
  have h1 : DiscreteU.var idQ1 ≫ DiscreteU.tp = DiscreteU.disp idQ1 ≫ idQ1 :=
    DiscreteU.var_tp idQ1
  discreteIdInh h0 h1 (fun p => by
    have heq : (toCoreAsSmallEquiv (DiscreteU.disp idQ1 ≫ idQ1)).obj p =
        (PGrpd.objFiber' (tm_forget_eq (by rw [Category.assoc, DiscreteU.var_tp])) p.base.base ⟶
          PGrpd.objFiber' (tm_forget_eq (DiscreteU.var_tp Q1)) p.base.base) := by
      change (toCoreAsSmallEquiv (discreteId _ _ _ _)).obj p.base.base = _
      unfold discreteId
      rw [Equiv.apply_symm_apply]; rfl
    have hsub : Subsingleton ((toCoreAsSmallEquiv (DiscreteU.disp idQ1 ≫ idQ1)).obj p) := by
      rw [heq]; exact discrete_hom_subsingleton'
    exact @Subsingleton.elim _ hsub _ _)

/-- Recursion `SetQuot.rec₀ : SetQuot A R → B` in context `Γ.(SetQuot A R)`. -/
def quotRec {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (R : DiscreteU.ext (DiscreteU.disp A ≫ A) ⟶ DiscreteU.Ty)
    (B : Γ ⟶ DiscreteU.Ty)
    (f : DiscreteU.ext A ⟶ DiscreteU.Tm)
    (hf : f ≫ DiscreteU.tp = DiscreteU.disp A ≫ B)
    (h : DiscreteU.ext R ⟶ DiscreteU.Tm)
    (hh : h ≫ DiscreteU.tp =
      discreteId
        (DiscreteU.disp R ≫ DiscreteU.disp (DiscreteU.disp A ≫ A) ≫ f)
        (DiscreteU.disp R ≫ DiscreteU.substWk (DiscreteU.disp A) A (DiscreteU.disp A ≫ A) rfl ≫ f)
        (quot_mkA_tp A R B f hf)
        (quot_mkB_tp A R B f hf)) :
    DiscreteU.ext (quotTy A R) ⟶ DiscreteU.Tm :=
  let liftAt : ∀ (x : Γ), Quot (quotRel A R x) → (toCoreAsSmallEquiv B).obj x := fun x =>
    Quot.lift
      (fun a => secOfTm f hf ⟨x, Discrete.mk a⟩)
      (fun a b ⟨r⟩ => by
        let pt : DiscreteU.ext R := ⟨⟨⟨x, Discrete.mk a⟩, Discrete.mk b⟩, Discrete.mk r⟩
        have heq := secOfTm_eq_of_discreteId
          (quot_mkA_tp A R B f hf) (quot_mkB_tp A R B f hf) hh pt
        have h1 : secOfTm (DiscreteU.disp R ≫ DiscreteU.disp (DiscreteU.disp A ≫ A) ≫ f)
            (quot_mkA_tp A R B f hf) pt = secOfTm f hf ⟨x, Discrete.mk a⟩ := by
          have ha1 := secOfTm_comp (DiscreteU.disp R) (DiscreteU.disp (DiscreteU.disp A ≫ A) ≫ f)
            (by rw [Category.assoc, hf]) pt
          have ha2 := secOfTm_comp (DiscreteU.disp (DiscreteU.disp A ≫ A)) f hf pt.base
          exact ha1.trans ha2
        have h2 : secOfTm (DiscreteU.disp R ≫ DiscreteU.substWk (DiscreteU.disp A) A (DiscreteU.disp A ≫ A) rfl ≫ f)
            (quot_mkB_tp A R B f hf) pt = secOfTm f hf ⟨x, Discrete.mk b⟩ := by
          let σ := DiscreteU.disp R ≫ DiscreteU.substWk (DiscreteU.disp A) A (DiscreteU.disp A ≫ A) rfl
          have hcomp := secOfTm_comp σ f hf pt
          have htyEq : DiscreteU.disp R ≫ DiscreteU.disp (DiscreteU.disp A ≫ A) ≫ DiscreteU.disp A ≫ B =
              σ ≫ DiscreteU.disp A ≫ B := by
            dsimp only [σ]
            rw [Category.assoc, ← Category.assoc (DiscreteU.substWk ..), substWk_disp, Category.assoc]
          have hheq := secOfTm_cast (t := σ ≫ f) (hA := htyEq)
            (h₁ := by change (DiscreteU.disp R ≫ DiscreteU.substWk (DiscreteU.disp A) A (DiscreteU.disp A ≫ A) rfl ≫ f) ≫ DiscreteU.tp = _; exact quot_mkB_tp A R B f hf)
            (h₂ := by rw [Category.assoc, hf]) pt
          have hobj : σ.obj pt = ⟨x, Discrete.mk b⟩ := by
            change (DiscreteU.substWk (DiscreteU.disp A) A (DiscreteU.disp A ≫ A) rfl).obj pt.base = _
            rw [DiscreteU_substWk_eq_pre]; rfl
          have haux : ∀ (u v : DiscreteU.ext A), u = v →
              secOfTm f hf u ≍ secOfTm f hf v := by
            rintro _ _ rfl; exact HEq.rfl
          exact eq_of_heq (hheq.trans ((heq_of_eq hcomp).trans (haux _ _ hobj)))
        exact h1.symm.trans (heq.trans h2))
  tmOfSec (DiscreteU.disp (quotTy A R) ≫ B)
    (fun p =>
      let q : Quot (quotRel A R p.base) :=
        (eqToHom (quotTy_obj_eq A R p.base)) p.fiber.as
      liftAt p.base q)
    (fun {p q} g => by
      have hcast : ∀ (F : Γ ⥤ Type 0) (hF : F = quotFunctor A R)
          (pf : F.obj p.base) (qf : F.obj q.base) (hg : F.map g.base pf = qf),
          (toCoreAsSmallEquiv B).map g.base
              (liftAt p.base ((eqToHom (CategoryTheory.Functor.congr_obj hF p.base)) pf)) =
            liftAt q.base ((eqToHom (CategoryTheory.Functor.congr_obj hF q.base)) qf) := by
        rintro _ rfl pf qf hg
        subst hg
        induction pf using Quot.ind with
        | _ a =>
          exact secOfTm_natural f hf (discreteExtHomFwd A g.base a)
      exact hcast (toCoreAsSmallEquiv (quotTy A R)) (toCoreAsSmallEquiv_quotTy A R)
        p.fiber.as q.fiber.as g.fiber.eq)

@[simp]
lemma quotRec_tp {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (R : DiscreteU.ext (DiscreteU.disp A ≫ A) ⟶ DiscreteU.Ty)
    (B : Γ ⟶ DiscreteU.Ty)
    (f : DiscreteU.ext A ⟶ DiscreteU.Tm)
    (hf : f ≫ DiscreteU.tp = DiscreteU.disp A ≫ B)
    (h : DiscreteU.ext R ⟶ DiscreteU.Tm)
    (hh : h ≫ DiscreteU.tp =
      discreteId
        (DiscreteU.disp R ≫ DiscreteU.disp (DiscreteU.disp A ≫ A) ≫ f)
        (DiscreteU.disp R ≫ DiscreteU.substWk (DiscreteU.disp A) A (DiscreteU.disp A ≫ A) rfl ≫ f)
        (quot_mkA_tp A R B f hf)
        (quot_mkB_tp A R B f hf)) :
    quotRec A R B f hf h hh ≫ DiscreteU.tp = DiscreteU.disp (quotTy A R) ≫ B := by
  unfold quotRec
  exact tmOfSec_tp ..

/-- Strict computation rule `SetQuot.rec₀_mk : Id (rec₀ hB f h (mk a)) (f a)` in context `Γ.A`. -/
def quotRecMk {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (R : DiscreteU.ext (DiscreteU.disp A ≫ A) ⟶ DiscreteU.Ty)
    (B : Γ ⟶ DiscreteU.Ty)
    (f : DiscreteU.ext A ⟶ DiscreteU.Tm)
    (hf : f ≫ DiscreteU.tp = DiscreteU.disp A ≫ B)
    (h : DiscreteU.ext R ⟶ DiscreteU.Tm)
    (hh : h ≫ DiscreteU.tp =
      discreteId
        (DiscreteU.disp R ≫ DiscreteU.disp (DiscreteU.disp A ≫ A) ≫ f)
        (DiscreteU.disp R ≫ DiscreteU.substWk (DiscreteU.disp A) A (DiscreteU.disp A ≫ A) rfl ≫ f)
        (quot_mkA_tp A R B f hf)
        (quot_mkB_tp A R B f hf)) :
    DiscreteU.ext A ⟶ DiscreteU.Tm :=
  let sMk := DiscreteU.substCons (DiscreteU.disp A) (quotTy A R) (quotMk A R) (quotMk_tp A R)
  have hL : (sMk ≫ quotRec A R B f hf h hh) ≫ DiscreteU.tp = DiscreteU.disp A ≫ B := by
    rw [Category.assoc, quotRec_tp, ← Category.assoc, substCons_disp]
  discreteIdInh hL hf (fun p => by
    have hcomp := secOfTm_comp sMk (quotRec A R B f hf h hh) (quotRec_tp A R B f hf h hh) p
    have htyEq : DiscreteU.disp A ≫ B = sMk ≫ DiscreteU.disp (quotTy A R) ≫ B :=
      Eq.symm (by rw [← Category.assoc, substCons_disp])
    have hheq := secOfTm_cast (t := sMk ≫ quotRec A R B f hf h hh) (hA := htyEq)
      (h₁ := hL) (h₂ := by rw [Category.assoc, quotRec_tp]) p
    have hobj : sMk.obj p = ⟨p.base, Discrete.mk (secOfTm (quotMk A R) (quotMk_tp A R) p)⟩ :=
      DiscreteU_substCons_obj (DiscreteU.disp A) (quotTy A R) (quotMk A R) (quotMk_tp A R) p
    have hmk : secOfTm (quotMk A R) (quotMk_tp A R) p =
        (eqToHom (quotTy_obj_eq A R p.base).symm) (Quot.mk (quotRel A R p.base) p.fiber.as) :=
      secOfTm_tmOfSec (DiscreteU.disp A ≫ quotTy A R) _ _ p
    have hval : secOfTm (quotRec A R B f hf h hh) (quotRec_tp A R B f hf h hh) (sMk.obj p) ≍
        secOfTm f hf p := by
      rw [hobj]
      apply heq_of_eq
      unfold quotRec
      dsimp only
      refine (secOfTm_tmOfSec (DiscreteU.disp (quotTy A R) ≫ B) _ _ _).trans ?_
      rw [hmk]
      have hcast : ∀ (F : Γ ⥤ Type 0) (hF : F = quotFunctor A R),
          (eqToHom (CategoryTheory.Functor.congr_obj hF p.base))
            ((eqToHom (CategoryTheory.Functor.congr_obj hF p.base).symm)
              (Quot.mk (quotRel A R p.base) p.fiber.as)) =
            Quot.mk (quotRel A R p.base) p.fiber.as := by
        rintro _ rfl; rfl
      exact Eq.trans
        (congrArg _ (hcast (toCoreAsSmallEquiv (quotTy A R)) (toCoreAsSmallEquiv_quotTy A R)))
        rfl
    exact eq_of_heq (hheq.trans ((heq_of_eq hcomp).trans hval)))

/-- Dependent induction `SetQuot.indProp : ∀ q, P q` into a family of h-props `P` in context `Γ.(SetQuot A R)`. -/
def quotIndProp {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (R : DiscreteU.ext (DiscreteU.disp A ≫ A) ⟶ DiscreteU.Ty)
    (P : DiscreteU.ext (quotTy A R) ⟶ DiscreteU.Ty)
    (hP : DiscreteU.ext (DiscreteU.disp P ≫ P) ⟶ DiscreteU.Tm)
    (hhP : hP ≫ DiscreteU.tp =
      discreteId
        (DiscreteU.disp (DiscreteU.disp P ≫ P) ≫ DiscreteU.var P)
        (DiscreteU.var (DiscreteU.disp P ≫ P))
        (by rw [Category.assoc, DiscreteU.var_tp])
        (DiscreteU.var_tp (DiscreteU.disp P ≫ P)))
    (f : DiscreteU.ext A ⟶ DiscreteU.Tm)
    (hf : f ≫ DiscreteU.tp =
      DiscreteU.substCons (DiscreteU.disp A) (quotTy A R) (quotMk A R) (quotMk_tp A R) ≫ P) :
    DiscreteU.ext (quotTy A R) ⟶ DiscreteU.Tm :=
  let sMk := DiscreteU.substCons (DiscreteU.disp A) (quotTy A R) (quotMk A R) (quotMk_tp A R)
  tmOfSec P
    (fun p =>
      have hne : Nonempty ((toCoreAsSmallEquiv P).obj p) := by
        let q : Quot (quotRel A R p.base) :=
          (eqToHom (quotTy_obj_eq A R p.base)) p.fiber.as
        obtain ⟨a, ha⟩ := Quot.exists_rep q
        have hobj : sMk.obj ⟨p.base, Discrete.mk a⟩ = p := by
          have h0 : sMk.obj ⟨p.base, Discrete.mk a⟩ =
              ⟨p.base, Discrete.mk (secOfTm (quotMk A R) (quotMk_tp A R) ⟨p.base, Discrete.mk a⟩)⟩ :=
            DiscreteU_substCons_obj (DiscreteU.disp A) (quotTy A R) (quotMk A R) (quotMk_tp A R)
              ⟨p.base, Discrete.mk a⟩
          rw [h0]
          have hmk : secOfTm (quotMk A R) (quotMk_tp A R) ⟨p.base, Discrete.mk a⟩ =
              (eqToHom (quotTy_obj_eq A R p.base).symm) (Quot.mk (quotRel A R p.base) a) :=
            secOfTm_tmOfSec (DiscreteU.disp A ≫ quotTy A R) _ _ ⟨p.base, Discrete.mk a⟩
          have hfib : secOfTm (quotMk A R) (quotMk_tp A R) ⟨p.base, Discrete.mk a⟩ = p.fiber.as := by
            rw [hmk, ha]
            have hcast : ∀ (F : Γ ⥤ Type 0) (hF : F = quotFunctor A R) (pf : F.obj p.base),
                (eqToHom (CategoryTheory.Functor.congr_obj hF p.base).symm)
                  ((eqToHom (CategoryTheory.Functor.congr_obj hF p.base)) pf) = pf := by
              rintro _ rfl _; rfl
            exact hcast (toCoreAsSmallEquiv (quotTy A R)) (toCoreAsSmallEquiv_quotTy A R) p.fiber.as
          cases p with | mk b fib =>
          cases fib with | mk as =>
          exact congrArg (Functor.Grothendieck.mk b) (Discrete.ext hfib)
        exact ⟨(eqToHom (congrArg (toCoreAsSmallEquiv P).obj hobj))
          (secOfTm f hf ⟨p.base, Discrete.mk a⟩)⟩
      Classical.choice hne)
    (fun {p q} _ => by
      have hsub : Subsingleton ((toCoreAsSmallEquiv P).obj q) :=
        subsingleton_of_isProp P hP hhP q
      exact @Subsingleton.elim _ hsub _ _)

@[simp]
lemma quotIndProp_tp {Γ : Ctx.{4}} (A : Γ ⟶ DiscreteU.Ty)
    (R : DiscreteU.ext (DiscreteU.disp A ≫ A) ⟶ DiscreteU.Ty)
    (P : DiscreteU.ext (quotTy A R) ⟶ DiscreteU.Ty)
    (hP : DiscreteU.ext (DiscreteU.disp P ≫ P) ⟶ DiscreteU.Tm)
    (hhP : hP ≫ DiscreteU.tp =
      discreteId
        (DiscreteU.disp (DiscreteU.disp P ≫ P) ≫ DiscreteU.var P)
        (DiscreteU.var (DiscreteU.disp P ≫ P))
        (by rw [Category.assoc, DiscreteU.var_tp])
        (DiscreteU.var_tp (DiscreteU.disp P ≫ P)))
    (f : DiscreteU.ext A ⟶ DiscreteU.Tm)
    (hf : f ≫ DiscreteU.tp =
      DiscreteU.substCons (DiscreteU.disp A) (quotTy A R) (quotMk A R) (quotMk_tp A R) ≫ P) :
    quotIndProp A R P hP hhP f hf ≫ DiscreteU.tp = P := by
  unfold quotIndProp
  exact tmOfSec_tp ..

end GroupoidModel.SetModel.TruncQuot
