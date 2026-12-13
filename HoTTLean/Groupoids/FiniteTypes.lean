module

public import HoTTLean.Groupoids.UHom

/-!
# Finite Types (`Empty`, `Unit`, `Bool`) in `GroupoidModel.uHomSeq`

Constructs `FiniteSeq GroupoidModel.uHomSeq` by interpreting `Empty`, `Unit`, and `Bool`
as the constant discrete groupoids `Discrete PEmpty`, `Discrete PUnit`, and `Discrete Bool`
in `U.{0, 4}`, with large eliminators into `U.{v, max u v + 1}` for every universe level `v`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory ChosenTerminal
open Model UnstructuredUniverse Functor.Groupoidal GroupoidModel

namespace GroupoidModel.FiniteTypes

universe v u

/-! ## Constant discrete types and constructors in `U.{0, u + 1}` -/

def emptyTy {Γ : Ctx.{u + 1}} : Γ ⟶ U.{0, u + 1}.Ty :=
  toCoreAsSmallEquiv.symm ((Functor.const _).obj (Grpd.of (Discrete PEmpty.{1})))

def unitTy {Γ : Ctx.{u + 1}} : Γ ⟶ U.{0, u + 1}.Ty :=
  toCoreAsSmallEquiv.symm ((Functor.const _).obj (Grpd.of (Discrete PUnit.{1})))

def boolTy {Γ : Ctx.{u + 1}} : Γ ⟶ U.{0, u + 1}.Ty :=
  toCoreAsSmallEquiv.symm ((Functor.const _).obj (Grpd.of (Discrete Bool)))

def starTm {Γ : Ctx.{u + 1}} : Γ ⟶ U.{0, u + 1}.Tm :=
  toCoreAsSmallEquiv.symm ((Functor.const _).obj
    ⟨Grpd.of (Discrete PUnit.{1}), Discrete.mk PUnit.unit⟩)

def btrueTm {Γ : Ctx.{u + 1}} : Γ ⟶ U.{0, u + 1}.Tm :=
  toCoreAsSmallEquiv.symm ((Functor.const _).obj
    ⟨Grpd.of (Discrete Bool), Discrete.mk true⟩)

def bfalseTm {Γ : Ctx.{u + 1}} : Γ ⟶ U.{0, u + 1}.Tm :=
  toCoreAsSmallEquiv.symm ((Functor.const _).obj
    ⟨Grpd.of (Discrete Bool), Discrete.mk false⟩)

lemma comp_emptyTy {Δ Γ : Ctx.{u + 1}} (σ : Δ ⟶ Γ) :
    σ ≫ emptyTy (Γ := Γ) = emptyTy (Γ := Δ) :=
  toCoreAsSmallEquiv.injective <|
    (toCoreAsSmallEquiv_apply_comp_left σ (emptyTy (Γ := Γ))).trans <|
      (congrArg (σ ⋙ ·) (Equiv.apply_symm_apply toCoreAsSmallEquiv _)).trans
        (Equiv.apply_symm_apply toCoreAsSmallEquiv _).symm

lemma comp_unitTy {Δ Γ : Ctx.{u + 1}} (σ : Δ ⟶ Γ) :
    σ ≫ unitTy (Γ := Γ) = unitTy (Γ := Δ) :=
  toCoreAsSmallEquiv.injective <|
    (toCoreAsSmallEquiv_apply_comp_left σ (unitTy (Γ := Γ))).trans <|
      (congrArg (σ ⋙ ·) (Equiv.apply_symm_apply toCoreAsSmallEquiv _)).trans
        (Equiv.apply_symm_apply toCoreAsSmallEquiv _).symm

lemma comp_boolTy {Δ Γ : Ctx.{u + 1}} (σ : Δ ⟶ Γ) :
    σ ≫ boolTy (Γ := Γ) = boolTy (Γ := Δ) :=
  toCoreAsSmallEquiv.injective <|
    (toCoreAsSmallEquiv_apply_comp_left σ (boolTy (Γ := Γ))).trans <|
      (congrArg (σ ⋙ ·) (Equiv.apply_symm_apply toCoreAsSmallEquiv _)).trans
        (Equiv.apply_symm_apply toCoreAsSmallEquiv _).symm

lemma starTm_tp {Γ : Ctx.{u + 1}} : starTm (Γ := Γ) ≫ U.{0, u + 1}.tp = unitTy (Γ := Γ) := by
  apply toCoreAsSmallEquiv.injective
  change toCoreAsSmallEquiv starTm ⋙ PGrpd.forgetToGrpd.{0, 0} = toCoreAsSmallEquiv unitTy
  rw [starTm, unitTy, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

lemma comp_starTm {Δ Γ : Ctx.{u + 1}} (σ : Δ ⟶ Γ) :
    σ ≫ starTm (Γ := Γ) = starTm (Γ := Δ) :=
  toCoreAsSmallEquiv.injective <|
    (toCoreAsSmallEquiv_apply_comp_left σ (starTm (Γ := Γ))).trans <|
      (congrArg (σ ⋙ ·) (Equiv.apply_symm_apply toCoreAsSmallEquiv _)).trans
        (Equiv.apply_symm_apply toCoreAsSmallEquiv _).symm

lemma btrueTm_tp {Γ : Ctx.{u + 1}} : btrueTm (Γ := Γ) ≫ U.{0, u + 1}.tp = boolTy (Γ := Γ) := by
  apply toCoreAsSmallEquiv.injective
  change toCoreAsSmallEquiv btrueTm ⋙ PGrpd.forgetToGrpd.{0, 0} = toCoreAsSmallEquiv boolTy
  rw [btrueTm, boolTy, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

lemma comp_btrueTm {Δ Γ : Ctx.{u + 1}} (σ : Δ ⟶ Γ) :
    σ ≫ btrueTm (Γ := Γ) = btrueTm (Γ := Δ) :=
  toCoreAsSmallEquiv.injective <|
    (toCoreAsSmallEquiv_apply_comp_left σ (btrueTm (Γ := Γ))).trans <|
      (congrArg (σ ⋙ ·) (Equiv.apply_symm_apply toCoreAsSmallEquiv _)).trans
        (Equiv.apply_symm_apply toCoreAsSmallEquiv _).symm

lemma bfalseTm_tp {Γ : Ctx.{u + 1}} : bfalseTm (Γ := Γ) ≫ U.{0, u + 1}.tp = boolTy (Γ := Γ) := by
  apply toCoreAsSmallEquiv.injective
  change toCoreAsSmallEquiv bfalseTm ⋙ PGrpd.forgetToGrpd.{0, 0} = toCoreAsSmallEquiv boolTy
  rw [bfalseTm, boolTy, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

lemma comp_bfalseTm {Δ Γ : Ctx.{u + 1}} (σ : Δ ⟶ Γ) :
    σ ≫ bfalseTm (Γ := Γ) = bfalseTm (Γ := Δ) :=
  toCoreAsSmallEquiv.injective <|
    (toCoreAsSmallEquiv_apply_comp_left σ (bfalseTm (Γ := Γ))).trans <|
      (congrArg (σ ⋙ ·) (Equiv.apply_symm_apply toCoreAsSmallEquiv _)).trans
        (Equiv.apply_symm_apply toCoreAsSmallEquiv _).symm

/-! ## `Empty` eliminator -/

lemma isEmpty_of_emptyTm {Γ : Ctx.{u + 1}} (e : Γ ⟶ U.{0, u + 1}.Tm)
    (he : e ≫ U.{0, u + 1}.tp = emptyTy) (x : Γ) : False := by
  have h1 : toCoreAsSmallEquiv e ⋙ PGrpd.forgetToGrpd.{0, 0} =
      (Functor.const _).obj (Grpd.of (Discrete PEmpty.{1})) := by
    have h := congrArg toCoreAsSmallEquiv he
    change toCoreAsSmallEquiv e ⋙ PGrpd.forgetToGrpd.{0, 0} = toCoreAsSmallEquiv emptyTy at h
    rw [emptyTy, Equiv.apply_symm_apply] at h
    exact h
  have hobj : ((toCoreAsSmallEquiv e).obj x).base = Grpd.of (Discrete PEmpty.{1}) :=
    Functor.congr_obj h1 x
  have pt : Discrete PEmpty.{1} :=
    cast (congrArg (fun C : Grpd.{0, 0} => (C : Type 0)) hobj) ((toCoreAsSmallEquiv e).obj x).fiber
  exact pt.as.elim

def emptyRecU {Γ : Ctx.{max u v + 1}} (e : Γ ⟶ U.{0, max u v + 1}.Tm)
    (he : e ≫ U.{0, max u v + 1}.tp = emptyTy) : Γ ⟶ U.{v, max u v + 1}.Tm :=
  toCoreAsSmallEquiv.symm
    { obj := fun x => (isEmpty_of_emptyTm e he x).elim
      map := fun {x} _ => (isEmpty_of_emptyTm e he x).elim
      map_id := fun x => (isEmpty_of_emptyTm e he x).elim
      map_comp := fun {x} _ _ => (isEmpty_of_emptyTm e he x).elim }

lemma eq_of_emptyTm {Γ Δ : Ctx.{u + 1}} (e : Γ ⟶ U.{0, u + 1}.Tm)
    (he : e ≫ U.{0, u + 1}.tp = emptyTy) (f g : Γ ⟶ Δ) : f = g :=
  CategoryTheory.Functor.ext
    (fun x => (isEmpty_of_emptyTm e he x).elim)
    (fun {x} _ _ => (isEmpty_of_emptyTm e he x).elim)

/-! ## `Unit` uniqueness and eliminator -/

lemma eq_starTm {Γ : Ctx.{u + 1}} (u : Γ ⟶ U.{0, u + 1}.Tm)
    (hu : u ≫ U.{0, u + 1}.tp = unitTy) : u = starTm := by
  apply toCoreAsSmallEquiv.injective
  have hforget : toCoreAsSmallEquiv u ⋙ PGrpd.forgetToGrpd.{0, 0} =
      (Functor.const _).obj (Grpd.of (Discrete PUnit.{1})) := by
    have h := congrArg toCoreAsSmallEquiv hu
    change toCoreAsSmallEquiv u ⋙ PGrpd.forgetToGrpd.{0, 0} = toCoreAsSmallEquiv unitTy at h
    rw [unitTy, Equiv.apply_symm_apply] at h
    exact h
  rw [starTm, Equiv.apply_symm_apply]
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro x
    have hobj : ((toCoreAsSmallEquiv u).obj x).base = Grpd.of (Discrete PUnit.{1}) :=
      Functor.congr_obj hforget x
    apply Functor.Grothendieck.ext hobj
    exact (fun (a b : Discrete PUnit.{1}) => by cases a; cases b; rfl) _ _
  · intro x y g
    apply Functor.Grothendieck.Hom.ext
    · have hsub : ∀ {C : Grpd.{0, 0}} (hC : C = Grpd.of (Discrete PUnit.{1}))
          {a b : C} (f₁ f₂ : a ⟶ b), f₁ = f₂ := by
        rintro _ rfl ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨⟨h₁⟩⟩ ⟨⟨h₂⟩⟩; rfl
      exact hsub (Functor.congr_obj hforget y) _ _
    · have hmap := Functor.congr_hom hforget g
      have heq_base : ∀ {P Q : PGrpd.{0, 0}} (h : P = Q),
          (eqToHom h).base = eqToHom (congrArg Functor.Grothendieck.base h) := by
        rintro P _ rfl; rfl
      have hcb : ∀ {a b c : PGrpd.{0, 0}} (p : a ⟶ b) (q : b ⟶ c),
          (p ≫ q).base = p.base ≫ q.base := fun _ _ => rfl
      refine hmap.trans ?_
      rw [hcb, hcb, heq_base, heq_base]
      rfl

/-! ## `Bool` fiber readout and eliminator -/

lemma boolTm_forget {Γ : Ctx.{u + 1}} (b : Γ ⟶ U.{0, u + 1}.Tm)
    (hb : b ≫ U.{0, u + 1}.tp = boolTy) :
    toCoreAsSmallEquiv b ⋙ PGrpd.forgetToGrpd.{0, 0} =
      (Functor.const _).obj (Grpd.of (Discrete Bool)) := by
  have h := congrArg toCoreAsSmallEquiv hb
  change toCoreAsSmallEquiv b ⋙ PGrpd.forgetToGrpd.{0, 0} = toCoreAsSmallEquiv boolTy at h
  rw [boolTy, Equiv.apply_symm_apply] at h
  exact h

def boolVal {Γ : Ctx.{u + 1}} (b : Γ ⟶ U.{0, u + 1}.Tm)
    (hb : b ≫ U.{0, u + 1}.tp = boolTy) (x : Γ) : Bool :=
  have hobj : ((toCoreAsSmallEquiv b).obj x).base = Grpd.of (Discrete Bool) :=
    Functor.congr_obj (boolTm_forget b hb) x
  (cast (congrArg (fun C : Grpd.{0, 0} => (C : Type 0)) hobj)
    ((toCoreAsSmallEquiv b).obj x).fiber).as

private lemma boolVal_eq_of_hom {C D : Grpd.{0, 0}} (hC : C = Grpd.of (Discrete Bool))
    (hD : D = Grpd.of (Discrete Bool)) {a : C} {b : D}
    (f : (eqToHom (hC.trans hD.symm)).obj a ⟶ b) :
    (cast (congrArg (fun X : Grpd.{0, 0} => (X : Type 0)) hC) a).as =
    (cast (congrArg (fun X : Grpd.{0, 0} => (X : Type 0)) hD) b).as := by
  subst hC; subst hD
  exact Discrete.eq_of_hom f

lemma boolVal_map {Γ : Ctx.{u + 1}} (b : Γ ⟶ U.{0, u + 1}.Tm)
    (hb : b ≫ U.{0, u + 1}.tp = boolTy) {x y : Γ} (g : x ⟶ y) :
    boolVal b hb x = boolVal b hb y := by
  have hforget := boolTm_forget b hb
  have hx : ((toCoreAsSmallEquiv b).obj x).base = Grpd.of (Discrete Bool) :=
    Functor.congr_obj hforget x
  have hy : ((toCoreAsSmallEquiv b).obj y).base = Grpd.of (Discrete Bool) :=
    Functor.congr_obj hforget y
  have hmap := Functor.congr_hom hforget g
  have hbase : ((toCoreAsSmallEquiv b).map g).base = eqToHom (hx.trans hy.symm) := by
    refine hmap.trans ?_
    change eqToHom hx ≫ 𝟙 (Grpd.of (Discrete Bool)) ≫ eqToHom hy.symm = eqToHom (hx.trans hy.symm)
    rw [Category.id_comp, eqToHom_trans]
  have hfib := ((toCoreAsSmallEquiv b).map g).fiber
  rw [hbase] at hfib
  exact boolVal_eq_of_hom hx hy hfib

lemma boolVal_btrue {Γ : Ctx.{u + 1}} (x : Γ) :
    boolVal (Γ := Γ) btrueTm btrueTm_tp x = true := by
  dsimp [boolVal]
  have h : toCoreAsSmallEquiv (btrueTm (Γ := Γ)) =
      (Functor.const _).obj ⟨Grpd.of (Discrete Bool), Discrete.mk true⟩ :=
    Equiv.apply_symm_apply _ _
  have hpt : ((toCoreAsSmallEquiv (btrueTm (Γ := Γ))).obj x) =
      ⟨Grpd.of (Discrete Bool), Discrete.mk true⟩ := Functor.congr_obj h x
  cases hpt
  rfl

lemma boolVal_bfalse {Γ : Ctx.{u + 1}} (x : Γ) :
    boolVal (Γ := Γ) bfalseTm bfalseTm_tp x = false := by
  dsimp [boolVal]
  have h : toCoreAsSmallEquiv (bfalseTm (Γ := Γ)) =
      (Functor.const _).obj ⟨Grpd.of (Discrete Bool), Discrete.mk false⟩ :=
    Equiv.apply_symm_apply _ _
  have hpt : ((toCoreAsSmallEquiv (bfalseTm (Γ := Γ))).obj x) =
      ⟨Grpd.of (Discrete Bool), Discrete.mk false⟩ := Functor.congr_obj h x
  cases hpt
  rfl

lemma boolVal_comp {Δ Γ : Ctx.{u + 1}} (σ : Δ ⟶ Γ) (b : Γ ⟶ U.{0, u + 1}.Tm)
    (hb : b ≫ U.{0, u + 1}.tp = boolTy) (x : Δ) :
    boolVal (σ ≫ b) (by rw [Category.assoc, hb, comp_boolTy]) x = boolVal b hb (σ.obj x) := by
  dsimp [boolVal]
  have h : toCoreAsSmallEquiv (σ ≫ b) = σ ⋙ toCoreAsSmallEquiv b := rfl
  have hpt : (toCoreAsSmallEquiv (σ ≫ b)).obj x = (toCoreAsSmallEquiv b).obj (σ.obj x) :=
    Functor.congr_obj h x
  cases hpt
  rfl

/-- Pointwise case-split functor `Γ ⥤ PGrpd.{v, v}` along a `Bool`-valued section `b`. -/
def boolRecFunctor {Γ : Ctx.{max u v + 1}} (t f : Γ ⟶ U.{v, max u v + 1}.Tm)
    (b : Γ ⟶ U.{0, max u v + 1}.Tm) (hb : b ≫ U.{0, max u v + 1}.tp = boolTy) :
    Γ ⥤ PGrpd.{v, v} where
  obj x := if boolVal b hb x then (toCoreAsSmallEquiv t).obj x else (toCoreAsSmallEquiv f).obj x
  map {x y} g :=
    if h : boolVal b hb x then
      have hy : boolVal b hb y = true := (boolVal_map b hb g).symm.trans h
      eqToHom (by simp [h]) ≫ (toCoreAsSmallEquiv t).map g ≫ eqToHom (by simp [hy])
    else
      have hx : boolVal b hb x = false := Bool.eq_false_iff.mpr h
      have hy : boolVal b hb y = false := (boolVal_map b hb g).symm.trans hx
      eqToHom (by simp [hx]) ≫ (toCoreAsSmallEquiv f).map g ≫ eqToHom (by simp [hy])
  map_id x := by
    by_cases h : boolVal b hb x <;> simp [h]
  map_comp {x y z} g₁ g₂ := by
    by_cases h : boolVal b hb x
    · have hy : boolVal b hb y = true := (boolVal_map b hb g₁).symm.trans h
      have hz : boolVal b hb z = true := (boolVal_map b hb g₂).symm.trans hy
      simp [h, hy, hz, Category.assoc]
    · have hx : boolVal b hb x = false := Bool.eq_false_iff.mpr h
      have hy : boolVal b hb y = false := (boolVal_map b hb g₁).symm.trans hx
      have hz : boolVal b hb z = false := (boolVal_map b hb g₂).symm.trans hy
      simp [h, hy, hz, Category.assoc]

def boolRecU {Γ : Ctx.{max u v + 1}} (t f : Γ ⟶ U.{v, max u v + 1}.Tm)
    (b : Γ ⟶ U.{0, max u v + 1}.Tm) (hb : b ≫ U.{0, max u v + 1}.tp = boolTy) :
    Γ ⟶ U.{v, max u v + 1}.Tm :=
  toCoreAsSmallEquiv.symm (boolRecFunctor t f b hb)

lemma boolRecU_btrue {Γ : Ctx.{max u v + 1}} (t f : Γ ⟶ U.{v, max u v + 1}.Tm) :
    boolRecU t f btrueTm btrueTm_tp = t := by
  apply toCoreAsSmallEquiv.injective
  rw [boolRecU, Equiv.apply_symm_apply]
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro x; simp [boolRecFunctor, boolVal_btrue]
  · intro x y g; simp [boolRecFunctor, boolVal_btrue]

lemma boolRecU_bfalse {Γ : Ctx.{max u v + 1}} (t f : Γ ⟶ U.{v, max u v + 1}.Tm) :
    boolRecU t f bfalseTm bfalseTm_tp = f := by
  apply toCoreAsSmallEquiv.injective
  rw [boolRecU, Equiv.apply_symm_apply]
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro x; simp [boolRecFunctor, boolVal_bfalse]
  · intro x y g; simp [boolRecFunctor, boolVal_bfalse]

lemma comp_boolRecU {Δ Γ : Ctx.{max u v + 1}} (σ : Δ ⟶ Γ) (t f : Γ ⟶ U.{v, max u v + 1}.Tm)
    (b : Γ ⟶ U.{0, max u v + 1}.Tm) (hb : b ≫ U.{0, max u v + 1}.tp = boolTy) :
    σ ≫ boolRecU t f b hb =
      boolRecU (σ ≫ t) (σ ≫ f) (σ ≫ b) (by rw [Category.assoc, hb, comp_boolTy]) := by
  have hbσ : (σ ≫ b) ≫ U.{0, max u v + 1}.tp = boolTy := by rw [Category.assoc, hb, comp_boolTy]
  apply toCoreAsSmallEquiv.injective
  refine (toCoreAsSmallEquiv_apply_comp_left σ (boolRecU t f b hb)).trans ?_
  refine (congrArg (σ ⋙ ·) (Equiv.apply_symm_apply toCoreAsSmallEquiv _)).trans ?_
  refine Eq.trans ?_ (Equiv.apply_symm_apply toCoreAsSmallEquiv _).symm
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro x
    dsimp only [Functor.comp_obj, boolRecFunctor]
    have hc := boolVal_comp σ b hb x
    by_cases h : boolVal b hb (σ.obj x)
    · have h' : boolVal (σ ≫ b) hbσ x = true := hc.trans h
      simp only [h, h', ↓reduceIte]
      exact (Functor.congr_obj (toCoreAsSmallEquiv_apply_comp_left σ t) x).symm
    · have hx : boolVal b hb (σ.obj x) = false := Bool.eq_false_iff.mpr h
      have hx' : boolVal (σ ≫ b) hbσ x = false := hc.trans hx
      simp only [hx, hx', Bool.false_eq_true, ↓reduceIte]
      exact (Functor.congr_obj (toCoreAsSmallEquiv_apply_comp_left σ f) x).symm
  · intro x y g
    have hs : ∀ {a b c d e f g' h' : PGrpd.{v, v}}
        (p1 : a = b) (p2 : b = c) (p3 : c = d) (m : d ⟶ e)
        (q1 : e = f) (q2 : f = g') (q3 : g' = h')
        (r1 : a = d) (r2 : e = h'),
        eqToHom r1 ≫ m ≫ eqToHom r2 =
          eqToHom p1 ≫ (eqToHom p2 ≫ (eqToHom p3 ≫ m ≫ eqToHom q1) ≫ eqToHom q2) ≫ eqToHom q3 := by
      rintro a _ _ _ e _ _ _ rfl rfl rfl m rfl rfl rfl _ _; simp
    dsimp only [Functor.comp_map, boolRecFunctor]
    have hcx := boolVal_comp σ b hb x
    by_cases h : boolVal b hb (σ.obj x)
    · have h' : boolVal (σ ≫ b) hbσ x = true := hcx.trans h
      have ht : (toCoreAsSmallEquiv (σ ≫ t)).map g =
          eqToHom (Functor.congr_obj (toCoreAsSmallEquiv_apply_comp_left σ t) x) ≫
            (toCoreAsSmallEquiv t).map (σ.map g) ≫
            eqToHom (Functor.congr_obj (toCoreAsSmallEquiv_apply_comp_left σ t) y).symm :=
        Functor.congr_hom (toCoreAsSmallEquiv_apply_comp_left σ t) g
      simp only [h, h', ↓reduceDIte]
      exact (hs _ _ _ _ _ _ _ _ _).trans
        (congrArg (fun m => eqToHom _ ≫ (eqToHom _ ≫ m ≫ eqToHom _) ≫ eqToHom _) ht.symm)
    · have hx : boolVal b hb (σ.obj x) = false := Bool.eq_false_iff.mpr h
      have hx' : boolVal (σ ≫ b) hbσ x = false := hcx.trans hx
      have hf : (toCoreAsSmallEquiv (σ ≫ f)).map g =
          eqToHom (Functor.congr_obj (toCoreAsSmallEquiv_apply_comp_left σ f) x) ≫
            (toCoreAsSmallEquiv f).map (σ.map g) ≫
            eqToHom (Functor.congr_obj (toCoreAsSmallEquiv_apply_comp_left σ f) y).symm :=
        Functor.congr_hom (toCoreAsSmallEquiv_apply_comp_left σ f) g
      simp only [hx, hx', Bool.false_eq_true, ↓reduceDIte]
      exact (hs _ _ _ _ _ _ _ _ _).trans
        (congrArg (fun m => eqToHom _ ≫ (eqToHom _ ≫ m ≫ eqToHom _) ≫ eqToHom _) hf.symm)

set_option backward.isDefEq.respectTransparency false in
lemma boolRecU_tp {Γ : Ctx.{max u v + 1}} (M : U.{0, max u v + 1}.ext boolTy ⟶ U.{v, max u v + 1}.Ty)
    (t : Γ ⟶ U.{v, max u v + 1}.Tm)
    (ht : t ≫ U.{v, max u v + 1}.tp = U.{0, max u v + 1}.sec boolTy btrueTm btrueTm_tp ≫ M)
    (f : Γ ⟶ U.{v, max u v + 1}.Tm)
    (hf : f ≫ U.{v, max u v + 1}.tp = U.{0, max u v + 1}.sec boolTy bfalseTm bfalseTm_tp ≫ M)
    (b : Γ ⟶ U.{0, max u v + 1}.Tm) (hb : b ≫ U.{0, max u v + 1}.tp = boolTy) :
    boolRecU t f b hb ≫ U.{v, max u v + 1}.tp = U.{0, max u v + 1}.sec boolTy b hb ≫ M := by
  have hsec_obj : ∀ (x : Γ),
      (U.{0, max u v + 1}.sec boolTy b hb).obj x =
        if boolVal b hb x then (U.{0, max u v + 1}.sec boolTy btrueTm btrueTm_tp).obj x
        else (U.{0, max u v + 1}.sec boolTy bfalseTm bfalseTm_tp).obj x := by
    have hfib_eq : ∀ {C : Grpd.{0, 0}} (hC : C = Grpd.of (Discrete Bool))
        (a₁ a₂ : C),
        (cast (congrArg (fun X : Grpd.{0, 0} => (X : Type 0)) hC) a₁).as =
        (cast (congrArg (fun X : Grpd.{0, 0} => (X : Type 0)) hC) a₂).as → a₁ = a₂ := by
      rintro _ rfl ⟨a₁⟩ ⟨a₂⟩ h; cases h; rfl
    have hsec_pt : ∀ (b' : Γ ⟶ U.{0, max u v + 1}.Tm)
        (hb' : b' ≫ U.{0, max u v + 1}.tp = boolTy) (x : Γ),
        (cast (congrArg (fun X : Grpd.{0, 0} => (X : Type 0))
          (Functor.congr_obj (Equiv.apply_symm_apply _ _) x :
            (toCoreAsSmallEquiv (boolTy (Γ := Γ))).obj x = Grpd.of (Discrete Bool)))
          ((U.{0, max u v + 1}.sec boolTy b' hb').obj x).fiber).as = boolVal b' hb' x := by
      intro b' hb' x
      have hvar : (U.{0, max u v + 1}.sec boolTy b' hb') ≫ U.{0, max u v + 1}.var boolTy = b' :=
        UnstructuredUniverse.sec_var U.{0, max u v + 1} boolTy b' hb'
      have hvar_obj : (toCoreAsSmallEquiv (U.{0, max u v + 1}.var boolTy)).obj
          ((U.{0, max u v + 1}.sec boolTy b' hb').obj x) = (toCoreAsSmallEquiv b').obj x :=
        Functor.congr_obj (congrArg toCoreAsSmallEquiv hvar) x
      have hvar_eq : toCoreAsSmallEquiv (U.{0, max u v + 1}.var (boolTy (Γ := Γ))) =
          Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv (boolTy (Γ := Γ))) := by
        dsimp [U, GroupoidModel.U.var]
        exact Equiv.apply_symm_apply _ _
      rw [hvar_eq] at hvar_obj
      dsimp [boolVal]
      have haux : ∀ {P Q : PGrpd.{0, 0}} (hPQ : P = Q)
          (hP : P.base = Grpd.of (Discrete Bool)) (hQ : Q.base = Grpd.of (Discrete Bool)),
          (cast (congrArg (fun X : Grpd.{0, 0} => (X : Type 0)) hP) P.fiber).as =
          (cast (congrArg (fun X : Grpd.{0, 0} => (X : Type 0)) hQ) Q.fiber).as := by
        rintro P _ rfl hP hQ; rfl
      exact haux hvar_obj
        (Functor.congr_obj
          (Equiv.apply_symm_apply _ _ :
            toCoreAsSmallEquiv (boolTy (Γ := Γ)) = (Functor.const _).obj (Grpd.of (Discrete Bool))) x)
        (Functor.congr_obj (boolTm_forget b' hb') x)
    intro x
    have hC : (toCoreAsSmallEquiv (boolTy (Γ := Γ))).obj x = Grpd.of (Discrete Bool) :=
      Functor.congr_obj (Equiv.apply_symm_apply _ _) x
    by_cases hv : boolVal b hb x = true
    · simp only [hv, ↓reduceIte]
      have hf1 := hsec_pt b hb x
      have hf2 := hsec_pt btrueTm btrueTm_tp x
      rw [hv, ← boolVal_btrue x] at hf1
      have h1 := hfib_eq hC _ _ (hf1.trans hf2.symm)
      rw [U.sec_eq, U.sec_eq] at h1 ⊢
      refine Functor.Grothendieck.ext rfl ?_
      exact (congrArg (fun F : Cat.Hom _ _ => F.toFunctor.obj _)
        (CategoryTheory.Functor.map_id (toCoreAsSmallEquiv boolTy ⋙ Grpd.forgetToCat) _)).trans h1
    · have hv' : boolVal b hb x = false := Bool.eq_false_iff.mpr hv
      simp only [hv', Bool.false_eq_true, ↓reduceIte]
      have hf1 := hsec_pt b hb x
      have hf2 := hsec_pt bfalseTm bfalseTm_tp x
      rw [hv', ← boolVal_bfalse x] at hf1
      have h1 := hfib_eq hC _ _ (hf1.trans hf2.symm)
      rw [U.sec_eq, U.sec_eq] at h1 ⊢
      refine Functor.Grothendieck.ext rfl ?_
      exact (congrArg (fun F : Cat.Hom _ _ => F.toFunctor.obj _)
        (CategoryTheory.Functor.map_id (toCoreAsSmallEquiv boolTy ⋙ Grpd.forgetToCat) _)).trans h1
  apply toCoreAsSmallEquiv.injective
  have ht' : toCoreAsSmallEquiv t ⋙ PGrpd.forgetToGrpd.{v, v} =
      U.{0, max u v + 1}.sec boolTy btrueTm btrueTm_tp ⋙ toCoreAsSmallEquiv M :=
    congrArg toCoreAsSmallEquiv ht
  have hf' : toCoreAsSmallEquiv f ⋙ PGrpd.forgetToGrpd.{v, v} =
      U.{0, max u v + 1}.sec boolTy bfalseTm bfalseTm_tp ⋙ toCoreAsSmallEquiv M :=
    congrArg toCoreAsSmallEquiv hf
  change toCoreAsSmallEquiv (boolRecU t f b hb) ⋙ PGrpd.forgetToGrpd.{v, v} =
      U.{0, max u v + 1}.sec boolTy b hb ⋙ toCoreAsSmallEquiv M
  rw [boolRecU, Equiv.apply_symm_apply]
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro x
    dsimp [boolRecFunctor]
    by_cases h : boolVal b hb x
    · simp only [h, ↓reduceIte]
      have h1 := Functor.congr_obj ht' x
      have h2 := hsec_obj x
      simp only [h, ↓reduceIte] at h2
      exact h1.trans (congrArg (toCoreAsSmallEquiv M).obj h2.symm)
    · have hx : boolVal b hb x = false := Bool.eq_false_iff.mpr h
      simp only [hx, Bool.false_eq_true, ↓reduceIte]
      have h1 := Functor.congr_obj hf' x
      have h2 := hsec_obj x
      simp only [hx, Bool.false_eq_true, ↓reduceIte] at h2
      exact h1.trans (congrArg (toCoreAsSmallEquiv M).obj h2.symm)
  · intro x y g
    have hsec_map_true : ∀ (hx : boolVal b hb x = true) (hy : boolVal b hb y = true),
        (U.{0, max u v + 1}.sec boolTy b hb).map g =
          eqToHom (by have := hsec_obj x; simp only [hx, ↓reduceIte] at this; exact this) ≫
          (U.{0, max u v + 1}.sec boolTy btrueTm btrueTm_tp).map g ≫
          eqToHom (by have := hsec_obj y; simp only [hy, ↓reduceIte] at this; exact this.symm) := by
      intro hx hy
      apply Functor.Grothendieck.Hom.ext
      · exact (fun (a b : Discrete.Hom _ _) => by cases a; cases b; rfl) _ _
      · have hbase_sandwich : ∀ {a₁ a₂ b₁ b₂ : U.{0, max u v + 1}.ext (boolTy (Γ := Γ))}
            (hA : a₁ = a₂) (m : a₂ ⟶ b₂) (hB : b₂ = b₁) (p : a₁ ⟶ b₁)
            (ha₁ : a₁.base = x) (ha₂ : a₂.base = x) (hb₁ : b₁.base = y) (hb₂ : b₂.base = y),
            p.base = eqToHom ha₁ ≫ g ≫ eqToHom hb₁.symm →
            m.base = eqToHom ha₂ ≫ g ≫ eqToHom hb₂.symm →
            p.base = (eqToHom hA ≫ m ≫ eqToHom hB).base := by
          rintro a₁ _ _ b₂ rfl m rfl p ha₁ ha₂ hb₁ hb₂ hp hm
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          exact hp.trans hm.symm
        exact hbase_sandwich _ _ _ _
          (by rw [U.sec_eq]; rfl) (by rw [U.sec_eq]; rfl)
          (by rw [U.sec_eq]; rfl) (by rw [U.sec_eq]; rfl)
          (Functor.congr_hom (UnstructuredUniverse.sec_disp U.{0, max u v + 1} boolTy b hb) g)
          (Functor.congr_hom (UnstructuredUniverse.sec_disp U.{0, max u v + 1} boolTy btrueTm btrueTm_tp) g)
    have hsec_map_false : ∀ (hx : boolVal b hb x = false) (hy : boolVal b hb y = false),
        (U.{0, max u v + 1}.sec boolTy b hb).map g =
          eqToHom (by have := hsec_obj x; simp only [hx, Bool.false_eq_true, ↓reduceIte] at this; exact this) ≫
          (U.{0, max u v + 1}.sec boolTy bfalseTm bfalseTm_tp).map g ≫
          eqToHom (by have := hsec_obj y; simp only [hy, Bool.false_eq_true, ↓reduceIte] at this; exact this.symm) := by
      intro hx hy
      apply Functor.Grothendieck.Hom.ext
      · exact (fun (a b : Discrete.Hom _ _) => by cases a; cases b; rfl) _ _
      · have hbase_sandwich : ∀ {a₁ a₂ b₁ b₂ : U.{0, max u v + 1}.ext (boolTy (Γ := Γ))}
            (hA : a₁ = a₂) (m : a₂ ⟶ b₂) (hB : b₂ = b₁) (p : a₁ ⟶ b₁)
            (ha₁ : a₁.base = x) (ha₂ : a₂.base = x) (hb₁ : b₁.base = y) (hb₂ : b₂.base = y),
            p.base = eqToHom ha₁ ≫ g ≫ eqToHom hb₁.symm →
            m.base = eqToHom ha₂ ≫ g ≫ eqToHom hb₂.symm →
            p.base = (eqToHom hA ≫ m ≫ eqToHom hB).base := by
          rintro a₁ _ _ b₂ rfl m rfl p ha₁ ha₂ hb₁ hb₂ hp hm
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          exact hp.trans hm.symm
        exact hbase_sandwich _ _ _ _
          (by rw [U.sec_eq]; rfl) (by rw [U.sec_eq]; rfl)
          (by rw [U.sec_eq]; rfl) (by rw [U.sec_eq]; rfl)
          (Functor.congr_hom (UnstructuredUniverse.sec_disp U.{0, max u v + 1} boolTy b hb) g)
          (Functor.congr_hom (UnstructuredUniverse.sec_disp U.{0, max u v + 1} boolTy bfalseTm bfalseTm_tp) g)
    by_cases h : boolVal b hb x
    · have hy : boolVal b hb y = true := (boolVal_map b hb g).symm.trans h
      have hmap : ((toCoreAsSmallEquiv t).map g).base =
          eqToHom (Functor.congr_obj ht' x) ≫
            (toCoreAsSmallEquiv M).map ((U.{0, max u v + 1}.sec boolTy btrueTm btrueTm_tp).map g) ≫
            eqToHom (Functor.congr_obj ht' y).symm :=
        Functor.congr_hom ht' g
      dsimp [boolRecFunctor]
      simp only [h, ↓reduceDIte, Functor.map_comp, eqToHom_map]
      rw [hsec_map_true h hy, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      change eqToHom _ ≫ ((toCoreAsSmallEquiv t).map g).base ≫ eqToHom _ =
        eqToHom _ ≫ (eqToHom _ ≫ (toCoreAsSmallEquiv M).map ((U.{0, max u v + 1}.sec boolTy btrueTm btrueTm_tp).map g) ≫ eqToHom _) ≫ eqToHom _
      exact (congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _) hmap).trans (by
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans])
    · have hx : boolVal b hb x = false := Bool.eq_false_iff.mpr h
      have hy : boolVal b hb y = false := (boolVal_map b hb g).symm.trans hx
      have hmap : ((toCoreAsSmallEquiv f).map g).base =
          eqToHom (Functor.congr_obj hf' x) ≫
            (toCoreAsSmallEquiv M).map ((U.{0, max u v + 1}.sec boolTy bfalseTm bfalseTm_tp).map g) ≫
            eqToHom (Functor.congr_obj hf' y).symm :=
        Functor.congr_hom hf' g
      dsimp [boolRecFunctor]
      simp only [hx, Bool.false_eq_true, ↓reduceDIte, Functor.map_comp, eqToHom_map]
      rw [hsec_map_false hx hy, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      change eqToHom _ ≫ ((toCoreAsSmallEquiv f).map g).base ≫ eqToHom _ =
        eqToHom _ ≫ (eqToHom _ ≫ (toCoreAsSmallEquiv M).map ((U.{0, max u v + 1}.sec boolTy bfalseTm bfalseTm_tp).map g) ≫ eqToHom _) ≫ eqToHom _
      exact (congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _) hmap).trans (by
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans])

end GroupoidModel.FiniteTypes

namespace GroupoidModel

open FiniteTypes

instance : uHomSeq.FiniteSeq where
  empty := emptyTy.{3}
  comp_empty := comp_emptyTy.{3}
  emptyRec
    | 0, _, _, e, he => emptyRecU.{0, 3} e he
    | 1, _, _, e, he => emptyRecU.{1, 3} e he
    | 2, _, _, e, he => emptyRecU.{2, 3} e he
    | 3, _, _, e, he => emptyRecU.{3, 3} e he
    | _ + 4, jlen, _, _, _ => by simp [uHomSeq] at jlen; omega
  emptyRec_tp {j} jlen Γ M e he := match j, jlen, M with
    | 0, _, _ => eq_of_emptyTm.{3} e he _ _
    | 1, _, _ => eq_of_emptyTm.{3} e he _ _
    | 2, _, _ => eq_of_emptyTm.{3} e he _ _
    | 3, _, _ => eq_of_emptyTm.{3} e he _ _
    | _ + 4, jlen, _ => by simp [uHomSeq] at jlen; omega
  comp_emptyRec {j} jlen Δ Γ σ M e he := match j, jlen, M with
    | 0, _, _ => eq_of_emptyTm.{3} (σ ≫ e) ((Category.assoc σ e U.{0, 4}.tp).trans ((congrArg (σ ≫ ·) he).trans (comp_emptyTy.{3} σ))) _ _
    | 1, _, _ => eq_of_emptyTm.{3} (σ ≫ e) ((Category.assoc σ e U.{0, 4}.tp).trans ((congrArg (σ ≫ ·) he).trans (comp_emptyTy.{3} σ))) _ _
    | 2, _, _ => eq_of_emptyTm.{3} (σ ≫ e) ((Category.assoc σ e U.{0, 4}.tp).trans ((congrArg (σ ≫ ·) he).trans (comp_emptyTy.{3} σ))) _ _
    | 3, _, _ => eq_of_emptyTm.{3} (σ ≫ e) ((Category.assoc σ e U.{0, 4}.tp).trans ((congrArg (σ ≫ ·) he).trans (comp_emptyTy.{3} σ))) _ _
    | _ + 4, jlen, _ => by simp [uHomSeq] at jlen; omega

  unit := unitTy.{3}
  comp_unit := comp_unitTy.{3}
  star := starTm.{3}
  star_tp := starTm_tp.{3}
  comp_star := comp_starTm.{3}
  unitRec
    | _, _, _, r, _, _, _ => r
  unitRec_tp {j} jlen Γ M r hr u hu := by
    have h := eq_starTm.{3} u hu
    subst h
    exact hr
  unitRec_star _ _ _ := rfl
  comp_unitRec _ _ _ _ _ _ := rfl

  bool := boolTy.{3}
  comp_bool := comp_boolTy.{3}
  btrue := btrueTm.{3}
  btrue_tp := btrueTm_tp.{3}
  comp_btrue := comp_btrueTm.{3}
  bfalse := bfalseTm.{3}
  bfalse_tp := bfalseTm_tp.{3}
  comp_bfalse := comp_bfalseTm.{3}
  boolRec
    | 0, _, _, t, _, f, _, b, hb => boolRecU.{0, 3} t f b hb
    | 1, _, _, t, _, f, _, b, hb => boolRecU.{1, 3} t f b hb
    | 2, _, _, t, _, f, _, b, hb => boolRecU.{2, 3} t f b hb
    | 3, _, _, t, _, f, _, b, hb => boolRecU.{3, 3} t f b hb
    | _ + 4, jlen, _, _, _, _, _, _, _ => by simp [uHomSeq] at jlen; omega
  boolRec_tp {j} jlen Γ M t ht f hf b hb := match j, jlen, M, t, ht, f, hf with
    | 0, _, M, t, ht, f, hf => boolRecU_tp.{0, 3} M t ht f hf b hb
    | 1, _, M, t, ht, f, hf => boolRecU_tp.{1, 3} M t ht f hf b hb
    | 2, _, M, t, ht, f, hf => boolRecU_tp.{2, 3} M t ht f hf b hb
    | 3, _, M, t, ht, f, hf => boolRecU_tp.{3, 3} M t ht f hf b hb
    | _ + 4, jlen, _, _, _, _, _ => by simp [uHomSeq] at jlen; omega
  boolRec_btrue {j} jlen Γ M t ht f hf := match j, jlen, M, t, ht, f, hf with
    | 0, _, _, t, _, f, _ => boolRecU_btrue.{0, 3} t f
    | 1, _, _, t, _, f, _ => boolRecU_btrue.{1, 3} t f
    | 2, _, _, t, _, f, _ => boolRecU_btrue.{2, 3} t f
    | 3, _, _, t, _, f, _ => boolRecU_btrue.{3, 3} t f
    | _ + 4, jlen, _, _, _, _, _ => by simp [uHomSeq] at jlen; omega
  boolRec_bfalse {j} jlen Γ M t ht f hf := match j, jlen, M, t, ht, f, hf with
    | 0, _, _, t, _, f, _ => boolRecU_bfalse.{0, 3} t f
    | 1, _, _, t, _, f, _ => boolRecU_bfalse.{1, 3} t f
    | 2, _, _, t, _, f, _ => boolRecU_bfalse.{2, 3} t f
    | 3, _, _, t, _, f, _ => boolRecU_bfalse.{3, 3} t f
    | _ + 4, jlen, _, _, _, _, _ => by simp [uHomSeq] at jlen; omega
  comp_boolRec {j} jlen Δ Γ σ M t ht f hf b hb := match j, jlen, M, t, ht, f, hf with
    | 0, _, _, t, _, f, _ => comp_boolRecU.{0, 3} σ t f b hb
    | 1, _, _, t, _, f, _ => comp_boolRecU.{1, 3} σ t f b hb
    | 2, _, _, t, _, f, _ => comp_boolRecU.{2, 3} σ t f b hb
    | 3, _, _, t, _, f, _ => comp_boolRecU.{3, 3} σ t f b hb
    | _ + 4, jlen, _, _, _, _, _ => by simp [uHomSeq] at jlen; omega

end GroupoidModel
