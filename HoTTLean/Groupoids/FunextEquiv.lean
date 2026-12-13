module

public import HoTTLean.Groupoids.Funext

/-!
# Strong Function Extensionality (`HoTT0.funext₀₀`) in `GroupoidModel`

Extends `HoTTLean.Groupoids.Funext` with:
1. The inverse `UFunext.swapInv` of `UFunext.swap`, showing `ext (π ≫ A) ≅ I × ext A`.
2. The cubical `UFunext.happlyCubical : Id f g → ∀ a, Id (f a) (g a)`, together with strict
   identities `funext_refl`, `happlyCubical_refl`, `happlyCubical_funext`.
-/

@[expose] public section

universe v u

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Model.UnstructuredUniverse

namespace GroupoidModel

namespace UFunext

private lemma cyl_π_eq_snd' (X : Ctx.{u}) :
    cylinder.π.app X = snd Grpd.Interval X := rfl

private lemma cyl_I_map_fst {X Y : Ctx.{u}} (σ : X ⟶ Y) :
    cylinder.I.map σ ≫ fst Grpd.Interval Y = fst Grpd.Interval X := by
  change (Grpd.Interval ◁ σ) ≫ fst Grpd.Interval Y = fst Grpd.Interval X
  simp

private lemma cyl_I_map_π {X Y : Ctx.{u}} (σ : X ⟶ Y) :
    cylinder.I.map σ ≫ cylinder.π.app Y = cylinder.π.app X ≫ σ :=
  cylinder.π.naturality σ

/-- Inverse of `UFunext.swap`: `I × ext A ⟶ ext (π ≫ A)`. -/
def swapInv {Γ : Ctx.{max u (v + 1)}} (A : Γ ⟶ (U.{v, max u (v + 1)}).Ty) :
    cylinder.I.obj ((U.{v, max u (v + 1)}).ext A) ⟶
      (U.{v, max u (v + 1)}).ext (cylinder.π.app Γ ≫ A) :=
  (U.{v, max u (v + 1)}).substCons
    (cylinder.I.map ((U.{v, max u (v + 1)}).disp A))
    (cylinder.π.app Γ ≫ A)
    (cylinder.π.app ((U.{v, max u (v + 1)}).ext A) ≫ (U.{v, max u (v + 1)}).var A)
    (by
      rw [Category.assoc, (U.{v, max u (v + 1)}).var_tp A, ← Category.assoc,
        ← cyl_I_map_π, Category.assoc])

@[reassoc (attr := simp)]
theorem swapInv_comp_disp {Γ : Ctx.{max u (v + 1)}} (A : Γ ⟶ (U.{v, max u (v + 1)}).Ty) :
    swapInv A ≫ (U.{v, max u (v + 1)}).disp (cylinder.π.app Γ ≫ A) =
      cylinder.I.map ((U.{v, max u (v + 1)}).disp A) :=
  substCons_disp _ _ _ _ _

@[reassoc (attr := simp)]
theorem swapInv_comp_var {Γ : Ctx.{max u (v + 1)}} (A : Γ ⟶ (U.{v, max u (v + 1)}).Ty) :
    swapInv A ≫ (U.{v, max u (v + 1)}).var (cylinder.π.app Γ ≫ A) =
      cylinder.π.app ((U.{v, max u (v + 1)}).ext A) ≫ (U.{v, max u (v + 1)}).var A :=
  substCons_var _ _ _ _ _

@[reassoc (attr := simp)]
theorem swapInv_comp_swap {Γ : Ctx.{max u (v + 1)}} (A : Γ ⟶ (U.{v, max u (v + 1)}).Ty) :
    swapInv A ≫ swap A = 𝟙 (cylinder.I.obj ((U.{v, max u (v + 1)}).ext A)) := by
  change (swapInv A ≫ swap A :
      Grpd.Interval ⊗ (U.{v, max u (v + 1)}).ext A ⟶
        Grpd.Interval ⊗ (U.{v, max u (v + 1)}).ext A) = 𝟙 _
  apply CartesianMonoidalCategory.hom_ext
  · refine (Category.assoc _ _ _).trans ?_
    dsimp only [swap]
    rw [lift_fst]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ fst Grpd.Interval Γ) (swapInv_comp_disp A)).trans
        ((cyl_I_map_fst _).trans (Category.id_comp _).symm))
  · refine (Category.assoc _ _ _).trans ?_
    dsimp only [swap]
    rw [lift_snd, Category.id_comp, ← cyl_π_eq_snd']
    apply ((U.{v, max u (v + 1)}).disp_pullback A).hom_ext
    · exact (Category.assoc _ _ _).trans
        ((congrArg (swapInv A ≫ ·) (substWk_var _ _ _ _ _)).trans (swapInv_comp_var A))
    · exact (Category.assoc _ _ _).trans
        ((congrArg (swapInv A ≫ ·) (substWk_disp _ _ _ _ _)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ cylinder.π.app Γ) (swapInv_comp_disp A)).trans (cyl_I_map_π _))))

@[reassoc (attr := simp)]
theorem swap_comp_swapInv {Γ : Ctx.{max u (v + 1)}} (A : Γ ⟶ (U.{v, max u (v + 1)}).Ty) :
    swap A ≫ swapInv A = 𝟙 ((U.{v, max u (v + 1)}).ext (cylinder.π.app Γ ≫ A)) := by
  apply ((U.{v, max u (v + 1)}).disp_pullback (cylinder.π.app Γ ≫ A)).hom_ext
  · rw [Category.assoc, swapInv_comp_var, swap_comp_π_assoc, substWk_var, Category.id_comp]
  · rw [Category.assoc, swapInv_comp_disp, Category.id_comp]
    change (swap A ≫ cylinder.I.map ((U.{v, max u (v + 1)}).disp A) :
        (U.{v, max u (v + 1)}).ext (cylinder.π.app Γ ≫ A) ⟶ Grpd.Interval ⊗ Γ) =
      (U.{v, max u (v + 1)}).disp (cylinder.π.app Γ ≫ A)
    apply CartesianMonoidalCategory.hom_ext
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (swap A ≫ ·) (cyl_I_map_fst _)).trans ?_
      dsimp only [swap]
      exact lift_fst _ _
    · refine (Category.assoc _ _ _).trans ?_
      change swap A ≫ cylinder.I.map ((U.{v, max u (v + 1)}).disp A) ≫ cylinder.π.app Γ =
        (U.{v, max u (v + 1)}).disp (cylinder.π.app Γ ≫ A) ≫ cylinder.π.app Γ
      exact (congrArg (swap A ≫ ·) (cyl_I_map_π _)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (U.{v, max u (v + 1)}).disp A) (swap_comp_π A)).trans
            (substWk_disp _ _ _ _ _)))

@[reassoc (attr := simp)]
theorem swapInv_comp_substWk {Γ : Ctx.{max u (v + 1)}} (A : Γ ⟶ (U.{v, max u (v + 1)}).Ty) :
    swapInv A ≫ (U.{v, max u (v + 1)}).substWk (cylinder.π.app Γ) A (cylinder.π.app Γ ≫ A) rfl =
      cylinder.π.app ((U.{v, max u (v + 1)}).ext A) := by
  rw [← swap_comp_π, swapInv_comp_swap_assoc]

@[reassoc (attr := simp)]
theorem δ0_comp_swapInv {Γ : Ctx.{max u (v + 1)}} (A : Γ ⟶ (U.{v, max u (v + 1)}).Ty) :
    cylinder.δ0.app ((U.{v, max u (v + 1)}).ext A) ≫ swapInv A =
      (U.{v, max u (v + 1)}).substWk (cylinder.δ0.app Γ) (cylinder.π.app Γ ≫ A) A (δ0_π_comp A) := by
  rw [← substWk_δ0_comp_swap, Category.assoc, swap_comp_swapInv, Category.comp_id]

@[reassoc (attr := simp)]
theorem δ1_comp_swapInv {Γ : Ctx.{max u (v + 1)}} (A : Γ ⟶ (U.{v, max u (v + 1)}).Ty) :
    cylinder.δ1.app ((U.{v, max u (v + 1)}).ext A) ≫ swapInv A =
      (U.{v, max u (v + 1)}).substWk (cylinder.δ1.app Γ) (cylinder.π.app Γ ≫ A) A (δ1_π_comp A) := by
  rw [← substWk_δ1_comp_swap, Category.assoc, swap_comp_swapInv, Category.comp_id]

private lemma polyPi_lam_congr' {U : Model.UnstructuredUniverse Ctx.{u}}
    (P : PolymorphicPi U U U) {Γ : Ctx.{u}} {A : Γ ⟶ U.Ty}
    {B B' : U.ext A ⟶ U.Ty} (hB : B = B') {b b' : U.ext A ⟶ U.Tm} (hb : b = b')
    (hb_tp : b ≫ U.tp = B) (hb'_tp : b' ≫ U.tp = B') :
    P.lam B b hb_tp = P.lam B' b' hb'_tp := by
  subst hB hb; rfl

private lemma polyPi_unLam_congr' {U : Model.UnstructuredUniverse Ctx.{u}}
    (P : PolymorphicPi U U U) {Γ : Ctx.{u}} {A : Γ ⟶ U.Ty}
    {B B' : U.ext A ⟶ U.Ty} (hB : B = B') {f f' : Γ ⟶ U.Tm} (hf : f = f')
    (hf_tp : f ≫ U.tp = P.Pi B) (hf'_tp : f' ≫ U.tp = P.Pi B') :
    P.unLam B f hf_tp = P.unLam B' f' hf'_tp := by
  subst hB hf; rfl

private lemma substWk_δ0_comp_substWk_π {Γ : Ctx.{max u (v + 1)}}
    (A : Γ ⟶ (U.{v, max u (v + 1)}).Ty) :
    (U.{v, max u (v + 1)}).substWk (cylinder.δ0.app Γ) (cylinder.π.app Γ ≫ A) A (δ0_π_comp A) ≫
      (U.{v, max u (v + 1)}).substWk (cylinder.π.app Γ) A (cylinder.π.app Γ ≫ A) rfl =
      𝟙 ((U.{v, max u (v + 1)}).ext A) := by
  apply ((U.{v, max u (v + 1)}).disp_pullback A).hom_ext
  · rw [Category.assoc, substWk_var, substWk_var, Category.id_comp]
  · rw [Category.assoc, substWk_disp, ← Category.assoc, substWk_disp, Category.assoc,
      cylinder.δ0_π'_app, Category.comp_id, Category.id_comp]

private lemma substWk_δ1_comp_substWk_π {Γ : Ctx.{max u (v + 1)}}
    (A : Γ ⟶ (U.{v, max u (v + 1)}).Ty) :
    (U.{v, max u (v + 1)}).substWk (cylinder.δ1.app Γ) (cylinder.π.app Γ ≫ A) A (δ1_π_comp A) ≫
      (U.{v, max u (v + 1)}).substWk (cylinder.π.app Γ) A (cylinder.π.app Γ ≫ A) rfl =
      𝟙 ((U.{v, max u (v + 1)}).ext A) := by
  apply ((U.{v, max u (v + 1)}).disp_pullback A).hom_ext
  · rw [Category.assoc, substWk_var, substWk_var, Category.id_comp]
  · rw [Category.assoc, substWk_disp, ← Category.assoc, substWk_disp, Category.assoc,
      cylinder.δ1_π'_app, Category.comp_id, Category.id_comp]

private lemma path_congr {Γ : Ctx.{max u (v + 1)}} {A : Γ ⟶ (U.{v, max u (v + 1)}).Ty}
    {p p' : cylinder.I.obj Γ ⟶ (U.{v, max u (v + 1)}).Tm} (hp : p = p')
    (hp_tp : p ≫ (U.{v, max u (v + 1)}).tp = cylinder.π.app Γ ≫ A)
    (hp'_tp : p' ≫ (U.{v, max u (v + 1)}).tp = cylinder.π.app Γ ≫ A) :
    UPath.path p hp_tp = UPath.path p' hp'_tp := by
  subst hp; rfl

/-- `funext` on `lam (refl (unLam f))` is strictly `refl f`. -/
theorem funext_refl {Γ : Ctx.{max u (v + 1)}}
    (P : PolymorphicPi (U.{v, max u (v + 1)}) (U.{v, max u (v + 1)}) (U.{v, max u (v + 1)}))
    {A : Γ ⟶ (U.{v, max u (v + 1)}).Ty}
    (B : (U.{v, max u (v + 1)}).ext A ⟶ (U.{v, max u (v + 1)}).Ty)
    {f : Γ ⟶ (U.{v, max u (v + 1)}).Tm}
    (hf : f ≫ (U.{v, max u (v + 1)}).tp = P.Pi B) :
    funext P B hf hf
      (P.lam
        (UPath.Path (P.unLam B f hf) (P.unLam B f hf) (P.unLam_tp B f hf) (P.unLam_tp B f hf))
        (UPath.polymorphicIdIntro.refl (P.unLam B f hf) (P.unLam_tp B f hf))
        (UPath.polymorphicIdIntro.refl_tp _ _))
      (P.lam_tp _ _ _) =
      UPath.polymorphicIdIntro.refl f hf := by
  let Idff := UPath.Path (P.unLam B f hf) (P.unLam B f hf) (P.unLam_tp B f hf) (P.unLam_tp B f hf)
  let rf := UPath.polymorphicIdIntro.refl (P.unLam B f hf) (P.unLam_tp B f hf)
  let hrf : rf ≫ (U.{v, max u (v + 1)}).tp = Idff := UPath.polymorphicIdIntro.refl_tp _ _
  let lrf := P.lam Idff rf hrf
  let hlrf : lrf ≫ (U.{v, max u (v + 1)}).tp = P.Pi Idff := P.lam_tp Idff rf hrf
  change funext P B hf hf lrf hlrf = UPath.polymorphicIdIntro.refl f hf
  dsimp only [funext]
  have h1 : P.unLam Idff lrf hlrf = rf := P.unLam_lam Idff rf hrf
  have h2 : UPath.unpath (P.unLam B f hf) (P.unLam B f hf)
      (P.unLam_tp B f hf) (P.unLam_tp B f hf)
      (P.unLam Idff lrf hlrf) (P.unLam_tp Idff lrf hlrf) =
      cylinder.π.app ((U.{v, max u (v + 1)}).ext A) ≫ P.unLam B f hf := by
    have h2a := UPath.unpath_path' (P.unLam B f hf) (P.unLam B f hf)
      (cylinder.π.app ((U.{v, max u (v + 1)}).ext A) ≫ P.unLam B f hf)
      (by rw [Category.assoc, P.unLam_tp B f hf])
      (by rw [← Category.assoc, cylinder.δ0_π'_app, Category.id_comp])
      (by rw [← Category.assoc, cylinder.δ1_π'_app, Category.id_comp])
    refine Eq.trans ?_ h2a
    congr 1
  have h3 : swap A ≫
      UPath.unpath (P.unLam B f hf) (P.unLam B f hf)
        (P.unLam_tp B f hf) (P.unLam_tp B f hf)
        (P.unLam Idff lrf hlrf) (P.unLam_tp Idff lrf hlrf) =
      P.unLam ((U.{v, max u (v + 1)}).substWk (cylinder.π.app Γ) A (cylinder.π.app Γ ≫ A) rfl ≫ B)
        (cylinder.π.app Γ ≫ f)
        (by rw [Category.assoc, hf, ← P.Pi_comp (cylinder.π.app Γ) A rfl B]) := by
    rw [h2, swap_comp_π_assoc]
    exact (P.unLam_comp (cylinder.π.app Γ) rfl f hf).symm
  exact path_congr ((polyPi_lam_congr' P rfl h3 _ _).trans (P.lam_unLam _ _ _)) _
    (by rw [Category.assoc, hf])

/-- Direct cubical `happly`: from a path `p : Id (Pi B) f g`, construct a pointwise path
`∀ a : A, Id (B a) (f a) (g a)`. -/
def happlyCubical {Γ : Ctx.{max u (v + 1)}}
    (P : PolymorphicPi (U.{v, max u (v + 1)}) (U.{v, max u (v + 1)}) (U.{v, max u (v + 1)}))
    {A : Γ ⟶ (U.{v, max u (v + 1)}).Ty}
    (B : (U.{v, max u (v + 1)}).ext A ⟶ (U.{v, max u (v + 1)}).Ty)
    {f g : Γ ⟶ (U.{v, max u (v + 1)}).Tm}
    (hf : f ≫ (U.{v, max u (v + 1)}).tp = P.Pi B)
    (hg : g ≫ (U.{v, max u (v + 1)}).tp = P.Pi B)
    (p : Γ ⟶ (U.{v, max u (v + 1)}).Tm)
    (hp : p ≫ (U.{v, max u (v + 1)}).tp = UPath.Path f g hf hg) :
    Γ ⟶ (U.{v, max u (v + 1)}).Tm :=
  let up := UPath.unpath f g hf hg p hp
  have hup_tp : up ≫ (U.{v, max u (v + 1)}).tp =
      P.Pi ((U.{v, max u (v + 1)}).substWk (cylinder.π.app Γ) A (cylinder.π.app Γ ≫ A) rfl ≫ B) := by
    rw [UPath.unpath_tp', ← P.Pi_comp (cylinder.π.app Γ) A rfl B]
  let q := swapInv A ≫ P.unLam _ up hup_tp
  have hq_tp : q ≫ (U.{v, max u (v + 1)}).tp =
      cylinder.π.app ((U.{v, max u (v + 1)}).ext A) ≫ B := by
    dsimp only [q]
    rw [Category.assoc, P.unLam_tp, swapInv_comp_substWk_assoc]
  have hδ0 : cylinder.δ0.app ((U.{v, max u (v + 1)}).ext A) ≫ q = P.unLam B f hf := by
    dsimp only [q]
    rw [δ0_comp_swapInv_assoc, ← P.unLam_comp (cylinder.δ0.app Γ) (δ0_π_comp A) up hup_tp]
    exact polyPi_unLam_congr' P
      (by rw [← Category.assoc, substWk_δ0_comp_substWk_π, Category.id_comp])
      (UPath.δ0_unpath' f g hf hg p hp) _ hf
  have hδ1 : cylinder.δ1.app ((U.{v, max u (v + 1)}).ext A) ≫ q = P.unLam B g hg := by
    dsimp only [q]
    rw [δ1_comp_swapInv_assoc, ← P.unLam_comp (cylinder.δ1.app Γ) (δ1_π_comp A) up hup_tp]
    exact polyPi_unLam_congr' P
      (by rw [← Category.assoc, substWk_δ1_comp_substWk_π, Category.id_comp])
      (UPath.δ1_unpath' f g hf hg p hp) _ hg
  P.lam
    (UPath.Path (P.unLam B f hf) (P.unLam B g hg) (P.unLam_tp B f hf) (P.unLam_tp B g hg))
    (UPath.path q hq_tp)
    (UPath.path_tp' (P.unLam B f hf) (P.unLam B g hg) q hq_tp hδ0 hδ1)

@[simp]
theorem happlyCubical_tp {Γ : Ctx.{max u (v + 1)}}
    (P : PolymorphicPi (U.{v, max u (v + 1)}) (U.{v, max u (v + 1)}) (U.{v, max u (v + 1)}))
    {A : Γ ⟶ (U.{v, max u (v + 1)}).Ty}
    (B : (U.{v, max u (v + 1)}).ext A ⟶ (U.{v, max u (v + 1)}).Ty)
    {f g : Γ ⟶ (U.{v, max u (v + 1)}).Tm}
    (hf : f ≫ (U.{v, max u (v + 1)}).tp = P.Pi B)
    (hg : g ≫ (U.{v, max u (v + 1)}).tp = P.Pi B)
    (p : Γ ⟶ (U.{v, max u (v + 1)}).Tm)
    (hp : p ≫ (U.{v, max u (v + 1)}).tp = UPath.Path f g hf hg) :
    happlyCubical P B hf hg p hp ≫ (U.{v, max u (v + 1)}).tp =
      P.Pi (UPath.Path (P.unLam B f hf) (P.unLam B g hg) (P.unLam_tp B f hf) (P.unLam_tp B g hg)) :=
  P.lam_tp _ _ _

/-- `happlyCubical` on `refl f` is strictly `lam (refl (unLam f))`. -/
theorem happlyCubical_refl {Γ : Ctx.{max u (v + 1)}}
    (P : PolymorphicPi (U.{v, max u (v + 1)}) (U.{v, max u (v + 1)}) (U.{v, max u (v + 1)}))
    {A : Γ ⟶ (U.{v, max u (v + 1)}).Ty}
    (B : (U.{v, max u (v + 1)}).ext A ⟶ (U.{v, max u (v + 1)}).Ty)
    {f : Γ ⟶ (U.{v, max u (v + 1)}).Tm}
    (hf : f ≫ (U.{v, max u (v + 1)}).tp = P.Pi B) :
    happlyCubical P B hf hf
      (UPath.polymorphicIdIntro.refl f hf) (UPath.polymorphicIdIntro.refl_tp f hf) =
      P.lam
        (UPath.Path (P.unLam B f hf) (P.unLam B f hf) (P.unLam_tp B f hf) (P.unLam_tp B f hf))
        (UPath.polymorphicIdIntro.refl (P.unLam B f hf) (P.unLam_tp B f hf))
        (UPath.polymorphicIdIntro.refl_tp _ _) := by
  dsimp only [happlyCubical]
  let Bπ := (U.{v, max u (v + 1)}).substWk (cylinder.π.app Γ) A (cylinder.π.app Γ ≫ A) rfl ≫ B
  let rf := UPath.polymorphicIdIntro.refl f hf
  have hrf : rf ≫ (U.{v, max u (v + 1)}).tp = UPath.Path f f hf hf :=
    UPath.polymorphicIdIntro.refl_tp f hf
  have hup : UPath.unpath f f hf hf rf hrf = cylinder.π.app Γ ≫ f :=
    UPath.unpath_path' f f (cylinder.π.app Γ ≫ f) (by rw [Category.assoc, hf])
      (by rw [← Category.assoc, cylinder.δ0_π'_app, Category.id_comp])
      (by rw [← Category.assoc, cylinder.δ1_π'_app, Category.id_comp])
  have hup_tp : UPath.unpath f f hf hf rf hrf ≫ (U.{v, max u (v + 1)}).tp = P.Pi Bπ :=
    (UPath.unpath_tp' f f hf hf rf hrf).trans (P.Pi_comp (cylinder.π.app Γ) A rfl B).symm
  have hun : P.unLam Bπ (UPath.unpath f f hf hf rf hrf) hup_tp =
      (U.{v, max u (v + 1)}).substWk (cylinder.π.app Γ) A (cylinder.π.app Γ ≫ A) rfl ≫
        P.unLam B f hf :=
    (polyPi_unLam_congr' P rfl hup hup_tp _).trans (P.unLam_comp (cylinder.π.app Γ) rfl f hf)
  have hq : swapInv A ≫ P.unLam Bπ (UPath.unpath f f hf hf rf hrf) hup_tp =
      cylinder.π.app ((U.{v, max u (v + 1)}).ext A) ≫ P.unLam B f hf := by
    rw [hun, swapInv_comp_substWk_assoc]
  exact polyPi_lam_congr' P rfl
    (path_congr hq _ (by rw [Category.assoc, P.unLam_tp B f hf])) _ _

/-- Strict left-inverse law: `happlyCubical (funext h) = h`. -/
theorem happlyCubical_funext {Γ : Ctx.{max u (v + 1)}}
    (P : PolymorphicPi (U.{v, max u (v + 1)}) (U.{v, max u (v + 1)}) (U.{v, max u (v + 1)}))
    {A : Γ ⟶ (U.{v, max u (v + 1)}).Ty}
    (B : (U.{v, max u (v + 1)}).ext A ⟶ (U.{v, max u (v + 1)}).Ty)
    {f g : Γ ⟶ (U.{v, max u (v + 1)}).Tm}
    (hf : f ≫ (U.{v, max u (v + 1)}).tp = P.Pi B)
    (hg : g ≫ (U.{v, max u (v + 1)}).tp = P.Pi B)
    (h : Γ ⟶ (U.{v, max u (v + 1)}).Tm)
    (hh : h ≫ (U.{v, max u (v + 1)}).tp =
      P.Pi (UPath.Path (P.unLam B f hf) (P.unLam B g hg)
        (P.unLam_tp B f hf) (P.unLam_tp B g hg))) :
    happlyCubical P B hf hg (funext P B hf hg h hh) (funext_tp P B hf hg h hh) = h := by
  dsimp only [happlyCubical]
  let Bπ := (U.{v, max u (v + 1)}).substWk (cylinder.π.app Γ) A (cylinder.π.app Γ ≫ A) rfl ≫ B
  let uh := UPath.unpath (P.unLam B f hf) (P.unLam B g hg)
    (P.unLam_tp B f hf) (P.unLam_tp B g hg) (P.unLam _ h hh) (P.unLam_tp _ h hh)
  let qfe := P.lam Bπ (swap A ≫ uh) (by rw [Category.assoc, UPath.unpath_tp', swap_comp_π_assoc])
  have hqfe_tp : qfe ≫ (U.{v, max u (v + 1)}).tp = cylinder.π.app Γ ≫ P.Pi B := by
    rw [P.lam_tp, ← P.Pi_comp (cylinder.π.app Γ) A rfl B]
  have hδ0 : cylinder.δ0.app Γ ≫ qfe = f := by
    dsimp only [qfe]
    rw [← P.lam_comp (cylinder.δ0.app Γ) (δ0_π_comp A)]
    refine (polyPi_lam_congr' P
      (by rw [← Category.assoc, substWk_δ0_comp_substWk_π, Category.id_comp])
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ uh) (substWk_δ0_comp_swap A)).trans (UPath.δ0_unpath' _ _ _ _ _ _)))
      _ (P.unLam_tp B f hf)).trans ?_
    exact P.lam_unLam B f hf
  have hδ1 : cylinder.δ1.app Γ ≫ qfe = g := by
    dsimp only [qfe]
    rw [← P.lam_comp (cylinder.δ1.app Γ) (δ1_π_comp A)]
    refine (polyPi_lam_congr' P
      (by rw [← Category.assoc, substWk_δ1_comp_substWk_π, Category.id_comp])
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ uh) (substWk_δ1_comp_swap A)).trans (UPath.δ1_unpath' _ _ _ _ _ _)))
      _ (P.unLam_tp B g hg)).trans ?_
    exact P.lam_unLam B g hg
  let ufe := UPath.unpath f g hf hg (funext P B hf hg h hh) (funext_tp P B hf hg h hh)
  have hufe_tp : ufe ≫ (U.{v, max u (v + 1)}).tp = P.Pi Bπ := by
    rw [UPath.unpath_tp', ← P.Pi_comp (cylinder.π.app Γ) A rfl B]
  have h1 : ufe = qfe := by
    dsimp only [ufe, funext]
    exact UPath.unpath_path' f g qfe hqfe_tp hδ0 hδ1
  have h2 : P.unLam Bπ ufe hufe_tp = swap A ≫ uh := by
    have hlam := P.unLam_lam Bπ (swap A ≫ uh)
      (by rw [Category.assoc, UPath.unpath_tp', swap_comp_π_assoc])
    exact (polyPi_unLam_congr' P rfl h1 hufe_tp _).trans hlam
  have h3 : swapInv A ≫ P.unLam Bπ ufe hufe_tp = uh := by
    rw [h2, swapInv_comp_swap_assoc]
  have hinner : UPath.path (A := B) (swapInv A ≫ P.unLam Bπ ufe hufe_tp)
      (by rw [Category.assoc, P.unLam_tp, swapInv_comp_substWk_assoc]) =
      P.unLam _ h hh :=
    (path_congr h3 _ _).trans
      (UPath.path_unpath' (P.unLam B f hf) (P.unLam B g hg)
        (P.unLam_tp B f hf) (P.unLam_tp B g hg) (P.unLam _ h hh) (P.unLam_tp _ h hh))
  exact (polyPi_lam_congr' P rfl hinner _ _).trans (P.lam_unLam _ h hh)

@[reassoc]
theorem swap_comp_I_map_substWk {Γ Δ : Ctx.{max u (v + 1)}} (σ : Δ ⟶ Γ)
    (A : Γ ⟶ (U.{v, max u (v + 1)}).Ty) :
    swap (σ ≫ A) ≫ cylinder.I.map ((U.{v, max u (v + 1)}).substWk σ A (σ ≫ A) rfl) =
      (U.{v, max u (v + 1)}).substWk (cylinder.I.map σ) (cylinder.π.app Γ ≫ A)
        (cylinder.π.app Δ ≫ σ ≫ A) (by rw [← Category.assoc, cyl_I_map_π, Category.assoc]) ≫
        swap A := by
  change (swap (σ ≫ A) ≫ cylinder.I.map ((U.{v, max u (v + 1)}).substWk σ A (σ ≫ A) rfl) :
      _ ⟶ Grpd.Interval ⊗ (U.{v, max u (v + 1)}).ext A) = _
  apply CartesianMonoidalCategory.hom_ext
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (swap (σ ≫ A) ≫ ·) (cyl_I_map_fst _)).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    dsimp only [swap]
    refine (lift_fst _ _).trans ?_
    refine Eq.trans ?_ (congrArg _ (lift_fst _ _)).symm
    exact ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ fst Grpd.Interval Γ) (substWk_disp _ _ _ _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg ((U.{v, max u (v + 1)}).disp _ ≫ ·)
          (cyl_I_map_fst σ))))).symm
  · refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    change swap (σ ≫ A) ≫ cylinder.I.map ((U.{v, max u (v + 1)}).substWk σ A (σ ≫ A) rfl) ≫
        cylinder.π.app ((U.{v, max u (v + 1)}).ext A) =
      (U.{v, max u (v + 1)}).substWk (cylinder.I.map σ) (cylinder.π.app Γ ≫ A)
        (cylinder.π.app Δ ≫ σ ≫ A) _ ≫ swap A ≫ cylinder.π.app ((U.{v, max u (v + 1)}).ext A)
    rw [cyl_I_map_π, swap_comp_π_assoc, swap_comp_π]
    apply ((U.{v, max u (v + 1)}).disp_pullback A).hom_ext
    · rw [Category.assoc, substWk_var, substWk_var, Category.assoc, substWk_var, substWk_var]
    · rw [Category.assoc, substWk_disp]
      refine (Category.assoc _ _ _).symm.trans ?_
      rw [substWk_disp]
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      rw [substWk_disp]
      refine Eq.trans ?_ (Category.assoc _ _ _)
      rw [substWk_disp, Category.assoc, ← cyl_I_map_π]
      exact (Category.assoc _ _ _).symm

@[reassoc]
theorem I_map_substWk_comp_swapInv {Γ Δ : Ctx.{max u (v + 1)}} (σ : Δ ⟶ Γ)
    (A : Γ ⟶ (U.{v, max u (v + 1)}).Ty) :
    cylinder.I.map ((U.{v, max u (v + 1)}).substWk σ A (σ ≫ A) rfl) ≫ swapInv A =
      swapInv (σ ≫ A) ≫
        (U.{v, max u (v + 1)}).substWk (cylinder.I.map σ) (cylinder.π.app Γ ≫ A)
          (cylinder.π.app Δ ≫ σ ≫ A) (by rw [← Category.assoc, cyl_I_map_π, Category.assoc]) := by
  calc
    cylinder.I.map ((U.{v, max u (v + 1)}).substWk σ A (σ ≫ A) rfl) ≫ swapInv A
      = (swapInv (σ ≫ A) ≫ swap (σ ≫ A)) ≫
          cylinder.I.map ((U.{v, max u (v + 1)}).substWk σ A (σ ≫ A) rfl) ≫ swapInv A := by
        rw [swapInv_comp_swap, Category.id_comp]
    _ = swapInv (σ ≫ A) ≫
          (swap (σ ≫ A) ≫ cylinder.I.map ((U.{v, max u (v + 1)}).substWk σ A (σ ≫ A) rfl)) ≫
            swapInv A := by
        simp only [Category.assoc]
    _ = swapInv (σ ≫ A) ≫
          (U.{v, max u (v + 1)}).substWk (cylinder.I.map σ) (cylinder.π.app Γ ≫ A)
            (cylinder.π.app Δ ≫ σ ≫ A) (by rw [← Category.assoc, cyl_I_map_π, Category.assoc]) ≫
            (swap A ≫ swapInv A) := by
        rw [swap_comp_I_map_substWk, Category.assoc]
    _ = _ := by
        rw [swap_comp_swapInv, Category.comp_id]

private lemma Path_congr {Γ : Ctx.{max u (v + 1)}}
    {A A' : Γ ⟶ (U.{v, max u (v + 1)}).Ty} (hA : A = A')
    {a0 a0' a1 a1' : Γ ⟶ (U.{v, max u (v + 1)}).Tm} (h0 : a0 = a0') (h1 : a1 = a1')
    (ha0 : a0 ≫ (U.{v, max u (v + 1)}).tp = A) (ha1 : a1 ≫ (U.{v, max u (v + 1)}).tp = A)
    (ha0' : a0' ≫ (U.{v, max u (v + 1)}).tp = A') (ha1' : a1' ≫ (U.{v, max u (v + 1)}).tp = A') :
    UPath.Path a0 a1 ha0 ha1 = UPath.Path a0' a1' ha0' ha1' := by
  subst hA h0 h1; rfl

private lemma unpath_congr {Γ : Ctx.{max u (v + 1)}}
    {A A' : Γ ⟶ (U.{v, max u (v + 1)}).Ty} (hA : A = A')
    {a0 a0' a1 a1' p p' : Γ ⟶ (U.{v, max u (v + 1)}).Tm}
    (h0 : a0 = a0') (h1 : a1 = a1') (hp : p = p')
    (ha0 : a0 ≫ (U.{v, max u (v + 1)}).tp = A) (ha1 : a1 ≫ (U.{v, max u (v + 1)}).tp = A)
    (hp_tp : p ≫ (U.{v, max u (v + 1)}).tp = UPath.Path a0 a1 ha0 ha1)
    (ha0' : a0' ≫ (U.{v, max u (v + 1)}).tp = A') (ha1' : a1' ≫ (U.{v, max u (v + 1)}).tp = A')
    (hp'_tp : p' ≫ (U.{v, max u (v + 1)}).tp = UPath.Path a0' a1' ha0' ha1') :
    UPath.unpath a0 a1 ha0 ha1 p hp_tp = UPath.unpath a0' a1' ha0' ha1' p' hp'_tp := by
  subst hA h0 h1 hp; rfl

private lemma substWk_I_map_comp_substWk_π {Γ Δ : Ctx.{max u (v + 1)}} (σ : Δ ⟶ Γ)
    (A : Γ ⟶ (U.{v, max u (v + 1)}).Ty) :
    (U.{v, max u (v + 1)}).substWk (cylinder.I.map σ) (cylinder.π.app Γ ≫ A)
      (cylinder.π.app Δ ≫ σ ≫ A) (by rw [← Category.assoc, cyl_I_map_π, Category.assoc]) ≫
      (U.{v, max u (v + 1)}).substWk (cylinder.π.app Γ) A (cylinder.π.app Γ ≫ A) rfl =
      (U.{v, max u (v + 1)}).substWk (cylinder.π.app Δ) (σ ≫ A) (cylinder.π.app Δ ≫ σ ≫ A) rfl ≫
      (U.{v, max u (v + 1)}).substWk σ A (σ ≫ A) rfl := by
  apply ((U.{v, max u (v + 1)}).disp_pullback A).hom_ext
  · rw [Category.assoc, substWk_var, substWk_var, Category.assoc, substWk_var, substWk_var]
  · rw [Category.assoc, substWk_disp]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [substWk_disp]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [substWk_disp]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [substWk_disp, Category.assoc, ← cyl_I_map_π]
    exact (Category.assoc _ _ _).symm

/-- Naturality of `UFunext.funext` under context morphisms `σ : Δ ⟶ Γ`. -/
theorem funext_comp {Γ Δ : Ctx.{max u (v + 1)}} (σ : Δ ⟶ Γ)
    (P : PolymorphicPi (U.{v, max u (v + 1)}) (U.{v, max u (v + 1)}) (U.{v, max u (v + 1)}))
    {A : Γ ⟶ (U.{v, max u (v + 1)}).Ty}
    (B : (U.{v, max u (v + 1)}).ext A ⟶ (U.{v, max u (v + 1)}).Ty)
    {f g : Γ ⟶ (U.{v, max u (v + 1)}).Tm}
    (hf : f ≫ (U.{v, max u (v + 1)}).tp = P.Pi B)
    (hg : g ≫ (U.{v, max u (v + 1)}).tp = P.Pi B)
    (h : Γ ⟶ (U.{v, max u (v + 1)}).Tm)
    (hh : h ≫ (U.{v, max u (v + 1)}).tp =
      P.Pi (UPath.Path (P.unLam B f hf) (P.unLam B g hg)
        (P.unLam_tp B f hf) (P.unLam_tp B g hg))) :
    σ ≫ funext P B hf hg h hh =
      funext P ((U.{v, max u (v + 1)}).substWk σ A (σ ≫ A) rfl ≫ B) (f := σ ≫ f) (g := σ ≫ g)
        (by rw [Category.assoc, hf, ← P.Pi_comp σ A rfl B])
        (by rw [Category.assoc, hg, ← P.Pi_comp σ A rfl B])
        (σ ≫ h)
        (by
          rw [Category.assoc, hh, ← P.Pi_comp σ A rfl]
          congr 1
          rw [← UPath.Path_comp]
          exact Path_congr rfl (P.unLam_comp σ rfl f hf).symm (P.unLam_comp σ rfl g hg).symm _ _ _ _) := by
  dsimp only [funext]
  have hPi : σ ≫ P.Pi B = P.Pi ((U.{v, max u (v + 1)}).substWk σ A (σ ≫ A) rfl ≫ B) :=
    (P.Pi_comp σ A rfl B).symm
  refine (UPath.path_comp σ _ _).symm.trans ?_
  have hB : (U.{v, max u (v + 1)}).substWk (cylinder.I.map σ) (cylinder.π.app Γ ≫ A)
      (cylinder.π.app Δ ≫ σ ≫ A) (by rw [← Category.assoc, cyl_I_map_π, Category.assoc]) ≫
      (U.{v, max u (v + 1)}).substWk (cylinder.π.app Γ) A (cylinder.π.app Γ ≫ A) rfl ≫ B =
      (U.{v, max u (v + 1)}).substWk (cylinder.π.app Δ) (σ ≫ A) (cylinder.π.app Δ ≫ σ ≫ A) rfl ≫
      (U.{v, max u (v + 1)}).substWk σ A (σ ≫ A) rfl ≫ B := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ B) (substWk_I_map_comp_substWk_π σ A)).trans ?_
    exact Category.assoc _ _ _
  have hpath_eq : ∀ {A' : Δ ⟶ (U.{v, max u (v + 1)}).Ty} (hA : σ ≫ P.Pi B = A')
      {p p' : cylinder.I.obj Δ ⟶ (U.{v, max u (v + 1)}).Tm} (hp : p = p')
      (hp_tp : p ≫ (U.{v, max u (v + 1)}).tp = cylinder.π.app Δ ≫ σ ≫ P.Pi B)
      (hp'_tp : p' ≫ (U.{v, max u (v + 1)}).tp = cylinder.π.app Δ ≫ A'),
      UPath.path (A := σ ≫ P.Pi B) p hp_tp = UPath.path (A := A') p' hp'_tp := by
    intro A' hA p p' hp hp_tp hp'_tp
    subst hA hp; rfl
  refine hpath_eq hPi ?_ _ _
  refine (P.lam_comp (cylinder.I.map σ) (by rw [← Category.assoc, cyl_I_map_π, Category.assoc]) _ _ _).symm.trans ?_
  refine polyPi_lam_congr' P hB ?_ _ _
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (swap_comp_I_map_substWk σ A).symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine congrArg (swap (σ ≫ A) ≫ ·) ?_
  refine (UPath.unpath_comp ((U.{v, max u (v + 1)}).substWk σ A (σ ≫ A) rfl) _ _ _ _ _ _).symm.trans ?_
  have hP : (U.{v, max u (v + 1)}).substWk σ A (σ ≫ A) rfl ≫
      UPath.Path (P.unLam B f hf) (P.unLam B g hg) (P.unLam_tp B f hf) (P.unLam_tp B g hg) =
      UPath.Path
        (P.unLam ((U.{v, max u (v + 1)}).substWk σ A (σ ≫ A) rfl ≫ B) (σ ≫ f)
          (by rw [Category.assoc, hf, ← P.Pi_comp σ A rfl B]))
        (P.unLam ((U.{v, max u (v + 1)}).substWk σ A (σ ≫ A) rfl ≫ B) (σ ≫ g)
          (by rw [Category.assoc, hg, ← P.Pi_comp σ A rfl B]))
        (P.unLam_tp _ _ _) (P.unLam_tp _ _ _) :=
    (UPath.Path_comp _ _ _ _ _).symm.trans
      (Path_congr rfl (P.unLam_comp σ rfl f hf).symm (P.unLam_comp σ rfl g hg).symm _ _ _ _)
  have hun : (U.{v, max u (v + 1)}).substWk σ A (σ ≫ A) rfl ≫ P.unLam _ h hh =
      P.unLam
        (UPath.Path
          (P.unLam ((U.{v, max u (v + 1)}).substWk σ A (σ ≫ A) rfl ≫ B) (σ ≫ f)
            (by rw [Category.assoc, hf, ← P.Pi_comp σ A rfl B]))
          (P.unLam ((U.{v, max u (v + 1)}).substWk σ A (σ ≫ A) rfl ≫ B) (σ ≫ g)
            (by rw [Category.assoc, hg, ← P.Pi_comp σ A rfl B]))
          (P.unLam_tp _ _ _) (P.unLam_tp _ _ _))
        (σ ≫ h)
        (by rw [Category.assoc, hh, ← P.Pi_comp σ A rfl, hP]) :=
    (P.unLam_comp σ rfl h hh).symm.trans (polyPi_unLam_congr' P hP rfl _ _)
  exact unpath_congr rfl (P.unLam_comp σ rfl f hf).symm (P.unLam_comp σ rfl g hg).symm hun _ _ _ _ _ _

/-- Naturality of `UFunext.happlyCubical` under context morphisms `σ : Δ ⟶ Γ`. -/
theorem happlyCubical_comp {Γ Δ : Ctx.{max u (v + 1)}} (σ : Δ ⟶ Γ)
    (P : PolymorphicPi (U.{v, max u (v + 1)}) (U.{v, max u (v + 1)}) (U.{v, max u (v + 1)}))
    {A : Γ ⟶ (U.{v, max u (v + 1)}).Ty}
    (B : (U.{v, max u (v + 1)}).ext A ⟶ (U.{v, max u (v + 1)}).Ty)
    {f g : Γ ⟶ (U.{v, max u (v + 1)}).Tm}
    (hf : f ≫ (U.{v, max u (v + 1)}).tp = P.Pi B)
    (hg : g ≫ (U.{v, max u (v + 1)}).tp = P.Pi B)
    (p : Γ ⟶ (U.{v, max u (v + 1)}).Tm)
    (hp : p ≫ (U.{v, max u (v + 1)}).tp = UPath.Path f g hf hg) :
    σ ≫ happlyCubical P B hf hg p hp =
      happlyCubical P ((U.{v, max u (v + 1)}).substWk σ A (σ ≫ A) rfl ≫ B) (f := σ ≫ f) (g := σ ≫ g)
        (by rw [Category.assoc, hf, ← P.Pi_comp σ A rfl B])
        (by rw [Category.assoc, hg, ← P.Pi_comp σ A rfl B])
        (σ ≫ p)
        (by
          rw [Category.assoc, hp, ← UPath.Path_comp]
          exact Path_congr (P.Pi_comp σ A rfl B).symm rfl rfl _ _ _ _) := by
  dsimp only [happlyCubical]
  rw [← P.lam_comp σ rfl]
  have hP : (U.{v, max u (v + 1)}).substWk σ A (σ ≫ A) rfl ≫
      UPath.Path (P.unLam B f hf) (P.unLam B g hg) (P.unLam_tp B f hf) (P.unLam_tp B g hg) =
      UPath.Path
        (P.unLam ((U.{v, max u (v + 1)}).substWk σ A (σ ≫ A) rfl ≫ B) (σ ≫ f)
          (by rw [Category.assoc, hf, ← P.Pi_comp σ A rfl B]))
        (P.unLam ((U.{v, max u (v + 1)}).substWk σ A (σ ≫ A) rfl ≫ B) (σ ≫ g)
          (by rw [Category.assoc, hg, ← P.Pi_comp σ A rfl B]))
        (P.unLam_tp _ _ _) (P.unLam_tp _ _ _) := by
    rw [← UPath.Path_comp]
    exact Path_congr rfl (P.unLam_comp σ rfl f hf).symm (P.unLam_comp σ rfl g hg).symm _ _ _ _
  refine polyPi_lam_congr' P hP ?_ _ _
  rw [← UPath.path_comp]
  apply path_congr
  rw [I_map_substWk_comp_swapInv_assoc]
  congr 1
  rw [← P.unLam_comp (cylinder.I.map σ) (by rw [← Category.assoc, cyl_I_map_π, Category.assoc])]
  have hB : (U.{v, max u (v + 1)}).substWk (cylinder.I.map σ) (cylinder.π.app Γ ≫ A)
      (cylinder.π.app Δ ≫ σ ≫ A) (by rw [← Category.assoc, cyl_I_map_π, Category.assoc]) ≫
      (U.{v, max u (v + 1)}).substWk (cylinder.π.app Γ) A (cylinder.π.app Γ ≫ A) rfl ≫ B =
      (U.{v, max u (v + 1)}).substWk (cylinder.π.app Δ) (σ ≫ A) (cylinder.π.app Δ ≫ σ ≫ A) rfl ≫
      (U.{v, max u (v + 1)}).substWk σ A (σ ≫ A) rfl ≫ B := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ B) (substWk_I_map_comp_substWk_π σ A)).trans ?_
    exact Category.assoc _ _ _
  refine polyPi_unLam_congr' P hB ?_ _ _
  exact (UPath.unpath_comp σ f g hf hg p hp).symm.trans
    (unpath_congr (P.Pi_comp σ A rfl B).symm rfl rfl rfl _ _ _ _ _ _)

end UFunext

end GroupoidModel
