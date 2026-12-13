module

public import HoTTLean.Groupoids.UHom
public import HoTTLean.Groupoids.FiniteTypes
public import HoTTLean.Groupoids.NatType
public import HoTTLean.Model.Unstructured.Interpretation

/-!
# Function Extensionality in `GroupoidModel`

Using the cubical/interval path-type structure `UPath : U.PathType cylinder`
and the `PolymorphicPi` structure `UMonomorphicPi` on `GroupoidModel.U.{v}`,
we construct a completely categorical, `sorry`-free proof of function extensionality:

Given `A : Γ ⟶ U.Ty`, `B : U.ext A ⟶ U.Ty`, `f g : Γ ⟶ U.Tm` of type `Pi B`, and
`h : Γ ⟶ U.Tm` of type `Pi (Id (unLam f) (unLam g))` (i.e. `∀ a : A, Id (B a) (f a) (g a)`),
we obtain `UFunext.funext ... : Γ ⟶ U.Tm` of type `Id f g` by:
1. `unLam h : U.ext A ⟶ U.Tm` of type `Id (unLam f) (unLam g)`
2. `unpath (unLam h) : I × U.ext A ⟶ U.Tm` of type `π ≫ B`
3. precomposing with `swap : U.ext (π ≫ A) ⟶ I × U.ext A`
4. `lam : I × Γ ⟶ U.Tm` of type `Pi (substWk π A ≫ B) = π ≫ Pi B`
5. `path : Γ ⟶ U.Tm` of type `Id (Pi B) f g`.
-/

@[expose] public section

universe v u

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Model.UnstructuredUniverse

namespace GroupoidModel

namespace UFunext

private lemma cyl_π_eq_snd (X : Ctx.{u}) :
    cylinder.π.app X = snd Grpd.Interval X := rfl

private lemma cyl_δ0_comp_fst (X : Ctx.{u}) :
    cylinder.δ0.app X ≫ fst Grpd.Interval X = toUnit X ≫ Grpd.δ0 := rfl

private lemma cyl_δ1_comp_fst (X : Ctx.{u}) :
    cylinder.δ1.app X ≫ fst Grpd.Interval X = toUnit X ≫ Grpd.δ1 := rfl

lemma δ0_π_comp {Γ : Ctx.{u}} {X : Ctx.{u}} (A : Γ ⟶ X) :
    cylinder.δ0.app Γ ≫ cylinder.π.app Γ ≫ A = A := by
  rw [← Category.assoc, cylinder.δ0_π'_app, Category.id_comp]

lemma δ1_π_comp {Γ : Ctx.{u}} {X : Ctx.{u}} (A : Γ ⟶ X) :
    cylinder.δ1.app Γ ≫ cylinder.π.app Γ ≫ A = A := by
  rw [← Category.assoc, cylinder.δ1_π'_app, Category.id_comp]

/-- Canonical swap morphism `ext (π ≫ A) ⟶ I × ext A` for `GroupoidModel.cylinder`. -/
def swap {Γ : Ctx.{max u (v + 1)}} (A : Γ ⟶ (U.{v, max u (v + 1)}).Ty) :
    (U.{v, max u (v + 1)}).ext (cylinder.π.app Γ ≫ A) ⟶
      cylinder.I.obj ((U.{v, max u (v + 1)}).ext A) :=
  CartesianMonoidalCategory.lift
    ((U.{v, max u (v + 1)}).disp (cylinder.π.app Γ ≫ A) ≫ fst Grpd.Interval Γ)
    ((U.{v, max u (v + 1)}).substWk (cylinder.π.app Γ) A (cylinder.π.app Γ ≫ A) rfl)

@[reassoc (attr := simp)]
theorem swap_comp_π {Γ : Ctx.{max u (v + 1)}} (A : Γ ⟶ (U.{v, max u (v + 1)}).Ty) :
    swap A ≫ cylinder.π.app ((U.{v, max u (v + 1)}).ext A) =
      (U.{v, max u (v + 1)}).substWk (cylinder.π.app Γ) A (cylinder.π.app Γ ≫ A) rfl := by
  have h := cyl_π_eq_snd ((U.{v, max u (v + 1)}).ext A)
  change swap A ≫ cylinder.π.app _ = _
  rw [h]
  exact lift_snd _ _

@[reassoc (attr := simp)]
theorem substWk_δ0_comp_swap {Γ : Ctx.{max u (v + 1)}} (A : Γ ⟶ (U.{v, max u (v + 1)}).Ty) :
    (U.{v, max u (v + 1)}).substWk (cylinder.δ0.app Γ) (cylinder.π.app Γ ≫ A) A (δ0_π_comp A) ≫
        swap A =
      cylinder.δ0.app ((U.{v, max u (v + 1)}).ext A) := by
  change ((U.{v, max u (v + 1)}).substWk (cylinder.δ0.app Γ) (cylinder.π.app Γ ≫ A) A (δ0_π_comp A) ≫
      swap A : (U.{v, max u (v + 1)}).ext A ⟶ Grpd.Interval ⊗ (U.{v, max u (v + 1)}).ext A) =
    cylinder.δ0.app _
  apply CartesianMonoidalCategory.hom_ext
  · dsimp only [swap]
    rw [Category.assoc, lift_fst]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [substWk_disp]
    refine (Category.assoc _ _ _).trans ?_
    rw [cyl_δ0_comp_fst]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Grpd.δ0) (toUnit_unique _ _)).trans (cyl_δ0_comp_fst _).symm)
  · dsimp only [swap]
    rw [Category.assoc, lift_snd, ← cyl_π_eq_snd]
    refine Eq.trans ?_ (cylinder.δ0_π'_app ((U.{v, max u (v + 1)}).ext A)).symm
    apply ((U.{v, max u (v + 1)}).disp_pullback A).hom_ext
    · rw [Category.assoc, substWk_var, substWk_var]; rfl
    · rw [Category.assoc, substWk_disp, ← Category.assoc, substWk_disp, Category.assoc,
        cylinder.δ0_π'_app, Category.comp_id]; rfl

@[reassoc (attr := simp)]
theorem substWk_δ1_comp_swap {Γ : Ctx.{max u (v + 1)}} (A : Γ ⟶ (U.{v, max u (v + 1)}).Ty) :
    (U.{v, max u (v + 1)}).substWk (cylinder.δ1.app Γ) (cylinder.π.app Γ ≫ A) A (δ1_π_comp A) ≫
        swap A =
      cylinder.δ1.app ((U.{v, max u (v + 1)}).ext A) := by
  change ((U.{v, max u (v + 1)}).substWk (cylinder.δ1.app Γ) (cylinder.π.app Γ ≫ A) A (δ1_π_comp A) ≫
      swap A : (U.{v, max u (v + 1)}).ext A ⟶ Grpd.Interval ⊗ (U.{v, max u (v + 1)}).ext A) =
    cylinder.δ1.app _
  apply CartesianMonoidalCategory.hom_ext
  · dsimp only [swap]
    rw [Category.assoc, lift_fst]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [substWk_disp]
    refine (Category.assoc _ _ _).trans ?_
    rw [cyl_δ1_comp_fst]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Grpd.δ1) (toUnit_unique _ _)).trans (cyl_δ1_comp_fst _).symm)
  · dsimp only [swap]
    rw [Category.assoc, lift_snd, ← cyl_π_eq_snd]
    refine Eq.trans ?_ (cylinder.δ1_π'_app ((U.{v, max u (v + 1)}).ext A)).symm
    apply ((U.{v, max u (v + 1)}).disp_pullback A).hom_ext
    · rw [Category.assoc, substWk_var, substWk_var]; rfl
    · rw [Category.assoc, substWk_disp, ← Category.assoc, substWk_disp, Category.assoc,
        cylinder.δ1_π'_app, Category.comp_id]; rfl

private lemma polyPi_lam_congr {U : Model.UnstructuredUniverse Ctx.{u}}
    (P : PolymorphicPi U U U) {Γ : Ctx.{u}} {A : Γ ⟶ U.Ty}
    {B B' : U.ext A ⟶ U.Ty} (hB : B = B') {b b' : U.ext A ⟶ U.Tm} (hb : b = b')
    (hb_tp : b ≫ U.tp = B) (hb'_tp : b' ≫ U.tp = B') :
    P.lam B b hb_tp = P.lam B' b' hb'_tp := by
  subst hB hb; rfl

/-- Semantic function extensionality in `GroupoidModel.U.{v}` for any monomorphic `Pi` structure `P`:
from a pointwise path `h : ∀ a : A, Id (B a) (f a) (g a)`, construct a path
`funext ... : Id (Pi B) f g`. -/
def funext {Γ : Ctx.{max u (v + 1)}}
    (P : PolymorphicPi (U.{v, max u (v + 1)}) (U.{v, max u (v + 1)}) (U.{v, max u (v + 1)}))
    {A : Γ ⟶ (U.{v, max u (v + 1)}).Ty}
    (B : (U.{v, max u (v + 1)}).ext A ⟶ (U.{v, max u (v + 1)}).Ty)
    {f g : Γ ⟶ (U.{v, max u (v + 1)}).Tm}
    (hf : f ≫ (U.{v, max u (v + 1)}).tp = P.Pi B)
    (hg : g ≫ (U.{v, max u (v + 1)}).tp = P.Pi B)
    (h : Γ ⟶ (U.{v, max u (v + 1)}).Tm)
    (hh : h ≫ (U.{v, max u (v + 1)}).tp =
      P.Pi (UPath.Path
        (P.unLam B f hf) (P.unLam B g hg)
        (P.unLam_tp B f hf) (P.unLam_tp B g hg))) :
    Γ ⟶ (U.{v, max u (v + 1)}).Tm :=
  let h' := P.unLam _ h hh
  let p := UPath.unpath (P.unLam B f hf) (P.unLam B g hg)
    (P.unLam_tp B f hf) (P.unLam_tp B g hg)
    h' (P.unLam_tp _ h hh)
  let q := swap A ≫ p
  have hq_tp : q ≫ (U.{v, max u (v + 1)}).tp =
      (U.{v, max u (v + 1)}).substWk (cylinder.π.app Γ) A (cylinder.π.app Γ ≫ A) rfl ≫ B := by
    dsimp only [q]
    rw [Category.assoc, UPath.unpath_tp', swap_comp_π_assoc]
  let f' := P.lam _ q hq_tp
  UPath.path (A := P.Pi B) f' <| by
    dsimp only [f']
    rw [P.lam_tp, P.Pi_comp]

theorem funext_tp {Γ : Ctx.{max u (v + 1)}}
    (P : PolymorphicPi (U.{v, max u (v + 1)}) (U.{v, max u (v + 1)}) (U.{v, max u (v + 1)}))
    {A : Γ ⟶ (U.{v, max u (v + 1)}).Ty}
    (B : (U.{v, max u (v + 1)}).ext A ⟶ (U.{v, max u (v + 1)}).Ty)
    {f g : Γ ⟶ (U.{v, max u (v + 1)}).Tm}
    (hf : f ≫ (U.{v, max u (v + 1)}).tp = P.Pi B)
    (hg : g ≫ (U.{v, max u (v + 1)}).tp = P.Pi B)
    (h : Γ ⟶ (U.{v, max u (v + 1)}).Tm)
    (hh : h ≫ (U.{v, max u (v + 1)}).tp =
      P.Pi (UPath.Path
        (P.unLam B f hf) (P.unLam B g hg)
        (P.unLam_tp B f hf) (P.unLam_tp B g hg))) :
    funext P B hf hg h hh ≫ (U.{v, max u (v + 1)}).tp = UPath.Path f g hf hg := by
  dsimp only [funext]
  set p := UPath.unpath (P.unLam B f hf) (P.unLam B g hg)
    (P.unLam_tp B f hf) (P.unLam_tp B g hg)
    (P.unLam _ h hh) (P.unLam_tp _ h hh)
  have hq_tp : (swap A ≫ p) ≫ (U.{v, max u (v + 1)}).tp =
      (U.{v, max u (v + 1)}).substWk (cylinder.π.app Γ) A (cylinder.π.app Γ ≫ A) rfl ≫ B := by
    rw [Category.assoc, UPath.unpath_tp', swap_comp_π_assoc]
  have hB0 : (U.{v, max u (v + 1)}).substWk (cylinder.δ0.app Γ) (cylinder.π.app Γ ≫ A) A (δ0_π_comp A) ≫
      (U.{v, max u (v + 1)}).substWk (cylinder.π.app Γ) A (cylinder.π.app Γ ≫ A) rfl ≫ B = B := by
    rw [← swap_comp_π, ← Category.assoc, ← Category.assoc, substWk_δ0_comp_swap,
      cylinder.δ0_π'_app]
    rfl
  have hB1 : (U.{v, max u (v + 1)}).substWk (cylinder.δ1.app Γ) (cylinder.π.app Γ ≫ A) A (δ1_π_comp A) ≫
      (U.{v, max u (v + 1)}).substWk (cylinder.π.app Γ) A (cylinder.π.app Γ ≫ A) rfl ≫ B = B := by
    rw [← swap_comp_π, ← Category.assoc, ← Category.assoc, substWk_δ1_comp_swap,
      cylinder.δ1_π'_app]
    rfl
  have hb0 : (U.{v, max u (v + 1)}).substWk (cylinder.δ0.app Γ) (cylinder.π.app Γ ≫ A) A (δ0_π_comp A) ≫
      swap A ≫ p = P.unLam B f hf := by
    rw [← Category.assoc, substWk_δ0_comp_swap, UPath.δ0_unpath']
  have hb1 : (U.{v, max u (v + 1)}).substWk (cylinder.δ1.app Γ) (cylinder.π.app Γ ≫ A) A (δ1_π_comp A) ≫
      swap A ≫ p = P.unLam B g hg := by
    rw [← Category.assoc, substWk_δ1_comp_swap, UPath.δ1_unpath']
  have hδ0 : cylinder.δ0.app Γ ≫
      P.lam ((U.{v, max u (v + 1)}).substWk (cylinder.π.app Γ) A _ rfl ≫ B)
        (swap A ≫ p) hq_tp = f := by
    rw [← P.lam_comp (cylinder.δ0.app Γ) (δ0_π_comp A)]
    exact (polyPi_lam_congr P hB0 hb0 _ (P.unLam_tp B f hf)).trans (P.lam_unLam B f hf)
  have hδ1 : cylinder.δ1.app Γ ≫
      P.lam ((U.{v, max u (v + 1)}).substWk (cylinder.π.app Γ) A _ rfl ≫ B)
        (swap A ≫ p) hq_tp = g := by
    rw [← P.lam_comp (cylinder.δ1.app Γ) (δ1_π_comp A)]
    exact (polyPi_lam_congr P hB1 hb1 _ (P.unLam_tp B g hg)).trans (P.lam_unLam B g hg)
  exact UPath.path_tp f g _ _ hδ0 hδ1

end UFunext

/-! ## Closed semantic witness for `funext` in `GroupoidModel.uHomSeq` -/

section FunextWitness

open ChosenTerminal

/-- The syntactic normal-form type of level-0 function extensionality:
`∀ (A : Type) (B : A → Type) (f g : (a : A) → B a), (∀ a, Id (B a) (f a) (g a)) → Id ((a : A) → B a) f g`. -/
def funextExpr (χ : Type*) : SynthLean.Expr χ :=
  .pi 1 1 (.univ 0) <|
    .pi 1 0 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) <|
      .pi 0 0 (.pi 0 0 (.el (.bvar 1)) (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0)))) <|
        .pi 0 0 (.pi 0 0 (.el (.bvar 2)) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0)))) <|
          .pi 0 0 (.pi 0 0 (.el (.bvar 3))
              (.Id (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0)))
                (.app 0 (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) (.bvar 2) (.bvar 0))
                (.app 0 (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) (.bvar 1) (.bvar 0)))) <|
            .Id (.pi 0 0 (.el (.bvar 4)) (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))))
              (.bvar 2) (.bvar 1)

private lemma sec_var_comp_substWk_disp {U : Model.UnstructuredUniverse Ctx.{4}}
    {Γ : Ctx.{4}} (A : Γ ⟶ U.Ty) :
    U.sec (U.disp A ≫ A) (U.var A) (U.var_tp A) ≫ U.substWk (U.disp A) A (U.disp A ≫ A) rfl =
      𝟙 (U.ext A) := by
  apply (U.disp_pullback A).hom_ext
  · rw [Category.assoc, substWk_var, sec_var, Category.id_comp]
  · rw [Category.assoc, substWk_disp, ← Category.assoc, sec_disp, Category.id_comp]

private lemma app_disp_var_eq_unLam
    {U V W : Model.UnstructuredUniverse Ctx.{4}} (P : PolymorphicPi U V W)
    {Γ : Ctx.{4}} {A : Γ ⟶ U.Ty} (B : U.ext A ⟶ V.Ty)
    (f : Γ ⟶ W.Tm) (hf : f ≫ W.tp = P.Pi B) :
    P.app (U.substWk (U.disp A) A (U.disp A ≫ A) rfl ≫ B)
      (U.disp A ≫ f) (by rw [Category.assoc, hf, ← P.Pi_comp])
      (U.var A) (U.var_tp A) = P.unLam B f hf := by
  dsimp only [PolymorphicPi.app]
  rw [P.unLam_comp, ← Category.assoc, sec_var_comp_substWk_disp, Category.id_comp]

/-- Function extensionality directly in `uHomSeq[0]`. -/
def uHomSeq_funext_zero {Γ : Ctx.{4}}
    {A : Γ ⟶ uHomSeq[0].Ty} (B : uHomSeq[0].ext A ⟶ uHomSeq[0].Ty)
    {f g : Γ ⟶ uHomSeq[0].Tm}
    (hf : f ≫ uHomSeq[0].tp = (uHomSeq.polyPi 0 0).Pi B)
    (hg : g ≫ uHomSeq[0].tp = (uHomSeq.polyPi 0 0).Pi B)
    (h : Γ ⟶ uHomSeq[0].Tm)
    (hh : h ≫ uHomSeq[0].tp =
      (uHomSeq.polyPi 0 0).Pi ((uHomSeq.idIntro 0).Id
        ((uHomSeq.polyPi 0 0).unLam B f hf) ((uHomSeq.polyPi 0 0).unLam B g hg)
        ((uHomSeq.polyPi 0 0).unLam_tp B f hf) ((uHomSeq.polyPi 0 0).unLam_tp B g hg))) :
    Γ ⟶ uHomSeq[0].Tm :=
  UFunext.funext.{0, 4} (uHomSeq.polyPi 0 0) B hf hg h hh

theorem uHomSeq_funext_zero_tp {Γ : Ctx.{4}}
    {A : Γ ⟶ uHomSeq[0].Ty} (B : uHomSeq[0].ext A ⟶ uHomSeq[0].Ty)
    {f g : Γ ⟶ uHomSeq[0].Tm}
    (hf : f ≫ uHomSeq[0].tp = (uHomSeq.polyPi 0 0).Pi B)
    (hg : g ≫ uHomSeq[0].tp = (uHomSeq.polyPi 0 0).Pi B)
    (h : Γ ⟶ uHomSeq[0].Tm)
    (hh : h ≫ uHomSeq[0].tp =
      (uHomSeq.polyPi 0 0).Pi ((uHomSeq.idIntro 0).Id
        ((uHomSeq.polyPi 0 0).unLam B f hf) ((uHomSeq.polyPi 0 0).unLam B g hg)
        ((uHomSeq.polyPi 0 0).unLam_tp B f hf) ((uHomSeq.polyPi 0 0).unLam_tp B g hg))) :
    uHomSeq_funext_zero B hf hg h hh ≫ uHomSeq[0].tp =
      (uHomSeq.idIntro 0).Id f g hf hg :=
  UFunext.funext_tp.{0, 4} (uHomSeq.polyPi 0 0) B hf hg h hh

namespace FunextCtx

abbrev Γ₀ : uHomSeq.CObj := uHomSeq.nilCObj
abbrev A₀ : Γ₀.1 ⟶ uHomSeq[1].Ty := (uHomSeq.homSucc 0).wkU Γ₀.1

abbrev Γ₁ : uHomSeq.CObj := Γ₀.snoc (by get_elem_tactic) A₀
abbrev vA₁ : Γ₁.1 ⟶ uHomSeq[1].Tm := uHomSeq[1].var A₀
lemma vA₁_tp : vA₁ ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Γ₁.1 :=
  (uHomSeq[1].var_tp A₀).trans ((uHomSeq.homSucc 0).comp_wkU _)
abbrev A₁ : Γ₁.1 ⟶ uHomSeq[0].Ty := uHomSeq.el (by get_elem_tactic) vA₁ vA₁_tp

abbrev Γ₁A : uHomSeq.CObj := Γ₁.snoc (by get_elem_tactic) A₁
abbrev U₁A : Γ₁A.1 ⟶ uHomSeq[1].Ty := (uHomSeq.homSucc 0).wkU Γ₁A.1
abbrev Bty₁ : Γ₁.1 ⟶ uHomSeq[1].Ty := (uHomSeq.polyPi 0 1).Pi U₁A

abbrev Γ₂ : uHomSeq.CObj := Γ₁.snoc (by get_elem_tactic) Bty₁
abbrev d₂ : Γ₂.1 ⟶ Γ₁.1 := uHomSeq[1].disp Bty₁
abbrev vB₂ : Γ₂.1 ⟶ uHomSeq[1].Tm := uHomSeq[1].var Bty₁
abbrev A₂ : Γ₂.1 ⟶ uHomSeq[0].Ty := d₂ ≫ A₁
abbrev Γ₂A : uHomSeq.CObj := Γ₂.snoc (by get_elem_tactic) A₂
abbrev U₂A : Γ₂A.1 ⟶ uHomSeq[1].Ty := (uHomSeq.homSucc 0).wkU Γ₂A.1

lemma vB₂_tp : vB₂ ≫ uHomSeq[1].tp = (uHomSeq.polyPi 0 1).Pi U₂A := by
  have h1 : vB₂ ≫ uHomSeq[1].tp = d₂ ≫ Bty₁ := uHomSeq[1].var_tp Bty₁
  have h2 : uHomSeq[0].substWk d₂ A₁ A₂ rfl ≫ U₁A = U₂A := (uHomSeq.homSucc 0).comp_wkU _
  rw [h1, ← (uHomSeq.polyPi 0 1).Pi_comp d₂ A₁ rfl U₁A, h2]

abbrev b₂ : Γ₂A.1 ⟶ uHomSeq[1].Tm := (uHomSeq.polyPi 0 1).unLam U₂A vB₂ vB₂_tp
lemma b₂_tp : b₂ ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Γ₂A.1 :=
  (uHomSeq.polyPi 0 1).unLam_tp U₂A vB₂ vB₂_tp
def B₂ : Γ₂A.1 ⟶ uHomSeq[0].Ty := uHomSeq.el (by get_elem_tactic) b₂ b₂_tp
def PiB₂ : Γ₂.1 ⟶ uHomSeq[0].Ty := (uHomSeq.polyPi 0 0).Pi B₂

abbrev Γ₃ : uHomSeq.CObj := Γ₂.snoc (by get_elem_tactic) PiB₂
abbrev d₃ : Γ₃.1 ⟶ Γ₂.1 := uHomSeq[0].disp PiB₂
abbrev f₃ : Γ₃.1 ⟶ uHomSeq[0].Tm := uHomSeq[0].var PiB₂
abbrev PiB₃ : Γ₃.1 ⟶ uHomSeq[0].Ty := d₃ ≫ PiB₂
lemma f₃_tp : f₃ ≫ uHomSeq[0].tp = PiB₃ := uHomSeq[0].var_tp PiB₂

abbrev Γ₄ : uHomSeq.CObj := Γ₃.snoc (by get_elem_tactic) PiB₃
abbrev d₄ : Γ₄.1 ⟶ Γ₃.1 := uHomSeq[0].disp PiB₃
abbrev f₄ : Γ₄.1 ⟶ uHomSeq[0].Tm := d₄ ≫ f₃
abbrev g₄ : Γ₄.1 ⟶ uHomSeq[0].Tm := uHomSeq[0].var PiB₃
abbrev PiB₄ : Γ₄.1 ⟶ uHomSeq[0].Ty := d₄ ≫ PiB₃
lemma f₄_tp : f₄ ≫ uHomSeq[0].tp = PiB₄ := by rw [Category.assoc, f₃_tp]
lemma g₄_tp : g₄ ≫ uHomSeq[0].tp = PiB₄ := uHomSeq[0].var_tp PiB₃

abbrev σ₄ : Γ₄.1 ⟶ Γ₂.1 := d₄ ≫ d₃
abbrev A₄ : Γ₄.1 ⟶ uHomSeq[0].Ty := σ₄ ≫ A₂
abbrev Γ₄A : uHomSeq.CObj := Γ₄.snoc (by get_elem_tactic) A₄
def B₄ : Γ₄A.1 ⟶ uHomSeq[0].Ty := uHomSeq[0].substWk σ₄ A₂ A₄ rfl ≫ B₂
lemma PiB₄_eq : PiB₄ = (uHomSeq.polyPi 0 0).Pi B₄ := by
  have h := (uHomSeq.polyPi 0 0).Pi_comp σ₄ A₂ rfl B₂
  exact (Category.assoc d₄ d₃ PiB₂).symm.trans h.symm

lemma f₄_tp' : f₄ ≫ uHomSeq[0].tp = (uHomSeq.polyPi 0 0).Pi B₄ := f₄_tp.trans PiB₄_eq
lemma g₄_tp' : g₄ ≫ uHomSeq[0].tp = (uHomSeq.polyPi 0 0).Pi B₄ := g₄_tp.trans PiB₄_eq

def uf₄ : Γ₄A.1 ⟶ uHomSeq[0].Tm := (uHomSeq.polyPi 0 0).unLam B₄ f₄ f₄_tp'
def ug₄ : Γ₄A.1 ⟶ uHomSeq[0].Tm := (uHomSeq.polyPi 0 0).unLam B₄ g₄ g₄_tp'
lemma uf₄_tp : uf₄ ≫ uHomSeq[0].tp = B₄ := (uHomSeq.polyPi 0 0).unLam_tp B₄ f₄ f₄_tp'
lemma ug₄_tp : ug₄ ≫ uHomSeq[0].tp = B₄ := (uHomSeq.polyPi 0 0).unLam_tp B₄ g₄ g₄_tp'
def IdFG₄ : Γ₄A.1 ⟶ uHomSeq[0].Ty := (uHomSeq.idIntro 0).Id uf₄ ug₄ uf₄_tp ug₄_tp
def H₄ : Γ₄.1 ⟶ uHomSeq[0].Ty := (uHomSeq.polyPi 0 0).Pi IdFG₄

abbrev Γ₅ : uHomSeq.CObj := Γ₄.snoc (by get_elem_tactic) H₄
abbrev d₅ : Γ₅.1 ⟶ Γ₄.1 := uHomSeq[0].disp H₄
abbrev f₅ : Γ₅.1 ⟶ uHomSeq[0].Tm := d₅ ≫ f₄
abbrev g₅ : Γ₅.1 ⟶ uHomSeq[0].Tm := d₅ ≫ g₄
abbrev h₅ : Γ₅.1 ⟶ uHomSeq[0].Tm := uHomSeq[0].var H₄
abbrev PiB₅ : Γ₅.1 ⟶ uHomSeq[0].Ty := d₅ ≫ PiB₄
lemma f₅_tp : f₅ ≫ uHomSeq[0].tp = PiB₅ := by rw [Category.assoc, f₄_tp]
lemma g₅_tp : g₅ ≫ uHomSeq[0].tp = PiB₅ := by rw [Category.assoc, g₄_tp]

abbrev A₅ : Γ₅.1 ⟶ uHomSeq[0].Ty := d₅ ≫ A₄
abbrev Γ₅A : uHomSeq.CObj := Γ₅.snoc (by get_elem_tactic) A₅
def B₅ : Γ₅A.1 ⟶ uHomSeq[0].Ty := uHomSeq[0].substWk d₅ A₄ A₅ rfl ≫ B₄
lemma PiB₅_eq : PiB₅ = (uHomSeq.polyPi 0 0).Pi B₅ := by
  rw [PiB₅, PiB₄_eq, ← (uHomSeq.polyPi 0 0).Pi_comp d₅ A₄ rfl B₄]
  rfl

lemma f₅_tp' : f₅ ≫ uHomSeq[0].tp = (uHomSeq.polyPi 0 0).Pi B₅ := f₅_tp.trans PiB₅_eq
lemma g₅_tp' : g₅ ≫ uHomSeq[0].tp = (uHomSeq.polyPi 0 0).Pi B₅ := g₅_tp.trans PiB₅_eq

lemma h₅_tp' :
    h₅ ≫ uHomSeq[0].tp =
      (uHomSeq.polyPi 0 0).Pi ((uHomSeq.idIntro 0).Id
        ((uHomSeq.polyPi 0 0).unLam B₅ f₅ f₅_tp')
        ((uHomSeq.polyPi 0 0).unLam B₅ g₅ g₅_tp')
        ((uHomSeq.polyPi 0 0).unLam_tp B₅ f₅ f₅_tp')
        ((uHomSeq.polyPi 0 0).unLam_tp B₅ g₅ g₅_tp')) := by
  have h1 : h₅ ≫ uHomSeq[0].tp = d₅ ≫ H₄ := uHomSeq[0].var_tp H₄
  rw [h1, H₄, ← (uHomSeq.polyPi 0 0).Pi_comp d₅ A₄ rfl IdFG₄]
  congr 1
  dsimp only [IdFG₄]
  refine ((uHomSeq.idIntro 0).Id_comp (uHomSeq[0].substWk d₅ A₄ A₅ rfl) uf₄ ug₄ uf₄_tp ug₄_tp).symm.trans ?_
  have huf : uHomSeq[0].substWk d₅ A₄ A₅ rfl ≫ uf₄ = (uHomSeq.polyPi 0 0).unLam B₅ f₅ f₅_tp' :=
    ((uHomSeq.polyPi 0 0).unLam_comp d₅ rfl f₄ f₄_tp').symm
  have hug : uHomSeq[0].substWk d₅ A₄ A₅ rfl ≫ ug₄ = (uHomSeq.polyPi 0 0).unLam B₅ g₅ g₅_tp' :=
    ((uHomSeq.polyPi 0 0).unLam_comp d₅ rfl g₄ g₄_tp').symm
  congr 1

abbrev K₅ : Γ₅.1 ⟶ uHomSeq[0].Ty := (uHomSeq.idIntro 0).Id f₅ g₅ f₅_tp g₅_tp

def fe₅ : Γ₅.1 ⟶ uHomSeq[0].Tm :=
  uHomSeq_funext_zero B₅ f₅_tp' g₅_tp' h₅ h₅_tp'

theorem fe₅_tp : fe₅ ≫ uHomSeq[0].tp = K₅ := by
  dsimp only [fe₅]
  have h := uHomSeq_funext_zero_tp B₅ f₅_tp' g₅_tp' h₅ h₅_tp'
  rw [h]
  dsimp only [K₅]
  congr 1
  exact PiB₅_eq.symm

abbrev T₄ : Γ₄.1 ⟶ uHomSeq[0].Ty := (uHomSeq.polyPi 0 0).Pi K₅
abbrev T₃ : Γ₃.1 ⟶ uHomSeq[0].Ty := (uHomSeq.polyPi 0 0).Pi T₄
abbrev T₂ : Γ₂.1 ⟶ uHomSeq[0].Ty := (uHomSeq.polyPi 0 0).Pi T₃
abbrev T₁ : Γ₁.1 ⟶ uHomSeq[1].Ty := (uHomSeq.polyPi 1 0).Pi T₂
abbrev T₀ : Γ₀.1 ⟶ uHomSeq[1].Ty := (uHomSeq.polyPi 1 1).Pi T₁

abbrev w₄ : Γ₄.1 ⟶ uHomSeq[0].Tm := (uHomSeq.polyPi 0 0).lam K₅ fe₅ fe₅_tp
abbrev w₃ : Γ₃.1 ⟶ uHomSeq[0].Tm := (uHomSeq.polyPi 0 0).lam T₄ w₄ ((uHomSeq.polyPi 0 0).lam_tp ..)
abbrev w₂ : Γ₂.1 ⟶ uHomSeq[0].Tm := (uHomSeq.polyPi 0 0).lam T₃ w₃ ((uHomSeq.polyPi 0 0).lam_tp ..)
abbrev w₁ : Γ₁.1 ⟶ uHomSeq[1].Tm := (uHomSeq.polyPi 1 0).lam T₂ w₂ ((uHomSeq.polyPi 0 0).lam_tp ..)
abbrev w₀ : Γ₀.1 ⟶ uHomSeq[1].Tm := (uHomSeq.polyPi 1 1).lam T₁ w₁ ((uHomSeq.polyPi 1 0).lam_tp ..)

theorem w₀_tp : w₀ ≫ uHomSeq[1].tp = T₀ :=
  (uHomSeq.polyPi 1 1).lam_tp ..

end FunextCtx

/-- Closed semantic witness in `GroupoidModel.uHomSeq` for `funextExpr`. -/
def funextWitness : 𝟭_ Ctx.{4} ⟶ uHomSeq[1].Tm :=
  FunextCtx.w₀

theorem funextWitness_tp : funextWitness ≫ uHomSeq[1].tp = FunextCtx.T₀ :=
  FunextCtx.w₀_tp

private lemma app_disp_var_eq_unLam_wkU
    {Γ : Ctx.{4}} {A : Γ ⟶ uHomSeq[0].Ty}
    (f : Γ ⟶ uHomSeq[1].Tm)
    (hf : f ≫ uHomSeq[1].tp = (uHomSeq.polyPi 0 1).Pi ((uHomSeq.homSucc 0).wkU (uHomSeq[0].ext A))) :
    (uHomSeq.polyPi 0 1).app
      ((uHomSeq.homSucc 0).wkU (uHomSeq[0].ext (uHomSeq[0].disp A ≫ A)))
      (uHomSeq[0].disp A ≫ f)
      ((Category.assoc _ _ _).trans
        ((congrArg (uHomSeq[0].disp A ≫ ·) hf).trans
          (((uHomSeq.polyPi 0 1).Pi_comp (uHomSeq[0].disp A) A rfl _).symm.trans
            (congrArg (uHomSeq.polyPi 0 1).Pi ((uHomSeq.homSucc 0).comp_wkU _)))))
      (uHomSeq[0].var A) (uHomSeq[0].var_tp A) =
    (uHomSeq.polyPi 0 1).unLam ((uHomSeq.homSucc 0).wkU (uHomSeq[0].ext A)) f hf := by
  have h1 := app_disp_var_eq_unLam (uHomSeq.polyPi 0 1)
    ((uHomSeq.homSucc 0).wkU (uHomSeq[0].ext A)) f hf
  have hB : uHomSeq[0].substWk (uHomSeq[0].disp A) A (uHomSeq[0].disp A ≫ A) rfl ≫
      (uHomSeq.homSucc 0).wkU (uHomSeq[0].ext A) =
      (uHomSeq.homSucc 0).wkU (uHomSeq[0].ext (uHomSeq[0].disp A ≫ A)) :=
    (uHomSeq.homSucc 0).comp_wkU _
  refine Eq.trans ?_ h1
  dsimp only [PolymorphicPi.app]
  congr 1

private lemma mem_ofTerm_bvar_zero {χ : Type*} (I : Interpretation χ uHomSeq)
    {Γ : uHomSeq.CObj} {l : Nat} (llen : l < uHomSeq.length + 1) (A : Γ.1 ⟶ uHomSeq[l].Ty) :
    uHomSeq[l].var A ∈ I.ofTerm (Γ.snoc llen A) l (.bvar 0) llen := by
  change uHomSeq[l].var A ∈ (Γ.2.snoc llen A).var llen 0
  simp [UHomSeq.ExtSeq.var]

private lemma mem_ofTerm_bvar_succ {χ : Type*} (I : Interpretation χ uHomSeq)
    {Γ : uHomSeq.CObj} {l l' n : Nat} {llen : l < uHomSeq.length + 1}
    (llen' : l' < uHomSeq.length + 1) (A : Γ.1 ⟶ uHomSeq[l'].Ty)
    {v : Γ.1 ⟶ uHomSeq[l].Tm} (hv : v ∈ I.ofTerm Γ l (.bvar n) llen) :
    uHomSeq[l'].disp A ≫ v ∈ I.ofTerm (Γ.snoc llen' A) l (.bvar (n + 1)) llen := by
  change uHomSeq[l'].disp A ≫ v ∈ (Γ.2.snoc llen' A).var llen (n + 1)
  change v ∈ Γ.2.var llen n at hv
  simp only [UHomSeq.ExtSeq.var, Part.bind_eq_bind, Part.pure_eq_some, Part.mem_bind_iff,
    Part.mem_some_iff]
  exact ⟨v, hv, rfl⟩

private lemma comp_vA₁_tp {Δ : Ctx.{4}} (σ : Δ ⟶ FunextCtx.Γ₁.1) :
    (σ ≫ FunextCtx.vA₁) ≫ uHomSeq[0 + 1].tp = (uHomSeq.homSucc 0).wkU Δ := by
  change (σ ≫ FunextCtx.vA₁) ≫ uHomSeq[1].tp = _
  rw [Category.assoc, FunextCtx.vA₁_tp, UHom.comp_wkU]

private lemma comp_A₁ {Δ : Ctx.{4}} (σ : Δ ⟶ FunextCtx.Γ₁.1) :
    σ ≫ FunextCtx.A₁ = uHomSeq.el (by get_elem_tactic) (σ ≫ FunextCtx.vA₁) (comp_vA₁_tp σ) :=
  uHomSeq.comp_el (by get_elem_tactic) σ FunextCtx.vA₁ FunextCtx.vA₁_tp

private lemma mem_ofType_el_bvar {χ : Type*} (I : Interpretation χ uHomSeq)
    {Γ : uHomSeq.CObj} {n : Nat} {σ : Γ.1 ⟶ FunextCtx.Γ₁.1}
    (hv : σ ≫ FunextCtx.vA₁ ∈ I.ofTerm Γ 1 (.bvar n)) :
    σ ≫ FunextCtx.A₁ ∈ I.ofType Γ 0 (.el (.bvar n)) :=
  I.mem_ofType_el.2 ⟨by get_elem_tactic, σ ≫ FunextCtx.vA₁, hv, comp_vA₁_tp σ, comp_A₁ σ⟩

private lemma cast_CSb {χ : Type*} {s : UHomSeq Ctx.{4}} [s.PiSeq] [s.SigSeq] [s.IdSeq] [s.FiniteSeq] [s.NatSeq]
    (I : Interpretation χ s)
    {Δ Γ : s.CObj} {σ₁ σ₂ : Δ.1 ⟶ Γ.1} (heq : σ₁ = σ₂) (h : I.CSb Δ Γ σ₁ false)
    {sb : Nat → SynthLean.Expr χ} (hsb : h.toSb = sb) :
    ∃ h' : I.CSb Δ Γ σ₂ false, h'.toSb = sb := by
  cases heq; exact ⟨h, hsb⟩

private lemma substCons_disp_var_eq_substWk {U : Model.UnstructuredUniverse Ctx.{4}}
    {Γ : Ctx.{4}} (A : Γ ⟶ U.Ty) :
    U.substCons (U.disp (U.disp A ≫ A) ≫ U.disp A) A (U.var (U.disp A ≫ A))
      (by rw [U.var_tp, Category.assoc]) =
    U.substWk (U.disp A) A (U.disp A ≫ A) rfl := by
  apply (U.disp_pullback A).hom_ext
  · rw [substCons_var, substWk_var]
  · rw [substCons_disp, substWk_disp]

private lemma CSb_substWk_disp {χ : Type*} {s : UHomSeq Ctx.{4}} [s.PiSeq] [s.SigSeq] [s.IdSeq] [s.FiniteSeq] [s.NatSeq]
    (I : Interpretation χ s) {l : Nat} (llen : l < s.length + 1)
    {Γ : s.CObj} (A : Γ.1 ⟶ s[l].Ty) :
    ∃ hsb : I.CSb ((Γ.snoc llen A).snoc llen (s[l].disp A ≫ A))
      (Γ.snoc llen A)
      (s[l].substWk (s[l].disp A) A (s[l].disp A ≫ A) rfl) false,
      hsb.toSb = SynthLean.Expr.snoc (SynthLean.Expr.comp SynthLean.Expr.wk SynthLean.Expr.wk) (.bvar 0) := by
  let hwk := Interpretation.CSb.wk (I := I) (Γ := Γ) llen A false
  let hwk2 := Interpretation.CSb.comp
    (Interpretation.CSb.wk llen (s[l].disp A ≫ A) false) hwk
  have hv0 : s[l].var (s[l].disp A ≫ A) ∈
      I.ofTerm ((Γ.snoc llen A).snoc llen (s[l].disp A ≫ A)) l (.bvar 0) llen := by
    change s[l].var (s[l].disp A ≫ A) ∈ (((Γ.snoc llen A).2).snoc llen (s[l].disp A ≫ A)).var llen 0
    simp only [UHomSeq.ExtSeq.var, Part.pure_eq_some]
    exact ⟨⟨rfl, trivial⟩, rfl⟩
  let hsn := Interpretation.CSb.snoc' hwk2 llen A (.bvar 0)
    (fun _ => ⟨0, rfl⟩) ((s[l].var_tp (s[l].disp A ≫ A)).trans (Category.assoc _ _ _).symm) hv0
  exact cast_CSb I (substCons_disp_var_eq_substWk A) hsn rfl

private lemma B₄_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq) :
    FunextCtx.B₄ ∈ I.ofType FunextCtx.Γ₄A 0 (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0))) := by
  open FunextCtx in
  have hvB₂ : vB₂ ∈ I.ofTerm Γ₂ 1 (.bvar 0) := mem_ofTerm_bvar_zero I (by get_elem_tactic) Bty₁
  have hvB₃ : d₃ ≫ vB₂ ∈ I.ofTerm Γ₃ 1 (.bvar 1) := mem_ofTerm_bvar_succ I (by get_elem_tactic) PiB₂ hvB₂
  have hvB₄ : σ₄ ≫ vB₂ ∈ I.ofTerm Γ₄ 1 (.bvar 2) := mem_ofTerm_bvar_succ I (by get_elem_tactic) PiB₃ hvB₃
  have hvB₄A : uHomSeq[0].disp A₄ ≫ σ₄ ≫ vB₂ ∈ I.ofTerm Γ₄A 1 (.bvar 3) :=
    mem_ofTerm_bvar_succ I (by get_elem_tactic) A₄ hvB₄
  have ha₄A : uHomSeq[0].var A₄ ∈ I.ofTerm Γ₄A 0 (.bvar 0) :=
    mem_ofTerm_bvar_zero I (by get_elem_tactic) A₄
  have hσvB : (σ₄ ≫ vB₂) ≫ uHomSeq[1].tp =
      (uHomSeq.polyPi 0 1).Pi ((uHomSeq.homSucc 0).wkU Γ₄A.1) :=
    (Category.assoc _ _ _).trans
      ((congrArg (σ₄ ≫ ·) vB₂_tp).trans
        (((uHomSeq.polyPi 0 1).Pi_comp σ₄ A₂ rfl U₂A).symm.trans
          (congrArg (uHomSeq.polyPi 0 1).Pi ((uHomSeq.homSucc 0).comp_wkU _))))
  have hb₄_eq : uHomSeq[0].substWk σ₄ A₂ A₄ rfl ≫ b₂ =
      (uHomSeq.polyPi 0 1).unLam ((uHomSeq.homSucc 0).wkU Γ₄A.1) (σ₄ ≫ vB₂) hσvB := by
    have h := ((uHomSeq.polyPi 0 1).unLam_comp σ₄ rfl vB₂ vB₂_tp).symm
    have hB : uHomSeq[0].substWk σ₄ A₂ A₄ rfl ≫ U₂A = (uHomSeq.homSucc 0).wkU Γ₄A.1 :=
      (uHomSeq.homSucc 0).comp_wkU _
    refine h.trans ?_
    cases hB
    rfl
  have hb₄ : uHomSeq[0].substWk σ₄ A₂ A₄ rfl ≫ b₂ ∈
      I.ofTerm Γ₄A 1 (.app 0 (.univ 0) (.bvar 3) (.bvar 0)) := by
    refine I.mem_ofTerm_app.2 ⟨by get_elem_tactic, uHomSeq[0].disp A₄ ≫ σ₄ ≫ vB₂, hvB₄A,
      uHomSeq[0].var A₄, ha₄A, uHomSeq[0].disp A₄ ≫ A₄, uHomSeq[0].var_tp A₄,
      (uHomSeq.homSucc 0).wkU _, I.mem_ofType_univ.2 ⟨rfl, rfl⟩,
      (Category.assoc _ _ _).trans
        ((congrArg (uHomSeq[0].disp A₄ ≫ ·) hσvB).trans
          (((uHomSeq.polyPi 0 1).Pi_comp (uHomSeq[0].disp A₄) A₄ rfl _).symm.trans
            (congrArg (uHomSeq.polyPi 0 1).Pi ((uHomSeq.homSucc 0).comp_wkU _)))),
      hb₄_eq.trans (app_disp_var_eq_unLam_wkU (σ₄ ≫ vB₂) hσvB).symm⟩
  refine I.mem_ofType_el.2 ⟨by get_elem_tactic, uHomSeq[0].substWk σ₄ A₂ A₄ rfl ≫ b₂, hb₄,
    (Category.assoc _ _ _).trans
      ((congrArg (uHomSeq[0].substWk σ₄ A₂ A₄ rfl ≫ ·) b₂_tp).trans ((uHomSeq.homSucc 0).comp_wkU _)),
    ?_⟩
  dsimp only [B₄, B₂]
  exact uHomSeq.comp_el (by get_elem_tactic) (uHomSeq[0].substWk σ₄ A₂ A₄ rfl) b₂ b₂_tp

lemma H₄_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq) :
    FunextCtx.H₄ ∈ I.ofType FunextCtx.Γ₄ 0
      (.pi 0 0 (.el (.bvar 3))
        (.Id (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0)))
          (.app 0 (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) (.bvar 2) (.bvar 0))
          (.app 0 (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) (.bvar 1) (.bvar 0)))) := by
  open FunextCtx in
  have hv₁ : vA₁ ∈ I.ofTerm Γ₁ 1 (.bvar 0) := mem_ofTerm_bvar_zero I (by get_elem_tactic) A₀
  have hv₂ : d₂ ≫ vA₁ ∈ I.ofTerm Γ₂ 1 (.bvar 1) := mem_ofTerm_bvar_succ I (by get_elem_tactic) Bty₁ hv₁
  have hv₃ : (d₃ ≫ d₂) ≫ vA₁ ∈ I.ofTerm Γ₃ 1 (.bvar 2) := mem_ofTerm_bvar_succ I (by get_elem_tactic) PiB₂ hv₂
  have hv₄ : (σ₄ ≫ d₂) ≫ vA₁ ∈ I.ofTerm Γ₄ 1 (.bvar 3) := mem_ofTerm_bvar_succ I (by get_elem_tactic) PiB₃ hv₃
  have hA₄ : A₄ ∈ I.ofType Γ₄ 0 (.el (.bvar 3)) := mem_ofType_el_bvar I hv₄
  have hB₄ : B₄ ∈ I.ofType Γ₄A 0 (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0))) := B₄_mem_ofType I
  have hB₄_wk : uHomSeq[0].substWk (uHomSeq[0].disp A₄) A₄ (uHomSeq[0].disp A₄ ≫ A₄) rfl ≫ B₄ ∈
      I.ofType (Γ₄A.snoc (by get_elem_tactic) (uHomSeq[0].disp A₄ ≫ A₄)) 0
        (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) := by
    obtain ⟨hsb, hsb_eq⟩ := CSb_substWk_disp I (l := 0) (by get_elem_tactic) A₄
    have h := (I.mem_ofType_ofTerm_subst (by get_elem_tactic) hsb hsb_eq).1 hB₄
    have he : SynthLean.Expr.subst
        (SynthLean.Expr.snoc (SynthLean.Expr.comp SynthLean.Expr.wk SynthLean.Expr.wk) (.bvar 0))
        (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0))) =
        (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0)) : SynthLean.Expr χ) := rfl
    rwa [he] at h
  have hf₃ : f₃ ∈ I.ofTerm Γ₃ 0 (.bvar 0) := mem_ofTerm_bvar_zero I (by get_elem_tactic) PiB₂
  have hf₄ : f₄ ∈ I.ofTerm Γ₄ 0 (.bvar 1) := mem_ofTerm_bvar_succ I (by get_elem_tactic) PiB₃ hf₃
  have hg₄ : g₄ ∈ I.ofTerm Γ₄ 0 (.bvar 0) := mem_ofTerm_bvar_zero I (by get_elem_tactic) PiB₃
  have hf₄A : uHomSeq[0].disp A₄ ≫ f₄ ∈ I.ofTerm Γ₄A 0 (.bvar 2) := mem_ofTerm_bvar_succ I (by get_elem_tactic) A₄ hf₄
  have hg₄A : uHomSeq[0].disp A₄ ≫ g₄ ∈ I.ofTerm Γ₄A 0 (.bvar 1) := mem_ofTerm_bvar_succ I (by get_elem_tactic) A₄ hg₄
  have ha₄A : uHomSeq[0].var A₄ ∈ I.ofTerm Γ₄A 0 (.bvar 0) := mem_ofTerm_bvar_zero I (by get_elem_tactic) A₄
  have huf₄ : uf₄ ∈ I.ofTerm Γ₄A 0 (.app 0 (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) (.bvar 2) (.bvar 0)) := by
    refine I.mem_ofTerm_app.2 ⟨by get_elem_tactic, uHomSeq[0].disp A₄ ≫ f₄, hf₄A,
      uHomSeq[0].var A₄, ha₄A, uHomSeq[0].disp A₄ ≫ A₄, uHomSeq[0].var_tp A₄,
      uHomSeq[0].substWk (uHomSeq[0].disp A₄) A₄ (uHomSeq[0].disp A₄ ≫ A₄) rfl ≫ B₄, hB₄_wk,
      (Category.assoc _ _ _).trans
        ((congrArg (uHomSeq[0].disp A₄ ≫ ·) f₄_tp').trans
          ((uHomSeq.polyPi 0 0).Pi_comp (uHomSeq[0].disp A₄) A₄ rfl B₄).symm),
      (app_disp_var_eq_unLam (uHomSeq.polyPi 0 0) B₄ f₄ f₄_tp').symm⟩
  have hug₄ : ug₄ ∈ I.ofTerm Γ₄A 0 (.app 0 (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) (.bvar 1) (.bvar 0)) := by
    refine I.mem_ofTerm_app.2 ⟨by get_elem_tactic, uHomSeq[0].disp A₄ ≫ g₄, hg₄A,
      uHomSeq[0].var A₄, ha₄A, uHomSeq[0].disp A₄ ≫ A₄, uHomSeq[0].var_tp A₄,
      uHomSeq[0].substWk (uHomSeq[0].disp A₄) A₄ (uHomSeq[0].disp A₄ ≫ A₄) rfl ≫ B₄, hB₄_wk,
      (Category.assoc _ _ _).trans
        ((congrArg (uHomSeq[0].disp A₄ ≫ ·) g₄_tp').trans
          ((uHomSeq.polyPi 0 0).Pi_comp (uHomSeq[0].disp A₄) A₄ rfl B₄).symm),
      (app_disp_var_eq_unLam (uHomSeq.polyPi 0 0) B₄ g₄ g₄_tp').symm⟩
  have hIdFG₄ : IdFG₄ ∈ I.ofType Γ₄A 0
      (.Id (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0)))
        (.app 0 (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) (.bvar 2) (.bvar 0))
        (.app 0 (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) (.bvar 1) (.bvar 0))) :=
    I.mem_ofType_Id.2 ⟨B₄, hB₄, uf₄, huf₄, ug₄, hug₄, uf₄_tp, ug₄_tp, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, A₄, hA₄, IdFG₄, hIdFG₄, rfl⟩

/-- `FunextCtx.T₀` is the semantic interpretation of `funextExpr` under any interpretation. -/
theorem funextT₀_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq) :
    FunextCtx.T₀ ∈ I.ofType uHomSeq.nilCObj 1 (funextExpr χ) := by
  open FunextCtx in
  have hA₀ : A₀ ∈ I.ofType Γ₀ 1 (.univ 0) := I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hv₁ : vA₁ ∈ I.ofTerm Γ₁ 1 (.bvar 0) := mem_ofTerm_bvar_zero I (by get_elem_tactic) A₀
  have hA₁ : A₁ ∈ I.ofType Γ₁ 0 (.el (.bvar 0)) :=
    I.mem_ofType_el.2 ⟨by get_elem_tactic, vA₁, hv₁, vA₁_tp, rfl⟩
  have hU₁A : U₁A ∈ I.ofType Γ₁A 1 (.univ 0) := I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hBty₁ : Bty₁ ∈ I.ofType Γ₁ 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) :=
    I.mem_ofType_pi.2 ⟨rfl, A₁, hA₁, U₁A, hU₁A, rfl⟩
  have hv₂ : d₂ ≫ vA₁ ∈ I.ofTerm Γ₂ 1 (.bvar 1) := mem_ofTerm_bvar_succ I (by get_elem_tactic) Bty₁ hv₁
  have hvB₂ : vB₂ ∈ I.ofTerm Γ₂ 1 (.bvar 0) := mem_ofTerm_bvar_zero I (by get_elem_tactic) Bty₁
  have hA₂ : A₂ ∈ I.ofType Γ₂ 0 (.el (.bvar 1)) := mem_ofType_el_bvar I hv₂
  have hvB₂A : uHomSeq[0].disp A₂ ≫ vB₂ ∈ I.ofTerm Γ₂A 1 (.bvar 1) :=
    mem_ofTerm_bvar_succ I (by get_elem_tactic) A₂ hvB₂
  have ha₂A : uHomSeq[0].var A₂ ∈ I.ofTerm Γ₂A 0 (.bvar 0) :=
    mem_ofTerm_bvar_zero I (by get_elem_tactic) A₂
  have hb₂ : b₂ ∈ I.ofTerm Γ₂A 1 (.app 0 (.univ 0) (.bvar 1) (.bvar 0)) := by
    refine I.mem_ofTerm_app.2 ⟨by get_elem_tactic, uHomSeq[0].disp A₂ ≫ vB₂, hvB₂A,
      uHomSeq[0].var A₂, ha₂A, uHomSeq[0].disp A₂ ≫ A₂, uHomSeq[0].var_tp A₂,
      (uHomSeq.homSucc 0).wkU _, I.mem_ofType_univ.2 ⟨rfl, rfl⟩,
      (Category.assoc _ _ _).trans
        ((congrArg (uHomSeq[0].disp A₂ ≫ ·) vB₂_tp).trans
          (((uHomSeq.polyPi 0 1).Pi_comp (uHomSeq[0].disp A₂) A₂ rfl U₂A).symm.trans
            (congrArg (uHomSeq.polyPi 0 1).Pi ((uHomSeq.homSucc 0).comp_wkU _)))),
      (app_disp_var_eq_unLam_wkU vB₂ vB₂_tp).symm⟩
  have hB₂ : B₂ ∈ I.ofType Γ₂A 0 (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0))) :=
    I.mem_ofType_el.2 ⟨by get_elem_tactic, b₂, hb₂, b₂_tp, rfl⟩
  have hPiB₂ : PiB₂ ∈ I.ofType Γ₂ 0
      (.pi 0 0 (.el (.bvar 1)) (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0)))) :=
    I.mem_ofType_pi.2 ⟨rfl, A₂, hA₂, B₂, hB₂, rfl⟩
  have hPiB₃ : PiB₃ ∈ I.ofType Γ₃ 0
      (.pi 0 0 (.el (.bvar 2)) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0)))) := by
    have h := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := PiB₂) hPiB₂
    have he : SynthLean.Expr.subst SynthLean.Expr.wk
        (.pi 0 0 (.el (.bvar 1)) (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0)))) =
        (.pi 0 0 (.el (.bvar 2)) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0))) : SynthLean.Expr χ) := by
      simp only [SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk, SynthLean.Expr.ofRen,
        SynthLean.Expr.snoc, SynthLean.Expr.rename, Function.comp_apply]
    rwa [he] at h
  have hPiB₄ : PiB₄ ∈ I.ofType Γ₄ 0
      (.pi 0 0 (.el (.bvar 3)) (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0)))) := by
    have h := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := PiB₃) hPiB₃
    have he : SynthLean.Expr.subst SynthLean.Expr.wk
        (.pi 0 0 (.el (.bvar 2)) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0)))) =
        (.pi 0 0 (.el (.bvar 3)) (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0))) : SynthLean.Expr χ) := by
      simp only [SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk, SynthLean.Expr.ofRen,
        SynthLean.Expr.snoc, SynthLean.Expr.rename, Function.comp_apply]
    rwa [he] at h
  have hH₄ := H₄_mem_ofType I
  have hPiB₅ : PiB₅ ∈ I.ofType Γ₅ 0
      (.pi 0 0 (.el (.bvar 4)) (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0)))) := by
    have h := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := H₄) hPiB₄
    have he : SynthLean.Expr.subst SynthLean.Expr.wk
        (.pi 0 0 (.el (.bvar 3)) (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0)))) =
        (.pi 0 0 (.el (.bvar 4)) (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) : SynthLean.Expr χ) := by
      simp only [SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk, SynthLean.Expr.ofRen,
        SynthLean.Expr.snoc, SynthLean.Expr.rename, Function.comp_apply]
    rwa [he] at h
  have hf₃ : f₃ ∈ I.ofTerm Γ₃ 0 (.bvar 0) := mem_ofTerm_bvar_zero I (by get_elem_tactic) PiB₂
  have hf₄ : f₄ ∈ I.ofTerm Γ₄ 0 (.bvar 1) := mem_ofTerm_bvar_succ I (by get_elem_tactic) PiB₃ hf₃
  have hg₄ : g₄ ∈ I.ofTerm Γ₄ 0 (.bvar 0) := mem_ofTerm_bvar_zero I (by get_elem_tactic) PiB₃
  have hf₅ : f₅ ∈ I.ofTerm Γ₅ 0 (.bvar 2) := mem_ofTerm_bvar_succ I (by get_elem_tactic) H₄ hf₄
  have hg₅ : g₅ ∈ I.ofTerm Γ₅ 0 (.bvar 1) := mem_ofTerm_bvar_succ I (by get_elem_tactic) H₄ hg₄
  have hK₅ : K₅ ∈ I.ofType Γ₅ 0
      (.Id (.pi 0 0 (.el (.bvar 4)) (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0)))) (.bvar 2) (.bvar 1)) :=
    I.mem_ofType_Id.2 ⟨PiB₅, hPiB₅, f₅, hf₅, g₅, hg₅, f₅_tp, g₅_tp, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, A₀, hA₀, T₁, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, Bty₁, hBty₁, T₂, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, PiB₂, hPiB₂, T₃, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, PiB₃, hPiB₃, T₄, ?_, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, H₄, hH₄, K₅, hK₅, rfl⟩

end FunextWitness

end GroupoidModel

end
