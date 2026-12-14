module

public import HoTTLean.Cubical.PiSigma

/-!
# Unstructured Model Structure on `fibU`: `PolymorphicSigma` and `PolymorphicPi`

Wires the fibrant Hofmann–Streicher cubical universe `fibU.{u} : Model.UnstructuredUniverse cSet.{u + 1}`
into the `Model.UnstructuredUniverse` type-former interfaces:
1. **Dependent fibrant family extraction (`depFibFamOfTy`)**:
   Converts any semantic dependent type `B : fibU.{u}.ext A ⟶ fibU.{u}.Ty` over `A : Γ ⟶ fibU.{u}.Ty`
   into a fiberwise `DepFibFam.{u} (A.app (op I) γ)` at every cube `I` and `γ : Γ.obj (op I)`,
   with strict naturality under context restriction and `fibU.substWk`.
2. **`fibU_polySigma : Model.UnstructuredUniverse.PolymorphicSigma fibU.{u} fibU.{u} fibU.{u}`**:
   Constructed via `PolymorphicSigma.mk'` from `fibSigmaFam`, with strict β/η laws.
3. **`fibU_polyPi : Model.UnstructuredUniverse.PolymorphicPi fibU.{u} fibU.{u} fibU.{u}`**:
   Constructed from `fibPiFam`, with strict β/η laws (`unLam_lam`, `lam_unLam`, `app_lam`, `etaExpand_eq`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Model Model.UnstructuredUniverse

namespace Cubical

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe u

/-! ## 1. Extensionality & Pullback Naturality Helpers -/

theorem compStruct_ext {I : CubeCat} {A : HSFam.{u} I} {c₁ c₂ : CompStruct A}
    (h : ∀ {J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (φ : Face J.dim)
      (u : Tube A g φ) (a₀ : A.fiber (CubeCat.face0 J ≫ g)) hagree,
      c₁.comp g φ u a₀ hagree = c₂.comp g φ u a₀ hagree) :
    c₁ = c₂ := by
  rcases c₁ with ⟨comp₁, f₁, n₁⟩
  rcases c₂ with ⟨comp₂, f₂, n₂⟩
  have hc : @comp₁ = @comp₂ :=
    funext fun J => funext fun g => funext fun φ => funext fun u => funext fun a₀ => funext fun ha =>
      h g φ u a₀ ha
  subst hc; rfl

theorem fibFam_ext {I : CubeCat} {A B : FibFam.{u} I}
    (hfam : A.fam = B.fam)
    (hcomp : ∀ {J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (φ : Face J.dim)
      (u₁ : Tube A.fam g φ) (u₂ : Tube B.fam g φ) (_ : HEq u₁ u₂)
      (a₁ : A.fam.fiber (CubeCat.face0 J ≫ g)) (a₂ : B.fam.fiber (CubeCat.face0 J ≫ g)) (_ : HEq a₁ a₂)
      h₁ h₂, HEq (A.comp.comp g φ u₁ a₁ h₁) (B.comp.comp g φ u₂ a₂ h₂)) :
    A = B := by
  rcases A with ⟨fA, cA⟩
  rcases B with ⟨fB, cB⟩
  dsimp only at hfam
  subst hfam
  congr 1
  apply compStruct_ext
  intro J g φ u a₀ hagree
  exact eq_of_heq (hcomp g φ u u HEq.rfl a₀ a₀ HEq.rfl hagree hagree)

theorem depHSFam_ext {I : CubeCat} {A : HSFam.{u} I} {B₁ B₂ : DepHSFam.{u} A}
    (hfib : ∀ {J : CubeCat} (g : J ⟶ I) (a : A.fiber g), B₁.fiber g a = B₂.fiber g a)
    (hrestr : ∀ {K J : CubeCat} (f : K ⟶ J) (g : J ⟶ I) {a : A.fiber g}
      (b₁ : B₁.fiber g a) (b₂ : B₂.fiber g a),
      HEq b₁ b₂ → HEq (B₁.restr f g b₁) (B₂.restr f g b₂)) :
    B₁ = B₂ := by
  rcases B₁ with ⟨f₁, r₁, id₁, comp₁⟩
  rcases B₂ with ⟨f₂, r₂, id₂, comp₂⟩
  have hf : @f₁ = @f₂ := funext fun J => funext fun g => funext fun a => hfib g a
  subst hf
  have hr : @r₁ = @r₂ :=
    funext fun K => funext fun J => funext fun f => funext fun g => funext fun a => funext fun b =>
      eq_of_heq (hrestr f g b b HEq.rfl)
  subst hr
  rfl

theorem depCompStruct_ext {I : CubeCat} {A : HSFam.{u} I} {B : DepHSFam.{u} A}
    {c₁ c₂ : DepCompStruct B}
    (h : ∀ {J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (a : A.fiber g) (φ : Face J.dim)
      (u : DepTube B g a φ) (b₀ : B.fiber (CubeCat.face0 J ≫ g) (A.restr (CubeCat.face0 J) g a))
      hagree, c₁.comp g a φ u b₀ hagree = c₂.comp g a φ u b₀ hagree) :
    c₁ = c₂ := by
  rcases c₁ with ⟨comp₁, f₁, n₁⟩
  rcases c₂ with ⟨comp₂, f₂, n₂⟩
  have hc : @comp₁ = @comp₂ :=
    funext fun J => funext fun g => funext fun a => funext fun φ => funext fun u =>
      funext fun b₀ => funext fun ha => h g a φ u b₀ ha
  subst hc; rfl

theorem depFibFam_heq {I : CubeCat} {A₁ A₂ : FibFam.{u} I} (hA : A₁ = A₂)
    {B₁ : DepFibFam.{u} A₁} {B₂ : DepFibFam.{u} A₂}
    (hfib : ∀ {J : CubeCat} (g : J ⟶ I) (a₁ : A₁.fam.fiber g) (a₂ : A₂.fam.fiber g),
      HEq a₁ a₂ → B₁.fam.fiber g a₁ = B₂.fam.fiber g a₂)
    (hrestr : ∀ {K J : CubeCat} (f : K ⟶ J) (g : J ⟶ I)
      {a₁ : A₁.fam.fiber g} {a₂ : A₂.fam.fiber g} (_ : HEq a₁ a₂)
      (b₁ : B₁.fam.fiber g a₁) (b₂ : B₂.fam.fiber g a₂),
      HEq b₁ b₂ → HEq (B₁.fam.restr f g b₁) (B₂.fam.restr f g b₂))
    (hcomp : ∀ {J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I)
      (a₁ : A₁.fam.fiber g) (a₂ : A₂.fam.fiber g) (_ : HEq a₁ a₂) (φ : Face J.dim)
      (u₁ : DepTube B₁.fam g a₁ φ) (u₂ : DepTube B₂.fam g a₂ φ) (_ : HEq u₁ u₂)
      (b₁ : B₁.fam.fiber (CubeCat.face0 J ≫ g) (A₁.fam.restr (CubeCat.face0 J) g a₁))
      (b₂ : B₂.fam.fiber (CubeCat.face0 J ≫ g) (A₂.fam.restr (CubeCat.face0 J) g a₂))
      (_ : HEq b₁ b₂) h₁ h₂,
      HEq (B₁.comp.comp g a₁ φ u₁ b₁ h₁) (B₂.comp.comp g a₂ φ u₂ b₂ h₂)) :
    HEq B₁ B₂ := by
  subst hA
  refine heq_of_eq ?_
  rcases B₁ with ⟨f₁, c₁⟩
  rcases B₂ with ⟨f₂, c₂⟩
  have hf : f₁ = f₂ := depHSFam_ext (fun g a => hfib g a a HEq.rfl)
    (fun {_ _} f g {_} b₁ b₂ hb => hrestr f g HEq.rfl b₁ b₂ hb)
  subst hf
  congr 1
  apply depCompStruct_ext
  intro J g a φ u b₀ ha
  exact eq_of_heq (hcomp g a a HEq.rfl φ u u HEq.rfl b₀ b₀ HEq.rfl ha ha)

/-- Pullback of a `DepFibFam` along `σ : K ⟶ I`. -/
def DepFibFam.pull {K I : CubeCat} (σ : K ⟶ I) {A : FibFam.{u} I} (B : DepFibFam.{u} A) :
    DepFibFam.{u} (A.pull σ) where
  fam := B.fam.pull σ
  comp :=
    { comp := fun g a φ u b₀ hagree =>
        B.comp.comp (g ≫ σ) a φ ⟨u.val, u.nat⟩ b₀ hagree
      comp_face := fun {_} g a φ u b₀ hagree {_} τ hτ =>
        B.comp.comp_face (g ≫ σ) a φ ⟨u.val, u.nat⟩ b₀ hagree τ hτ
      comp_natural := fun f g a φ u b₀ hagree b₀' hb₀' hagree' =>
        B.comp.comp_natural f (g ≫ σ) a φ ⟨u.val, u.nat⟩ b₀ hagree b₀' hb₀' hagree' }

/-- `fibSigmaFam` strictly commutes with pullback! -/
theorem fibSigmaFam_pull {K I : CubeCat} (σ : K ⟶ I)
    (A : FibFam.{u} I) (B : DepFibFam.{u} A) :
    (fibSigmaFam A B).pull σ = fibSigmaFam (A.pull σ) (B.pull σ) := rfl

/-- `fibPiFam` strictly commutes with pullback! -/
theorem fibPiFam_pull {K I : CubeCat} (σ : K ⟶ I)
    (A : FibFam.{u} I) (B : DepFibFam.{u} A) :
    (fibPiFam A B).pull σ = fibPiFam (A.pull σ) (B.pull σ) := rfl

theorem fibSigmaFam_congr {I : CubeCat} {A₁ A₂ : FibFam.{u} I} (hA : A₁ = A₂)
    {B₁ : DepFibFam.{u} A₁} {B₂ : DepFibFam.{u} A₂} (hB : HEq B₁ B₂) :
    fibSigmaFam A₁ B₁ = fibSigmaFam A₂ B₂ := by
  subst hA; cases eq_of_heq hB; rfl

theorem fibPiFam_congr {I : CubeCat} {A₁ A₂ : FibFam.{u} I} (hA : A₁ = A₂)
    {B₁ : DepFibFam.{u} A₁} {B₂ : DepFibFam.{u} A₂} (hB : HEq B₁ B₂) :
    fibPiFam A₁ B₁ = fibPiFam A₂ B₂ := by
  subst hA; cases eq_of_heq hB; rfl

/-! ## 2. Dependent Fibrant Family Extraction (`depFibFamOfTy`) -/

/-- Point of `(fibExt A).obj (op J)` associated to `γ : Γ.obj (op I)`, `σ : J ⟶ I`,
    and `a : (A.app (op I) γ).fam.fiber σ`. -/
def fibExtPt {Γ : cSet.{u + 1}} {A : Γ ⟶ fibU.{u}.Ty} {I J : CubeCat}
    (γ : Γ.obj (op I)) (σ : J ⟶ I) (a : (A.app (op I) γ).fam.fiber σ) :
    (fibExt A).obj (op J) :=
  ⟨Γ.map σ.op γ,
    cast (congrArg (fun X : FibFam.{u} J => X.fam.fiber (𝟙 J))
      (congrArg (fun h => h γ) (A.naturality σ.op)).symm) a⟩

theorem fibExtPt_id {Γ : cSet.{u + 1}} {A : Γ ⟶ fibU.{u}.Ty} {I : CubeCat}
    (γ : Γ.obj (op I)) (a : (A.app (op I) γ).fam.fiber (𝟙 I)) :
    fibExtPt (A := A) γ (𝟙 I) a = ⟨γ, a⟩ := by
  dsimp only [fibExtPt]
  have hγ : Γ.map (𝟙 (op I)) γ = γ := congrArg (fun h => h γ) (Γ.map_id (op I))
  exact Sigma.ext hγ (cast_heq _ _)

theorem fibExt_map_fibExtPt {Γ : cSet.{u + 1}} {A : Γ ⟶ fibU.{u}.Ty} {K J I : CubeCat}
    (γ : Γ.obj (op I)) (τ : K ⟶ J) (σ : J ⟶ I) (a : (A.app (op I) γ).fam.fiber σ) :
    (fibExt A).map τ.op (fibExtPt (A := A) γ σ a) =
      fibExtPt (A := A) γ (τ ≫ σ) ((A.app (op I) γ).fam.restr τ σ a) := by
  dsimp only [fibExt, fibExtPt]
  have hγ : Γ.map τ.op (Γ.map σ.op γ) = Γ.map (τ ≫ σ).op γ :=
    (congrArg (fun h => h γ) (Γ.map_comp σ.op τ.op)).symm
  refine Sigma.ext hγ ?_
  refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
  have hnat : A.app (op J) (Γ.map σ.op γ) = (A.app (op I) γ).pull σ :=
    congrArg (fun h => h γ) (A.naturality σ.op)
  have haux : ∀ (X : FibFam.{u} J) (hX : X = (A.app (op I) γ).pull σ),
      HEq (X.fam.restr τ (𝟙 J) (cast (congrArg (fun Y : FibFam.{u} J => Y.fam.fiber (𝟙 J)) hX.symm) a))
        ((A.app (op I) γ).fam.restr τ σ a) := by
    rintro _ rfl; rfl
  exact haux _ hnat

/-- Fiber of `B : fibU.ext A ⟶ fibU.Ty` at `(γ, σ, a)` as a `FibFam.{u} J`. -/
def depFibAt {Γ : cSet.{u + 1}} {A : Γ ⟶ fibU.{u}.Ty} (B : fibU.{u}.ext A ⟶ fibU.{u}.Ty)
    {I J : CubeCat} (γ : Γ.obj (op I)) (σ : J ⟶ I) (a : (A.app (op I) γ).fam.fiber σ) :
    FibFam.{u} J :=
  B.app (op J) (fibExtPt (A := A) γ σ a)

theorem depFibAt_pull {Γ : cSet.{u + 1}} {A : Γ ⟶ fibU.{u}.Ty} (B : fibU.{u}.ext A ⟶ fibU.{u}.Ty)
    {K J I : CubeCat} (γ : Γ.obj (op I)) (τ : K ⟶ J) (σ : J ⟶ I)
    (a : (A.app (op I) γ).fam.fiber σ) :
    (depFibAt B γ σ a).pull τ = depFibAt B γ (τ ≫ σ) ((A.app (op I) γ).fam.restr τ σ a) := by
  dsimp only [depFibAt]
  have hnat : B.app (op K) ((fibExt A).map τ.op (fibExtPt (A := A) γ σ a)) =
      (B.app (op J) (fibExtPt (A := A) γ σ a)).pull τ :=
    congrArg (fun h => h (fibExtPt (A := A) γ σ a)) (B.naturality τ.op)
  rw [← hnat, fibExt_map_fibExtPt]

/-- Dependent Hofmann–Streicher family `DepHSFam (A.app (op I) γ).fam` extracted from
    `B : fibU.ext A ⟶ fibU.Ty`. -/
def depHSFamOfTy {Γ : cSet.{u + 1}} {A : Γ ⟶ fibU.{u}.Ty} (B : fibU.{u}.ext A ⟶ fibU.{u}.Ty)
    (I : CubeCat) (γ : Γ.obj (op I)) : DepHSFam.{u} (A.app (op I) γ).fam where
  fiber σ a := (depFibAt B γ σ a).fam.fiber (𝟙 _)
  restr τ σ a b :=
    cast (congrArg (fun X : FibFam.{u} _ => X.fam.fiber (𝟙 _)) (depFibAt_pull B γ τ σ a))
      ((depFibAt B γ σ a).fam.restr τ (𝟙 _) b)
  restr_id σ a b := by
    refine (cast_heq _ _).trans ?_
    exact heq_of_eq ((depFibAt B γ σ a).fam.restr_id (𝟙 _) b)
  restr_comp h f σ a b := by
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have haux : ∀ (X : FibFam.{u} _) (hX : (depFibAt B γ σ a).pull f = X),
        HEq ((depFibAt B γ σ a).fam.restr (h ≫ f) (𝟙 _) b)
          (X.fam.restr h (𝟙 _)
            (cast (congrArg (fun Y : FibFam.{u} _ => Y.fam.fiber (𝟙 _)) hX)
              ((depFibAt B γ σ a).fam.restr f (𝟙 _) b))) := by
      rintro _ rfl
      exact heq_of_eq ((depFibAt B γ σ a).fam.restr_comp h f (𝟙 _) b)
    exact haux _ (depFibAt_pull B γ f σ a)

/-- Helper: convert a `DepTube (depHSFamOfTy B I γ) g a φ` into a `Tube (depFibAt B γ g a).fam (𝟙 _) φ`. -/
def depTubeToFibTube {Γ : cSet.{u + 1}} {A : Γ ⟶ fibU.{u}.Ty} (B : fibU.{u}.ext A ⟶ fibU.{u}.Ty)
    (I : CubeCat) (γ : Γ.obj (op I)) {J : CubeCat}
    (g : CubeCat.prod J CubeCat.one ⟶ I) (a : (A.app (op I) γ).fam.fiber g) (φ : Face J.dim)
    (u : DepTube (depHSFamOfTy B I γ) g a φ) :
    Tube (depFibAt B γ g a).fam (𝟙 (CubeCat.prod J CubeCat.one)) φ where
  val σ hσ :=
    cast (congrArg (fun X : FibFam.{u} _ => X.fam.fiber (𝟙 _)) (depFibAt_pull B γ σ g a).symm)
      (u.val σ hσ)
  nat h σ hσ := by
    refine eq_of_heq ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have haux : ∀ (X : FibFam.{u} _) (hX : (depFibAt B γ g a).pull σ = X)
        (x : X.fam.fiber (𝟙 _)),
        HEq ((depFibAt B γ g a).fam.restr h σ
          (cast (congrArg (fun Y : FibFam.{u} _ => Y.fam.fiber (𝟙 _)) hX.symm) x))
          (X.fam.restr h (𝟙 _) x) := by
      rintro _ rfl _; rfl
    refine (haux _ (depFibAt_pull B γ σ g a) (u.val σ hσ)).trans ?_
    exact (cast_heq _ _).symm.trans (u.nat h σ hσ)

/-- Dependent Kan composition structure extracted from `B : fibU.ext A ⟶ fibU.Ty`! -/
def depCompStructOfTy {Γ : cSet.{u + 1}} {A : Γ ⟶ fibU.{u}.Ty} (B : fibU.{u}.ext A ⟶ fibU.{u}.Ty)
    (I : CubeCat) (γ : Γ.obj (op I)) : DepCompStruct (depHSFamOfTy B I γ) where
  comp {J} g a φ u b₀ hagree :=
    let u' := depTubeToFibTube B I γ g a φ u
    let b₀' : (depFibAt B γ g a).fam.fiber (CubeCat.face0 J ≫ 𝟙 (CubeCat.prod J CubeCat.one)) :=
      cast (congrArg (fun X : FibFam.{u} J => X.fam.fiber (𝟙 J)) (depFibAt_pull B γ (CubeCat.face0 J) g a).symm) b₀
    have hagree' : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
        (depFibAt B γ g a).fam.restr σ (CubeCat.face0 J ≫ 𝟙 (CubeCat.prod J CubeCat.one)) b₀' =
          u'.at0.val σ hσ := fun {K} σ hσ => by
      refine eq_of_heq ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have haux : ∀ (X : FibFam.{u} J) (hX : (depFibAt B γ g a).pull (CubeCat.face0 J) = X)
          (x : X.fam.fiber (𝟙 J)),
          HEq ((depFibAt B γ g a).fam.restr σ (CubeCat.face0 J)
            (cast (congrArg (fun Y : FibFam.{u} J => Y.fam.fiber (𝟙 J)) hX.symm) x))
            (X.fam.restr σ (𝟙 J) x) := by rintro _ rfl _; rfl
      refine (haux _ (depFibAt_pull B γ (CubeCat.face0 J) g a) b₀).trans ?_
      exact (cast_heq _ _).symm.trans (hagree σ hσ)
    cast (congrArg (fun X : FibFam.{u} J => X.fam.fiber (𝟙 J)) (depFibAt_pull B γ (CubeCat.face1 J) g a))
      ((depFibAt B γ g a).comp.comp (𝟙 (CubeCat.prod J CubeCat.one)) φ u' b₀' hagree')
  comp_face {J} g a φ u b₀ hagree {K} σ hσ := by
    dsimp only [depHSFamOfTy]
    refine (cast_heq _ _).trans ?_
    have haux : ∀ (X : FibFam.{u} J) (hX : (depFibAt B γ g a).pull (CubeCat.face1 J) = X)
        (x : (depFibAt B γ g a).fam.fiber (CubeCat.face1 J)),
        HEq (X.fam.restr σ (𝟙 J)
          (cast (congrArg (fun Y : FibFam.{u} J => Y.fam.fiber (𝟙 J)) hX) x))
          ((depFibAt B γ g a).fam.restr σ (CubeCat.face1 J) x) := by rintro _ rfl _; rfl
    refine (haux _ (depFibAt_pull B γ (CubeCat.face1 J) g a) _).trans ?_
    refine (heq_of_eq ((depFibAt B γ g a).comp.comp_face (𝟙 (CubeCat.prod J CubeCat.one)) φ _ _ _ σ hσ)).trans ?_
    exact cast_heq _ _
  comp_natural {K J} f g a φ u b₀ hagree b₀' hb₀' hagree' := by
    dsimp only [depHSFamOfTy]
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have haux : ∀ (X : FibFam.{u} J) (hX : (depFibAt B γ g a).pull (CubeCat.face1 J) = X)
        (x : (depFibAt B γ g a).fam.fiber (CubeCat.face1 J)),
        HEq (X.fam.restr f (𝟙 J)
          (cast (congrArg (fun Y : FibFam.{u} J => Y.fam.fiber (𝟙 J)) hX) x))
          ((depFibAt B γ g a).fam.restr f (CubeCat.face1 J) x) := by rintro _ rfl _; rfl
    refine (haux _ (depFibAt_pull B γ (CubeCat.face1 J) g a) _).trans ?_
    refine ((depFibAt B γ g a).comp.comp_natural f (𝟙 (CubeCat.prod J CubeCat.one)) φ _ _ _).trans ?_
    have hpull : (depFibAt B γ g a).pull (cubeLift f) =
        depFibAt B γ (cubeLift f ≫ g) ((A.app (op I) γ).fam.restr (cubeLift f) g a) :=
      depFibAt_pull B γ (cubeLift f) g a
    have hcomp_eq : ∀ (X : FibFam.{u} (CubeCat.prod K CubeCat.one))
        (hX : (depFibAt B γ g a).pull (cubeLift f) = X)
        (t₁ : Tube ((depFibAt B γ g a).pull (cubeLift f)).fam (𝟙 (CubeCat.prod K CubeCat.one)) (Face.subst f φ))
        (t₂ : Tube X.fam (𝟙 (CubeCat.prod K CubeCat.one)) (Face.subst f φ))
        (ht : ∀ {L} (σ : L ⟶ CubeCat.prod K CubeCat.one)
          (hσ : (Face.subst (CubeCat.wk K) (Face.subst f φ)).holds σ), HEq (t₁.val σ hσ) (t₂.val σ hσ))
        (x₁ : ((depFibAt B γ g a).pull (cubeLift f)).fam.fiber (CubeCat.face0 K ≫ 𝟙 _))
        (x₂ : X.fam.fiber (CubeCat.face0 K ≫ 𝟙 _)) (hx : HEq x₁ x₂) h₁ h₂,
        HEq (((depFibAt B γ g a).pull (cubeLift f)).comp.comp (𝟙 _) (Face.subst f φ) t₁ x₁ h₁)
          (X.comp.comp (𝟙 _) (Face.subst f φ) t₂ x₂ h₂) := by
      rintro _ rfl t₁ t₂ ht x₁ x₂ hx _ _
      have ht' : t₁ = t₂ := PartialElem.ext fun σ hσ => eq_of_heq (ht σ hσ)
      cases ht'; cases eq_of_heq hx; rfl
    change HEq (((depFibAt B γ g a).pull (cubeLift f)).comp.comp (𝟙 (CubeCat.prod K CubeCat.one)) (Face.subst f φ)
      ⟨(Tube.pull f (depTubeToFibTube B I γ g a φ u)).val, (Tube.pull f (depTubeToFibTube B I γ g a φ u)).nat⟩ _ _) _
    refine hcomp_eq _ hpull _ _ ?_ _ _ ?_ _ _
    · intro L σ hσ
      dsimp only [Tube.pull, depTubeToFibTube, DepTube.pull]
      exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
    · refine (cast_heq _ _).trans ?_
      have haux0 : ∀ (X : FibFam.{u} J) (hX : (depFibAt B γ g a).pull (CubeCat.face0 J) = X)
          (x : X.fam.fiber (𝟙 J)),
          HEq ((depFibAt B γ g a).fam.restr f (CubeCat.face0 J)
            (cast (congrArg (fun Y : FibFam.{u} J => Y.fam.fiber (𝟙 J)) hX.symm) x))
            (X.fam.restr f (𝟙 J) x) := by rintro _ rfl _; rfl
      refine (haux0 _ (depFibAt_pull B γ (CubeCat.face0 J) g a) b₀).trans ?_
      exact (cast_heq _ _).symm.trans (hb₀'.symm.trans (cast_heq _ _).symm)

/-- The dependent fibrant family `DepFibFam (A.app (op I) γ)` extracted from `B : fibU.ext A ⟶ fibU.Ty`! -/
def depFibFamOfTy {Γ : cSet.{u + 1}} {A : Γ ⟶ fibU.{u}.Ty} (B : fibU.{u}.ext A ⟶ fibU.{u}.Ty)
    (I : CubeCat) (γ : Γ.obj (op I)) : DepFibFam.{u} (A.app (op I) γ) where
  fam := depHSFamOfTy B I γ
  comp := depCompStructOfTy B I γ

/-- Naturality of `depFibFamOfTy` under cube restriction `σ : K ⟶ I`. -/
theorem depFibFamOfTy_pull {Γ : cSet.{u + 1}} {A : Γ ⟶ fibU.{u}.Ty}
    (B : fibU.{u}.ext A ⟶ fibU.{u}.Ty) {K I : CubeCat} (σ : K ⟶ I) (γ : Γ.obj (op I)) :
    HEq (depFibFamOfTy B K (Γ.map σ.op γ)) ((depFibFamOfTy B I γ).pull σ) := by
  have hA : A.app (op K) (Γ.map σ.op γ) = (A.app (op I) γ).pull σ :=
    congrArg (fun h => h γ) (A.naturality σ.op)
  have hpt : ∀ {J : CubeCat} (g : J ⟶ K)
      (a₁ : (A.app (op K) (Γ.map σ.op γ)).fam.fiber g)
      (a₂ : ((A.app (op I) γ).pull σ).fam.fiber g),
      HEq a₁ a₂ → fibExtPt (A := A) (Γ.map σ.op γ) g a₁ = fibExtPt (A := A) γ (g ≫ σ) a₂ := by
    intro J g a₁ a₂ ha
    dsimp only [fibExtPt]
    have hγ : Γ.map g.op (Γ.map σ.op γ) = Γ.map (g ≫ σ).op γ :=
      (congrArg (fun h => h γ) (Γ.map_comp σ.op g.op)).symm
    exact Sigma.ext hγ ((cast_heq _ _).trans (ha.trans (cast_heq _ _).symm))
  have hdep : ∀ {J : CubeCat} (g : J ⟶ K)
      (a₁ : (A.app (op K) (Γ.map σ.op γ)).fam.fiber g)
      (a₂ : ((A.app (op I) γ).pull σ).fam.fiber g),
      HEq a₁ a₂ → depFibAt B (Γ.map σ.op γ) g a₁ = depFibAt B γ (g ≫ σ) a₂ :=
    fun g a₁ a₂ ha => congrArg (B.app (op _)) (hpt g a₁ a₂ ha)
  refine depFibFam_heq hA ?_ ?_ ?_
  · intro J g a₁ a₂ ha
    exact congrArg (fun X : FibFam.{u} J => X.fam.fiber (𝟙 J)) (hdep g a₁ a₂ ha)
  · intro L J τ g a₁ a₂ ha b₁ b₂ hb
    dsimp only [depFibFamOfTy, DepFibFam.pull, DepHSFam.pull, depHSFamOfTy]
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have haux : ∀ (X₁ X₂ : FibFam.{u} J) (hX : X₁ = X₂)
        (x₁ : X₁.fam.fiber (𝟙 J)) (x₂ : X₂.fam.fiber (𝟙 J)),
        HEq x₁ x₂ → HEq (X₁.fam.restr τ (𝟙 J) x₁) (X₂.fam.restr τ (𝟙 J) x₂) := by
      rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
    exact haux _ _ (hdep g a₁ a₂ ha) b₁ b₂ hb
  · intro J g a₁ a₂ ha φ u₁ u₂ hu b₁ b₂ hb h₁ h₂
    dsimp only [depFibFamOfTy, DepFibFam.pull, depCompStructOfTy]
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have hcomp_eq : ∀ (X₁ X₂ : FibFam.{u} (CubeCat.prod J CubeCat.one)) (hX : X₁ = X₂)
        (t₁ : Tube X₁.fam (𝟙 _) φ) (t₂ : Tube X₂.fam (𝟙 _) φ)
        (ht : ∀ {L} (τ : L ⟶ CubeCat.prod J CubeCat.one) (hτ : (Face.subst (CubeCat.wk J) φ).holds τ),
          HEq (t₁.val τ hτ) (t₂.val τ hτ))
        (x₁ : X₁.fam.fiber (CubeCat.face0 J ≫ 𝟙 _)) (x₂ : X₂.fam.fiber (CubeCat.face0 J ≫ 𝟙 _))
        (hx : HEq x₁ x₂) h₁' h₂',
        HEq (X₁.comp.comp (𝟙 _) φ t₁ x₁ h₁') (X₂.comp.comp (𝟙 _) φ t₂ x₂ h₂') := by
      rintro _ _ rfl t₁ t₂ ht x₁ x₂ hx _ _
      have ht' : t₁ = t₂ := PartialElem.ext fun τ hτ => eq_of_heq (ht τ hτ)
      cases ht'; cases eq_of_heq hx; rfl
    refine hcomp_eq _ _ (hdep g a₁ a₂ ha) _ _ ?_ _ _ ?_ _ _
    · intro L τ hτ
      dsimp only [depTubeToFibTube]
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have hu_val : ∀ (A₁ A₂ : FibFam.{u} K) (hA' : A₁ = A₂)
          (B₁ : DepHSFam.{u} A₁.fam) (B₂ : DepHSFam.{u} A₂.fam) (hB' : HEq B₁ B₂)
          (x₁ : A₁.fam.fiber g) (x₂ : A₂.fam.fiber g) (hx : HEq x₁ x₂)
          (v₁ : DepTube B₁ g x₁ φ) (v₂ : DepTube B₂ g x₂ φ),
          HEq v₁ v₂ → HEq (v₁.val τ hτ) (v₂.val τ hτ) := by
        rintro _ _ rfl _ _ hB' _ _ hx _ _ hv
        cases eq_of_heq hB'; cases eq_of_heq hx; cases eq_of_heq hv; rfl
      have hfam_heq : HEq (depHSFamOfTy B K (Γ.map σ.op γ)) ((depHSFamOfTy B I γ).pull σ) := by
        have h := hA
        have haux2 : ∀ (A₁ A₂ : FibFam.{u} K) (hA' : A₁ = A₂)
            (F₁ : DepHSFam.{u} A₁.fam) (F₂ : DepHSFam.{u} A₂.fam),
            (∀ {M} (ρ : M ⟶ K) (y₁ : A₁.fam.fiber ρ) (y₂ : A₂.fam.fiber ρ), HEq y₁ y₂ → F₁.fiber ρ y₁ = F₂.fiber ρ y₂) →
            (∀ {N M} (ρ₁ : N ⟶ M) (ρ₂ : M ⟶ K) {y₁ : A₁.fam.fiber ρ₂} {y₂ : A₂.fam.fiber ρ₂} (_ : HEq y₁ y₂)
              (z₁ : F₁.fiber ρ₂ y₁) (z₂ : F₂.fiber ρ₂ y₂), HEq z₁ z₂ → HEq (F₁.restr ρ₁ ρ₂ z₁) (F₂.restr ρ₁ ρ₂ z₂)) →
            HEq F₁ F₂ := by
          rintro _ _ rfl _ _ hf hr
          exact heq_of_eq (depHSFam_ext (fun ρ y => hf ρ y y HEq.rfl) (fun {_ _} ρ₁ ρ₂ {_} z₁ z₂ hz => hr ρ₁ ρ₂ HEq.rfl z₁ z₂ hz))
        refine haux2 _ _ h _ _ (fun ρ y₁ y₂ hy => congrArg (fun X : FibFam.{u} _ => X.fam.fiber (𝟙 _)) (hdep ρ y₁ y₂ hy)) ?_
        intro N M ρ₁ ρ₂ y₁ y₂ hy z₁ z₂ hz
        dsimp only [depHSFamOfTy, DepHSFam.pull]
        refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
        have haux3 : ∀ (X₁ X₂ : FibFam.{u} M) (hX : X₁ = X₂)
            (w₁ : X₁.fam.fiber (𝟙 M)) (w₂ : X₂.fam.fiber (𝟙 M)),
            HEq w₁ w₂ → HEq (X₁.fam.restr ρ₁ (𝟙 M) w₁) (X₂.fam.restr ρ₁ (𝟙 M) w₂) := by
          rintro _ _ rfl _ _ hw; cases eq_of_heq hw; rfl
        exact haux3 _ _ (hdep ρ₂ y₁ y₂ hy) z₁ z₂ hz
      exact hu_val _ _ hA _ _ hfam_heq _ _ ha _ _ hu
    · exact (cast_heq _ _).trans (hb.trans (cast_heq _ _).symm)

/-- Naturality of `depFibFamOfTy` under context substitution `σ : Δ ⟶ Γ`. -/
theorem depFibFamOfTy_substWk {Δ Γ : cSet.{u + 1}} (σ : Δ ⟶ Γ)
    {A : Γ ⟶ fibU.{u}.Ty} {σA : Δ ⟶ fibU.{u}.Ty} (eq : σ ≫ A = σA)
    (B : fibU.{u}.ext A ⟶ fibU.{u}.Ty) (I : CubeCat) (δ : Δ.obj (op I)) :
    HEq (depFibFamOfTy (fibU.{u}.substWk σ A σA eq ≫ B) I δ)
      (depFibFamOfTy B I (σ.app (op I) δ)) := by
  have hA : σA.app (op I) δ = A.app (op I) (σ.app (op I) δ) := by
    rw [← eq]; rfl
  have hpt : ∀ {J : CubeCat} (g : J ⟶ I)
      (a₁ : (σA.app (op I) δ).fam.fiber g) (a₂ : (A.app (op I) (σ.app (op I) δ)).fam.fiber g),
      HEq a₁ a₂ →
      (fibU.{u}.substWk σ A σA eq).app (op J) (fibExtPt (A := σA) δ g a₁) =
        fibExtPt (A := A) (σ.app (op I) δ) g a₂ := by
    intro J g a₁ a₂ ha
    have hdisp : ((fibU.{u}.substWk σ A σA eq).app (op J) (fibExtPt (A := σA) δ g a₁)).1 =
        σ.app (op J) (Δ.map g.op δ) :=
      congrArg (fun h => h (fibExtPt (A := σA) δ g a₁))
        (NatTrans.congr_app (fibU.{u}.substWk_disp σ A σA eq) (op J))
    have hvar : (fibU.{u}.var A).app (op J)
        ((fibU.{u}.substWk σ A σA eq).app (op J) (fibExtPt (A := σA) δ g a₁)) =
        (fibU.{u}.var σA).app (op J) (fibExtPt (A := σA) δ g a₁) :=
      congrArg (fun h => h (fibExtPt (A := σA) δ g a₁))
        (NatTrans.congr_app (fibU.{u}.substWk_var σ A σA eq) (op J))
    have hnatσ : σ.app (op J) (Δ.map g.op δ) = Γ.map g.op (σ.app (op I) δ) :=
      congrArg (fun h => h δ) (σ.naturality g.op)
    refine Sigma.ext (hdisp.trans hnatσ) ?_
    have hsnd : ∀ {α : Type (u + 1)} {β : α → Type u} {x y : Sigma β}, x = y → HEq x.2 y.2 := by
      rintro _ _ _ _ rfl; rfl
    exact (hsnd hvar).trans ((cast_heq _ _).trans (ha.trans (cast_heq _ _).symm))
  have hdep : ∀ {J : CubeCat} (g : J ⟶ I)
      (a₁ : (σA.app (op I) δ).fam.fiber g) (a₂ : (A.app (op I) (σ.app (op I) δ)).fam.fiber g),
      HEq a₁ a₂ →
      depFibAt (fibU.{u}.substWk σ A σA eq ≫ B) δ g a₁ = depFibAt B (σ.app (op I) δ) g a₂ :=
    fun g a₁ a₂ ha => congrArg (B.app (op _)) (hpt g a₁ a₂ ha)
  refine depFibFam_heq hA ?_ ?_ ?_
  · intro J g a₁ a₂ ha
    exact congrArg (fun X : FibFam.{u} J => X.fam.fiber (𝟙 J)) (hdep g a₁ a₂ ha)
  · intro L J τ g a₁ a₂ ha b₁ b₂ hb
    dsimp only [depFibFamOfTy, depHSFamOfTy]
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have haux : ∀ (X₁ X₂ : FibFam.{u} J) (hX : X₁ = X₂)
        (x₁ : X₁.fam.fiber (𝟙 J)) (x₂ : X₂.fam.fiber (𝟙 J)),
        HEq x₁ x₂ → HEq (X₁.fam.restr τ (𝟙 J) x₁) (X₂.fam.restr τ (𝟙 J) x₂) := by
      rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
    exact haux _ _ (hdep g a₁ a₂ ha) b₁ b₂ hb
  · intro J g a₁ a₂ ha φ u₁ u₂ hu b₁ b₂ hb h₁ h₂
    dsimp only [depFibFamOfTy, depCompStructOfTy]
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have hcomp_eq : ∀ (X₁ X₂ : FibFam.{u} (CubeCat.prod J CubeCat.one)) (hX : X₁ = X₂)
        (t₁ : Tube X₁.fam (𝟙 _) φ) (t₂ : Tube X₂.fam (𝟙 _) φ)
        (ht : ∀ {L} (τ : L ⟶ CubeCat.prod J CubeCat.one) (hτ : (Face.subst (CubeCat.wk J) φ).holds τ),
          HEq (t₁.val τ hτ) (t₂.val τ hτ))
        (x₁ : X₁.fam.fiber (CubeCat.face0 J ≫ 𝟙 _)) (x₂ : X₂.fam.fiber (CubeCat.face0 J ≫ 𝟙 _))
        (hx : HEq x₁ x₂) h₁' h₂',
        HEq (X₁.comp.comp (𝟙 _) φ t₁ x₁ h₁') (X₂.comp.comp (𝟙 _) φ t₂ x₂ h₂') := by
      rintro _ _ rfl t₁ t₂ ht x₁ x₂ hx _ _
      have ht' : t₁ = t₂ := PartialElem.ext fun τ hτ => eq_of_heq (ht τ hτ)
      cases ht'; cases eq_of_heq hx; rfl
    refine hcomp_eq _ _ (hdep g a₁ a₂ ha) _ _ ?_ _ _ ?_ _ _
    · intro L τ hτ
      dsimp only [depTubeToFibTube]
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have hu_val : ∀ (A₁ A₂ : FibFam.{u} I) (hA' : A₁ = A₂)
          (B₁ : DepHSFam.{u} A₁.fam) (B₂ : DepHSFam.{u} A₂.fam) (hB' : HEq B₁ B₂)
          (x₁ : A₁.fam.fiber g) (x₂ : A₂.fam.fiber g) (hx : HEq x₁ x₂)
          (v₁ : DepTube B₁ g x₁ φ) (v₂ : DepTube B₂ g x₂ φ),
          HEq v₁ v₂ → HEq (v₁.val τ hτ) (v₂.val τ hτ) := by
        rintro _ _ rfl _ _ hB' _ _ hx _ _ hv
        cases eq_of_heq hB'; cases eq_of_heq hx; cases eq_of_heq hv; rfl
      have hfam_heq : HEq (depHSFamOfTy (fibU.{u}.substWk σ A σA eq ≫ B) I δ)
          (depHSFamOfTy B I (σ.app (op I) δ)) := by
        have haux2 : ∀ (A₁ A₂ : FibFam.{u} I) (hA' : A₁ = A₂)
            (F₁ : DepHSFam.{u} A₁.fam) (F₂ : DepHSFam.{u} A₂.fam),
            (∀ {M} (ρ : M ⟶ I) (y₁ : A₁.fam.fiber ρ) (y₂ : A₂.fam.fiber ρ), HEq y₁ y₂ → F₁.fiber ρ y₁ = F₂.fiber ρ y₂) →
            (∀ {N M} (ρ₁ : N ⟶ M) (ρ₂ : M ⟶ I) {y₁ : A₁.fam.fiber ρ₂} {y₂ : A₂.fam.fiber ρ₂} (_ : HEq y₁ y₂)
              (z₁ : F₁.fiber ρ₂ y₁) (z₂ : F₂.fiber ρ₂ y₂), HEq z₁ z₂ → HEq (F₁.restr ρ₁ ρ₂ z₁) (F₂.restr ρ₁ ρ₂ z₂)) →
            HEq F₁ F₂ := by
          rintro _ _ rfl _ _ hf hr
          exact heq_of_eq (depHSFam_ext (fun ρ y => hf ρ y y HEq.rfl) (fun {_ _} ρ₁ ρ₂ {_} z₁ z₂ hz => hr ρ₁ ρ₂ HEq.rfl z₁ z₂ hz))
        refine haux2 _ _ hA _ _ (fun ρ y₁ y₂ hy => congrArg (fun X : FibFam.{u} _ => X.fam.fiber (𝟙 _)) (hdep ρ y₁ y₂ hy)) ?_
        intro N M ρ₁ ρ₂ y₁ y₂ hy z₁ z₂ hz
        dsimp only [depHSFamOfTy]
        refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
        have haux3 : ∀ (X₁ X₂ : FibFam.{u} M) (hX : X₁ = X₂)
            (w₁ : X₁.fam.fiber (𝟙 M)) (w₂ : X₂.fam.fiber (𝟙 M)),
            HEq w₁ w₂ → HEq (X₁.fam.restr ρ₁ (𝟙 M) w₁) (X₂.fam.restr ρ₁ (𝟙 M) w₂) := by
          rintro _ _ rfl _ _ hw; cases eq_of_heq hw; rfl
        exact haux3 _ _ (hdep ρ₂ y₁ y₂ hy) z₁ z₂ hz
      exact hu_val _ _ hA _ _ hfam_heq _ _ ha _ _ hu
    · exact (cast_heq _ _).trans (hb.trans (cast_heq _ _).symm)

/-! ## 3. `PolymorphicSigma` on `fibU` -/

/-- Semantic `Σ`-type `fibSig B : Γ ⟶ fibU.Ty` from `fibSigmaFam`. -/
def fibSig {Γ : cSet.{u + 1}} {A : Γ ⟶ fibU.{u}.Ty}
    (B : fibU.{u}.ext A ⟶ fibU.{u}.Ty) : Γ ⟶ fibU.{u}.Ty where
  app I := TypeCat.ofHom (fun γ => fibSigmaFam (A.app I γ) (depFibFamOfTy B I.unop γ))
  naturality I J f := type_hom_ext fun γ => by
    change fibSigmaFam (A.app J (Γ.map f γ)) (depFibFamOfTy B J.unop (Γ.map f γ)) =
      (fibSigmaFam (A.app I γ) (depFibFamOfTy B I.unop γ)).pull f.unop
    rw [fibSigmaFam_pull]
    exact fibSigmaFam_congr (congrArg (fun h => h γ) (A.naturality f)) (depFibFamOfTy_pull B f.unop γ)

theorem fibSig_comp {Γ Δ : cSet.{u + 1}} (σ : Δ ⟶ Γ) (A : Γ ⟶ fibU.{u}.Ty)
    {σA : Δ ⟶ fibU.{u}.Ty} (eq : σ ≫ A = σA) (B : fibU.{u}.ext A ⟶ fibU.{u}.Ty) :
    fibSig (fibU.{u}.substWk σ A σA eq ≫ B) = σ ≫ fibSig B := by
  refine NatTrans.ext (funext fun I => type_hom_ext fun δ => ?_)
  have hA : σA.app I δ = A.app I (σ.app I δ) := by rw [← eq]; rfl
  exact fibSigmaFam_congr hA (depFibFamOfTy_substWk σ eq B I.unop δ)

/-- Context associativity isomorphism `fibExt B ≅ fibExt (fibSig B)`. -/
def fibSigAssoc {Γ : cSet.{u + 1}} {A : Γ ⟶ fibU.{u}.Ty}
    (B : fibU.{u}.ext A ⟶ fibU.{u}.Ty) :
    fibU.{u}.ext B ≅ fibU.{u}.ext (fibSig B) where
  hom :=
    { app := fun I => TypeCat.ofHom (fun ⟨⟨γ, a⟩, b⟩ =>
        ⟨γ, ⟨a, cast (congrArg (fun p => (B.app I p).fam.fiber (𝟙 I.unop)) (fibExtPt_id (A := A) γ a).symm) b⟩⟩)
      naturality := fun I J f => type_hom_ext fun ⟨⟨γ, a⟩, b⟩ => by
        refine Sigma.ext rfl ?_
        refine (?_ : HEq _ _).trans (cast_heq _ _).symm
        have hpair : ∀ (A₁ A₂ : FibFam.{u} J.unop) (hA' : A₁ = A₂)
            (B₁ : DepFibFam.{u} A₁) (B₂ : DepFibFam.{u} A₂) (hB' : HEq B₁ B₂)
            (x₁ : A₁.fam.fiber (𝟙 J.unop)) (x₂ : A₂.fam.fiber (𝟙 J.unop)) (_ : HEq x₁ x₂)
            (y₁ : B₁.fam.fiber (𝟙 J.unop) x₁) (y₂ : B₂.fam.fiber (𝟙 J.unop) x₂) (_ : HEq y₁ y₂),
            HEq (⟨x₁, y₁⟩ : (fibSigmaFam A₁ B₁).fam.fiber (𝟙 J.unop))
              (⟨x₂, y₂⟩ : (fibSigmaFam A₂ B₂).fam.fiber (𝟙 J.unop)) := by
          rintro _ _ rfl _ _ hB' _ _ hx _ _ hy
          cases eq_of_heq hB'; cases eq_of_heq hx; cases eq_of_heq hy; rfl
        refine hpair _ _ (congrArg (fun h => h γ) (A.naturality f)) _ _ (depFibFamOfTy_pull B f.unop γ)
          _ _ (cast_heq _ _) _ _ ?_
        refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
        dsimp only [fibSig, fibSigmaFam, pshSigmaFam, depFibFamOfTy, depHSFamOfTy]
        refine (?_ : HEq _ _).trans (cast_heq _ _).symm
        have haux : ∀ (p₁ p₂ : (fibExt A).obj I) (hp : p₁ = p₂)
            (x₁ : (B.app I p₁).fam.fiber (𝟙 I.unop)) (x₂ : (B.app I p₂).fam.fiber (𝟙 I.unop)),
            HEq x₁ x₂ → HEq ((B.app I p₁).fam.restr f.unop (𝟙 I.unop) x₁)
              ((B.app I p₂).fam.restr f.unop (𝟙 I.unop) x₂) := by
          rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
        exact haux _ _ (fibExtPt_id (A := A) γ a).symm b _ (cast_heq _ _).symm }
  inv :=
    { app := fun I => TypeCat.ofHom (fun ⟨γ, ⟨a, b⟩⟩ =>
        ⟨⟨γ, a⟩, cast (congrArg (fun p => (B.app I p).fam.fiber (𝟙 I.unop)) (fibExtPt_id (A := A) γ a)) b⟩)
      naturality := fun I J f => type_hom_ext fun ⟨γ, ⟨a, b⟩⟩ => by
        have hbase : (⟨Γ.map f γ,
            (cast (congrArg (fun X : FibFam.{u} J.unop => X.fam.fiber (𝟙 J.unop))
              (congrArg (fun h => h γ) ((fibSig B).naturality f)).symm)
              (((fibSig B).app I γ).fam.restr f.unop (𝟙 I.unop) ⟨a, b⟩)).1⟩ : (fibExt A).obj J) =
            (fibExt A).map f ⟨γ, a⟩ := by
          refine Sigma.ext rfl ?_
          refine (?_ : HEq _ _).trans (cast_heq _ _).symm
          have hproj : ∀ (A₁ A₂ : FibFam.{u} J.unop) (hA' : A₁ = A₂)
              (B₁ : DepFibFam.{u} A₁) (B₂ : DepFibFam.{u} A₂) (hB' : HEq B₁ B₂)
              (p₁ : (fibSigmaFam A₁ B₁).fam.fiber (𝟙 J.unop))
              (p₂ : (fibSigmaFam A₂ B₂).fam.fiber (𝟙 J.unop)),
              HEq p₁ p₂ → HEq p₁.1 p₂.1 := by
            rintro _ _ rfl _ _ hB' _ _ hp; cases eq_of_heq hB'; cases eq_of_heq hp; rfl
          exact hproj _ _ (congrArg (fun h => h γ) (A.naturality f)) _ _ (depFibFamOfTy_pull B f.unop γ)
            _ _ (cast_heq _ _)
        refine Sigma.ext hbase ?_
        refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
        have hproj2 : ∀ (A₁ A₂ : FibFam.{u} J.unop) (hA' : A₁ = A₂)
            (B₁ : DepFibFam.{u} A₁) (B₂ : DepFibFam.{u} A₂) (hB' : HEq B₁ B₂)
            (p₁ : (fibSigmaFam A₁ B₁).fam.fiber (𝟙 J.unop))
            (p₂ : (fibSigmaFam A₂ B₂).fam.fiber (𝟙 J.unop)),
            HEq p₁ p₂ → HEq p₁.2 p₂.2 := by
          rintro _ _ rfl _ _ hB' _ _ hp; cases eq_of_heq hB'; cases eq_of_heq hp; rfl
        refine (hproj2 _ _ (congrArg (fun h => h γ) (A.naturality f)) _ _ (depFibFamOfTy_pull B f.unop γ)
          _ _ (cast_heq _ _)).trans ?_
        dsimp only [fibSig, fibSigmaFam, pshSigmaFam, depFibFamOfTy, depHSFamOfTy]
        refine (cast_heq _ _).trans ?_
        have haux : ∀ (p₁ p₂ : (fibExt A).obj I) (hp : p₁ = p₂)
            (x₁ : (B.app I p₁).fam.fiber (𝟙 I.unop)) (x₂ : (B.app I p₂).fam.fiber (𝟙 I.unop)),
            HEq x₁ x₂ → HEq ((B.app I p₁).fam.restr f.unop (𝟙 I.unop) x₁)
              ((B.app I p₂).fam.restr f.unop (𝟙 I.unop) x₂) := by
          rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
        exact haux _ _ (fibExtPt_id (A := A) γ a) b _ (cast_heq _ _).symm }
  hom_inv_id := NatTrans.ext (funext fun _ => type_hom_ext fun ⟨⟨_, _⟩, _⟩ => by
    refine Sigma.ext rfl ?_
    exact (cast_heq _ _).trans (cast_heq _ _))
  inv_hom_id := NatTrans.ext (funext fun _ => type_hom_ext fun ⟨_, ⟨_, _⟩⟩ => by
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl ?_))
    exact (cast_heq _ _).trans (cast_heq _ _))

/-- `PolymorphicSigma` structure on the fibrant cubical universe `fibU.{u}`! -/
def fibU_polySigma : PolymorphicSigma fibU.{u} fibU.{u} fibU.{u} :=
  PolymorphicSigma.mk'
    (Sig := fun B => fibSig B)
    (Sig_comp := fun σ A _ eq B => fibSig_comp σ A eq B)
    (assoc := fun B => fibSigAssoc B)
    (assoc_comp := fun {Γ Δ} σ {A σA} eq B => by
      apply (fibU.{u}.disp_pullback (fibSig B)).hom_ext
      · rw [Category.assoc, fibU.{u}.substWk_var]
        refine NatTrans.ext (funext fun I => type_hom_ext fun ⟨⟨δ, a⟩, b⟩ => ?_)
        have hA : σA.app I δ = A.app I (σ.app I δ) := by rw [← eq]; rfl
        have hvar : (fibU.{u}.var A).app I ((fibU.{u}.substWk σ A σA eq).app I ⟨δ, a⟩) =
            (fibU.{u}.var σA).app I ⟨δ, a⟩ :=
          congrArg (fun h => h ⟨δ, a⟩) (NatTrans.congr_app (fibU.{u}.substWk_var σ A σA eq) I)
        have hsig_eq : (fibSig (fibU.{u}.substWk σ A σA eq ≫ B)).app I δ = (fibSig B).app I (σ.app I δ) :=
          congrArg (fun h => h δ) (NatTrans.congr_app (fibSig_comp σ A eq B) I)
        have hdispB : ((fibU.{u}.substWk (fibU.{u}.substWk σ A σA eq) B _ rfl).app I ⟨⟨δ, a⟩, b⟩).1 =
            (fibU.{u}.substWk σ A σA eq).app I ⟨δ, a⟩ :=
          congrArg (fun h => h ⟨⟨δ, a⟩, b⟩)
            (NatTrans.congr_app (fibU.{u}.substWk_disp (fibU.{u}.substWk σ A σA eq) B _ rfl) I)
        have hdispA : ((fibU.{u}.substWk σ A σA eq).app I ⟨δ, a⟩).1 = σ.app I δ :=
          congrArg (fun h => h ⟨δ, a⟩) (NatTrans.congr_app (fibU.{u}.substWk_disp σ A σA eq) I)
        have hbase_eq : ((fibU.{u}.substWk (fibU.{u}.substWk σ A σA eq) B _ rfl).app I ⟨⟨δ, a⟩, b⟩).1.1 =
            σ.app I δ := (congrArg Sigma.fst hdispB).trans hdispA
        have hsnd : ∀ {α : Type (u + 1)} {β : α → Type u} {x y : Sigma β}, x = y → HEq x.2 y.2 := by
          rintro _ _ _ _ rfl; rfl
        refine Sigma.ext (hsig_eq.trans (congrArg ((fibSig B).app I) hbase_eq.symm)) ?_
        have hpair : ∀ (A₁ A₂ : FibFam.{u} I.unop) (hA' : A₁ = A₂)
            (B₁ : DepFibFam.{u} A₁) (B₂ : DepFibFam.{u} A₂) (hB' : HEq B₁ B₂)
            (x₁ : A₁.fam.fiber (𝟙 I.unop)) (x₂ : A₂.fam.fiber (𝟙 I.unop)) (_ : HEq x₁ x₂)
            (y₁ : B₁.fam.fiber (𝟙 I.unop) x₁) (y₂ : B₂.fam.fiber (𝟙 I.unop) x₂) (_ : HEq y₁ y₂),
            HEq (⟨x₁, y₁⟩ : (fibSigmaFam A₁ B₁).fam.fiber (𝟙 I.unop))
              (⟨x₂, y₂⟩ : (fibSigmaFam A₂ B₂).fam.fiber (𝟙 I.unop)) := by
          rintro _ _ rfl _ _ hB' _ _ hx _ _ hy
          cases eq_of_heq hB'; cases eq_of_heq hx; cases eq_of_heq hy; rfl
        have hrhs_var : (fibU.{u}.var B).app I
            ((fibU.{u}.substWk (fibU.{u}.substWk σ A σA eq) B _ rfl).app I ⟨⟨δ, a⟩, b⟩) =
            (fibU.{u}.var (fibU.{u}.substWk σ A σA eq ≫ B)).app I ⟨⟨δ, a⟩, b⟩ :=
          congrArg (fun h => h ⟨⟨δ, a⟩, b⟩)
            (NatTrans.congr_app (fibU.{u}.substWk_var (fibU.{u}.substWk σ A σA eq) B _ rfl) I)
        have hA2 : σA.app I δ = A.app I ((fibU.{u}.substWk (fibU.{u}.substWk σ A σA eq) B _ rfl).app I ⟨⟨δ, a⟩, b⟩).1.1 :=
          hA.trans (congrArg (A.app I) hbase_eq.symm)
        have hB2 : HEq (depFibFamOfTy (fibU.{u}.substWk σ A σA eq ≫ B) I.unop δ)
            (depFibFamOfTy B I.unop ((fibU.{u}.substWk (fibU.{u}.substWk σ A σA eq) B _ rfl).app I ⟨⟨δ, a⟩, b⟩).1.1) := by
          rw [hbase_eq]; exact depFibFamOfTy_substWk σ eq B I.unop δ
        refine hpair _ _ hA2 _ _ hB2 _ _ ?_ _ _ ?_
        · exact (hsnd hvar).symm.trans (hsnd hdispB).symm
        · exact (cast_heq _ _).trans ((hsnd hrhs_var).symm.trans (cast_heq _ _).symm)
      · rw [Category.assoc, fibU.{u}.substWk_disp]
        refine NatTrans.ext (funext fun I => type_hom_ext fun ⟨⟨δ, a⟩, b⟩ => ?_)
        have h2 := congrArg (fun h => h ⟨⟨δ, a⟩, b⟩)
          (NatTrans.congr_app (fibU.{u}.substWk_disp (fibU.{u}.substWk σ A σA eq) B _ rfl) I)
        have h3 := congrArg (fun h => h ⟨δ, a⟩)
          (NatTrans.congr_app (fibU.{u}.substWk_disp σ A σA eq) I)
        exact h3.symm.trans (congrArg Sigma.fst h2.symm))
    (assoc_disp := fun _ => NatTrans.ext (funext fun _ => type_hom_ext fun _ => rfl))

/-! ## 4. `PolymorphicPi` on `fibU` -/

/-- Semantic `Π`-type `fibPi B : Γ ⟶ fibU.Ty` from `fibPiFam`. -/
def fibPi {Γ : cSet.{u + 1}} {A : Γ ⟶ fibU.{u}.Ty}
    (B : fibU.{u}.ext A ⟶ fibU.{u}.Ty) : Γ ⟶ fibU.{u}.Ty where
  app I := TypeCat.ofHom (fun γ => fibPiFam (A.app I γ) (depFibFamOfTy B I.unop γ))
  naturality I J f := type_hom_ext fun γ => by
    change fibPiFam (A.app J (Γ.map f γ)) (depFibFamOfTy B J.unop (Γ.map f γ)) =
      (fibPiFam (A.app I γ) (depFibFamOfTy B I.unop γ)).pull f.unop
    rw [fibPiFam_pull]
    exact fibPiFam_congr (congrArg (fun h => h γ) (A.naturality f)) (depFibFamOfTy_pull B f.unop γ)

theorem fibPi_comp {Γ Δ : cSet.{u + 1}} (σ : Δ ⟶ Γ) (A : Γ ⟶ fibU.{u}.Ty)
    {σA : Δ ⟶ fibU.{u}.Ty} (eq : σ ≫ A = σA) (B : fibU.{u}.ext A ⟶ fibU.{u}.Ty) :
    fibPi (fibU.{u}.substWk σ A σA eq ≫ B) = σ ≫ fibPi B := by
  refine NatTrans.ext (funext fun I => type_hom_ext fun δ => ?_)
  have hA : σA.app I δ = A.app I (σ.app I δ) := by rw [← eq]; rfl
  exact fibPiFam_congr hA (depFibFamOfTy_substWk σ eq B I.unop δ)

/-- Lambda abstraction `fibLam B b b_tp : Γ ⟶ fibU.Tm`. -/
def fibLam {Γ : cSet.{u + 1}} {A : Γ ⟶ fibU.{u}.Ty} (B : fibU.{u}.ext A ⟶ fibU.{u}.Ty)
    (b : fibU.{u}.ext A ⟶ fibU.{u}.Tm) (b_tp : b ≫ fibU.{u}.tp = B) : Γ ⟶ fibU.{u}.Tm where
  app I := TypeCat.ofHom (fun γ =>
    ⟨fibPiFam (A.app I γ) (depFibFamOfTy B I.unop γ),
      ⟨fun {K} σ a =>
          cast (congrArg (fun X : FibFam.{u} K => X.fam.fiber (𝟙 K))
            (congrArg (fun h => h (fibExtPt (A := A) γ σ a)) (NatTrans.congr_app b_tp (op K))))
            (b.app (op K) (fibExtPt (A := A) γ σ a)).2,
        fun {L K} h σ a => by
          dsimp only [depFibFamOfTy, depHSFamOfTy]
          refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
          have hbtp : (b.app (op K) (fibExtPt (A := A) γ σ a)).1 = depFibAt B γ σ a :=
            congrArg (fun h => h (fibExtPt (A := A) γ σ a)) (NatTrans.congr_app b_tp (op K))
          have haux : ∀ (X₁ X₂ : FibFam.{u} K) (hX : X₁ = X₂) (x : X₁.fam.fiber (𝟙 K)),
              HEq (X₂.fam.restr h (𝟙 K) (cast (congrArg (fun Y : FibFam.{u} K => Y.fam.fiber (𝟙 K)) hX) x))
                (X₁.fam.restr h (𝟙 K) x) := by rintro _ _ rfl _; rfl
          refine (haux _ _ hbtp _).trans ?_
          have hnat : b.app (op L) ((fibExt A).map h.op (fibExtPt (A := A) γ σ a)) =
              fibTm.map h.op (b.app (op K) (fibExtPt (A := A) γ σ a)) :=
            congrArg (fun f => f (fibExtPt (A := A) γ σ a)) (b.naturality h.op)
          have hsnd : ∀ {α : Type (u + 1)} {β : α → Type u} {x y : Sigma β}, x = y → HEq x.2 y.2 := by
            rintro _ _ _ _ rfl; rfl
          have h2 : HEq ((b.app (op K) (fibExtPt (A := A) γ σ a)).1.fam.restr h (𝟙 K)
              (b.app (op K) (fibExtPt (A := A) γ σ a)).2)
              (b.app (op L) ((fibExt A).map h.op (fibExtPt (A := A) γ σ a))).2 :=
            (hsnd hnat).symm
          refine h2.trans ?_
          rw [fibExt_map_fibExtPt]; rfl ⟩⟩)
  naturality I J f := type_hom_ext fun γ => by
    have hty : fibPiFam (A.app J (Γ.map f γ)) (depFibFamOfTy B J.unop (Γ.map f γ)) =
        (fibPiFam (A.app I γ) (depFibFamOfTy B I.unop γ)).pull f.unop :=
      congrArg (fun h => h γ) ((fibPi B).naturality f)
    refine Sigma.ext hty ?_
    have hsub : ∀ (A₁ A₂ : FibFam.{u} J.unop) (hA : A₁ = A₂)
        (B₁ : DepFibFam.{u} A₁) (B₂ : DepFibFam.{u} A₂) (hB : HEq B₁ B₂)
        (fn₁ : (fibPiFam A₁ B₁).fam.fiber (𝟙 J.unop))
        (fn₂ : (fibPiFam A₂ B₂).fam.fiber (𝟙 J.unop)),
        (∀ {K : CubeCat} (σ : K ⟶ J.unop) (a₁ : A₁.fam.fiber σ) (a₂ : A₂.fam.fiber σ),
          HEq a₁ a₂ → HEq (fn₁.1 σ a₁) (fn₂.1 σ a₂)) →
        HEq fn₁ fn₂ := by
      rintro _ _ rfl _ _ hB fn₁ fn₂ hfn
      cases eq_of_heq hB
      exact heq_of_eq (Subtype.ext (funext fun K => funext fun σ => funext fun a => eq_of_heq (hfn σ a a HEq.rfl)))
    refine hsub _ _ (congrArg (fun h => h γ) (A.naturality f)) _ _ (depFibFamOfTy_pull B f.unop γ) _ _ ?_
    intro K σ a₁ a₂ ha
    dsimp only [fibPiFam, pshPiFam]
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have hpt : fibExtPt (A := A) (Γ.map f γ) σ a₁ =
        fibExtPt (A := A) γ (σ ≫ f.unop) (cast (congrArg (A.app I γ).fam.fiber (Category.comp_id _).symm) a₂) := by
      dsimp only [fibExtPt]
      have hγ : Γ.map σ.op (Γ.map f γ) = Γ.map (σ ≫ f.unop).op γ :=
        (congrArg (fun h => h γ) (Γ.map_comp f σ.op)).symm
      exact Sigma.ext hγ ((cast_heq _ _).trans (ha.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)))
    have hsnd : ∀ {α : Type (u + 1)} {β : α → Type u} {x y : Sigma β}, x = y → HEq x.2 y.2 := by
      rintro _ _ _ _ rfl; rfl
    exact hsnd (congrArg (b.app (op K)) hpt)

/-- Uncurrying `fibUnLam B f f_tp : fibU.ext A ⟶ fibU.Tm`. -/
def fibUnLam {Γ : cSet.{u + 1}} {A : Γ ⟶ fibU.{u}.Ty} (B : fibU.{u}.ext A ⟶ fibU.{u}.Ty)
    (f : Γ ⟶ fibU.{u}.Tm) (f_tp : f ≫ fibU.{u}.tp = fibPi B) : fibU.{u}.ext A ⟶ fibU.{u}.Tm where
  app I := TypeCat.ofHom (fun ⟨γ, a⟩ =>
    ⟨B.app I ⟨γ, a⟩,
      cast (congrArg (fun p => (B.app I p).fam.fiber (𝟙 I.unop)) (fibExtPt_id (A := A) γ a))
        ((cast (congrArg (fun X : FibFam.{u} I.unop => X.fam.fiber (𝟙 I.unop))
          (congrArg (fun h => h γ) (NatTrans.congr_app f_tp I)))
          (f.app I γ).2).1 (𝟙 I.unop) a)⟩)
  naturality I J σ := type_hom_ext fun ⟨γ, a⟩ => by
    have hB : B.app J ((fibExt A).map σ ⟨γ, a⟩) = (B.app I ⟨γ, a⟩).pull σ.unop :=
      congrArg (fun h => h ⟨γ, a⟩) (B.naturality σ)
    refine Sigma.ext hB ?_
    refine (cast_heq _ _).trans ?_
    have hfn_nat : f.app J (Γ.map σ γ) = fibTm.map σ (f.app I γ) :=
      congrArg (fun h => h γ) (f.naturality σ)
    have hftpI : (f.app I γ).1 = fibPiFam (A.app I γ) (depFibFamOfTy B I.unop γ) :=
      congrArg (fun h => h γ) (NatTrans.congr_app f_tp I)
    have hftpJ : (f.app J (Γ.map σ γ)).1 = fibPiFam (A.app J (Γ.map σ γ)) (depFibFamOfTy B J.unop (Γ.map σ γ)) :=
      congrArg (fun h => h (Γ.map σ γ)) (NatTrans.congr_app f_tp J)
    have hsnd : ∀ {α : Type (u + 1)} {β : α → Type u} {x y : Sigma β}, x = y → HEq x.2 y.2 := by
      rintro _ _ _ _ rfl; rfl
    have hf2 : HEq (cast (congrArg (fun X : FibFam.{u} J.unop => X.fam.fiber (𝟙 J.unop)) hftpJ) (f.app J (Γ.map σ γ)).2)
        ((fibPiFam (A.app I γ) (depFibFamOfTy B I.unop γ)).fam.restr σ.unop (𝟙 I.unop)
          (cast (congrArg (fun X : FibFam.{u} I.unop => X.fam.fiber (𝟙 I.unop)) hftpI) (f.app I γ).2)) := by
      refine (cast_heq _ _).trans ((hsnd hfn_nat).trans ?_)
      have haux : ∀ (X₁ X₂ : FibFam.{u} I.unop) (hX : X₁ = X₂) (x : X₁.fam.fiber (𝟙 I.unop)),
          HEq (X₁.fam.restr σ.unop (𝟙 I.unop) x)
            (X₂.fam.restr σ.unop (𝟙 I.unop) (cast (congrArg (fun Y : FibFam.{u} I.unop => Y.fam.fiber (𝟙 I.unop)) hX) x)) := by
        rintro _ _ rfl _; rfl
      exact haux _ _ hftpI (f.app I γ).2
    have hval : ∀ (A₁ A₂ : FibFam.{u} J.unop) (hA' : A₁ = A₂)
        (B₁ : DepFibFam.{u} A₁) (B₂ : DepFibFam.{u} A₂) (hB' : HEq B₁ B₂)
        (g₁ : (fibPiFam A₁ B₁).fam.fiber (𝟙 J.unop)) (g₂ : (fibPiFam A₂ B₂).fam.fiber (𝟙 J.unop)),
        HEq g₁ g₂ →
        ∀ (x₁ : A₁.fam.fiber (𝟙 J.unop)) (x₂ : A₂.fam.fiber (𝟙 J.unop)), HEq x₁ x₂ →
        HEq (g₁.1 (𝟙 J.unop) x₁) (g₂.1 (𝟙 J.unop) x₂) := by
      rintro _ _ rfl _ _ hB' _ _ hg _ _ hx
      cases eq_of_heq hB'; cases eq_of_heq hg; cases eq_of_heq hx; rfl
    refine (hval _ _ (congrArg (fun h => h γ) (A.naturality σ)) _ _ (depFibFamOfTy_pull B σ.unop γ)
      _ _ hf2 _ _ (cast_heq _ _)).trans ?_
    dsimp only [fibPiFam, pshPiFam]
    refine (cast_heq _ _).trans ?_
    let fnI := cast (congrArg (fun X : FibFam.{u} I.unop => X.fam.fiber (𝟙 I.unop)) hftpI) (f.app I γ).2
    have hnatI := fnI.2 σ.unop (𝟙 I.unop) a
    have h2 : HEq (fnI.1 (𝟙 J.unop ≫ σ.unop) (cast (congrArg (A.app I γ).fam.fiber (Category.comp_id _).symm)
        ((A.app I γ).fam.restr σ.unop (𝟙 I.unop) a)))
        (fnI.1 (σ.unop ≫ 𝟙 I.unop) ((A.app I γ).fam.restr σ.unop (𝟙 I.unop) a)) := by
      have h3 : ∀ (τ₁ τ₂ : J.unop ⟶ I.unop) (hτ : τ₁ = τ₂)
          (x₁ : (A.app I γ).fam.fiber (τ₁ ≫ 𝟙 I.unop)) (x₂ : (A.app I γ).fam.fiber (τ₂ ≫ 𝟙 I.unop)),
          HEq x₁ x₂ → HEq (fnI.1 τ₁ x₁) (fnI.1 τ₂ x₂) := by
        rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      exact h3 _ _ rfl _ _ (cast_heq _ _)
    refine h2.trans (hnatI.symm.trans ?_)
    dsimp only [depFibFamOfTy, depHSFamOfTy]
    refine (cast_heq _ _).trans ?_
    have haux2 : ∀ (p₁ p₂ : (fibExt A).obj I) (hp : p₁ = p₂)
        (x₁ : (B.app I p₁).fam.fiber (𝟙 I.unop)) (x₂ : (B.app I p₂).fam.fiber (𝟙 I.unop)),
        HEq x₁ x₂ → HEq ((B.app I p₁).fam.restr σ.unop (𝟙 I.unop) x₁)
          ((B.app I p₂).fam.restr σ.unop (𝟙 I.unop) x₂) := by
      rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
    exact haux2 _ _ (fibExtPt_id (A := A) γ a) _ _ (cast_heq _ _).symm

/-- `PolymorphicPi` structure on the fibrant cubical universe `fibU.{u}`! -/
def fibU_polyPi : PolymorphicPi fibU.{u} fibU.{u} fibU.{u} where
  Pi B := fibPi B
  Pi_comp σ A _ eq B := fibPi_comp σ A eq B
  lam B b b_tp := fibLam B b b_tp
  lam_comp {Γ Δ} σ {A σA} eq B b b_tp := by
    refine NatTrans.ext (funext fun I => type_hom_ext fun δ => ?_)
    have hA : σA.app I δ = A.app I (σ.app I δ) := by rw [← eq]; rfl
    have hty : fibPiFam (σA.app I δ) (depFibFamOfTy (fibU.{u}.substWk σ A σA eq ≫ B) I.unop δ) =
        fibPiFam (A.app I (σ.app I δ)) (depFibFamOfTy B I.unop (σ.app I δ)) :=
      fibPiFam_congr hA (depFibFamOfTy_substWk σ eq B I.unop δ)
    refine Sigma.ext hty ?_
    have hsub : ∀ (A₁ A₂ : FibFam.{u} I.unop) (hA' : A₁ = A₂)
        (B₁ : DepFibFam.{u} A₁) (B₂ : DepFibFam.{u} A₂) (hB' : HEq B₁ B₂)
        (fn₁ : (fibPiFam A₁ B₁).fam.fiber (𝟙 I.unop))
        (fn₂ : (fibPiFam A₂ B₂).fam.fiber (𝟙 I.unop)),
        (∀ {K : CubeCat} (τ : K ⟶ I.unop) (a₁ : A₁.fam.fiber τ) (a₂ : A₂.fam.fiber τ),
          HEq a₁ a₂ → HEq (fn₁.1 τ a₁) (fn₂.1 τ a₂)) →
        HEq fn₁ fn₂ := by
      rintro _ _ rfl _ _ hB' fn₁ fn₂ hfn
      cases eq_of_heq hB'
      exact heq_of_eq (Subtype.ext (funext fun K => funext fun τ => funext fun a => eq_of_heq (hfn τ a a HEq.rfl)))
    refine hsub _ _ hA _ _ (depFibFamOfTy_substWk σ eq B I.unop δ) _ _ fun {K} τ a₁ a₂ ha => ?_
    dsimp only [fibLam]
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have hpt : (fibU.{u}.substWk σ A σA eq).app (op K) (fibExtPt (A := σA) δ τ a₁) =
        fibExtPt (A := A) (σ.app I δ) τ a₂ := by
      have hdisp := congrArg (fun h => h (fibExtPt (A := σA) δ τ a₁))
        (NatTrans.congr_app (fibU.{u}.substWk_disp σ A σA eq) (op K))
      have hvar := congrArg (fun h => h (fibExtPt (A := σA) δ τ a₁))
        (NatTrans.congr_app (fibU.{u}.substWk_var σ A σA eq) (op K))
      have hnatσ : σ.app (op K) (Δ.map τ.op δ) = Γ.map τ.op (σ.app I δ) :=
        congrArg (fun h => h δ) (σ.naturality τ.op)
      refine Sigma.ext (hdisp.trans hnatσ) ?_
      have hsnd : ∀ {α : Type (u + 1)} {β : α → Type u} {x y : Sigma β}, x = y → HEq x.2 y.2 := by
        rintro _ _ _ _ rfl; rfl
      exact (hsnd hvar).trans ((cast_heq _ _).trans (ha.trans (cast_heq _ _).symm))
    have hsnd : ∀ {α : Type (u + 1)} {β : α → Type u} {x y : Sigma β}, x = y → HEq x.2 y.2 := by
      rintro _ _ _ _ rfl; rfl
    exact hsnd (congrArg (b.app (op K)) hpt)
  lam_tp _ _ _ := NatTrans.ext (funext fun _ => type_hom_ext fun _ => rfl)
  unLam B f f_tp := fibUnLam B f f_tp
  unLam_tp _ _ _ := NatTrans.ext (funext fun _ => type_hom_ext fun _ => rfl)
  unLam_lam {Γ A} B b b_tp := by
    refine NatTrans.ext (funext fun I => type_hom_ext fun ⟨γ, a⟩ => ?_)
    have hbtp : B.app I ⟨γ, a⟩ = (b.app I ⟨γ, a⟩).1 :=
      (congrArg (fun h => h ⟨γ, a⟩) (NatTrans.congr_app b_tp I)).symm
    refine Sigma.ext hbtp ?_
    dsimp only [fibUnLam, fibLam]
    refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
    rw [fibExtPt_id]
  lam_unLam {Γ A} B f f_tp := by
    refine NatTrans.ext (funext fun I => type_hom_ext fun γ => ?_)
    have hftp : fibPiFam (A.app I γ) (depFibFamOfTy B I.unop γ) = (f.app I γ).1 :=
      (congrArg (fun h => h γ) (NatTrans.congr_app f_tp I)).symm
    refine Sigma.ext hftp ?_
    refine (?_ : HEq _ _).trans (cast_heq (congrArg (fun X : FibFam.{u} I.unop => X.fam.fiber (𝟙 I.unop)) hftp.symm) (f.app I γ).2)
    refine heq_of_eq (Subtype.ext (funext fun K => funext fun σ => funext fun a => ?_))
    dsimp only [fibLam, fibUnLam]
    refine eq_of_heq ((cast_heq _ _).trans ?_)
    have hfn_nat : f.app (op K) (Γ.map σ.op γ) = fibTm.map σ.op (f.app I γ) :=
      congrArg (fun h => h γ) (f.naturality σ.op)
    have hsnd : ∀ {α : Type (u + 1)} {β : α → Type u} {x y : Sigma β}, x = y → HEq x.2 y.2 := by
      rintro _ _ _ _ rfl; rfl
    have hf2 : HEq (cast (congrArg (fun X : FibFam.{u} K => X.fam.fiber (𝟙 K))
        (congrArg (fun h => h (Γ.map σ.op γ)) (NatTrans.congr_app f_tp (op K)))) (f.app (op K) (Γ.map σ.op γ)).2)
        ((fibPiFam (A.app I γ) (depFibFamOfTy B I.unop γ)).fam.restr σ (𝟙 I.unop)
          (cast (congrArg (fun X : FibFam.{u} I.unop => X.fam.fiber (𝟙 I.unop)) hftp.symm) (f.app I γ).2)) := by
      refine (cast_heq _ _).trans ((hsnd hfn_nat).trans ?_)
      have haux : ∀ (X₁ X₂ : FibFam.{u} I.unop) (hX : X₁ = X₂) (x : X₁.fam.fiber (𝟙 I.unop)),
          HEq (X₁.fam.restr σ (𝟙 I.unop) x)
            (X₂.fam.restr σ (𝟙 I.unop) (cast (congrArg (fun Y : FibFam.{u} I.unop => Y.fam.fiber (𝟙 I.unop)) hX) x)) := by
        rintro _ _ rfl _; rfl
      exact haux _ _ hftp.symm (f.app I γ).2
    have hval : ∀ (A₁ A₂ : FibFam.{u} K) (hA' : A₁ = A₂)
        (B₁ : DepFibFam.{u} A₁) (B₂ : DepFibFam.{u} A₂) (hB' : HEq B₁ B₂)
        (g₁ : (fibPiFam A₁ B₁).fam.fiber (𝟙 K)) (g₂ : (fibPiFam A₂ B₂).fam.fiber (𝟙 K)),
        HEq g₁ g₂ →
        ∀ (x₁ : A₁.fam.fiber (𝟙 K)) (x₂ : A₂.fam.fiber (𝟙 K)), HEq x₁ x₂ →
        HEq (g₁.1 (𝟙 K) x₁) (g₂.1 (𝟙 K) x₂) := by
      rintro _ _ rfl _ _ hB' _ _ hg _ _ hx
      cases eq_of_heq hB'; cases eq_of_heq hg; cases eq_of_heq hx; rfl
    refine (hval _ _ (congrArg (fun h => h γ) (A.naturality σ.op)) _ _ (depFibFamOfTy_pull B σ γ)
      _ _ hf2 _ _ (cast_heq _ _)).trans ?_
    dsimp only [fibPiFam, pshPiFam]
    exact cast_heq _ _

end

end Cubical
