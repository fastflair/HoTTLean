module

public import HoTTLean.Cubical.Basic
public import HoTTLean.Model.Unstructured.UnstructuredUniverse

/-!
# Hofmann–Streicher Presheaf Universe & Cubical Path Types on `cSet`

Constructs the Hofmann–Streicher presheaf universe `pshU.{u} : Model.UnstructuredUniverse cSet.{u + 1}`
over De Morgan cubical sets `cSet.{u + 1}`:
- `HSFam.{u} I` — small presheaves over the slice `□ / I`, with **strict** pullback `HSFam.pull`
  whose functoriality laws hold by `rfl` (enabled by `CubeCat`'s definitional category laws).
- `pshTy`, `pshTm`, `pshTp`, `pshExt`, `pshDisp`, `pshVar`, and `pshU : UnstructuredUniverse cSet.{u + 1}`.
- **Cubical `Path` types** (`pshPathFam`, `pshPath`) with constant path `pshRefl` and
  endpoint evaluation `pshPathApp` satisfying exact `i0`/`i1` β-computation rules
  (`pshPathApp_i0`, `pshPathApp_i1`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Model

namespace Cubical

@[expose] public section

universe u

/-- Pointwise extensionality for morphisms in `Type v` without over-unfolding `Sigma`/`Subtype`. -/
theorem type_hom_ext.{v} {α β : Type v} {f g : α ⟶ β} (h : ∀ x, f x = g x) : f = g := by
  rcases f with ⟨⟨f'⟩⟩
  rcases g with ⟨⟨g'⟩⟩
  congr; funext x; exact h x

/-! ## 1. Hofmann–Streicher Families `HSFam` -/

/-- A small presheaf family over the representable cube `y(I)` (a presheaf on `(□ / I)ᵒᵖ`). -/
structure HSFam (I : CubeCat) : Type (u + 1) where
  fiber : ∀ {J : CubeCat}, (J ⟶ I) → Type u
  restr : ∀ {K J : CubeCat} (f : K ⟶ J) (g : J ⟶ I), fiber g → fiber (f ≫ g)
  restr_id : ∀ {J : CubeCat} (g : J ⟶ I) (x : fiber g), restr (𝟙 J) g x = x
  restr_comp : ∀ {L K J : CubeCat} (h : L ⟶ K) (f : K ⟶ J) (g : J ⟶ I) (x : fiber g),
    restr (h ≫ f) g x = restr h (f ≫ g) (restr f g x)

namespace HSFam

/-- Pullback (reindexing) of a family over `I` along `σ : K ⟶ I`. -/
def pull {K I : CubeCat} (σ : K ⟶ I) (A : HSFam.{u} I) : HSFam.{u} K where
  fiber g := A.fiber (g ≫ σ)
  restr f g x := A.restr f (g ≫ σ) x
  restr_id g x := A.restr_id (g ≫ σ) x
  restr_comp h f g x := A.restr_comp h f (g ≫ σ) x

theorem pull_id {I : CubeCat} (A : HSFam.{u} I) : pull (𝟙 I) A = A := rfl

theorem pull_comp {L K I : CubeCat} (τ : L ⟶ K) (σ : K ⟶ I) (A : HSFam.{u} I) :
    pull (τ ≫ σ) A = pull τ (pull σ A) := rfl

theorem restr_heq_of_eq {I J K : CubeCat} (A : HSFam.{u} I)
    {f₁ f₂ : K ⟶ J} (hf : f₁ = f₂) (g : J ⟶ I) (a : A.fiber g) :
    HEq (A.restr f₁ g a) (A.restr f₂ g a) := by
  subst hf; rfl

theorem ext {I : CubeCat} {A B : HSFam.{u} I}
    (hf : ∀ {J : CubeCat} (g : J ⟶ I), A.fiber g = B.fiber g)
    (hr : ∀ {K J : CubeCat} (f : K ⟶ J) (g : J ⟶ I) (x : A.fiber g) (y : B.fiber g),
      HEq x y → HEq (A.restr f g x) (B.restr f g y)) : A = B := by
  cases A with | mk fA rA _ _ =>
  cases B with | mk fB rB _ _ =>
  have hf' : @fA = @fB := funext fun J => funext fun g => hf g
  subst hf'
  congr
  funext K J f g x
  exact eq_of_heq (hr f g x x HEq.rfl)

end HSFam

/-! ## 2. The Hofmann–Streicher Universe `pshU : UnstructuredUniverse cSet.{u + 1}` -/

/-- The presheaf of small cubical families `Ty : cSet.{u + 1}`. -/
def pshTy : cSet.{u + 1} where
  obj I := HSFam.{u} I.unop
  map f := TypeCat.ofHom (fun A => A.pull f.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The presheaf of pointed small cubical families `Tm : cSet.{u + 1}`. -/
def pshTm : cSet.{u + 1} where
  obj I := Σ A : HSFam.{u} I.unop, A.fiber (𝟙 I.unop)
  map f := TypeCat.ofHom (fun ⟨A, a⟩ => ⟨A.pull f.unop, A.restr f.unop (𝟙 _) a⟩)
  map_id I := type_hom_ext fun ⟨A, a⟩ =>
    Sigma.ext rfl (heq_of_eq (A.restr_id (𝟙 I.unop) a))
  map_comp f g := type_hom_ext fun ⟨A, a⟩ =>
    Sigma.ext rfl (heq_of_eq (A.restr_comp g.unop f.unop (𝟙 _) a))

/-- Type projection `tp : pshTm ⟶ pshTy`. -/
def pshTp : pshTm.{u} ⟶ pshTy.{u} where
  app _ := TypeCat.ofHom Sigma.fst

/-- Context extension `Γ.A : cSet.{u + 1}` for `A : Γ ⟶ pshTy`. -/
def pshExt {Γ : cSet.{u + 1}} (A : Γ ⟶ pshTy.{u}) : cSet.{u + 1} where
  obj I := Σ γ : Γ.obj I, (A.app I γ).fiber (𝟙 I.unop)
  map {I J} f := TypeCat.ofHom (fun ⟨γ, a⟩ =>
    ⟨Γ.map f γ,
      cast (congrArg (fun X : HSFam.{u} J.unop => X.fiber (𝟙 J.unop))
        (congrArg (fun h => h γ) (A.naturality f)).symm)
        ((A.app I γ).restr f.unop (𝟙 I.unop) a)⟩)
  map_id I := type_hom_ext fun ⟨γ, a⟩ => by
    have hγ : Γ.map (𝟙 I) γ = γ := congrArg (fun h => h γ) (Γ.map_id I)
    refine Sigma.ext hγ ?_
    exact (cast_heq _ _).trans (heq_of_eq ((A.app I γ).restr_id (𝟙 I.unop) a))
  map_comp {I J K} f g := type_hom_ext fun ⟨γ, a⟩ => by
    have hγ : Γ.map (f ≫ g) γ = Γ.map g (Γ.map f γ) := congrArg (fun h => h γ) (Γ.map_comp f g)
    refine Sigma.ext hγ ?_
    refine (cast_heq _ _).trans ?_
    have hnat : A.app J (Γ.map f γ) = (A.app I γ).pull f.unop :=
      congrArg (fun h => h γ) (A.naturality f)
    have haux : ∀ (X : HSFam.{u} J.unop) (hX : X = (A.app I γ).pull f.unop),
        HEq ((A.app I γ).restr (g.unop ≫ f.unop) (𝟙 I.unop) a)
          (X.restr g.unop (𝟙 J.unop)
            (cast (congrArg (fun Y : HSFam.{u} J.unop => Y.fiber (𝟙 J.unop)) hX.symm)
              ((A.app I γ).restr f.unop (𝟙 I.unop) a))) := by
      rintro _ rfl
      exact heq_of_eq ((A.app I γ).restr_comp g.unop f.unop (𝟙 I.unop) a)
    exact (haux (A.app J (Γ.map f γ)) hnat).trans (cast_heq _ _).symm

/-- Display projection `disp A : pshExt A ⟶ Γ`. -/
def pshDisp {Γ : cSet.{u + 1}} (A : Γ ⟶ pshTy.{u}) : pshExt A ⟶ Γ where
  app _ := TypeCat.ofHom Sigma.fst

/-- Generic variable `var A : pshExt A ⟶ pshTm`. -/
def pshVar {Γ : cSet.{u + 1}} (A : Γ ⟶ pshTy.{u}) : pshExt A ⟶ pshTm.{u} where
  app I := TypeCat.ofHom (fun x => ⟨A.app I x.1, x.2⟩)
  naturality _ _ f := type_hom_ext fun ⟨γ, _⟩ =>
    Sigma.ext (congrArg (fun h => h γ) (A.naturality f)) (cast_heq _ _)

/-- The pullback square witnessing that `pshExt A` is the context extension of `A`. -/
theorem pshDisp_pullback {Γ : cSet.{u + 1}} (A : Γ ⟶ pshTy.{u}) :
    IsPullback (pshVar A) (pshDisp A) pshTp.{u} A := by
  refine IsPullback.of_isLimit (c := PullbackCone.mk (pshVar A) (pshDisp A) (by ext; rfl)) ?_
  refine PullbackCone.isLimitAux' _ fun s => ?_
  have hw : ∀ I (x : s.pt.obj I), (s.fst.app I x).1 = A.app I (s.snd.app I x) := fun I x =>
    congrArg (fun h => h x) (NatTrans.congr_app s.condition I)
  refine ⟨{
    app := fun I => TypeCat.ofHom (fun x =>
      ⟨s.snd.app I x,
        cast (congrArg (fun X : HSFam.{u} I.unop => X.fiber (𝟙 I.unop)) (hw I x))
          (s.fst.app I x).2⟩)
    naturality := fun I J f => type_hom_ext fun x => by
      have hsnd : s.snd.app J (s.pt.map f x) = Γ.map f (s.snd.app I x) :=
        congrArg (fun h => h x) (s.snd.naturality f)
      have hfst : s.fst.app J (s.pt.map f x) = pshTm.map f (s.fst.app I x) :=
        congrArg (fun h => h x) (s.fst.naturality f)
      refine Sigma.ext hsnd ?_
      refine (cast_heq _ _).trans ?_
      have hfst2 : HEq (s.fst.app J (s.pt.map f x)).2
          ((s.fst.app I x).1.restr f.unop (𝟙 I.unop) (s.fst.app I x).2) := by
        rw [hfst]; rfl
      refine hfst2.trans ?_
      have haux : ∀ (X Y : HSFam.{u} I.unop) (hXY : X = Y) (a : X.fiber (𝟙 I.unop)),
          HEq (X.restr f.unop (𝟙 I.unop) a)
            (Y.restr f.unop (𝟙 I.unop)
              (cast (congrArg (fun Z : HSFam.{u} I.unop => Z.fiber (𝟙 I.unop)) hXY) a)) := by
        rintro _ _ rfl _; rfl
      exact (haux _ _ (hw I x) (s.fst.app I x).2).trans (cast_heq _ _).symm
  }, ?_, ?_, ?_⟩
  · exact NatTrans.ext (funext fun I => type_hom_ext fun x => Sigma.ext (hw I x).symm (cast_heq _ _))
  · exact NatTrans.ext (funext fun _ => type_hom_ext fun _ => rfl)
  · intro m hm₁ hm₂
    refine NatTrans.ext (funext fun I => type_hom_ext fun x => ?_)
    have h2 : (m.app I x).1 = s.snd.app I x :=
      congrArg (fun h => h x) (NatTrans.congr_app hm₂ I)
    have h1 : (⟨A.app I (m.app I x).1, (m.app I x).2⟩ : pshTm.obj I) = s.fst.app I x :=
      congrArg (fun h => h x) (NatTrans.congr_app hm₁ I)
    refine Sigma.ext h2 ?_
    have h12 : HEq (m.app I x).2 (s.fst.app I x).2 := by
      have hsnd : ∀ {α : Type (u + 1)} {β : α → Type u} {u v : Sigma β}, u = v → HEq u.2 v.2 := by
        rintro _ _ _ _ rfl; rfl
      exact hsnd h1
    exact h12.trans (cast_heq _ _).symm

/-- The Hofmann–Streicher presheaf universe on `cSet.{u + 1}`. -/
def pshU : UnstructuredUniverse cSet.{u + 1} where
  Ty := pshTy.{u}
  Tm := pshTm.{u}
  tp := pshTp.{u}
  ext A := pshExt A
  disp A := pshDisp A
  var A := pshVar A
  disp_pullback A := pshDisp_pullback A

/-! ## 3. Cubical Path Types `pshPathFam`, `pshPath`, `pshRefl`, `pshPathApp` -/

/-- Auxiliary morphism `f × id_𝕀 : K × 1 ⟶ J × 1` for cube map `f : K ⟶ J`. -/
def cubeLift {K J : CubeCat} (f : K ⟶ J) :
    CubeCat.prod K CubeCat.one ⟶ CubeCat.prod J CubeCat.one :=
  CubeCat.pair (CubeCat.wk K ≫ f) (CubeCat.snd K CubeCat.one)

theorem cubeLift_wk {K J : CubeCat} (f : K ⟶ J) :
    cubeLift f ≫ CubeCat.wk J = CubeCat.wk K ≫ f :=
  CubeCat.pair_fst ..

theorem face0_cubeLift {K J : CubeCat} (f : K ⟶ J) :
    CubeCat.face0 K ≫ cubeLift f = f ≫ CubeCat.face0 J := by
  apply CubeCat.prod_hom_ext
  · dsimp only [cubeLift, CubeCat.face0, CubeCat.wk]
    rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.pair_fst, Category.id_comp,
      Category.assoc, CubeCat.pair_fst, Category.comp_id]
  · dsimp only [cubeLift, CubeCat.face0]
    rw [Category.assoc, CubeCat.pair_snd, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd]
    funext _; rfl

theorem face1_cubeLift {K J : CubeCat} (f : K ⟶ J) :
    CubeCat.face1 K ≫ cubeLift f = f ≫ CubeCat.face1 J := by
  apply CubeCat.prod_hom_ext
  · dsimp only [cubeLift, CubeCat.face1, CubeCat.wk]
    rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.pair_fst, Category.id_comp,
      Category.assoc, CubeCat.pair_fst, Category.comp_id]
  · dsimp only [cubeLift, CubeCat.face1]
    rw [Category.assoc, CubeCat.pair_snd, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd]
    funext _; rfl

theorem cubeLift_id (J : CubeCat) : cubeLift (𝟙 J) = 𝟙 (CubeCat.prod J CubeCat.one) := by
  apply CubeCat.prod_hom_ext
  · dsimp only [cubeLift, CubeCat.wk]; rw [CubeCat.pair_fst, Category.comp_id, Category.id_comp]
  · dsimp only [cubeLift]; rw [CubeCat.pair_snd, Category.id_comp]

theorem cubeLift_comp {L K J : CubeCat} (h : L ⟶ K) (f : K ⟶ J) :
    cubeLift (h ≫ f) = cubeLift h ≫ cubeLift f := by
  apply CubeCat.prod_hom_ext
  · dsimp only [cubeLift, CubeCat.wk]
    exact (CubeCat.pair_fst ..).trans
      ((Category.assoc ..).symm.trans
        ((congrArg (· ≫ f) (CubeCat.pair_fst ..).symm).trans
          ((Category.assoc ..).trans
            ((congrArg (_ ≫ ·) (CubeCat.pair_fst ..).symm).trans (Category.assoc ..).symm))))
  · simp only [cubeLift, Category.assoc, CubeCat.pair_snd]

theorem pair_comp_cubeLift {K J : CubeCat} (f : K ⟶ J) (r : J ⟶ CubeCat.one) :
    CubeCat.pair (𝟙 K) (f ≫ r) ≫ cubeLift f = f ≫ CubeCat.pair (𝟙 J) r := by
  apply CubeCat.prod_hom_ext
  · have h1 : CubeCat.pair (𝟙 K) (f ≫ r) ≫ cubeLift f ≫ CubeCat.fst J CubeCat.one = f := by
      change CubeCat.pair (𝟙 K) (f ≫ r) ≫ cubeLift f ≫ CubeCat.wk J = f
      rw [cubeLift_wk, ← Category.assoc, CubeCat.wk, CubeCat.pair_fst, Category.id_comp]
    have h2 : f ≫ CubeCat.pair (𝟙 J) r ≫ CubeCat.fst J CubeCat.one = f := by
      rw [CubeCat.pair_fst, Category.comp_id]
    exact (Category.assoc ..).trans (h1.trans ((Category.assoc ..).trans h2).symm)
  · simp only [cubeLift, Category.assoc, CubeCat.pair_snd]

/-- Fiberwise cubical path family `Path A a₀ a₁ : HSFam I` for `A : HSFam I` and
    endpoints `a₀ a₁ : A.fiber (𝟙 I)`. -/
def pshPathFam {I : CubeCat} (A : HSFam.{u} I) (a₀ a₁ : A.fiber (𝟙 I)) : HSFam.{u} I where
  fiber {J} g :=
    { p : A.fiber (CubeCat.wk J ≫ g) //
        HEq (A.restr (CubeCat.face0 J) (CubeCat.wk J ≫ g) p) (A.restr g (𝟙 I) a₀) ∧
        HEq (A.restr (CubeCat.face1 J) (CubeCat.wk J ≫ g) p) (A.restr g (𝟙 I) a₁) }
  restr {K J} f g := fun ⟨p, hp0, hp1⟩ =>
    ⟨cast (congrArg A.fiber (by rw [← Category.assoc, cubeLift_wk, Category.assoc]))
        (A.restr (cubeLift f) (CubeCat.wk J ≫ g) p),
      by
        have hwk : cubeLift f ≫ CubeCat.wk J ≫ g = CubeCat.wk K ≫ f ≫ g := by
          rw [← Category.assoc, cubeLift_wk, Category.assoc]
        have h1 : HEq (A.restr (CubeCat.face0 K) (CubeCat.wk K ≫ f ≫ g)
            (cast (congrArg A.fiber hwk) (A.restr (cubeLift f) (CubeCat.wk J ≫ g) p)))
            (A.restr (CubeCat.face0 K ≫ cubeLift f) (CubeCat.wk J ≫ g) p) := by
          have haux : ∀ (g' : CubeCat.prod K CubeCat.one ⟶ I) (hg' : cubeLift f ≫ CubeCat.wk J ≫ g = g'),
              HEq (A.restr (CubeCat.face0 K) g' (cast (congrArg A.fiber hg') (A.restr (cubeLift f) (CubeCat.wk J ≫ g) p)))
                (A.restr (CubeCat.face0 K ≫ cubeLift f) (CubeCat.wk J ≫ g) p) := by
            rintro _ rfl; exact heq_of_eq (A.restr_comp (CubeCat.face0 K) (cubeLift f) (CubeCat.wk J ≫ g) p).symm
          exact haux _ hwk
        have h2 : HEq (A.restr (CubeCat.face0 K ≫ cubeLift f) (CubeCat.wk J ≫ g) p)
            (A.restr f (CubeCat.face0 J ≫ CubeCat.wk J ≫ g) (A.restr (CubeCat.face0 J) (CubeCat.wk J ≫ g) p)) := by
          rw [face0_cubeLift f]; exact heq_of_eq (A.restr_comp f (CubeCat.face0 J) (CubeCat.wk J ≫ g) p)
        have h3 : HEq (A.restr f (CubeCat.face0 J ≫ CubeCat.wk J ≫ g) (A.restr (CubeCat.face0 J) (CubeCat.wk J ≫ g) p))
            (A.restr f (g ≫ 𝟙 I) (A.restr g (𝟙 I) a₀)) := by
          have hg0 : CubeCat.face0 J ≫ CubeCat.wk J ≫ g = g ≫ 𝟙 I := by
            rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp, Category.comp_id]
          have haux : ∀ (g₁ g₂ : J ⟶ I) (hg : g₁ = g₂) (x₁ : A.fiber g₁) (x₂ : A.fiber g₂),
              HEq x₁ x₂ → HEq (A.restr f g₁ x₁) (A.restr f g₂ x₂) := by
            rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
          exact haux _ _ hg0 _ _ hp0
        exact h1.trans (h2.trans (h3.trans (heq_of_eq (A.restr_comp f g (𝟙 I) a₀).symm))),
      by
        have hwk : cubeLift f ≫ CubeCat.wk J ≫ g = CubeCat.wk K ≫ f ≫ g := by
          rw [← Category.assoc, cubeLift_wk, Category.assoc]
        have h1 : HEq (A.restr (CubeCat.face1 K) (CubeCat.wk K ≫ f ≫ g)
            (cast (congrArg A.fiber hwk) (A.restr (cubeLift f) (CubeCat.wk J ≫ g) p)))
            (A.restr (CubeCat.face1 K ≫ cubeLift f) (CubeCat.wk J ≫ g) p) := by
          have haux : ∀ (g' : CubeCat.prod K CubeCat.one ⟶ I) (hg' : cubeLift f ≫ CubeCat.wk J ≫ g = g'),
              HEq (A.restr (CubeCat.face1 K) g' (cast (congrArg A.fiber hg') (A.restr (cubeLift f) (CubeCat.wk J ≫ g) p)))
                (A.restr (CubeCat.face1 K ≫ cubeLift f) (CubeCat.wk J ≫ g) p) := by
            rintro _ rfl; exact heq_of_eq (A.restr_comp (CubeCat.face1 K) (cubeLift f) (CubeCat.wk J ≫ g) p).symm
          exact haux _ hwk
        have h2 : HEq (A.restr (CubeCat.face1 K ≫ cubeLift f) (CubeCat.wk J ≫ g) p)
            (A.restr f (CubeCat.face1 J ≫ CubeCat.wk J ≫ g) (A.restr (CubeCat.face1 J) (CubeCat.wk J ≫ g) p)) := by
          rw [face1_cubeLift f]; exact heq_of_eq (A.restr_comp f (CubeCat.face1 J) (CubeCat.wk J ≫ g) p)
        have h3 : HEq (A.restr f (CubeCat.face1 J ≫ CubeCat.wk J ≫ g) (A.restr (CubeCat.face1 J) (CubeCat.wk J ≫ g) p))
            (A.restr f (g ≫ 𝟙 I) (A.restr g (𝟙 I) a₁)) := by
          have hg1 : CubeCat.face1 J ≫ CubeCat.wk J ≫ g = g ≫ 𝟙 I := by
            rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp, Category.comp_id]
          have haux : ∀ (g₁ g₂ : J ⟶ I) (hg : g₁ = g₂) (x₁ : A.fiber g₁) (x₂ : A.fiber g₂),
              HEq x₁ x₂ → HEq (A.restr f g₁ x₁) (A.restr f g₂ x₂) := by
            rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
          exact haux _ _ hg1 _ _ hp1
        exact h1.trans (h2.trans (h3.trans (heq_of_eq (A.restr_comp f g (𝟙 I) a₁).symm)))⟩
  restr_id {J} g := fun ⟨p, _, _⟩ => by
    apply Subtype.ext
    refine eq_of_heq ((cast_heq _ _).trans ?_)
    have haux : ∀ (u : CubeCat.prod J CubeCat.one ⟶ CubeCat.prod J CubeCat.one) (hu : u = 𝟙 _),
        HEq (A.restr u (CubeCat.wk J ≫ g) p) p := by
      rintro _ rfl; exact heq_of_eq (A.restr_id _ p)
    exact haux (cubeLift (𝟙 J)) (cubeLift_id J)
  restr_comp {L K J} h f g := fun ⟨p, _, _⟩ => by
    apply Subtype.ext
    refine eq_of_heq ((cast_heq _ _).trans ?_)
    have haux : ∀ (u : CubeCat.prod L CubeCat.one ⟶ CubeCat.prod J CubeCat.one) (hu : u = cubeLift h ≫ cubeLift f)
        (g' : CubeCat.prod K CubeCat.one ⟶ I) (hg' : cubeLift f ≫ CubeCat.wk J ≫ g = g'),
        HEq (A.restr u (CubeCat.wk J ≫ g) p)
          (A.restr (cubeLift h) g' (cast (congrArg A.fiber hg') (A.restr (cubeLift f) (CubeCat.wk J ≫ g) p))) := by
      rintro _ rfl _ rfl; exact heq_of_eq (A.restr_comp (cubeLift h) (cubeLift f) (CubeCat.wk J ≫ g) p)
    exact (haux (cubeLift (h ≫ f)) (cubeLift_comp h f) (CubeCat.wk K ≫ f ≫ g)
      (by rw [← Category.assoc, cubeLift_wk, Category.assoc])).trans (cast_heq _ _).symm

/-- Reindexing `pshPathFam` along `σ : K ⟶ I` is strictly natural! -/
theorem pull_pshPathFam {K I : CubeCat} (σ : K ⟶ I) (A : HSFam.{u} I) (a₀ a₁ : A.fiber (𝟙 I)) :
    pshPathFam (A.pull σ) (A.restr σ (𝟙 I) a₀) (A.restr σ (𝟙 I) a₁) = (pshPathFam A a₀ a₁).pull σ := by
  have h0 : ∀ {J : CubeCat} (g : J ⟶ K),
      A.restr g (𝟙 K ≫ σ) (A.restr σ (𝟙 I) a₀) = A.restr (g ≫ σ) (𝟙 I) a₀ :=
    fun g => (A.restr_comp g σ (𝟙 I) a₀).symm
  have h1 : ∀ {J : CubeCat} (g : J ⟶ K),
      A.restr g (𝟙 K ≫ σ) (A.restr σ (𝟙 I) a₁) = A.restr (g ≫ σ) (𝟙 I) a₁ :=
    fun g => (A.restr_comp g σ (𝟙 I) a₁).symm
  refine HSFam.ext (fun {J} g => ?_) (fun {M J} f g x y hxy => ?_)
  · dsimp only [pshPathFam, HSFam.pull]
    congr 1; funext p
    exact congrArg₂ And
      (propext ⟨fun h => h.trans (heq_of_eq (h0 g)), fun h => h.trans (heq_of_eq (h0 g).symm)⟩)
      (propext ⟨fun h => h.trans (heq_of_eq (h1 g)), fun h => h.trans (heq_of_eq (h1 g).symm)⟩)
  · have hpred : ∀ {L : CubeCat} (k : L ⟶ K),
        (fun p : A.fiber (CubeCat.wk L ≫ k ≫ σ) =>
          HEq (A.restr (CubeCat.face0 L) (CubeCat.wk L ≫ k ≫ σ) p) (A.restr k (𝟙 K ≫ σ) (A.restr σ (𝟙 I) a₀)) ∧
          HEq (A.restr (CubeCat.face1 L) (CubeCat.wk L ≫ k ≫ σ) p) (A.restr k (𝟙 K ≫ σ) (A.restr σ (𝟙 I) a₁))) =
        (fun p : A.fiber (CubeCat.wk L ≫ k ≫ σ) =>
          HEq (A.restr (CubeCat.face0 L) (CubeCat.wk L ≫ k ≫ σ) p) (A.restr (k ≫ σ) (𝟙 I) a₀) ∧
          HEq (A.restr (CubeCat.face1 L) (CubeCat.wk L ≫ k ≫ σ) p) (A.restr (k ≫ σ) (𝟙 I) a₁)) := fun k => by
      funext p
      exact congrArg₂ And
        (propext ⟨fun h => h.trans (heq_of_eq (h0 k)), fun h => h.trans (heq_of_eq (h0 k).symm)⟩)
        (propext ⟨fun h => h.trans (heq_of_eq (h1 k)), fun h => h.trans (heq_of_eq (h1 k).symm)⟩)
    have hsub : ∀ {α : Type u} {P₁ P₂ : α → Prop} (hP : P₁ = P₂)
        (u₁ : Subtype P₁) (u₂ : Subtype P₂), u₁.1 = u₂.1 → HEq u₁ u₂ := by
      rintro _ _ _ rfl ⟨a, _⟩ ⟨b, _⟩ rfl; rfl
    have hval_xy : x.1 = y.1 := by
      have hsub_val : ∀ {α : Type u} {P₁ P₂ : α → Prop} (hP : P₁ = P₂)
          (u₁ : Subtype P₁) (u₂ : Subtype P₂), HEq u₁ u₂ → u₁.1 = u₂.1 := by
        rintro _ _ _ rfl _ _ h; cases eq_of_heq h; rfl
      exact hsub_val (hpred g) x y hxy
    refine hsub (hpred (f ≫ g)) _ _ ?_
    dsimp only [pshPathFam, HSFam.pull]
    rw [hval_xy]; rfl

/-- Extract the fiber element of `x : Γ ⟶ pshTm` cast into `A : Γ ⟶ pshTy` at cube `I`. -/
def tmFiber {Γ : cSet.{u + 1}} {A : Γ ⟶ pshTy.{u}}
    (x : Γ ⟶ pshTm.{u}) (hx : x ≫ pshTp = A) (I : CubeCatᵒᵖ) (γ : Γ.obj I) :
    (A.app I γ).fiber (𝟙 I.unop) :=
  cast (congrArg (fun X : HSFam.{u} I.unop => X.fiber (𝟙 I.unop))
    (congrArg (fun h => h γ) (NatTrans.congr_app hx I))) (x.app I γ).2

theorem tmFiber_naturality {Γ : cSet.{u + 1}} {A : Γ ⟶ pshTy.{u}}
    (x : Γ ⟶ pshTm.{u}) (hx : x ≫ pshTp = A) {I J : CubeCatᵒᵖ} (f : I ⟶ J) (γ : Γ.obj I) :
    tmFiber x hx J (Γ.map f γ) =
      cast (congrArg (fun X : HSFam.{u} J.unop => X.fiber (𝟙 J.unop))
        (congrArg (fun h => h γ) (A.naturality f)).symm)
        ((A.app I γ).restr f.unop (𝟙 I.unop) (tmFiber x hx I γ)) := by
  have hnatA : A.app J (Γ.map f γ) = (A.app I γ).pull f.unop :=
    congrArg (fun h => h γ) (A.naturality f)
  have hnatx : x.app J (Γ.map f γ) = pshTm.map f (x.app I γ) :=
    congrArg (fun h => h γ) (x.naturality f)
  have hxI : (x.app I γ).1 = A.app I γ := congrArg (fun h => h γ) (NatTrans.congr_app hx I)
  refine eq_of_heq ((cast_heq _ _).trans ?_)
  have h2 : HEq (x.app J (Γ.map f γ)).2 ((x.app I γ).1.restr f.unop (𝟙 I.unop) (x.app I γ).2) := by
    rw [hnatx]; rfl
  refine h2.trans ?_
  have haux : ∀ (X : HSFam.{u} I.unop) (hX : X = A.app I γ) (a : X.fiber (𝟙 I.unop)),
      HEq (X.restr f.unop (𝟙 I.unop) a)
        ((A.app I γ).restr f.unop (𝟙 I.unop)
          (cast (congrArg (fun Z : HSFam.{u} I.unop => Z.fiber (𝟙 I.unop)) hX) a)) := by
    rintro _ rfl _; rfl
  exact (haux (x.app I γ).1 hxI (x.app I γ).2).trans (cast_heq _ _).symm

/-- The cubical path family `Path A x y : Γ ⟶ pshTy`. -/
def pshPath {Γ : cSet.{u + 1}} (A : Γ ⟶ pshTy.{u})
    (x y : Γ ⟶ pshTm.{u}) (hx : x ≫ pshTp = A) (hy : y ≫ pshTp = A) : Γ ⟶ pshTy.{u} where
  app I := TypeCat.ofHom fun γ => pshPathFam (A.app I γ) (tmFiber x hx I γ) (tmFiber y hy I γ)
  naturality I J f := type_hom_ext fun γ => by
    have hnatA : A.app J (Γ.map f γ) = (A.app I γ).pull f.unop :=
      congrArg (fun h => h γ) (A.naturality f)
    have hnx := tmFiber_naturality x hx f γ
    have hny := tmFiber_naturality y hy f γ
    have haux : ∀ (A' : HSFam.{u} J.unop) (hA' : A' = (A.app I γ).pull f.unop)
        (a₀' a₁' : A'.fiber (𝟙 J.unop))
        (ha₀ : a₀' = cast (congrArg (fun X : HSFam.{u} J.unop => X.fiber (𝟙 J.unop)) hA'.symm)
          ((A.app I γ).restr f.unop (𝟙 I.unop) (tmFiber x hx I γ)))
        (ha₁ : a₁' = cast (congrArg (fun X : HSFam.{u} J.unop => X.fiber (𝟙 J.unop)) hA'.symm)
          ((A.app I γ).restr f.unop (𝟙 I.unop) (tmFiber y hy I γ))),
        pshPathFam A' a₀' a₁' = (pshPathFam (A.app I γ) (tmFiber x hx I γ) (tmFiber y hy I γ)).pull f.unop := by
      rintro _ rfl _ _ rfl rfl
      exact pull_pshPathFam f.unop (A.app I γ) (tmFiber x hx I γ) (tmFiber y hy I γ)
    exact haux _ hnatA _ _ hnx hny

/-- Constant path `refl x : Γ ⟶ pshTm` inhabiting `pshPath A x x`. -/
def pshRefl {Γ : cSet.{u + 1}} (A : Γ ⟶ pshTy.{u})
    (x : Γ ⟶ pshTm.{u}) (hx : x ≫ pshTp = A) : Γ ⟶ pshTm.{u} where
  app I := TypeCat.ofHom fun γ =>
    ⟨pshPathFam (A.app I γ) (tmFiber x hx I γ) (tmFiber x hx I γ),
      (⟨(A.app I γ).restr (CubeCat.wk I.unop) (𝟙 I.unop) (tmFiber x hx I γ),
        (heq_of_eq ((A.app I γ).restr_comp (CubeCat.face0 I.unop) (CubeCat.wk I.unop) (𝟙 I.unop) _).symm).trans
          ((A.app I γ).restr_heq_of_eq (CubeCat.face0_wk I.unop) (𝟙 I.unop) _),
        (heq_of_eq ((A.app I γ).restr_comp (CubeCat.face1 I.unop) (CubeCat.wk I.unop) (𝟙 I.unop) _).symm).trans
          ((A.app I γ).restr_heq_of_eq (CubeCat.face1_wk I.unop) (𝟙 I.unop) _)⟩ :
        (pshPathFam (A.app I γ) (tmFiber x hx I γ) (tmFiber x hx I γ)).fiber (𝟙 I.unop))⟩
  naturality I J f := type_hom_ext fun γ => by
    have hnatA : A.app J (Γ.map f γ) = (A.app I γ).pull f.unop :=
      congrArg (fun h => h γ) (A.naturality f)
    have hnx := tmFiber_naturality x hx f γ
    have haux : ∀ (A' : HSFam.{u} J.unop) (hA' : A' = (A.app I γ).pull f.unop)
        (a' : A'.fiber (𝟙 J.unop))
        (ha' : a' = cast (congrArg (fun X : HSFam.{u} J.unop => X.fiber (𝟙 J.unop)) hA'.symm)
          ((A.app I γ).restr f.unop (𝟙 I.unop) (tmFiber x hx I γ))),
        (⟨pshPathFam A' a' a',
          ⟨A'.restr (CubeCat.wk J.unop) (𝟙 J.unop) a',
            (heq_of_eq (A'.restr_comp (CubeCat.face0 J.unop) (CubeCat.wk J.unop) (𝟙 J.unop) a').symm).trans
              (A'.restr_heq_of_eq (CubeCat.face0_wk J.unop) (𝟙 J.unop) a'),
            (heq_of_eq (A'.restr_comp (CubeCat.face1 J.unop) (CubeCat.wk J.unop) (𝟙 J.unop) a').symm).trans
              (A'.restr_heq_of_eq (CubeCat.face1_wk J.unop) (𝟙 J.unop) a')⟩⟩ : pshTm.obj J) =
        pshTm.map f
          ⟨pshPathFam (A.app I γ) (tmFiber x hx I γ) (tmFiber x hx I γ),
            ⟨(A.app I γ).restr (CubeCat.wk I.unop) (𝟙 I.unop) (tmFiber x hx I γ),
              (heq_of_eq ((A.app I γ).restr_comp (CubeCat.face0 I.unop) (CubeCat.wk I.unop) (𝟙 I.unop) _).symm).trans
                ((A.app I γ).restr_heq_of_eq (CubeCat.face0_wk I.unop) (𝟙 I.unop) _),
              (heq_of_eq ((A.app I γ).restr_comp (CubeCat.face1 I.unop) (CubeCat.wk I.unop) (𝟙 I.unop) _).symm).trans
                ((A.app I γ).restr_heq_of_eq (CubeCat.face1_wk I.unop) (𝟙 I.unop) _)⟩⟩ := by
      rintro _ rfl _ rfl
      refine Sigma.ext (pull_pshPathFam f.unop (A.app I γ) (tmFiber x hx I γ) (tmFiber x hx I γ)) ?_
      have hval : ((A.app I γ).pull f.unop).restr (CubeCat.wk J.unop) (𝟙 J.unop)
            ((A.app I γ).restr f.unop (𝟙 I.unop) (tmFiber x hx I γ)) =
          cast (congrArg (A.app I γ).fiber (by rw [← Category.assoc, cubeLift_wk, Category.assoc]; rfl))
            ((A.app I γ).restr (cubeLift f.unop) (CubeCat.wk I.unop ≫ 𝟙 I.unop)
              ((A.app I γ).restr (CubeCat.wk I.unop) (𝟙 I.unop) (tmFiber x hx I γ))) := by
        refine eq_of_heq ((?_ : HEq _ _).trans (cast_heq _ _).symm)
        have hl : ((A.app I γ).pull f.unop).restr (CubeCat.wk J.unop) (𝟙 J.unop)
              ((A.app I γ).restr f.unop (𝟙 I.unop) (tmFiber x hx I γ)) =
            (A.app I γ).restr (CubeCat.wk J.unop ≫ f.unop) (𝟙 I.unop) (tmFiber x hx I γ) :=
          ((A.app I γ).restr_comp (CubeCat.wk J.unop) f.unop (𝟙 I.unop) (tmFiber x hx I γ)).symm
        have hr : (A.app I γ).restr (cubeLift f.unop) (CubeCat.wk I.unop ≫ 𝟙 I.unop)
              ((A.app I γ).restr (CubeCat.wk I.unop) (𝟙 I.unop) (tmFiber x hx I γ)) =
            (A.app I γ).restr (cubeLift f.unop ≫ CubeCat.wk I.unop) (𝟙 I.unop) (tmFiber x hx I γ) :=
          ((A.app I γ).restr_comp (cubeLift f.unop) (CubeCat.wk I.unop) (𝟙 I.unop) (tmFiber x hx I γ)).symm
        rw [hl, hr]
        exact ((A.app I γ).restr_heq_of_eq (cubeLift_wk f.unop) (𝟙 I.unop) (tmFiber x hx I γ)).symm
      have hsub : ∀ {α : Type u} {P₁ P₂ : α → Prop} (hP : P₁ = P₂)
          (u₁ : Subtype P₁) (u₂ : Subtype P₂), u₁.1 = u₂.1 → HEq u₁ u₂ := by
        rintro _ _ _ rfl ⟨a, _⟩ ⟨b, _⟩ rfl; rfl
      refine hsub ?_ _ _ hval
      funext p
      have h0 : (A.app I γ).restr (𝟙 J.unop) (𝟙 J.unop ≫ f.unop)
            ((A.app I γ).restr f.unop (𝟙 I.unop) (tmFiber x hx I γ)) =
          (A.app I γ).restr (𝟙 J.unop ≫ f.unop) (𝟙 I.unop) (tmFiber x hx I γ) :=
        ((A.app I γ).restr_comp (𝟙 J.unop) f.unop (𝟙 I.unop) (tmFiber x hx I γ)).symm
      exact congrArg₂ And
        (propext ⟨fun h => h.trans (heq_of_eq h0), fun h => h.trans (heq_of_eq h0.symm)⟩)
        (propext ⟨fun h => h.trans (heq_of_eq h0), fun h => h.trans (heq_of_eq h0.symm)⟩)
    exact haux _ hnatA _ hnx

theorem pshRefl_tp {Γ : cSet.{u + 1}} (A : Γ ⟶ pshTy.{u})
    (x : Γ ⟶ pshTm.{u}) (hx : x ≫ pshTp = A) :
    pshRefl A x hx ≫ pshTp = pshPath A x x hx hx :=
  NatTrans.ext (funext fun _ => type_hom_ext fun _ => rfl)

/-- Evaluating a cubical path `p : Path A x y` at any interval term `r : Γ ⟶ 𝕀`
    yields a term `pshPathApp A x y hx hy p hp r : Γ ⟶ pshTm` of type `A`. -/
def pshPathApp {Γ : cSet.{u + 1}} (A : Γ ⟶ pshTy.{u})
    (x y : Γ ⟶ pshTm.{u}) (hx : x ≫ pshTp = A) (hy : y ≫ pshTp = A)
    (p : Γ ⟶ pshTm.{u}) (hp : p ≫ pshTp = pshPath A x y hx hy)
    (r : Γ ⟶ II.{u + 1}) : Γ ⟶ pshTm.{u} where
  app I := TypeCat.ofHom fun γ =>
    let line := (tmFiber p hp I γ).1
    let sec : I.unop ⟶ CubeCat.prod I.unop CubeCat.one :=
      CubeCat.pair (𝟙 I.unop) (fun _ => (r.app I γ).down)
    ⟨A.app I γ,
      cast (congrArg (A.app I γ).fiber (by
        have h : sec ≫ CubeCat.wk I.unop = 𝟙 I.unop := CubeCat.pair_fst ..
        rw [← Category.assoc, h, Category.id_comp]))
        ((A.app I γ).restr sec (CubeCat.wk I.unop ≫ 𝟙 I.unop) line)⟩
  naturality I J f := type_hom_ext fun γ => by
    have hnatA : A.app J (Γ.map f γ) = (A.app I γ).pull f.unop :=
      congrArg (fun h => h γ) (A.naturality f)
    have hnp := tmFiber_naturality p hp f γ
    have hnatr : (r.app J (Γ.map f γ)).down = FreeDM.subst f.unop (r.app I γ).down :=
      congrArg ULift.down (congrArg (fun h => h γ) (r.naturality f))
    let secI : I.unop ⟶ CubeCat.prod I.unop CubeCat.one :=
      CubeCat.pair (𝟙 I.unop) (fun _ => (r.app I γ).down)
    let secJ : J.unop ⟶ CubeCat.prod J.unop CubeCat.one :=
      CubeCat.pair (𝟙 J.unop) (fun _ => (r.app J (Γ.map f γ)).down)
    have hsec : secJ ≫ cubeLift f.unop = f.unop ≫ secI := by
      have hr : (fun _ : Fin CubeCat.one.dim => (r.app J (Γ.map f γ)).down : J.unop ⟶ CubeCat.one) =
          f.unop ≫ (fun _ : Fin CubeCat.one.dim => (r.app I γ).down : I.unop ⟶ CubeCat.one) :=
        funext fun _ => hnatr
      dsimp only [secJ, secI]
      rw [hr]
      exact pair_comp_cubeLift f.unop (fun _ => (r.app I γ).down)
    refine Sigma.ext hnatA ?_
    refine (cast_heq _ _).trans ?_
    have hline_eq : HEq (tmFiber p hp J (Γ.map f γ)).1
        ((A.app I γ).restr (cubeLift f.unop) (CubeCat.wk I.unop ≫ 𝟙 I.unop) (tmFiber p hp I γ).1) := by
      have hnx := tmFiber_naturality x hx f γ
      have hny := tmFiber_naturality y hy f γ
      have h0 : ∀ (A' : HSFam.{u} J.unop) (hA' : A' = (A.app I γ).pull f.unop)
          (a₀' a₁' : A'.fiber (𝟙 J.unop))
          (ha₀ : a₀' = cast (congrArg (fun X : HSFam.{u} J.unop => X.fiber (𝟙 J.unop)) hA'.symm)
            ((A.app I γ).restr f.unop (𝟙 I.unop) (tmFiber x hx I γ)))
          (ha₁ : a₁' = cast (congrArg (fun X : HSFam.{u} J.unop => X.fiber (𝟙 J.unop)) hA'.symm)
            ((A.app I γ).restr f.unop (𝟙 I.unop) (tmFiber y hy I γ)))
          (q' : (pshPathFam A' a₀' a₁').fiber (𝟙 J.unop))
          (hq' : HEq q' (((pshPath A x y hx hy).app I γ).restr f.unop (𝟙 I.unop) (tmFiber p hp I γ))),
          HEq q'.1 ((A.app I γ).restr (cubeLift f.unop) (CubeCat.wk I.unop ≫ 𝟙 I.unop) (tmFiber p hp I γ).1) := by
        rintro _ rfl _ _ rfl rfl q' hq'
        have hpred : (fun p : (A.app I γ).fiber (CubeCat.wk J.unop ≫ f.unop) =>
            HEq ((A.app I γ).restr (CubeCat.face0 J.unop) (CubeCat.wk J.unop ≫ f.unop) p)
              ((A.app I γ).restr (𝟙 J.unop) (𝟙 J.unop ≫ f.unop) ((A.app I γ).restr f.unop (𝟙 I.unop) (tmFiber x hx I γ))) ∧
            HEq ((A.app I γ).restr (CubeCat.face1 J.unop) (CubeCat.wk J.unop ≫ f.unop) p)
              ((A.app I γ).restr (𝟙 J.unop) (𝟙 J.unop ≫ f.unop) ((A.app I γ).restr f.unop (𝟙 I.unop) (tmFiber y hy I γ)))) =
          (fun p : (A.app I γ).fiber (CubeCat.wk J.unop ≫ f.unop) =>
            HEq ((A.app I γ).restr (CubeCat.face0 J.unop) (CubeCat.wk J.unop ≫ f.unop) p)
              ((A.app I γ).restr (𝟙 J.unop ≫ f.unop) (𝟙 I.unop) (tmFiber x hx I γ)) ∧
            HEq ((A.app I γ).restr (CubeCat.face1 J.unop) (CubeCat.wk J.unop ≫ f.unop) p)
              ((A.app I γ).restr (𝟙 J.unop ≫ f.unop) (𝟙 I.unop) (tmFiber y hy I γ))) := by
          funext p'
          have h0x := ((A.app I γ).restr_comp (𝟙 J.unop) f.unop (𝟙 I.unop) (tmFiber x hx I γ)).symm
          have h0y := ((A.app I γ).restr_comp (𝟙 J.unop) f.unop (𝟙 I.unop) (tmFiber y hy I γ)).symm
          exact congrArg₂ And
            (propext ⟨fun h => h.trans (heq_of_eq h0x), fun h => h.trans (heq_of_eq h0x.symm)⟩)
            (propext ⟨fun h => h.trans (heq_of_eq h0y), fun h => h.trans (heq_of_eq h0y.symm)⟩)
        have hsub_val : ∀ {α : Type u} {P₁ P₂ : α → Prop} (hP : P₁ = P₂)
            (u₁ : Subtype P₁) (u₂ : Subtype P₂), HEq u₁ u₂ → u₁.1 = u₂.1 := by
          rintro _ _ _ rfl _ _ h; cases eq_of_heq h; rfl
        have hv := hsub_val hpred q' (((pshPath A x y hx hy).app I γ).restr f.unop (𝟙 I.unop) (tmFiber p hp I γ)) hq'
        exact (heq_of_eq hv).trans (cast_heq _ _)
      exact h0 _ hnatA _ _ hnx hny (tmFiber p hp J (Γ.map f γ))
        ((heq_of_eq hnp).trans (cast_heq _ _))
    have h0 : ∀ (A' : HSFam.{u} J.unop) (hA' : A' = (A.app I γ).pull f.unop)
        (lJ : A'.fiber (CubeCat.wk J.unop ≫ 𝟙 J.unop))
        (lI : (A.app I γ).fiber (CubeCat.wk I.unop ≫ 𝟙 I.unop))
        (hl : HEq lJ ((A.app I γ).restr (cubeLift f.unop) (CubeCat.wk I.unop ≫ 𝟙 I.unop) lI)),
        HEq (A'.restr secJ (CubeCat.wk J.unop ≫ 𝟙 J.unop) lJ)
          ((A.app I γ).restr f.unop (𝟙 I.unop)
            (cast (congrArg (A.app I γ).fiber (by
              have h : secI ≫ CubeCat.wk I.unop = 𝟙 I.unop := CubeCat.pair_fst ..
              rw [← Category.assoc, h, Category.id_comp]))
              ((A.app I γ).restr secI (CubeCat.wk I.unop ≫ 𝟙 I.unop) lI))) := by
      rintro _ rfl lJ lI hl
      have hl' : lJ = cast (congrArg (A.app I γ).fiber (by rw [← Category.assoc, cubeLift_wk, Category.assoc]; rfl))
          ((A.app I γ).restr (cubeLift f.unop) (CubeCat.wk I.unop ≫ 𝟙 I.unop) lI) :=
        eq_of_heq (hl.trans (cast_heq _ _).symm)
      subst hl'
      have hleft : HEq
          (((A.app I γ).pull f.unop).restr secJ (CubeCat.wk J.unop ≫ 𝟙 J.unop)
            (cast (congrArg (A.app I γ).fiber (by rw [← Category.assoc, cubeLift_wk, Category.assoc]; rfl))
              ((A.app I γ).restr (cubeLift f.unop) (CubeCat.wk I.unop ≫ 𝟙 I.unop) lI)))
          ((A.app I γ).restr (f.unop ≫ secI) (CubeCat.wk I.unop ≫ 𝟙 I.unop) lI) := by
        have h1 : ∀ (g' : CubeCat.prod J.unop CubeCat.one ⟶ I.unop)
            (hg' : cubeLift f.unop ≫ CubeCat.wk I.unop ≫ 𝟙 I.unop = g'),
            HEq ((A.app I γ).restr secJ g'
              (cast (congrArg (A.app I γ).fiber hg') ((A.app I γ).restr (cubeLift f.unop) (CubeCat.wk I.unop ≫ 𝟙 I.unop) lI)))
              ((A.app I γ).restr (secJ ≫ cubeLift f.unop) (CubeCat.wk I.unop ≫ 𝟙 I.unop) lI) := by
          rintro _ rfl; exact heq_of_eq ((A.app I γ).restr_comp secJ (cubeLift f.unop) (CubeCat.wk I.unop ≫ 𝟙 I.unop) lI).symm
        exact (h1 ((CubeCat.wk J.unop ≫ 𝟙 J.unop) ≫ f.unop)
          (by rw [← Category.assoc, cubeLift_wk, Category.assoc]; rfl)).trans (by rw [hsec])
      have hright : HEq
          ((A.app I γ).restr (f.unop ≫ secI) (CubeCat.wk I.unop ≫ 𝟙 I.unop) lI)
          ((A.app I γ).restr f.unop (𝟙 I.unop)
            (cast (congrArg (A.app I γ).fiber (by
              have h : secI ≫ CubeCat.wk I.unop = 𝟙 I.unop := CubeCat.pair_fst ..
              rw [← Category.assoc, h, Category.id_comp]))
              ((A.app I γ).restr secI (CubeCat.wk I.unop ≫ 𝟙 I.unop) lI))) := by
        have h2 : ∀ (g' : I.unop ⟶ I.unop) (hg' : secI ≫ CubeCat.wk I.unop ≫ 𝟙 I.unop = g'),
            HEq ((A.app I γ).restr (f.unop ≫ secI) (CubeCat.wk I.unop ≫ 𝟙 I.unop) lI)
              ((A.app I γ).restr f.unop g'
                (cast (congrArg (A.app I γ).fiber hg') ((A.app I γ).restr secI (CubeCat.wk I.unop ≫ 𝟙 I.unop) lI))) := by
          rintro _ rfl; exact heq_of_eq ((A.app I γ).restr_comp f.unop secI (CubeCat.wk I.unop ≫ 𝟙 I.unop) lI)
        exact h2 (𝟙 I.unop) (by
          have h : secI ≫ CubeCat.wk I.unop = 𝟙 I.unop := CubeCat.pair_fst ..
          rw [← Category.assoc, h, Category.id_comp])
      exact hleft.trans hright
    exact h0 _ hnatA _ _ hline_eq

theorem pshPathApp_tp {Γ : cSet.{u + 1}} (A : Γ ⟶ pshTy.{u})
    (x y : Γ ⟶ pshTm.{u}) (hx : x ≫ pshTp = A) (hy : y ≫ pshTp = A)
    (p : Γ ⟶ pshTm.{u}) (hp : p ≫ pshTp = pshPath A x y hx hy)
    (r : Γ ⟶ II.{u + 1}) :
    pshPathApp A x y hx hy p hp r ≫ pshTp = A :=
  NatTrans.ext (funext fun _ => type_hom_ext fun _ => rfl)

/-- Endpoint β-rule at `0`: evaluating `p : Path A x y` at `i0` yields `x`! -/
theorem pshPathApp_i0 {Γ : cSet.{u + 1}} (A : Γ ⟶ pshTy.{u})
    (x y : Γ ⟶ pshTm.{u}) (hx : x ≫ pshTp = A) (hy : y ≫ pshTp = A)
    (p : Γ ⟶ pshTm.{u}) (hp : p ≫ pshTp = pshPath A x y hx hy) :
    pshPathApp A x y hx hy p hp (ChosenTerminal.isTerminal.from Γ ≫ II.i0) = x := by
  refine NatTrans.ext (funext fun I => type_hom_ext fun γ => ?_)
  have hx0 : (x.app I γ).1 = A.app I γ := congrArg (fun h => h γ) (NatTrans.congr_app hx I)
  refine Sigma.ext hx0.symm ?_
  refine (cast_heq _ _).trans ?_
  let q := tmFiber p hp I γ
  change HEq ((A.app I γ).restr (CubeCat.face0 I.unop) (CubeCat.wk I.unop ≫ 𝟙 I.unop) q.1) (x.app I γ).2
  exact q.2.1.trans ((heq_of_eq ((A.app I γ).restr_id (𝟙 I.unop) _)).trans (cast_heq _ _))

/-- Endpoint β-rule at `1`: evaluating `p : Path A x y` at `i1` yields `y`! -/
theorem pshPathApp_i1 {Γ : cSet.{u + 1}} (A : Γ ⟶ pshTy.{u})
    (x y : Γ ⟶ pshTm.{u}) (hx : x ≫ pshTp = A) (hy : y ≫ pshTp = A)
    (p : Γ ⟶ pshTm.{u}) (hp : p ≫ pshTp = pshPath A x y hx hy) :
    pshPathApp A x y hx hy p hp (ChosenTerminal.isTerminal.from Γ ≫ II.i1) = y := by
  refine NatTrans.ext (funext fun I => type_hom_ext fun γ => ?_)
  have hy0 : (y.app I γ).1 = A.app I γ := congrArg (fun h => h γ) (NatTrans.congr_app hy I)
  refine Sigma.ext hy0.symm ?_
  refine (cast_heq _ _).trans ?_
  let q := tmFiber p hp I γ
  change HEq ((A.app I γ).restr (CubeCat.face1 I.unop) (CubeCat.wk I.unop ≫ 𝟙 I.unop) q.1) (y.app I γ).2
  exact q.2.2.trans ((heq_of_eq ((A.app I γ).restr_id (𝟙 I.unop) _)).trans (cast_heq _ _))

/-- Constant-path β-rule: evaluating `pshRefl A x hx` at ANY interval term `r` yields `x`! -/
theorem pshPathApp_refl {Γ : cSet.{u + 1}} (A : Γ ⟶ pshTy.{u})
    (x : Γ ⟶ pshTm.{u}) (hx : x ≫ pshTp = A) (r : Γ ⟶ II.{u + 1}) :
    pshPathApp A x x hx hx (pshRefl A x hx) (pshRefl_tp A x hx) r = x := by
  refine NatTrans.ext (funext fun I => type_hom_ext fun γ => ?_)
  have hx0 : (x.app I γ).1 = A.app I γ := congrArg (fun h => h γ) (NatTrans.congr_app hx I)
  refine Sigma.ext hx0.symm ?_
  refine (cast_heq _ _).trans ?_
  let sec : I.unop ⟶ CubeCat.prod I.unop CubeCat.one :=
    CubeCat.pair (𝟙 I.unop) (fun _ => (r.app I γ).down)
  change HEq
    ((A.app I γ).restr sec (CubeCat.wk I.unop ≫ 𝟙 I.unop)
      ((A.app I γ).restr (CubeCat.wk I.unop) (𝟙 I.unop) (tmFiber x hx I γ)))
    (x.app I γ).2
  have hcomp := (A.app I γ).restr_comp sec (CubeCat.wk I.unop) (𝟙 I.unop) (tmFiber x hx I γ)
  have hfst : sec ≫ CubeCat.wk I.unop = 𝟙 I.unop := CubeCat.pair_fst ..
  exact (heq_of_eq hcomp.symm).trans
    (((A.app I γ).restr_heq_of_eq hfst (𝟙 I.unop) (tmFiber x hx I γ)).trans
      ((heq_of_eq ((A.app I γ).restr_id (𝟙 I.unop) (tmFiber x hx I γ))).trans (cast_heq _ _)))

end

end Cubical

end
