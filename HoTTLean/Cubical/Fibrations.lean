module

public import HoTTLean.Cubical.Kan

/-!
# Fibrant Cubical Families `FibFam`, Fibrant Universe `fibU`, and `Path` Fibrancy

Constructs:
- `FibFam.{u} I` — small cubical families equipped with a CCHM uniform Kan composition
  structure (`CompStruct`), with **strict `rfl`-functorial pullback** `FibFam.pull`.
- `fibU.{u} : Model.UnstructuredUniverse cSet.{u + 1}` — the fibrant Hofmann–Streicher
  universe of cubical sets, together with the forgetful morphism `fibToPshTy` / `fibToPshTm`
  into `pshU.{u}`.
- Exact endpoint equations for `CompStruct.fill` (`fill_face0`, `fill_face1`; `fill_tube` and
  `fill_natural` are proved in `HoTTLean.Cubical.PiSigma`).
- **Closure of `FibFam` under cubical `Path` types** (`pshPathFam_comp`, `fibPathFam`),
  showing that `Path A a₀ a₁` is fibrant whenever `A` is fibrant!
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Model

namespace Cubical

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe u

/-! ## 1. Fibrant Cubical Families `FibFam` & Fibrant Universe `fibU` -/

/-- A small fibrant cubical family over `y(I)`: an `HSFam I` equipped with a uniform
    CCHM Kan composition structure `CompStruct`. -/
structure FibFam (I : CubeCat) : Type (u + 1) where
  fam : HSFam.{u} I
  comp : CompStruct fam

namespace FibFam

/-- Strictly functorial pullback of a fibrant family along `σ : K ⟶ I`. -/
def pull {K I : CubeCat} (σ : K ⟶ I) (A : FibFam.{u} I) : FibFam.{u} K where
  fam := A.fam.pull σ
  comp := A.comp.pull σ

theorem pull_id {I : CubeCat} (A : FibFam.{u} I) : pull (𝟙 I) A = A := rfl

theorem pull_comp {L K I : CubeCat} (τ : L ⟶ K) (σ : K ⟶ I) (A : FibFam.{u} I) :
    pull (τ ≫ σ) A = pull τ (pull σ A) := rfl

/-- Constant discrete fibrant family (e.g. `Empty`, `Unit`, `Bool`, `Nat`). -/
def ofDiscrete (X : Type u) (I : CubeCat) : FibFam.{u} I where
  fam := CompStruct.discreteFam X I
  comp := CompStruct.ofDiscrete X I

end FibFam

/-- The presheaf of small fibrant cubical families `fibTy : cSet.{u + 1}`. -/
def fibTy : cSet.{u + 1} where
  obj I := FibFam.{u} I.unop
  map f := TypeCat.ofHom (fun A => A.pull f.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The presheaf of pointed small fibrant cubical families `fibTm : cSet.{u + 1}`. -/
def fibTm : cSet.{u + 1} where
  obj I := Σ A : FibFam.{u} I.unop, A.fam.fiber (𝟙 I.unop)
  map f := TypeCat.ofHom (fun ⟨A, a⟩ => ⟨A.pull f.unop, A.fam.restr f.unop (𝟙 _) a⟩)
  map_id I := type_hom_ext fun ⟨A, a⟩ =>
    Sigma.ext rfl (heq_of_eq (A.fam.restr_id (𝟙 I.unop) a))
  map_comp f g := type_hom_ext fun ⟨A, a⟩ =>
    Sigma.ext rfl (heq_of_eq (A.fam.restr_comp g.unop f.unop (𝟙 _) a))

/-- Type projection `fibTp : fibTm ⟶ fibTy`. -/
def fibTp : fibTm.{u} ⟶ fibTy.{u} where
  app _ := TypeCat.ofHom Sigma.fst

/-- Context extension `fibExt A : cSet.{u + 1}` for a fibrant type `A : Γ ⟶ fibTy`. -/
def fibExt {Γ : cSet.{u + 1}} (A : Γ ⟶ fibTy.{u}) : cSet.{u + 1} where
  obj I := Σ γ : Γ.obj I, (A.app I γ).fam.fiber (𝟙 I.unop)
  map {I J} f := TypeCat.ofHom (fun ⟨γ, a⟩ =>
    ⟨Γ.map f γ,
      cast (congrArg (fun X : FibFam.{u} J.unop => X.fam.fiber (𝟙 J.unop))
        (congrArg (fun h => h γ) (A.naturality f)).symm)
        ((A.app I γ).fam.restr f.unop (𝟙 I.unop) a)⟩)
  map_id I := type_hom_ext fun ⟨γ, a⟩ => by
    have hγ : Γ.map (𝟙 I) γ = γ := congrArg (fun h => h γ) (Γ.map_id I)
    refine Sigma.ext hγ ?_
    exact (cast_heq _ _).trans (heq_of_eq ((A.app I γ).fam.restr_id (𝟙 I.unop) a))
  map_comp {I J K} f g := type_hom_ext fun ⟨γ, a⟩ => by
    have hγ : Γ.map (f ≫ g) γ = Γ.map g (Γ.map f γ) := congrArg (fun h => h γ) (Γ.map_comp f g)
    refine Sigma.ext hγ ?_
    refine (cast_heq _ _).trans ?_
    have hnat : A.app J (Γ.map f γ) = (A.app I γ).pull f.unop :=
      congrArg (fun h => h γ) (A.naturality f)
    have haux : ∀ (X : FibFam.{u} J.unop) (hX : X = (A.app I γ).pull f.unop),
        HEq ((A.app I γ).fam.restr (g.unop ≫ f.unop) (𝟙 I.unop) a)
          (X.fam.restr g.unop (𝟙 J.unop)
            (cast (congrArg (fun Y : FibFam.{u} J.unop => Y.fam.fiber (𝟙 J.unop)) hX.symm)
              ((A.app I γ).fam.restr f.unop (𝟙 I.unop) a))) := by
      rintro _ rfl
      exact heq_of_eq ((A.app I γ).fam.restr_comp g.unop f.unop (𝟙 I.unop) a)
    exact (haux (A.app J (Γ.map f γ)) hnat).trans (cast_heq _ _).symm

/-- Display projection `fibDisp A : fibExt A ⟶ Γ`. -/
def fibDisp {Γ : cSet.{u + 1}} (A : Γ ⟶ fibTy.{u}) : fibExt A ⟶ Γ where
  app _ := TypeCat.ofHom Sigma.fst

/-- Generic variable `fibVar A : fibExt A ⟶ fibTm`. -/
def fibVar {Γ : cSet.{u + 1}} (A : Γ ⟶ fibTy.{u}) : fibExt A ⟶ fibTm.{u} where
  app I := TypeCat.ofHom (fun x => ⟨A.app I x.1, x.2⟩)
  naturality _ _ f := type_hom_ext fun ⟨γ, _⟩ =>
    Sigma.ext (congrArg (fun h => h γ) (A.naturality f)) (cast_heq _ _)

/-- Pullback square witnessing that `fibExt A` is the context extension of `A : Γ ⟶ fibTy`. -/
theorem fibDisp_pullback {Γ : cSet.{u + 1}} (A : Γ ⟶ fibTy.{u}) :
    IsPullback (fibVar A) (fibDisp A) fibTp.{u} A := by
  refine IsPullback.of_isLimit (c := PullbackCone.mk (fibVar A) (fibDisp A) (by ext; rfl)) ?_
  refine PullbackCone.isLimitAux' _ fun s => ?_
  have hw : ∀ I (x : s.pt.obj I), (s.fst.app I x).1 = A.app I (s.snd.app I x) := fun I x =>
    congrArg (fun h => h x) (NatTrans.congr_app s.condition I)
  refine ⟨{
    app := fun I => TypeCat.ofHom (fun x =>
      ⟨s.snd.app I x,
        cast (congrArg (fun X : FibFam.{u} I.unop => X.fam.fiber (𝟙 I.unop)) (hw I x))
          (s.fst.app I x).2⟩)
    naturality := fun I J f => type_hom_ext fun x => by
      have hsnd : s.snd.app J (s.pt.map f x) = Γ.map f (s.snd.app I x) :=
        congrArg (fun h => h x) (s.snd.naturality f)
      have hfst : s.fst.app J (s.pt.map f x) = fibTm.map f (s.fst.app I x) :=
        congrArg (fun h => h x) (s.fst.naturality f)
      refine Sigma.ext hsnd ?_
      refine (cast_heq _ _).trans ?_
      have hfst2 : HEq (s.fst.app J (s.pt.map f x)).2
          ((s.fst.app I x).1.fam.restr f.unop (𝟙 I.unop) (s.fst.app I x).2) := by
        rw [hfst]; rfl
      refine hfst2.trans ?_
      have haux : ∀ (X Y : FibFam.{u} I.unop) (hXY : X = Y) (a : X.fam.fiber (𝟙 I.unop)),
          HEq (X.fam.restr f.unop (𝟙 I.unop) a)
            (Y.fam.restr f.unop (𝟙 I.unop)
              (cast (congrArg (fun Z : FibFam.{u} I.unop => Z.fam.fiber (𝟙 I.unop)) hXY) a)) := by
        rintro _ _ rfl _; rfl
      exact (haux _ _ (hw I x) (s.fst.app I x).2).trans (cast_heq _ _).symm
  }, ?_, ?_, ?_⟩
  · exact NatTrans.ext (funext fun I => type_hom_ext fun x => Sigma.ext (hw I x).symm (cast_heq _ _))
  · exact NatTrans.ext (funext fun _ => type_hom_ext fun _ => rfl)
  · intro m hm₁ hm₂
    refine NatTrans.ext (funext fun I => type_hom_ext fun x => ?_)
    have h2 : (m.app I x).1 = s.snd.app I x :=
      congrArg (fun h => h x) (NatTrans.congr_app hm₂ I)
    have h1 : (⟨A.app I (m.app I x).1, (m.app I x).2⟩ : fibTm.obj I) = s.fst.app I x :=
      congrArg (fun h => h x) (NatTrans.congr_app hm₁ I)
    refine Sigma.ext h2 ?_
    have hsnd : ∀ {α : Type (u + 1)} {β : α → Type u} {u v : Sigma β}, u = v → HEq u.2 v.2 := by
      rintro _ _ _ _ rfl; rfl
    exact (hsnd h1).trans (cast_heq _ _).symm

/-- The fibrant Hofmann–Streicher universe `fibU.{u} : Model.UnstructuredUniverse cSet.{u + 1}`. -/
def fibU : UnstructuredUniverse cSet.{u + 1} where
  Ty := fibTy.{u}
  Tm := fibTm.{u}
  tp := fibTp.{u}
  ext A := fibExt A
  disp A := fibDisp A
  var A := fibVar A
  disp_pullback A := fibDisp_pullback A

/-- Forgetful morphism `fibTy ⟶ pshTy` forgetting the Kan composition structure. -/
def fibToPshTy : fibTy.{u} ⟶ pshTy.{u} where
  app _ := TypeCat.ofHom FibFam.fam

/-- Forgetful morphism `fibTm ⟶ pshTm`. -/
def fibToPshTm : fibTm.{u} ⟶ pshTm.{u} where
  app _ := TypeCat.ofHom (fun x => ⟨x.1.fam, x.2⟩)

theorem fibToPsh_comm : fibToPshTm.{u} ≫ pshTp.{u} = fibTp.{u} ≫ fibToPshTy.{u} :=
  NatTrans.ext (funext fun _ => type_hom_ext fun _ => rfl)

/-! ## 2. Exact Boundary Equations for `CompStruct.fill` -/

namespace CompStruct

/-- At `i = 0`, `fill g φ u a₀ hagree` restricts to the base `a₀`! -/
theorem fill_face0 {I J : CubeCat} {A : HSFam.{u} I} (c : CompStruct A)
    (g : CubeCat.prod J CubeCat.one ⟶ I) (φ : Face J.dim)
    (u : Tube A g φ) (a₀ : A.fiber (CubeCat.face0 J ≫ g))
    (hagree : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
      A.restr σ (CubeCat.face0 J ≫ g) a₀ = u.at0.val σ hσ) :
    A.restr (CubeCat.face0 J) g (c.fill g φ u a₀ hagree) = a₀ := by
  dsimp only [fill]
  have hf0_holds : (Face.or (Face.subst (CubeCat.wk J) φ) (Face.eq0 ((CubeCat.snd J CubeCat.one) 0))).holds
      (CubeCat.face0 J) := by
    rw [Face.holds_or_iff]
    refine Or.inr ?_
    rw [Face.holds_eq0_iff]
    exact congrFun (CubeCat.pair_snd (𝟙 J) (CubeCat.toZero J ≫ CubeCat.i0)) 0
  have hcast : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I)
      (hg' : CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ connMeet J ≫ g = g')
      (x : A.fiber (CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ connMeet J ≫ g)),
      HEq (A.restr (CubeCat.face0 J) g' (cast (congrArg A.fiber hg') x))
        (A.restr (CubeCat.face0 J) (CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ connMeet J ≫ g) x) := by
    rintro _ rfl _; rfl
  refine eq_of_heq ((hcast g (by rw [← Category.assoc, face1_connMeet, Category.id_comp]) _).trans ?_)
  rw [c.comp_face _ _ _ _ _ (CubeCat.face0 J) hf0_holds]
  dsimp only [Tube.at1]
  have h0_sub : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq0 ((CubeCat.snd J CubeCat.one) 0))).holds
      (CubeCat.face0 J ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) := by
    rw [Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id]
    rw [Face.holds_eq0_iff]
    exact congrFun (CubeCat.pair_snd (𝟙 J) (CubeCat.toZero J ≫ CubeCat.i0)) 0
  have hright := PartialElem.union_right (fillTubeLeft g φ u) (fillTubeRight g a₀)
    (fillTubeCompat g φ u a₀ hagree) (CubeCat.face0 J ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) h0_sub
  refine (heq_of_eq hright).trans ?_
  dsimp only [fillTubeRight]
  refine (cast_heq _ _).trans ?_
  have hwk_id : (CubeCat.face0 J ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫
      CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J = 𝟙 J := by
    rw [← Category.assoc, Category.assoc (f := CubeCat.face0 J), CubeCat.face1_wk, Category.comp_id, CubeCat.face0_wk]
  exact (A.restr_heq_of_eq hwk_id (CubeCat.face0 J ≫ g) a₀).trans (heq_of_eq (A.restr_id (CubeCat.face0 J ≫ g) a₀))

/-- At `i = 1`, `fill g φ u a₀ hagree` restricts to `comp g φ u a₀ hagree`! -/
theorem fill_face1 {I J : CubeCat} {A : HSFam.{u} I} (c : CompStruct A)
    (g : CubeCat.prod J CubeCat.one ⟶ I) (φ : Face J.dim)
    (u : Tube A g φ) (a₀ : A.fiber (CubeCat.face0 J ≫ g))
    (hagree : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
      A.restr σ (CubeCat.face0 J ≫ g) a₀ = u.at0.val σ hσ) :
    A.restr (CubeCat.face1 J) g (c.fill g φ u a₀ hagree) = c.comp g φ u a₀ hagree := by
  dsimp only [fill]
  have hcast : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I)
      (hg' : CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ connMeet J ≫ g = g')
      (x : A.fiber (CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ connMeet J ≫ g)),
      HEq (A.restr (CubeCat.face1 J) g' (cast (congrArg A.fiber hg') x))
        (A.restr (CubeCat.face1 J) (CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ connMeet J ≫ g) x) := by
    rintro _ rfl _; rfl
  refine eq_of_heq ((hcast g (by rw [← Category.assoc, face1_connMeet, Category.id_comp]) _).trans ?_)
  refine (c.comp_natural (CubeCat.face1 J) (connMeet J ≫ g) _ _ _ _).trans ?_
  -- Under `cubeLift (face1 J)`, `connMeet J` becomes `𝟙 (J × 1)`, `φ_fill` becomes `φ`, `u_fill` becomes `u`, and `base_fill` becomes `a₀`!
  have hconn1 : cubeLift (CubeCat.face1 J) ≫ connMeet J = 𝟙 (CubeCat.prod J CubeCat.one) := by
    apply CubeCat.prod_hom_ext
    · dsimp only [cubeLift, connMeet, CubeCat.face1, CubeCat.wk]
      rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.pair_fst, Category.assoc,
        CubeCat.pair_fst, Category.comp_id, Category.id_comp]
    · dsimp only [connMeet]
      rw [Category.assoc, CubeCat.pair_snd, Category.id_comp]
      funext k
      rcases k with ⟨k, hk⟩
      match k, hk with
      | 0, hk =>
        have h1 : FreeDM.subst (cubeLift (CubeCat.face1 J))
            ((CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one) 0) = FreeDM.top := by
          have hp : cubeLift (CubeCat.face1 J) ≫
              CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one =
              CubeCat.wk J ≫ CubeCat.toZero J ≫ CubeCat.i1 := by
            rw [← Category.assoc, cubeLift_wk, Category.assoc, CubeCat.face1, CubeCat.pair_snd]
          exact congrFun hp 0
        have h2 : FreeDM.subst (cubeLift (CubeCat.face1 J))
            (CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one 0) = CubeCat.snd J CubeCat.one 0 :=
          congrFun (CubeCat.pair_snd (CubeCat.wk J ≫ CubeCat.face1 J) (CubeCat.snd J CubeCat.one)) 0
        show FreeDM.subst (cubeLift (CubeCat.face1 J)) (FreeDM.inf _ _) = CubeCat.snd J CubeCat.one ⟨0, hk⟩
        rw [FreeDM.subst_inf, h1, h2, FreeDM.top_inf]; rfl
  have hφ1 : Face.subst (CubeCat.face1 J)
      (Face.or (Face.subst (CubeCat.wk J) φ) (Face.eq0 ((CubeCat.snd J CubeCat.one) 0))) = φ := by
    ext ρ
    have h1 : Face.subst (CubeCat.face1 J) (Face.subst (CubeCat.wk J) φ) = φ := by
      rw [Face.subst_comp]
      change Face.subst (CubeCat.face1 J ≫ CubeCat.wk J) φ = φ
      rw [CubeCat.face1_wk]; exact Face.subst_id φ
    have h2 : Face.subst (CubeCat.face1 J) (Face.eq0 ((CubeCat.snd J CubeCat.one) 0)) = Face.bot := by
      ext ρ'
      change decide (K3.eval (CubeCat.snd J CubeCat.one 0) (fun i => K3.eval (CubeCat.face1 J i) ρ') = .bot) = false
      rw [← K3.eval_subst]
      have htop : FreeDM.subst (CubeCat.face1 J) (CubeCat.snd J CubeCat.one 0) = FreeDM.top :=
        congrFun (CubeCat.pair_snd (𝟙 J) (CubeCat.toZero J ≫ CubeCat.i1)) 0
      rw [htop]; rfl
    change ((Face.subst (CubeCat.face1 J) (Face.subst (CubeCat.wk J) φ)).1 ρ ||
      (Face.subst (CubeCat.face1 J) (Face.eq0 ((CubeCat.snd J CubeCat.one) 0))).1 ρ) = φ.1 ρ
    rw [h1, h2]; exact Bool.or_false _
  have hcomp_cong : ∀ (g₁ g₂ : CubeCat.prod J CubeCat.one ⟶ I) (hg : g₁ = g₂)
      (φ₁ φ₂ : Face J.dim) (hφ : φ₁ = φ₂)
      (u₁ : Tube A g₁ φ₁) (u₂ : Tube A g₂ φ₂) (hu : HEq u₁ u₂)
      (b₁ : A.fiber (CubeCat.face0 J ≫ g₁)) (b₂ : A.fiber (CubeCat.face0 J ≫ g₂)) (hb : HEq b₁ b₂)
      h₁ h₂, HEq (c.comp g₁ φ₁ u₁ b₁ h₁) (c.comp g₂ φ₂ u₂ b₂ h₂) := by
    rintro _ _ rfl _ _ rfl _ _ hu _ _ hb _ _
    cases eq_of_heq hu; cases eq_of_heq hb; rfl
  refine hcomp_cong _ g (by rw [← Category.assoc, hconn1, Category.id_comp]) _ φ hφ1 _ u ?_ _ a₀ ?_ _ _
  · -- Show `u_fill.pull (face1 J) ≍ u`
    have htube : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I) (hg' : g' = g)
        (φ' : Face J.dim) (hφ' : φ' = φ)
        (t₁ : Tube A g' φ') (t₂ : Tube A g φ),
        (∀ {K : CubeCat} (σ : K ⟶ CubeCat.prod J CubeCat.one)
          (h₁ : (Face.subst (CubeCat.wk J) φ').holds σ) (h₂ : (Face.subst (CubeCat.wk J) φ).holds σ),
          HEq (t₁.val σ h₁) (t₂.val σ h₂)) →
        HEq t₁ t₂ := by
      rintro _ rfl _ rfl t₁ t₂ hv
      exact heq_of_eq (PartialElem.ext fun σ hσ => eq_of_heq (hv σ hσ hσ))
    refine htube _ (by rw [← Category.assoc, hconn1, Category.id_comp]) _ hφ1 _ _ fun {K} σ h₁ h₂ => ?_
    dsimp only [Tube.pull]
    have hφ_sub : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.subst (CubeCat.wk J) φ)).holds
        (σ ≫ cubeLift (CubeCat.face1 J)) := by
      rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc,
        Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id]
      rw [Face.holds_subst_iff] at h₂; exact h₂
    have hleft := PartialElem.union_left (fillTubeLeft g φ u) (fillTubeRight g a₀)
      (fillTubeCompat g φ u a₀ hagree) (σ ≫ cubeLift (CubeCat.face1 J)) hφ_sub
    refine (heq_of_eq hleft).trans ?_
    dsimp only [fillTubeLeft]
    have h2 : ∀ (τ₁ τ₂ : K ⟶ CubeCat.prod J CubeCat.one) (hτ : τ₁ = τ₂)
        (h₁' : (Face.subst (CubeCat.wk J) φ).holds τ₁) (h₂' : (Face.subst (CubeCat.wk J) φ).holds τ₂),
        HEq (u.val τ₁ h₁') (u.val τ₂ h₂') := by rintro _ _ rfl _ _; rfl
    exact h2 ((σ ≫ cubeLift (CubeCat.face1 J)) ≫ connMeet J) σ
      (by rw [Category.assoc, hconn1, Category.comp_id]) _ h₂
  · -- Show `cast ... (restr (face1 J) base_fill) ≍ a₀`
    refine (cast_heq _ _).trans ?_
    have haux : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I) (hg' : CubeCat.wk J ≫ CubeCat.face0 J ≫ g = g'),
        HEq (A.restr (CubeCat.face1 J) g' (cast (congrArg A.fiber hg') (A.restr (CubeCat.wk J) (CubeCat.face0 J ≫ g) a₀)))
          a₀ := by
      rintro _ rfl
      refine (heq_of_eq (A.restr_comp (CubeCat.face1 J) (CubeCat.wk J) (CubeCat.face0 J ≫ g) a₀).symm).trans ?_
      exact (A.restr_heq_of_eq (CubeCat.face1_wk J) (CubeCat.face0 J ≫ g) a₀).trans
        (heq_of_eq (A.restr_id (CubeCat.face0 J ≫ g) a₀))
    exact haux _ (by rw [← Category.assoc, ← face0_connMeet, Category.assoc])

end CompStruct

/-! ## 3. Closure of `FibFam` Under Cubical `Path` Types -/

/-- Swap the two interval coordinates `(J × 1) × 1 ⟶ (J × 1) × 1`. -/
def cubeSwap (J : CubeCat) :
    CubeCat.prod (CubeCat.prod J CubeCat.one) CubeCat.one ⟶
      CubeCat.prod (CubeCat.prod J CubeCat.one) CubeCat.one :=
  CubeCat.pair
    (CubeCat.pair (CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J)
      (CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
    (CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one)

private theorem pair_fst_assoc {K I J L : CubeCat} (f : K ⟶ I) (g : K ⟶ J) (h : I ⟶ L) :
    CubeCat.pair f g ≫ CubeCat.fst I J ≫ h = f ≫ h := by
  rw [← Category.assoc, CubeCat.pair_fst]

theorem cubeSwap_invol (J : CubeCat) : cubeSwap J ≫ cubeSwap J = 𝟙 _ := by
  apply CubeCat.prod_hom_ext
  · apply CubeCat.prod_hom_ext
    · simp only [cubeSwap, CubeCat.wk, Category.assoc, pair_fst_assoc, CubeCat.pair_fst, Category.id_comp]
    · simp only [cubeSwap, CubeCat.wk, Category.assoc, pair_fst_assoc, CubeCat.pair_snd, Category.id_comp]
  · simp only [cubeSwap, CubeCat.wk, Category.assoc, pair_fst_assoc, CubeCat.pair_snd, Category.id_comp]

theorem cubeSwap_wk_wk (J : CubeCat) :
    cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J =
      CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J := by
  dsimp only [cubeSwap, CubeCat.wk]
  rw [← Category.assoc, CubeCat.pair_fst, CubeCat.pair_fst]

theorem face0_cubeSwap (J : CubeCat) :
    CubeCat.face0 (CubeCat.prod J CubeCat.one) ≫ cubeSwap J = cubeLift (CubeCat.face0 J) := by
  apply CubeCat.prod_hom_ext
  · apply CubeCat.prod_hom_ext
    · simp only [cubeSwap, cubeLift, CubeCat.face0, CubeCat.wk, Category.assoc, pair_fst_assoc, CubeCat.pair_fst,
        Category.id_comp, Category.comp_id]
    · simp only [cubeSwap, cubeLift, CubeCat.face0, CubeCat.wk, Category.assoc, pair_fst_assoc, CubeCat.pair_snd]
      funext _; rfl
  · simp only [cubeSwap, cubeLift, CubeCat.face0, CubeCat.wk, Category.assoc, pair_fst_assoc, CubeCat.pair_snd,
      Category.id_comp]

theorem face1_cubeSwap (J : CubeCat) :
    CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ cubeSwap J = cubeLift (CubeCat.face1 J) := by
  apply CubeCat.prod_hom_ext
  · apply CubeCat.prod_hom_ext
    · simp only [cubeSwap, cubeLift, CubeCat.face1, CubeCat.wk, Category.assoc, pair_fst_assoc, CubeCat.pair_fst,
        Category.id_comp, Category.comp_id]
    · simp only [cubeSwap, cubeLift, CubeCat.face1, CubeCat.wk, Category.assoc, pair_fst_assoc, CubeCat.pair_snd]
      funext _; rfl
  · simp only [cubeSwap, cubeLift, CubeCat.face1, CubeCat.wk, Category.assoc, pair_fst_assoc, CubeCat.pair_snd,
      Category.id_comp]

theorem cubeSwap_natural {K J : CubeCat} (f : K ⟶ J) :
    cubeLift (cubeLift f) ≫ cubeSwap J = cubeSwap K ≫ cubeLift (cubeLift f) := by
  apply CubeCat.prod_hom_ext
  · apply CubeCat.prod_hom_ext
    · simp only [cubeSwap, cubeLift, CubeCat.wk, Category.assoc, pair_fst_assoc, CubeCat.pair_fst]
    · simp only [cubeSwap, cubeLift, CubeCat.wk, Category.assoc, pair_fst_assoc, CubeCat.pair_snd]
  · simp only [cubeSwap, cubeLift, CubeCat.wk, Category.assoc, pair_fst_assoc, CubeCat.pair_snd]

/-- Closure of `CompStruct` under cubical `Path` types: if `A` is fibrant, then
    `pshPathFam A a₀ a₁` is canonically fibrant! -/
def pshPathFam_comp {I : CubeCat} {A : HSFam.{u} I} (c : CompStruct A) (a₀ a₁ : A.fiber (𝟙 I)) :
    CompStruct (pshPathFam A a₀ a₁) where
  comp {J} g φ u p₀ hagree :=
    let g_path : CubeCat.prod (CubeCat.prod J CubeCat.one) CubeCat.one ⟶ I :=
      cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ g
    let φ_bdry : Face (CubeCat.prod J CubeCat.one).dim :=
      Face.or (Face.eq0 ((CubeCat.snd J CubeCat.one) 0)) (Face.eq1 ((CubeCat.snd J CubeCat.one) 0))
    let φ_tot : Face (CubeCat.prod J CubeCat.one).dim :=
      Face.or (Face.subst (CubeCat.wk J) φ) φ_bdry
    -- Tube on `wk* φ`: given by `u` evaluated via `cubeSwap`!
    let u_φ : Tube A g_path (Face.subst (CubeCat.wk J) φ) :=
      { val := fun {K} σ hσ =>
          have hσ_u : (Face.subst (CubeCat.wk J) φ).holds (σ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) := by
            rw [Face.holds_subst_iff, Category.assoc, Category.assoc, cubeSwap_wk_wk, ← Category.assoc]
            rw [Face.holds_subst_iff, Face.holds_subst_iff] at hσ; exact hσ
          have hline := (u.val (σ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) hσ_u).1
          let sec : K ⟶ CubeCat.prod K CubeCat.one :=
            CubeCat.pair (𝟙 K) (σ ≫ cubeSwap J ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one)
          have hsec : sec ≫ CubeCat.wk K ≫ (σ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) ≫ g =
              σ ≫ g_path := by
            dsimp only [sec, g_path, CubeCat.wk]
            rw [← Category.assoc, CubeCat.pair_fst, Category.id_comp, Category.assoc, Category.assoc]
          cast (congrArg A.fiber hsec) (A.restr sec _ hline)
        nat := fun {L K} h σ hσ => by
          refine eq_of_heq ((?_ : HEq _ _).trans (cast_heq _ _).symm)
          -- Naturality follows from `u.nat h` + `A.restr_comp`!
          have hσ_u : (Face.subst (CubeCat.wk J) φ).holds (σ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) := by
            rw [Face.holds_subst_iff, Category.assoc, Category.assoc, cubeSwap_wk_wk, ← Category.assoc]
            rw [Face.holds_subst_iff, Face.holds_subst_iff] at hσ; exact hσ
          have hun := u.nat h (σ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) hσ_u
          have hval : (u.val ((h ≫ σ) ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) _).1 =
              cast (congrArg A.fiber (by rw [← Category.assoc, cubeLift_wk]; simp only [Category.assoc]))
                (A.restr (cubeLift h) _ (u.val (σ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) hσ_u).1) :=
            (congrArg Subtype.val hun).symm
          let secK : K ⟶ CubeCat.prod K CubeCat.one :=
            CubeCat.pair (𝟙 K) (σ ≫ cubeSwap J ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one)
          let secL : L ⟶ CubeCat.prod L CubeCat.one :=
            CubeCat.pair (𝟙 L) ((h ≫ σ) ≫ cubeSwap J ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one)
          have hsec : secL ≫ cubeLift h = h ≫ secK := by
            dsimp only [secL, secK]; rw [Category.assoc (f := h)]; exact pair_comp_cubeLift h _
          have hσ_uL : (Face.subst (CubeCat.wk J) φ).holds
              ((h ≫ σ) ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) := by
            rw [Category.assoc]; exact Face.holds_comp h hσ_u
          have haux : ∀ (g' : K ⟶ I)
              (hg' : secK ≫ CubeCat.wk K ≫ (σ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) ≫ g = g'),
              HEq (A.restr h g' (cast (congrArg A.fiber hg')
                (A.restr secK _ (u.val (σ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) hσ_u).1)))
                (A.restr secL _ (u.val ((h ≫ σ) ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) hσ_uL).1) := by
            rintro _ rfl
            rw [hval]
            have h1 : HEq (A.restr h (secK ≫ CubeCat.wk K ≫ (σ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) ≫ g)
                (A.restr secK _ (u.val (σ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) hσ_u).1))
                (A.restr (h ≫ secK) _ (u.val (σ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) hσ_u).1) :=
              heq_of_eq (A.restr_comp h secK _ _).symm
            have h2 : HEq (A.restr (secL ≫ cubeLift h) _ (u.val (σ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) hσ_u).1)
                (A.restr secL _ (cast (congrArg A.fiber (by rw [← Category.assoc, cubeLift_wk]))
                  (A.restr (cubeLift h) _ (u.val (σ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) hσ_u).1))) := by
              have hcast2 : ∀ (g'' : CubeCat.prod L CubeCat.one ⟶ I)
                  (hg'' : cubeLift h ≫ CubeCat.wk K ≫ (σ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) ≫ g = g''),
                  HEq (A.restr (secL ≫ cubeLift h) _ (u.val (σ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) hσ_u).1)
                    (A.restr secL g'' (cast (congrArg A.fiber hg'')
                      (A.restr (cubeLift h) _ (u.val (σ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) hσ_u).1))) := by
                rintro _ rfl; exact heq_of_eq (A.restr_comp secL (cubeLift h) _ _)
              exact hcast2 (CubeCat.wk L ≫ ((h ≫ σ) ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) ≫ g)
                (by rw [← Category.assoc, cubeLift_wk]; simp only [Category.assoc])
            exact h1.trans ((A.restr_heq_of_eq hsec.symm _ _).trans h2)
          exact haux (σ ≫ g_path) (by
            dsimp only [secK, g_path, CubeCat.wk]
            rw [← Category.assoc, CubeCat.pair_fst, Category.id_comp, Category.assoc, Category.assoc]) }
    -- Tube on `j = 0`: constant `a₀`!
    let u_0 : Tube A g_path (Face.eq0 ((CubeCat.snd J CubeCat.one) 0)) :=
      { val := fun {K} σ _ => A.restr (σ ≫ g_path) (𝟙 I) a₀
        nat := fun h σ _ => (A.restr_comp h (σ ≫ g_path) (𝟙 I) a₀).symm }
    -- Tube on `j = 1`: constant `a₁`!
    let u_1 : Tube A g_path (Face.eq1 ((CubeCat.snd J CubeCat.one) 0)) :=
      { val := fun {K} σ _ => A.restr (σ ≫ g_path) (𝟙 I) a₁
        nat := fun h σ _ => (A.restr_comp h (σ ≫ g_path) (𝟙 I) a₁).symm }
    -- Disjointness of `j = 0` and `j = 1`:
    have hcompat_bdry : ∀ {M : CubeCat} (τ : M ⟶ CubeCat.prod (CubeCat.prod J CubeCat.one) CubeCat.one)
        (h0 : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq0 ((CubeCat.snd J CubeCat.one) 0))).holds τ)
        (h1 : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq1 ((CubeCat.snd J CubeCat.one) 0))).holds τ),
        u_0.val τ h0 = u_1.val τ h1 := fun {M} τ h0 h1 => by
      rw [Face.holds_subst_iff, Face.holds_eq0_iff] at h0
      rw [Face.holds_subst_iff, Face.holds_eq1_iff] at h1
      exact False.elim (FreeDM.bot_ne_top (h0.symm.trans h1))
    let u_bdry : Tube A g_path φ_bdry :=
      { val := fun {K} σ hσ =>
          (PartialElem.union u_0 u_1 hcompat_bdry).val σ (by
              rw [Face.holds_subst_iff, Face.holds_or_iff] at hσ
              rw [Face.holds_or_iff]
              exact hσ.imp (fun h => (Face.holds_subst_iff _ _ _).mpr h) (fun h => (Face.holds_subst_iff _ _ _).mpr h))
        nat := fun h σ hσ => (PartialElem.union u_0 u_1 hcompat_bdry).nat h σ _ }
    -- Compatibility of `u_φ` and `u_bdry` (using the endpoint conditions of `u` in `pshPathFam`!):
    have hcompat_tot : ∀ {M : CubeCat} (τ : M ⟶ CubeCat.prod (CubeCat.prod J CubeCat.one) CubeCat.one)
        (hφ : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.subst (CubeCat.wk J) φ)).holds τ)
        (hb : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) φ_bdry).holds τ),
        u_φ.val τ hφ = u_bdry.val τ hb := fun {M} τ hφ hb => by
      have hσ_u : (Face.subst (CubeCat.wk J) φ).holds (τ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) := by
        rw [Face.holds_subst_iff, Category.assoc, Category.assoc, cubeSwap_wk_wk, ← Category.assoc]
        rw [Face.holds_subst_iff, Face.holds_subst_iff] at hφ; exact hφ
      rw [Face.holds_subst_iff, Face.holds_or_iff] at hb
      rcases hb with h0 | h1
      · have h0' : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq0 ((CubeCat.snd J CubeCat.one) 0))).holds τ :=
          (Face.holds_subst_iff _ _ _).mpr h0
        have hleft := PartialElem.union_left u_0 u_1 hcompat_bdry τ h0'
        change u_φ.val τ hφ = (PartialElem.union u_0 u_1 hcompat_bdry).val τ ((Face.holds_or_iff _ _ _).mpr (Or.inl h0'))
        rw [hleft]
        dsimp only [u_φ, u_0]
        rw [Face.holds_eq0_iff] at h0
        have hsec0 : CubeCat.pair (𝟙 M) (τ ≫ cubeSwap J ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one) =
            CubeCat.face0 M := by
          apply CubeCat.prod_hom_ext
          · dsimp only [CubeCat.face0]; rw [CubeCat.pair_fst, CubeCat.pair_fst]
          · dsimp only [CubeCat.face0]; rw [CubeCat.pair_snd, CubeCat.pair_snd]
            have hsw : cubeSwap J ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one =
                CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one :=
              CubeCat.pair_snd ..
            rw [hsw, ← Category.assoc]
            funext k; rcases k with ⟨k, hk⟩; match k, hk with | 0, _ => exact h0
        refine eq_of_heq ((cast_heq _ _).trans ?_)
        refine (A.restr_heq_of_eq hsec0 _ _).trans ?_
        exact (u.val (τ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) hσ_u).2.1
      · have h1' : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq1 ((CubeCat.snd J CubeCat.one) 0))).holds τ :=
          (Face.holds_subst_iff _ _ _).mpr h1
        have hright := PartialElem.union_right u_0 u_1 hcompat_bdry τ h1'
        change u_φ.val τ hφ = (PartialElem.union u_0 u_1 hcompat_bdry).val τ ((Face.holds_or_iff _ _ _).mpr (Or.inr h1'))
        rw [hright]
        dsimp only [u_φ, u_1]
        rw [Face.holds_eq1_iff] at h1
        have hsec1 : CubeCat.pair (𝟙 M) (τ ≫ cubeSwap J ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one) =
            CubeCat.face1 M := by
          apply CubeCat.prod_hom_ext
          · dsimp only [CubeCat.face1]; rw [CubeCat.pair_fst, CubeCat.pair_fst]
          · dsimp only [CubeCat.face1]; rw [CubeCat.pair_snd, CubeCat.pair_snd]
            have hsw : cubeSwap J ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one =
                CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one :=
              CubeCat.pair_snd ..
            rw [hsw, ← Category.assoc]
            funext k; rcases k with ⟨k, hk⟩; match k, hk with | 0, _ => exact h1
        refine eq_of_heq ((cast_heq _ _).trans ?_)
        refine (A.restr_heq_of_eq hsec1 _ _).trans ?_
        exact (u.val (τ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) hσ_u).2.2
    let u_tot : Tube A g_path φ_tot :=
      { val := fun {K} σ hσ =>
          (PartialElem.union u_φ u_bdry hcompat_tot).val σ (by
            rw [Face.holds_subst_iff, Face.holds_or_iff] at hσ
            rw [Face.holds_or_iff]
            exact hσ.imp (fun h => (Face.holds_subst_iff _ _ _).mpr h) (fun h => (Face.holds_subst_iff _ _ _).mpr h))
        nat := fun h σ hσ => (PartialElem.union u_φ u_bdry hcompat_tot).nat h σ _ }
    -- Base at `i = 0`: `p₀.1 : A.fiber (wk J ≫ face0 J ≫ g)`!
    have hbase_eq : CubeCat.wk J ≫ CubeCat.face0 J ≫ g = CubeCat.face0 (CubeCat.prod J CubeCat.one) ≫ g_path := by
      dsimp only [g_path]
      rw [← Category.assoc (f := CubeCat.face0 _), face0_cubeSwap, ← Category.assoc (f := cubeLift _), cubeLift_wk, Category.assoc]
    let base : A.fiber (CubeCat.face0 (CubeCat.prod J CubeCat.one) ≫ g_path) :=
      cast (congrArg A.fiber hbase_eq) p₀.1
    have hbase_agree : ∀ {K : CubeCat} (σ : K ⟶ CubeCat.prod J CubeCat.one) (hσ : φ_tot.holds σ),
        A.restr σ (CubeCat.face0 (CubeCat.prod J CubeCat.one) ≫ g_path) base = u_tot.at0.val σ hσ := by
      intro K σ hσ
      rcases (Face.holds_or_iff _ _ σ).mp hσ with hφ | hb
      · have hφ_sub : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.subst (CubeCat.wk J) φ)).holds
            (σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) := by
          rw [Face.holds_subst_iff, Category.assoc, CubeCat.face0_wk, Category.comp_id]; exact hφ
        have hleft := PartialElem.union_left u_φ u_bdry hcompat_tot (σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) hφ_sub
        change _ = (PartialElem.union u_φ u_bdry hcompat_tot).val (σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one))
          ((Face.holds_or_iff _ _ _).mpr (Or.inl hφ_sub))
        rw [hleft]
        dsimp only [u_φ, base]
        rw [Face.holds_subst_iff] at hφ
        have ha := congrArg Subtype.val (hagree (σ ≫ CubeCat.wk J) hφ)
        -- Both sides equal `A.restr σ (wk J ≫ face0 J ≫ g) p₀.1`!
        refine eq_of_heq ?_
        have h1 : HEq (A.restr σ (CubeCat.face0 (CubeCat.prod J CubeCat.one) ≫ g_path) (cast (congrArg A.fiber hbase_eq) p₀.1))
            (A.restr σ (CubeCat.wk J ≫ CubeCat.face0 J ≫ g) p₀.1) := by
          have haux : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I) (hg' : CubeCat.wk J ≫ CubeCat.face0 J ≫ g = g'),
              HEq (A.restr σ g' (cast (congrArg A.fiber hg') p₀.1)) (A.restr σ (CubeCat.wk J ≫ CubeCat.face0 J ≫ g) p₀.1) := by
            rintro _ rfl; rfl
          exact haux _ hbase_eq
        refine h1.trans (?_ : HEq _ _).symm
        refine (cast_heq _ _).trans ?_
        -- On `σ ≫ face0`, `σ ≫ face0 ≫ cubeSwap ≫ wk = (σ ≫ wk) ≫ face0`, so `u.val` matches `p₀` via `hagree`!
        have hτ : (σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) =
            (σ ≫ CubeCat.wk J) ≫ CubeCat.face0 J := by
          rw [← Category.assoc, Category.assoc (f := σ), face0_cubeSwap, Category.assoc, cubeLift_wk, Category.assoc]
        have hσ_sw : (Face.subst (CubeCat.wk J) φ).holds
            ((σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) := by
          rw [hτ, Face.holds_subst_iff, Category.assoc, CubeCat.face0_wk, Category.comp_id]; exact hφ
        have hu_eq : HEq
            (u.val ((σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) hσ_sw).1
            (u.at0.val (σ ≫ CubeCat.wk J) hφ).1 := by
          dsimp only [Tube.at0]
          have h2 : ∀ (τ₁ τ₂ : K ⟶ CubeCat.prod J CubeCat.one) (hτ' : τ₁ = τ₂)
              (h₁ : (Face.subst (CubeCat.wk J) φ).holds τ₁) (h₂ : (Face.subst (CubeCat.wk J) φ).holds τ₂),
              HEq (u.val τ₁ h₁).1 (u.val τ₂ h₂).1 := by rintro _ _ rfl _ _; rfl
          exact h2 _ _ hτ hσ_sw _
        have hsec_eq : CubeCat.pair (𝟙 K)
            ((σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) ≫ cubeSwap J ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one) ≫
            cubeLift (σ ≫ CubeCat.wk J) = σ := by
          apply CubeCat.prod_hom_ext
          · simp only [cubeLift, CubeCat.wk, Category.assoc, pair_fst_assoc, CubeCat.pair_fst, Category.id_comp]
          · have hLift : cubeLift (σ ≫ CubeCat.wk J) ≫ CubeCat.snd J CubeCat.one =
                CubeCat.snd K CubeCat.one := CubeCat.pair_snd ..
            rw [Category.assoc, hLift, CubeCat.pair_snd,
              Category.assoc (f := σ), ← Category.assoc (f := CubeCat.face0 _), face0_cubeSwap]
            dsimp only [cubeLift]; rw [CubeCat.pair_snd]
        -- Combine `hu_eq`, `ha`, and `hsec_eq`:
        have hstep : HEq
            (A.restr (CubeCat.pair (𝟙 K)
              ((σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) ≫ cubeSwap J ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
              _ (u.val ((σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) hσ_sw).1)
            (A.restr (CubeCat.pair (𝟙 K)
              ((σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) ≫ cubeSwap J ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
              _ (u.at0.val (σ ≫ CubeCat.wk J) hφ).1) := by
          have h2 : ∀ (τ₁ τ₂ : K ⟶ CubeCat.prod J CubeCat.one) (hτ' : τ₁ = τ₂)
              (q₁ : A.fiber (CubeCat.wk K ≫ τ₁ ≫ g)) (q₂ : A.fiber (CubeCat.wk K ≫ τ₂ ≫ g)),
              HEq q₁ q₂ →
              HEq (A.restr (CubeCat.pair (𝟙 K)
                ((σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) ≫ cubeSwap J ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
                (CubeCat.wk K ≫ τ₁ ≫ g) q₁)
                (A.restr (CubeCat.pair (𝟙 K)
                ((σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) ≫ cubeSwap J ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
                (CubeCat.wk K ≫ τ₂ ≫ g) q₂) := by
            rintro _ _ rfl _ _ hq; cases eq_of_heq hq; rfl
          exact h2 _ _ hτ _ _ hu_eq
        refine hstep.trans ?_
        rw [← ha]
        dsimp only [pshPathFam]
        have hcast2 : ∀ (g'' : CubeCat.prod K CubeCat.one ⟶ I)
            (hg'' : cubeLift (σ ≫ CubeCat.wk J) ≫ CubeCat.wk J ≫ CubeCat.face0 J ≫ g = g''),
            HEq (A.restr (CubeCat.pair (𝟙 K)
                ((σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) ≫ cubeSwap J ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
                g'' (cast (congrArg A.fiber hg'') (A.restr (cubeLift (σ ≫ CubeCat.wk J)) (CubeCat.wk J ≫ CubeCat.face0 J ≫ g) p₀.1)))
              (A.restr σ (CubeCat.wk J ≫ CubeCat.face0 J ≫ g) p₀.1) := by
          rintro _ rfl
          exact (heq_of_eq (A.restr_comp _ (cubeLift (σ ≫ CubeCat.wk J)) _ p₀.1).symm).trans
            (A.restr_heq_of_eq hsec_eq _ p₀.1)
        exact hcast2 _ (by rw [← Category.assoc, cubeLift_wk, Category.assoc])
      · have hb_sub : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) φ_bdry).holds
            (σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) := by
          rw [Face.holds_subst_iff, Category.assoc, CubeCat.face0_wk, Category.comp_id]; exact hb
        have hright := PartialElem.union_right u_φ u_bdry hcompat_tot (σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) hb_sub
        change _ = (PartialElem.union u_φ u_bdry hcompat_tot).val (σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one))
          ((Face.holds_or_iff _ _ _).mpr (Or.inr hb_sub))
        rw [hright]
        rcases (Face.holds_or_iff _ _ σ).mp hb with h0 | h1
        · have h0_sub : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq0 ((CubeCat.snd J CubeCat.one) 0))).holds
              (σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) := by
            rw [Face.holds_subst_iff, Category.assoc, CubeCat.face0_wk, Category.comp_id]; exact h0
          have hleft0 := PartialElem.union_left u_0 u_1 hcompat_bdry (σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) h0_sub
          change _ = (PartialElem.union u_0 u_1 hcompat_bdry).val (σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one))
            ((Face.holds_or_iff _ _ _).mpr (Or.inl h0_sub))
          rw [hleft0]
          dsimp only [u_0, base]
          rw [Face.holds_eq0_iff] at h0
          have hσ0 : σ = (σ ≫ CubeCat.wk J) ≫ CubeCat.face0 J := by
            apply CubeCat.prod_hom_ext
            · dsimp only [CubeCat.face0, CubeCat.wk]; rw [Category.assoc, CubeCat.pair_fst, Category.comp_id]
            · dsimp only [CubeCat.face0, CubeCat.wk]; rw [Category.assoc, CubeCat.pair_snd]
              funext k; rcases k with ⟨k, hk⟩; match k, hk with | 0, _ => exact h0
          refine eq_of_heq ?_
          have h1' : HEq (A.restr σ (CubeCat.face0 (CubeCat.prod J CubeCat.one) ≫ g_path) (cast (congrArg A.fiber hbase_eq) p₀.1))
              (A.restr σ (CubeCat.wk J ≫ CubeCat.face0 J ≫ g) p₀.1) := by
            have haux : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I) (hg' : CubeCat.wk J ≫ CubeCat.face0 J ≫ g = g'),
                HEq (A.restr σ g' (cast (congrArg A.fiber hg') p₀.1)) (A.restr σ (CubeCat.wk J ≫ CubeCat.face0 J ≫ g) p₀.1) := by
              rintro _ rfl; rfl
            exact haux _ hbase_eq
          refine h1'.trans ((A.restr_heq_of_eq hσ0 _ p₀.1).trans ?_)
          refine (heq_of_eq (A.restr_comp (σ ≫ CubeCat.wk J) (CubeCat.face0 J) _ p₀.1)).trans ?_
          have hp0 := p₀.2.1
          have hstep : HEq (A.restr (σ ≫ CubeCat.wk J) (CubeCat.face0 J ≫ CubeCat.wk J ≫ CubeCat.face0 J ≫ g)
              (A.restr (CubeCat.face0 J) (CubeCat.wk J ≫ CubeCat.face0 J ≫ g) p₀.1))
              (A.restr (σ ≫ CubeCat.wk J) ((CubeCat.face0 J ≫ g) ≫ 𝟙 I)
                (A.restr (CubeCat.face0 J ≫ g) (𝟙 I) a₀)) := by
            have haux : ∀ (g₁ g₂ : J ⟶ I) (hg : g₁ = g₂) (x₁ : A.fiber g₁) (x₂ : A.fiber g₂),
                HEq x₁ x₂ → HEq (A.restr (σ ≫ CubeCat.wk J) g₁ x₁) (A.restr (σ ≫ CubeCat.wk J) g₂ x₂) := by
              rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
            exact haux _ _ (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp, Category.comp_id]) _ _ hp0
          refine hstep.trans ((heq_of_eq (A.restr_comp (σ ≫ CubeCat.wk J) (CubeCat.face0 J ≫ g) (𝟙 I) a₀).symm).trans ?_)
          exact A.restr_heq_of_eq (by
            rw [Category.assoc, Category.assoc, hbase_eq]) (𝟙 I) a₀
        · have h1_sub : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq1 ((CubeCat.snd J CubeCat.one) 0))).holds
              (σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) := by
            rw [Face.holds_subst_iff, Category.assoc, CubeCat.face0_wk, Category.comp_id]; exact h1
          have hright1 := PartialElem.union_right u_0 u_1 hcompat_bdry (σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) h1_sub
          change _ = (PartialElem.union u_0 u_1 hcompat_bdry).val (σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one))
            ((Face.holds_or_iff _ _ _).mpr (Or.inr h1_sub))
          rw [hright1]
          dsimp only [u_1, base]
          rw [Face.holds_eq1_iff] at h1
          have hσ1 : σ = (σ ≫ CubeCat.wk J) ≫ CubeCat.face1 J := by
            apply CubeCat.prod_hom_ext
            · dsimp only [CubeCat.face1, CubeCat.wk]; rw [Category.assoc, CubeCat.pair_fst, Category.comp_id]
            · dsimp only [CubeCat.face1, CubeCat.wk]; rw [Category.assoc, CubeCat.pair_snd]
              funext k; rcases k with ⟨k, hk⟩; match k, hk with | 0, _ => exact h1
          refine eq_of_heq ?_
          have h1' : HEq (A.restr σ (CubeCat.face0 (CubeCat.prod J CubeCat.one) ≫ g_path) (cast (congrArg A.fiber hbase_eq) p₀.1))
              (A.restr σ (CubeCat.wk J ≫ CubeCat.face0 J ≫ g) p₀.1) := by
            have haux : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I) (hg' : CubeCat.wk J ≫ CubeCat.face0 J ≫ g = g'),
                HEq (A.restr σ g' (cast (congrArg A.fiber hg') p₀.1)) (A.restr σ (CubeCat.wk J ≫ CubeCat.face0 J ≫ g) p₀.1) := by
              rintro _ rfl; rfl
            exact haux _ hbase_eq
          refine h1'.trans ((A.restr_heq_of_eq hσ1 _ p₀.1).trans ?_)
          refine (heq_of_eq (A.restr_comp (σ ≫ CubeCat.wk J) (CubeCat.face1 J) _ p₀.1)).trans ?_
          have hp1 := p₀.2.2
          have hstep : HEq (A.restr (σ ≫ CubeCat.wk J) (CubeCat.face1 J ≫ CubeCat.wk J ≫ CubeCat.face0 J ≫ g)
              (A.restr (CubeCat.face1 J) (CubeCat.wk J ≫ CubeCat.face0 J ≫ g) p₀.1))
              (A.restr (σ ≫ CubeCat.wk J) ((CubeCat.face0 J ≫ g) ≫ 𝟙 I)
                (A.restr (CubeCat.face0 J ≫ g) (𝟙 I) a₁)) := by
            have haux : ∀ (g₁ g₂ : J ⟶ I) (hg : g₁ = g₂) (x₁ : A.fiber g₁) (x₂ : A.fiber g₂),
                HEq x₁ x₂ → HEq (A.restr (σ ≫ CubeCat.wk J) g₁ x₁) (A.restr (σ ≫ CubeCat.wk J) g₂ x₂) := by
              rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
            exact haux _ _ (by rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp, Category.comp_id]) _ _ hp1
          refine hstep.trans ((heq_of_eq (A.restr_comp (σ ≫ CubeCat.wk J) (CubeCat.face0 J ≫ g) (𝟙 I) a₁).symm).trans ?_)
          exact A.restr_heq_of_eq (by
            rw [Category.assoc, Category.assoc, hbase_eq]) (𝟙 I) a₁
    -- Now compose in `A`!
    have hlid_eq : CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ g_path = CubeCat.wk J ≫ CubeCat.face1 J ≫ g := by
      dsimp only [g_path]
      rw [← Category.assoc (f := CubeCat.face1 _), face1_cubeSwap, ← Category.assoc (f := cubeLift _), cubeLift_wk, Category.assoc]
    let lid := cast (congrArg A.fiber hlid_eq) (c.comp g_path φ_tot u_tot base hbase_agree)
    ⟨lid,
      by
        -- At `j = 0`, `c.comp_face` yields `u_0 = a₀`!
        have hf0_tot : φ_tot.holds (CubeCat.face0 J) := by
          rw [Face.holds_or_iff]; right; rw [Face.holds_or_iff]; left
          rw [Face.holds_eq0_iff]; exact congrFun (CubeCat.pair_snd (𝟙 J) (CubeCat.toZero J ≫ CubeCat.i0)) 0
        have hcast : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I)
            (hg' : CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ g_path = g')
            (x : A.fiber (CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ g_path)),
            HEq (A.restr (CubeCat.face0 J) g' (cast (congrArg A.fiber hg') x))
              (A.restr (CubeCat.face0 J) (CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ g_path) x) := by
          rintro _ rfl _; rfl
        refine (hcast _ hlid_eq _).trans ?_
        rw [c.comp_face g_path φ_tot u_tot base hbase_agree (CubeCat.face0 J) hf0_tot]
        have hb_sub : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) φ_bdry).holds
            (CubeCat.face0 J ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) := by
          rw [Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id, Face.holds_or_iff]
          left; rw [Face.holds_eq0_iff]; exact congrFun (CubeCat.pair_snd (𝟙 J) (CubeCat.toZero J ≫ CubeCat.i0)) 0
        have hright := PartialElem.union_right u_φ u_bdry hcompat_tot
          (CubeCat.face0 J ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) hb_sub
        refine (heq_of_eq hright).trans ?_
        have h0_sub : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq0 ((CubeCat.snd J CubeCat.one) 0))).holds
            (CubeCat.face0 J ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) := by
          rw [Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id, Face.holds_eq0_iff]
          exact congrFun (CubeCat.pair_snd (𝟙 J) (CubeCat.toZero J ≫ CubeCat.i0)) 0
        have hleft0 := PartialElem.union_left u_0 u_1 hcompat_bdry
          (CubeCat.face0 J ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) h0_sub
        change (PartialElem.union u_0 u_1 hcompat_bdry).val
          (CubeCat.face0 J ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) _ ≍ _
        refine (heq_of_eq hleft0).trans ?_
        exact A.restr_heq_of_eq (by
          rw [Category.assoc, hlid_eq, ← Category.assoc, CubeCat.face0_wk, Category.id_comp]) (𝟙 I) a₀,
      by
        -- At `j = 1`, `c.comp_face` yields `u_1 = a₁`!
        have hf1_tot : φ_tot.holds (CubeCat.face1 J) := by
          rw [Face.holds_or_iff]; right; rw [Face.holds_or_iff]; right
          rw [Face.holds_eq1_iff]; exact congrFun (CubeCat.pair_snd (𝟙 J) (CubeCat.toZero J ≫ CubeCat.i1)) 0
        have hcast : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I)
            (hg' : CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ g_path = g')
            (x : A.fiber (CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ g_path)),
            HEq (A.restr (CubeCat.face1 J) g' (cast (congrArg A.fiber hg') x))
              (A.restr (CubeCat.face1 J) (CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ g_path) x) := by
          rintro _ rfl _; rfl
        refine (hcast _ hlid_eq _).trans ?_
        rw [c.comp_face g_path φ_tot u_tot base hbase_agree (CubeCat.face1 J) hf1_tot]
        have hb_sub : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) φ_bdry).holds
            (CubeCat.face1 J ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) := by
          rw [Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id, Face.holds_or_iff]
          right; rw [Face.holds_eq1_iff]; exact congrFun (CubeCat.pair_snd (𝟙 J) (CubeCat.toZero J ≫ CubeCat.i1)) 0
        have hright := PartialElem.union_right u_φ u_bdry hcompat_tot
          (CubeCat.face1 J ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) hb_sub
        refine (heq_of_eq hright).trans ?_
        have h1_sub : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq1 ((CubeCat.snd J CubeCat.one) 0))).holds
            (CubeCat.face1 J ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) := by
          rw [Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id, Face.holds_eq1_iff]
          exact congrFun (CubeCat.pair_snd (𝟙 J) (CubeCat.toZero J ≫ CubeCat.i1)) 0
        have hright1 := PartialElem.union_right u_0 u_1 hcompat_bdry
          (CubeCat.face1 J ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) h1_sub
        change (PartialElem.union u_0 u_1 hcompat_bdry).val
          (CubeCat.face1 J ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) _ ≍ _
        refine (heq_of_eq hright1).trans ?_
        exact A.restr_heq_of_eq (by
          rw [Category.assoc, hlid_eq, ← Category.assoc, CubeCat.face1_wk, Category.id_comp]) (𝟙 I) a₁⟩
  comp_face {J} g φ u p₀ hagree {K} σ hσ := by
    apply Subtype.ext
    -- Apply `c.comp_face` at `cubeLift σ`!
    dsimp only [pshPathFam]
    have hσ_tot : (Face.or (Face.subst (CubeCat.wk J) φ)
        (Face.or (Face.eq0 ((CubeCat.snd J CubeCat.one) 0)) (Face.eq1 ((CubeCat.snd J CubeCat.one) 0)))).holds
        (cubeLift σ) := by
      rw [Face.holds_or_iff]; left; rw [Face.holds_subst_iff, cubeLift_wk]
      exact Face.holds_comp (CubeCat.wk K) hσ
    have hcast : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I)
        (hg' : CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ (cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ g) = g')
        (x : A.fiber (CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ (cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ g))),
        HEq (A.restr (cubeLift σ) g' (cast (congrArg A.fiber hg') x))
          (A.restr (cubeLift σ) (CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ (cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ g)) x) := by
      rintro _ rfl _; rfl
    have hlid_eq : CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ (cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ g) =
        CubeCat.wk J ≫ CubeCat.face1 J ≫ g := by
      rw [← Category.assoc (f := CubeCat.face1 _), face1_cubeSwap, ← Category.assoc (f := cubeLift _), cubeLift_wk, Category.assoc]
    refine eq_of_heq ((cast_heq _ _).trans ((hcast (CubeCat.wk J ≫ CubeCat.face1 J ≫ g) hlid_eq _).trans ?_))
    rw [c.comp_face _ _ _ _ _ (cubeLift σ) hσ_tot]
    have hφ_sub : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.subst (CubeCat.wk J) φ)).holds
        (cubeLift σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) := by
      rw [Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id,
        Face.holds_subst_iff, cubeLift_wk]
      exact Face.holds_comp (CubeCat.wk K) hσ
    dsimp only [Tube.at1]
    refine (heq_of_eq (PartialElem.union_left _ _ _
      (cubeLift σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) hφ_sub)).trans ((cast_heq _ _).trans ?_)
    have hτ : (cubeLift σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) =
        CubeCat.wk K ≫ σ ≫ CubeCat.face1 J := by
      rw [← Category.assoc, Category.assoc (f := cubeLift σ), face1_cubeSwap, Category.assoc,
        cubeLift_wk, ← Category.assoc, cubeLift_wk, Category.assoc]
    have hsec_eq : CubeCat.pair (𝟙 (CubeCat.prod K CubeCat.one))
        ((cubeLift σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ cubeSwap J ≫
          CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one) ≫
        cubeLift (CubeCat.wk K) = 𝟙 (CubeCat.prod K CubeCat.one) := by
      apply CubeCat.prod_hom_ext
      · simp only [cubeLift, CubeCat.wk, Category.assoc, pair_fst_assoc, CubeCat.pair_fst, Category.id_comp]
      · have hLift : cubeLift (CubeCat.wk K) ≫ CubeCat.snd K CubeCat.one =
            CubeCat.snd (CubeCat.prod K CubeCat.one) CubeCat.one := CubeCat.pair_snd ..
        rw [Category.assoc, hLift, CubeCat.pair_snd,
          Category.assoc (f := cubeLift σ), ← Category.assoc (f := CubeCat.face1 _), face1_cubeSwap]
        dsimp only [cubeLift]; rw [CubeCat.pair_snd, CubeCat.pair_snd, Category.id_comp]
    -- Use `u.nat (wk K)` to relate `u.val (wk K ≫ σ ≫ face1 J)` to `u.at1.val σ hσ`:
    have hσ1 : (Face.subst (CubeCat.wk J) φ).holds (σ ≫ CubeCat.face1 J) := by
      rw [Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id]; exact hσ
    have hσ1_wk : (Face.subst (CubeCat.wk J) φ).holds (CubeCat.wk K ≫ σ ≫ CubeCat.face1 J) :=
      Face.holds_comp (CubeCat.wk K) hσ1
    have hσ1_sw : (Face.subst (CubeCat.wk J) φ).holds
        ((cubeLift σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) := by
      rw [hτ]; exact hσ1_wk
    have hun := congrArg Subtype.val (u.nat (CubeCat.wk K) (σ ≫ CubeCat.face1 J) hσ1)
    have hu_eq : HEq
        (u.val ((cubeLift σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) hσ1_sw).1
        (u.val (CubeCat.wk K ≫ σ ≫ CubeCat.face1 J) hσ1_wk).1 := by
      have h2 : ∀ (τ₁ τ₂ : CubeCat.prod K CubeCat.one ⟶ CubeCat.prod J CubeCat.one) (hτ' : τ₁ = τ₂)
          (h₁ : (Face.subst (CubeCat.wk J) φ).holds τ₁) (h₂ : (Face.subst (CubeCat.wk J) φ).holds τ₂),
          HEq (u.val τ₁ h₁).1 (u.val τ₂ h₂).1 := by rintro _ _ rfl _ _; rfl
      exact h2 _ _ hτ hσ1_sw hσ1_wk
    have hstep : HEq
        (A.restr (CubeCat.pair (𝟙 (CubeCat.prod K CubeCat.one))
          ((cubeLift σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ cubeSwap J ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
          _ (u.val ((cubeLift σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) hσ1_sw).1)
        (A.restr (CubeCat.pair (𝟙 (CubeCat.prod K CubeCat.one))
          ((cubeLift σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ cubeSwap J ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
          _ (u.val (CubeCat.wk K ≫ σ ≫ CubeCat.face1 J) hσ1_wk).1) := by
      have h2 : ∀ (τ₁ τ₂ : CubeCat.prod K CubeCat.one ⟶ CubeCat.prod J CubeCat.one) (hτ' : τ₁ = τ₂)
          (q₁ : A.fiber (CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ τ₁ ≫ g))
          (q₂ : A.fiber (CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ τ₂ ≫ g)),
          HEq q₁ q₂ →
          HEq (A.restr (CubeCat.pair (𝟙 (CubeCat.prod K CubeCat.one))
            ((cubeLift σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ cubeSwap J ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
            (CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ τ₁ ≫ g) q₁)
            (A.restr (CubeCat.pair (𝟙 (CubeCat.prod K CubeCat.one))
            ((cubeLift σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ cubeSwap J ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
            (CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ τ₂ ≫ g) q₂) := by
        rintro _ _ rfl _ _ hq; cases eq_of_heq hq; rfl
      exact h2 _ _ hτ _ _ hu_eq
    refine hstep.trans ?_
    rw [← hun]
    dsimp only [pshPathFam, Tube.at1]
    have hcast2 : ∀ (g'' : CubeCat.prod (CubeCat.prod K CubeCat.one) CubeCat.one ⟶ I)
        (hg'' : cubeLift (CubeCat.wk K) ≫ CubeCat.wk K ≫ (σ ≫ CubeCat.face1 J) ≫ g = g''),
        HEq (A.restr (CubeCat.pair (𝟙 (CubeCat.prod K CubeCat.one))
            ((cubeLift σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ cubeSwap J ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
            g'' (cast (congrArg A.fiber hg'') (A.restr (cubeLift (CubeCat.wk K)) _ (u.val (σ ≫ CubeCat.face1 J) hσ1).1)))
          (u.val (σ ≫ CubeCat.face1 J) hσ1).1 := by
      rintro _ rfl
      exact (heq_of_eq (A.restr_comp _ (cubeLift (CubeCat.wk K)) _ _).symm).trans
        ((A.restr_heq_of_eq hsec_eq _ _).trans (heq_of_eq (A.restr_id _ _)))
    exact hcast2 (CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ (CubeCat.wk K ≫ σ ≫ CubeCat.face1 J) ≫ g)
      (by rw [← Category.assoc, cubeLift_wk]; simp only [Category.assoc])
  comp_natural {K J} f g φ u p₀ hagree := by
    -- Follows directly from `c.comp_natural (cubeLift f)` + `cubeSwap_natural f`!
    have hsub : ∀ {α₁ α₂ : Type u} {P₁ : α₁ → Prop} {P₂ : α₂ → Prop}
        (hα : α₁ = α₂) (hP : HEq P₁ P₂) (x₁ : Subtype P₁) (x₂ : Subtype P₂),
        HEq x₁.1 x₂.1 → HEq x₁ x₂ := by
      rintro _ _ _ _ rfl hP ⟨a, _⟩ ⟨b, _⟩ hab
      cases eq_of_heq hP; cases eq_of_heq hab; rfl
    have hfib_eq : A.fiber (CubeCat.wk K ≫ f ≫ CubeCat.face1 J ≫ g) =
        A.fiber (CubeCat.wk K ≫ CubeCat.face1 K ≫ cubeLift f ≫ g) :=
      congrArg A.fiber (by rw [← Category.assoc (f := CubeCat.face1 K), face1_cubeLift, Category.assoc])
    refine hsub hfib_eq ?_ _ _ ?_
    · have h2 : ∀ (g₁ g₂ : K ⟶ I) (hg : g₁ = g₂),
          HEq (fun p : A.fiber (CubeCat.wk K ≫ g₁) =>
                HEq (A.restr (CubeCat.face0 K) (CubeCat.wk K ≫ g₁) p) (A.restr g₁ (𝟙 I) a₀) ∧
                HEq (A.restr (CubeCat.face1 K) (CubeCat.wk K ≫ g₁) p) (A.restr g₁ (𝟙 I) a₁))
              (fun p : A.fiber (CubeCat.wk K ≫ g₂) =>
                HEq (A.restr (CubeCat.face0 K) (CubeCat.wk K ≫ g₂) p) (A.restr g₂ (𝟙 I) a₀) ∧
                HEq (A.restr (CubeCat.face1 K) (CubeCat.wk K ≫ g₂) p) (A.restr g₂ (𝟙 I) a₁)) := by
        rintro _ _ rfl; rfl
      exact h2 _ _ (by rw [← Category.assoc, ← face1_cubeLift, Category.assoc])
    · dsimp only [pshPathFam]
      refine (cast_heq _ _).trans ?_
      have hcast : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I)
          (hg' : CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ (cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ g) = g')
          (x : A.fiber (CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ (cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ g))),
          HEq (A.restr (cubeLift f) g' (cast (congrArg A.fiber hg') x))
            (A.restr (cubeLift f) (CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ (cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ g)) x) := by
        rintro _ rfl _; rfl
      have hlid_eq : CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ (cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ g) =
          CubeCat.wk J ≫ CubeCat.face1 J ≫ g := by
        rw [← Category.assoc (f := CubeCat.face1 _), face1_cubeSwap, ← Category.assoc (f := cubeLift _), cubeLift_wk, Category.assoc]
      refine (hcast (CubeCat.wk J ≫ CubeCat.face1 J ≫ g) hlid_eq _).trans ?_
      refine (c.comp_natural (cubeLift f) _ _ _ _ _).trans ?_
      refine (?_ : HEq _ _).trans (cast_heq _ _).symm
      have hg_eq : cubeLift (cubeLift f) ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ g =
          cubeSwap K ≫ CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ cubeLift f ≫ g := by
        rw [← Category.assoc, cubeSwap_natural f, Category.assoc,
          ← Category.assoc (f := cubeLift (cubeLift f)), cubeLift_wk, Category.assoc]
      have hφ_eq : Face.subst (cubeLift f)
          (Face.or (Face.subst (CubeCat.wk J) φ)
            (Face.or (Face.eq0 ((CubeCat.snd J CubeCat.one) 0)) (Face.eq1 ((CubeCat.snd J CubeCat.one) 0)))) =
          Face.or (Face.subst (CubeCat.wk K) (Face.subst f φ))
            (Face.or (Face.eq0 ((CubeCat.snd K CubeCat.one) 0)) (Face.eq1 ((CubeCat.snd K CubeCat.one) 0))) := by
        ext ρ
        have h1 : Face.subst (cubeLift f) (Face.subst (CubeCat.wk J) φ) =
            Face.subst (CubeCat.wk K) (Face.subst f φ) := by
          rw [Face.subst_comp, Face.subst_comp]
          change Face.subst (cubeLift f ≫ CubeCat.wk J) φ = Face.subst (CubeCat.wk K ≫ f) φ
          rw [cubeLift_wk]
        have h2 : Face.subst (cubeLift f) (Face.eq0 ((CubeCat.snd J CubeCat.one) 0)) =
            Face.eq0 ((CubeCat.snd K CubeCat.one) 0) := by
          ext ρ'
          change decide (K3.eval (CubeCat.snd J CubeCat.one 0) (fun i => K3.eval (cubeLift f i) ρ') = .bot) = _
          rw [← K3.eval_subst]
          have hsnd : FreeDM.subst (cubeLift f) (CubeCat.snd J CubeCat.one 0) = CubeCat.snd K CubeCat.one 0 :=
            congrFun (CubeCat.pair_snd (CubeCat.wk K ≫ f) (CubeCat.snd K CubeCat.one)) 0
          rw [hsnd]; rfl
        have h3 : Face.subst (cubeLift f) (Face.eq1 ((CubeCat.snd J CubeCat.one) 0)) =
            Face.eq1 ((CubeCat.snd K CubeCat.one) 0) := by
          ext ρ'
          change decide (K3.eval (CubeCat.snd J CubeCat.one 0) (fun i => K3.eval (cubeLift f i) ρ') = .top) = _
          rw [← K3.eval_subst]
          have hsnd : FreeDM.subst (cubeLift f) (CubeCat.snd J CubeCat.one 0) = CubeCat.snd K CubeCat.one 0 :=
            congrFun (CubeCat.pair_snd (CubeCat.wk K ≫ f) (CubeCat.snd K CubeCat.one)) 0
          rw [hsnd]; rfl
        change ((Face.subst (cubeLift f) (Face.subst (CubeCat.wk J) φ)).1 ρ ||
          ((Face.subst (cubeLift f) (Face.eq0 ((CubeCat.snd J CubeCat.one) 0))).1 ρ ||
            (Face.subst (cubeLift f) (Face.eq1 ((CubeCat.snd J CubeCat.one) 0))).1 ρ)) = _
        rw [h1, h2, h3]; rfl
      have hcomp_cong : ∀ (g₁ g₂ : CubeCat.prod (CubeCat.prod K CubeCat.one) CubeCat.one ⟶ I) (hg : g₁ = g₂)
          (φ₁ φ₂ : Face (CubeCat.prod K CubeCat.one).dim) (hφ : φ₁ = φ₂)
          (u₁ : Tube A g₁ φ₁) (u₂ : Tube A g₂ φ₂) (hu : HEq u₁ u₂)
          (b₁ : A.fiber (CubeCat.face0 (CubeCat.prod K CubeCat.one) ≫ g₁))
          (b₂ : A.fiber (CubeCat.face0 (CubeCat.prod K CubeCat.one) ≫ g₂)) (hb : HEq b₁ b₂)
          h₁ h₂, HEq (c.comp g₁ φ₁ u₁ b₁ h₁) (c.comp g₂ φ₂ u₂ b₂ h₂) := by
        rintro _ _ rfl _ _ rfl _ _ hu _ _ hb _ _
        cases eq_of_heq hu; cases eq_of_heq hb; rfl
      refine hcomp_cong _ _ hg_eq _ _ hφ_eq _ _ ?_ _ _ ?_ _ _
      · -- Tube equality under `cubeLift f`
        have htube : ∀ (g₁ g₂ : CubeCat.prod (CubeCat.prod K CubeCat.one) CubeCat.one ⟶ I) (hg : g₁ = g₂)
            (φ₁ φ₂ : Face (CubeCat.prod K CubeCat.one).dim) (hφ : φ₁ = φ₂)
            (t₁ : Tube A g₁ φ₁) (t₂ : Tube A g₂ φ₂),
            (∀ {L : CubeCat} (σ : L ⟶ CubeCat.prod (CubeCat.prod K CubeCat.one) CubeCat.one)
              (h₁ : (Face.subst (CubeCat.wk (CubeCat.prod K CubeCat.one)) φ₁).holds σ)
              (h₂ : (Face.subst (CubeCat.wk (CubeCat.prod K CubeCat.one)) φ₂).holds σ),
              HEq (t₁.val σ h₁) (t₂.val σ h₂)) →
            HEq t₁ t₂ := by
          rintro _ _ rfl _ _ rfl t₁ t₂ hv
          exact heq_of_eq (PartialElem.ext fun σ hσ => eq_of_heq (hv σ hσ hσ))
        refine htube _ _ hg_eq _ _ hφ_eq _ _ fun {L} σ h₁ h₂ => ?_
        rw [Face.holds_subst_iff, Face.holds_or_iff] at h₂
        rcases h₂ with hφ₂ | hb₂
        · have hφ₁ : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.subst (CubeCat.wk J) φ)).holds
              (σ ≫ cubeLift (cubeLift f)) := by
            rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc,
              Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc]
            rw [Face.holds_subst_iff, Face.holds_subst_iff] at hφ₂; exact hφ₂
          have hφ₂' : (Face.subst (CubeCat.wk (CubeCat.prod K CubeCat.one)) (Face.subst (CubeCat.wk K) (Face.subst f φ))).holds σ :=
            (Face.holds_subst_iff _ _ _).mpr hφ₂
          dsimp only [Tube.pull]
          refine (heq_of_eq (PartialElem.union_left _ _ _ (σ ≫ cubeLift (cubeLift f)) hφ₁)).trans ((cast_heq _ _).trans ?_)
          refine (?_ : HEq _ _).trans (heq_of_eq (PartialElem.union_left _ _ _ σ hφ₂')).symm
          refine (?_ : HEq _ _).trans (cast_heq _ _).symm
          have hτ : (σ ≫ cubeLift (cubeLift f)) ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) =
              (σ ≫ cubeSwap K ≫ CubeCat.wk (CubeCat.prod K CubeCat.one)) ≫ cubeLift f := by
            rw [← Category.assoc, Category.assoc (f := σ), cubeSwap_natural f, Category.assoc,
              Category.assoc (f := cubeSwap K), cubeLift_wk]; simp only [Category.assoc]
          have hsnd : (σ ≫ cubeLift (cubeLift f)) ≫ cubeSwap J ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one =
              σ ≫ cubeSwap K ≫ CubeCat.snd (CubeCat.prod K CubeCat.one) CubeCat.one := by
            rw [← Category.assoc, Category.assoc (f := σ), cubeSwap_natural f, Category.assoc,
              Category.assoc (f := cubeSwap K)]
            have hL : cubeLift (cubeLift f) ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one =
                CubeCat.snd (CubeCat.prod K CubeCat.one) CubeCat.one := CubeCat.pair_snd ..
            rw [hL]
          have h2 : ∀ (τ₁ τ₂ : L ⟶ CubeCat.prod J CubeCat.one) (hτ' : τ₁ = τ₂)
              (s₁ s₂ : L ⟶ CubeCat.one) (hs : s₁ = s₂)
              (h₁' : (Face.subst (CubeCat.wk J) φ).holds τ₁) (h₂' : (Face.subst (CubeCat.wk J) φ).holds τ₂),
              HEq (A.restr (CubeCat.pair (𝟙 L) s₁) (CubeCat.wk L ≫ τ₁ ≫ g) (u.val τ₁ h₁').1)
                (A.restr (CubeCat.pair (𝟙 L) s₂) (CubeCat.wk L ≫ τ₂ ≫ g) (u.val τ₂ h₂').1) := by
            rintro _ _ rfl _ _ rfl _ _; rfl
          exact h2 _ _ hτ _ _ hsnd _ _
        · have hLift_snd : ((σ ≫ CubeCat.wk (CubeCat.prod K CubeCat.one)) ≫ cubeLift f) ≫ CubeCat.snd J CubeCat.one =
              (σ ≫ CubeCat.wk (CubeCat.prod K CubeCat.one)) ≫ CubeCat.snd K CubeCat.one := by
            rw [Category.assoc]; exact congrArg _ (CubeCat.pair_snd ..)
          have hb₁ : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one))
              (Face.or (Face.eq0 ((CubeCat.snd J CubeCat.one) 0)) (Face.eq1 ((CubeCat.snd J CubeCat.one) 0)))).holds
              (σ ≫ cubeLift (cubeLift f)) := by
            rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc, Face.holds_or_iff]
            rcases (Face.holds_or_iff _ _ _).mp hb₂ with h0 | h1
            · left; rw [Face.holds_eq0_iff] at h0 ⊢; exact (congrFun hLift_snd 0).trans h0
            · right; rw [Face.holds_eq1_iff] at h1 ⊢; exact (congrFun hLift_snd 0).trans h1
          have hb₂' : (Face.subst (CubeCat.wk (CubeCat.prod K CubeCat.one))
              (Face.or (Face.eq0 ((CubeCat.snd K CubeCat.one) 0)) (Face.eq1 ((CubeCat.snd K CubeCat.one) 0)))).holds σ :=
            (Face.holds_subst_iff _ _ _).mpr hb₂
          dsimp only [Tube.pull]
          refine (heq_of_eq (PartialElem.union_right _ _ _ (σ ≫ cubeLift (cubeLift f)) hb₁)).trans
            ((?_ : HEq _ _).trans (heq_of_eq (PartialElem.union_right _ _ _ σ hb₂')).symm)
          rcases (Face.holds_or_iff _ _ _).mp hb₂ with h0 | h1
          · have h0_1 : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq0 ((CubeCat.snd J CubeCat.one) 0))).holds
                (σ ≫ cubeLift (cubeLift f)) := by
              rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc, Face.holds_eq0_iff]
              rw [Face.holds_eq0_iff] at h0; exact (congrFun hLift_snd 0).trans h0
            have h0_2 : (Face.subst (CubeCat.wk (CubeCat.prod K CubeCat.one)) (Face.eq0 ((CubeCat.snd K CubeCat.one) 0))).holds σ :=
              (Face.holds_subst_iff _ _ _).mpr h0
            refine (heq_of_eq (PartialElem.union_left _ _
              (fun {_} τ ha hb => by
                rw [Face.holds_subst_iff, Face.holds_eq0_iff] at ha
                rw [Face.holds_subst_iff, Face.holds_eq1_iff] at hb
                exact False.elim (FreeDM.bot_ne_top (ha.symm.trans hb))) _ h0_1)).trans ?_
            refine (?_ : HEq _ _).trans (heq_of_eq (PartialElem.union_left _ _
              (fun {_} τ ha hb => by
                rw [Face.holds_subst_iff, Face.holds_eq0_iff] at ha
                rw [Face.holds_subst_iff, Face.holds_eq1_iff] at hb
                exact False.elim (FreeDM.bot_ne_top (ha.symm.trans hb))) _ h0_2)).symm
            exact A.restr_heq_of_eq (by rw [Category.assoc, hg_eq]) (𝟙 I) a₀
          · have h1_1 : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq1 ((CubeCat.snd J CubeCat.one) 0))).holds
                (σ ≫ cubeLift (cubeLift f)) := by
              rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc, Face.holds_eq1_iff]
              rw [Face.holds_eq1_iff] at h1; exact (congrFun hLift_snd 0).trans h1
            have h1_2 : (Face.subst (CubeCat.wk (CubeCat.prod K CubeCat.one)) (Face.eq1 ((CubeCat.snd K CubeCat.one) 0))).holds σ :=
              (Face.holds_subst_iff _ _ _).mpr h1
            refine (heq_of_eq (PartialElem.union_right _ _
              (fun {_} τ ha hb => by
                rw [Face.holds_subst_iff, Face.holds_eq0_iff] at ha
                rw [Face.holds_subst_iff, Face.holds_eq1_iff] at hb
                exact False.elim (FreeDM.bot_ne_top (ha.symm.trans hb))) _ h1_1)).trans ?_
            refine (?_ : HEq _ _).trans (heq_of_eq (PartialElem.union_right _ _
              (fun {_} τ ha hb => by
                rw [Face.holds_subst_iff, Face.holds_eq0_iff] at ha
                rw [Face.holds_subst_iff, Face.holds_eq1_iff] at hb
                exact False.elim (FreeDM.bot_ne_top (ha.symm.trans hb))) _ h1_2)).symm
            exact A.restr_heq_of_eq (by rw [Category.assoc, hg_eq]) (𝟙 I) a₁
      · -- Base equality under `cubeLift f`
        refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
        have hbase_eq : CubeCat.wk J ≫ CubeCat.face0 J ≫ g =
            CubeCat.face0 (CubeCat.prod J CubeCat.one) ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ g := by
          rw [← Category.assoc (f := CubeCat.face0 _), face0_cubeSwap, ← Category.assoc (f := cubeLift _), cubeLift_wk, Category.assoc]
        have h1 : HEq (A.restr (cubeLift f) _ (cast (congrArg A.fiber hbase_eq) p₀.1))
            (A.restr (cubeLift f) (CubeCat.wk J ≫ CubeCat.face0 J ≫ g) p₀.1) := by
          have haux : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I) (hg' : CubeCat.wk J ≫ CubeCat.face0 J ≫ g = g'),
              HEq (A.restr (cubeLift f) g' (cast (congrArg A.fiber hg') p₀.1))
                (A.restr (cubeLift f) (CubeCat.wk J ≫ CubeCat.face0 J ≫ g) p₀.1) := by
            rintro _ rfl; rfl
          exact haux _ hbase_eq
        refine h1.trans ?_
        have hsub_val : ∀ {α₁ α₂ : Type u} {P₁ : α₁ → Prop} {P₂ : α₂ → Prop}
            (hα : α₁ = α₂) (hP : HEq P₁ P₂) (x : Subtype P₁),
            HEq x.1 (cast (by subst hα; cases eq_of_heq hP; rfl : Subtype P₁ = Subtype P₂) x).1 := by
          rintro _ _ _ _ rfl hP ⟨a, _⟩; cases eq_of_heq hP; rfl
        refine (cast_heq (congrArg A.fiber (by rw [← Category.assoc, cubeLift_wk, Category.assoc])) _).symm.trans ?_
        have hfib0 : A.fiber (CubeCat.wk K ≫ f ≫ CubeCat.face0 J ≫ g) =
            A.fiber (CubeCat.wk K ≫ CubeCat.face0 K ≫ cubeLift f ≫ g) :=
          congrArg A.fiber (by rw [← Category.assoc (f := CubeCat.face0 K), face0_cubeLift, Category.assoc])
        have hP0 : HEq
            (fun p : A.fiber (CubeCat.wk K ≫ f ≫ CubeCat.face0 J ≫ g) =>
              HEq (A.restr (CubeCat.face0 K) (CubeCat.wk K ≫ f ≫ CubeCat.face0 J ≫ g) p) (A.restr (f ≫ CubeCat.face0 J ≫ g) (𝟙 I) a₀) ∧
              HEq (A.restr (CubeCat.face1 K) (CubeCat.wk K ≫ f ≫ CubeCat.face0 J ≫ g) p) (A.restr (f ≫ CubeCat.face0 J ≫ g) (𝟙 I) a₁))
            (fun p : A.fiber (CubeCat.wk K ≫ CubeCat.face0 K ≫ cubeLift f ≫ g) =>
              HEq (A.restr (CubeCat.face0 K) (CubeCat.wk K ≫ CubeCat.face0 K ≫ cubeLift f ≫ g) p) (A.restr (CubeCat.face0 K ≫ cubeLift f ≫ g) (𝟙 I) a₀) ∧
              HEq (A.restr (CubeCat.face1 K) (CubeCat.wk K ≫ CubeCat.face0 K ≫ cubeLift f ≫ g) p) (A.restr (CubeCat.face0 K ≫ cubeLift f ≫ g) (𝟙 I) a₁)) := by
          have h2 : ∀ (g₁ g₂ : K ⟶ I) (hg : g₁ = g₂),
              HEq (fun p : A.fiber (CubeCat.wk K ≫ g₁) =>
                    HEq (A.restr (CubeCat.face0 K) (CubeCat.wk K ≫ g₁) p) (A.restr g₁ (𝟙 I) a₀) ∧
                    HEq (A.restr (CubeCat.face1 K) (CubeCat.wk K ≫ g₁) p) (A.restr g₁ (𝟙 I) a₁))
                  (fun p : A.fiber (CubeCat.wk K ≫ g₂) =>
                    HEq (A.restr (CubeCat.face0 K) (CubeCat.wk K ≫ g₂) p) (A.restr g₂ (𝟙 I) a₀) ∧
                    HEq (A.restr (CubeCat.face1 K) (CubeCat.wk K ≫ g₂) p) (A.restr g₂ (𝟙 I) a₁)) := by
            rintro _ _ rfl; rfl
          exact h2 _ _ (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc])
        exact hsub_val hfib0 hP0 ((pshPathFam A a₀ a₁).restr f (CubeCat.face0 J ≫ g) p₀)

/-- Fibrant cubical path family `fibPathFam A a₀ a₁ : FibFam I`. -/
def fibPathFam {I : CubeCat} (A : FibFam.{u} I) (a₀ a₁ : A.fam.fiber (𝟙 I)) : FibFam.{u} I where
  fam := pshPathFam A.fam a₀ a₁
  comp := pshPathFam_comp A.comp a₀ a₁

end

end Cubical

end
