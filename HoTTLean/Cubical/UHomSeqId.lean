module

public import HoTTLean.Cubical.SwanId
public import HoTTLean.Cubical.UHomSeqModel

/-!
# Strict Cubical Identity Types (`IdSeq`) on `cubicalUHomSeq` via Swan's Construction

Wires Andrew Swan's (2016) / CCHM §9.1 strict cubical identity types (`fibSwanIdFam`)
into `Model.UnstructuredUniverse` on `fibUAt.{v, w}` and registers the full
`cubicalIdSeq : cubicalUHomSeq.IdSeq` instance:
1. **`fibUAt_polyIdIntro.{v, w}`**: `PolymorphicIdIntro fibUAt.{v, w} fibUAt.{v, w}`
   using `fibSwanIdFam` and `swanReflElem` (whose cofibration is `Face.top`).
2. **Swan Contraction Line (`swanJLine`)**:
   for `x = ⟨⟨γ, y⟩, sw⟩ : (motiveCtx a a_tp).obj (op I)` with path `p` and cofibration `φ`,
   builds the line over `I × 1` via `CompStruct.connMeet` with cofibration `φ|_{wk I} ∨ (r = 0)`:
   - strictly equals `(reflInst a a_tp).app (op I) γ` at `r = 0`,
   - strictly equals `x` at `r = 1`,
   - strictly constant at `reflInst a a_tp` on `φ|_{wk I}`.
3. **`fibUAt_polyIdElim.{v₁, v₂, w}`**: `PolymorphicIdElim` into ANY fibrant universe
   `fibUAt.{v₂, max (v₁ + 1) w}` via `CompStruct.comp` along `C ∘ swanJLine` with cofibration `φ`:
   - **strict** `reflSubst_jElim` for ALL fibrant motives `C` (at every universe level `v₂`)
     by `CompStruct.comp_face` on `Face.top`,
   - strict `jElim_tp` and `jElim_comp`.
4. **`instance cubicalIdSeq : cubicalUHomSeq.IdSeq`** for all levels `i, j ∈ {0, 1, 2, 3}`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Model Model.UnstructuredUniverse

namespace Cubical

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! ## 1. `PolymorphicIdIntro` & Swan Contraction Line on `fibUAt.{v, w}` -/

section SwanIdIntro

universe v w

/-- Semantic Swan identity type `fibUAtId a₀ a₁ h₀ h₁ : Γ ⟶ fibUAt.{v, w}.Ty`. -/
def fibUAtId {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (a₀ a₁ : Γ ⟶ fibUAt.{v, w}.Tm)
    (h₀ : a₀ ≫ fibUAt.{v, w}.tp = A) (h₁ : a₁ ≫ fibUAt.{v, w}.tp = A) :
    Γ ⟶ fibUAt.{v, w}.Ty where
  app I := TypeCat.ofHom fun γ =>
    ULift.up (fibSwanIdFam (A.app I γ).down
      (cast (congrArg (fun X : FibFam.{v} I.unop => X.fam.fiber (𝟙 I.unop))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ I) γ)))
        (a₀.app I γ).down.2)
      (cast (congrArg (fun X : FibFam.{v} I.unop => X.fam.fiber (𝟙 I.unop))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ I) γ)))
        (a₁.app I γ).down.2))
  naturality I J f := by
    apply ConcreteCategory.hom_ext; intro γ
    apply congrArg ULift.up
    change fibSwanIdFam (A.app J (Γ.map f γ)).down _ _ = (fibSwanIdFam (A.app I γ).down _ _).pull f.unop
    rw [fibSwanIdFam_pull]
    have hsnd : ∀ {p q : Σ X : FibFam.{v} J.unop, X.fam.fiber (𝟙 J.unop)}, p = q → HEq p.2 q.2 := by
      rintro _ _ rfl; rfl
    have hnat0 := congrArg ULift.down (ConcreteCategory.congr_hom (a₀.naturality f) γ)
    have hnat1 := congrArg ULift.down (ConcreteCategory.congr_hom (a₁.naturality f) γ)
    have htp0 : (a₀.app I γ).down.1 = (A.app I γ).down :=
      show ((a₀ ≫ fibUAt.{v, w}.tp).app I γ).down = _ from
        congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ I) γ)
    have htp1 : (a₁.app I γ).down.1 = (A.app I γ).down :=
      show ((a₁ ≫ fibUAt.{v, w}.tp).app I γ).down = _ from
        congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ I) γ)
    have haux : ∀ (X₁ X₂ : FibFam.{v} I.unop) (_ : X₁ = X₂) (x : X₁.fam.fiber (𝟙 I.unop)),
        HEq (X₁.fam.restr f.unop (𝟙 I.unop) x)
          (X₂.fam.restr f.unop (𝟙 I.unop)
            (cast (congrArg (fun Y : FibFam.{v} I.unop => Y.fam.fiber (𝟙 I.unop)) ‹X₁ = X₂›) x)) := by
      rintro _ _ rfl _; rfl
    have hA : (A.app J (Γ.map f γ)).down = (A.app I γ).down.pull f.unop :=
      congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality f) γ)
    refine fibSwanIdFam_congr hA ?_ ?_
    · exact (cast_heq _ _).trans ((hsnd hnat0).trans (haux _ _ htp0 (a₀.app I γ).down.2))
    · exact (cast_heq _ _).trans ((hsnd hnat1).trans (haux _ _ htp1 (a₁.app I γ).down.2))

/-- Constant Swan reflexivity witness `fibUAtRefl a ha : Γ ⟶ fibUAt.{v, w}.Tm` (cofibration `Face.top`). -/
def fibUAtRefl {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (a : Γ ⟶ fibUAt.{v, w}.Tm) (ha : a ≫ fibUAt.{v, w}.tp = A) :
    Γ ⟶ fibUAt.{v, w}.Tm where
  app I := TypeCat.ofHom fun γ =>
    let aγ : (A.app I γ).down.fam.fiber (𝟙 I.unop) :=
      cast (congrArg (fun X : FibFam.{v} I.unop => X.fam.fiber (𝟙 I.unop))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app ha I) γ)))
        (a.app I γ).down.2
    ULift.up ⟨fibSwanIdFam (A.app I γ).down aγ aγ, swanReflElem (A.app I γ).down.fam aγ⟩
  naturality I J f := by
    apply ConcreteCategory.hom_ext; intro γ
    apply congrArg ULift.up
    have hty : ((fibUAtId a a ha ha).app J (Γ.map f γ)).down =
        ((fibUAtId a a ha ha).app I γ).down.pull f.unop :=
      congrArg ULift.down (ConcreteCategory.congr_hom ((fibUAtId a a ha ha).naturality f) γ)
    refine Sigma.ext hty ?_
    have hsnd : ∀ {p q : Σ X : FibFam.{v} J.unop, X.fam.fiber (𝟙 J.unop)}, p = q → HEq p.2 q.2 := by
      rintro _ _ rfl; rfl
    have hnat := congrArg ULift.down (ConcreteCategory.congr_hom (a.naturality f) γ)
    have htpI : (a.app I γ).down.1 = (A.app I γ).down :=
      show ((a ≫ fibUAt.{v, w}.tp).app I γ).down = _ from
        congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app ha I) γ)
    have haux : ∀ (X₁ X₂ : FibFam.{v} I.unop) (_ : X₁ = X₂) (x : X₁.fam.fiber (𝟙 I.unop)),
        HEq (X₁.fam.restr f.unop (𝟙 I.unop) x)
          (X₂.fam.restr f.unop (𝟙 I.unop)
            (cast (congrArg (fun Y : FibFam.{v} I.unop => Y.fam.fiber (𝟙 I.unop)) ‹X₁ = X₂›) x)) := by
      rintro _ _ rfl _; rfl
    have hA : (A.app J (Γ.map f γ)).down = (A.app I γ).down.pull f.unop :=
      congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality f) γ)
    have ha_eq : HEq
        (cast (congrArg (fun X : FibFam.{v} J.unop => X.fam.fiber (𝟙 J.unop))
          (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app ha J) (Γ.map f γ))))
          (a.app J (Γ.map f γ)).down.2)
        ((A.app I γ).down.fam.restr f.unop (𝟙 I.unop)
          (cast (congrArg (fun X : FibFam.{v} I.unop => X.fam.fiber (𝟙 I.unop))
            (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app ha I) γ)))
            (a.app I γ).down.2)) :=
      (cast_heq _ _).trans ((hsnd hnat).trans (haux _ _ htpI (a.app I γ).down.2))
    let aI := cast (congrArg (fun X : FibFam.{v} I.unop => X.fam.fiber (𝟙 I.unop))
      (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app ha I) γ))) (a.app I γ).down.2
    have hstep1 : ∀ (X₁ X₂ : FibFam.{v} J.unop) (_ : X₁ = X₂)
        (x₁ : X₁.fam.fiber (𝟙 J.unop)) (x₂ : X₂.fam.fiber (𝟙 J.unop)) (_ : HEq x₁ x₂),
        HEq (swanReflElem X₁.fam x₁) (swanReflElem X₂.fam x₂) := by
      rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
    refine (hstep1 _ _ hA _ _ ha_eq).trans ?_
    refine ((swanIdElem_pull_heq_iff f.unop (A.app I γ).down.fam aI aI (𝟙 J.unop) _ _).mpr ⟨?_, ?_⟩).symm
    · have hsub_heq : ∀ {α : Type v} {P₁ P₂ : α → Prop} (_ : P₁ = P₂)
          (u₁ : Subtype P₁) (u₂ : Subtype P₂), u₁.1 = u₂.1 → HEq u₁ u₂ := by
        rintro _ _ _ rfl ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl
      have hP : (fun p : (A.app I γ).down.fam.fiber (CubeCat.wk J.unop ≫ f.unop) =>
          HEq ((A.app I γ).down.fam.restr (CubeCat.face0 J.unop) (CubeCat.wk J.unop ≫ f.unop) p)
            ((A.app I γ).down.fam.restr f.unop (𝟙 I.unop) aI) ∧
          HEq ((A.app I γ).down.fam.restr (CubeCat.face1 J.unop) (CubeCat.wk J.unop ≫ f.unop) p)
            ((A.app I γ).down.fam.restr f.unop (𝟙 I.unop) aI)) =
          (fun p : (A.app I γ).down.fam.fiber (CubeCat.wk J.unop ≫ f.unop) =>
          HEq ((A.app I γ).down.fam.restr (CubeCat.face0 J.unop) (CubeCat.wk J.unop ≫ f.unop) p)
            ((A.app I γ).down.fam.restr (𝟙 J.unop) f.unop ((A.app I γ).down.fam.restr f.unop (𝟙 I.unop) aI)) ∧
          HEq ((A.app I γ).down.fam.restr (CubeCat.face1 J.unop) (CubeCat.wk J.unop ≫ f.unop) p)
            ((A.app I γ).down.fam.restr (𝟙 J.unop) f.unop ((A.app I γ).down.fam.restr f.unop (𝟙 I.unop) aI))) := by
        funext p; rw [(A.app I γ).down.fam.restr_id]
      refine hsub_heq hP _ _ (eq_of_heq ?_)
      dsimp only [swanReflElem, fibSwanIdFam, pshSwanIdFam, pshPathFam, HSFam.pull]
      refine (cast_heq _ _).trans ?_
      refine (heq_of_eq ((A.app I γ).down.fam.restr_comp (cubeLift f.unop) (CubeCat.wk I.unop) (𝟙 I.unop) aI).symm).trans ?_
      refine ((A.app I γ).down.fam.restr_heq_of_eq (cubeLift_wk f.unop) (𝟙 I.unop) aI).trans ?_
      exact heq_of_eq ((A.app I γ).down.fam.restr_comp (CubeCat.wk J.unop) f.unop (𝟙 I.unop) aI)
    · rfl

/-- `PolymorphicIdIntro` structure on `fibUAt.{v, w}` via Swan's strict identity type! -/
def fibUAt_polyIdIntro : PolymorphicIdIntro fibUAt.{v, w} fibUAt.{v, w} where
  Id a₀ a₁ h₀ h₁ := fibUAtId a₀ a₁ h₀ h₁
  Id_comp {Γ Δ} σ {A} a₀ a₁ h₀ h₁ := by
    apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro δ; rfl
  refl a ha := fibUAtRefl a ha
  refl_comp {Γ Δ} σ {A} a ha := by
    apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro δ; rfl
  refl_tp a ha := by
    apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro γ; rfl

theorem face_subst_or {J I : CubeCat} (f : J ⟶ I) (φ ψ : Face I.dim) :
    Face.subst f (Face.or φ ψ) = Face.or (Face.subst f φ) (Face.subst f ψ) := rfl

theorem face_subst_id {I : CubeCat} (φ : Face I.dim) :
    Face.subst (𝟙 I) φ = φ := Face.subst_id φ

theorem face_subst_comp {K J I : CubeCat} (f : K ⟶ J) (g : J ⟶ I) (φ : Face I.dim) :
    Face.subst f (Face.subst g φ) = Face.subst (f ≫ g) φ := Face.subst_comp f g φ

theorem face_subst_eq0 {J I : CubeCat} (f : J ⟶ I) (e : FreeDM I.dim) :
    Face.subst f (Face.eq0 e) = Face.eq0 (FreeDM.subst f e) := by
  ext ρ; simp [Face.subst, Face.eq0, K3.eval_subst]

/-- Cube morphism identity: `cubeLift σ ≫ connMeet I` factors through `cubeLift (σ ≫ wk I)`. -/
theorem cubeLift_comp_connMeet_factor {K I : CubeCat} (σ : K ⟶ CubeCat.prod I CubeCat.one) :
    cubeLift σ ≫ CompStruct.connMeet I =
      CubeCat.pair (CubeCat.wk K)
        (fun _ => FreeDM.inf ((CubeCat.wk K ≫ σ ≫ CubeCat.snd I CubeCat.one) 0)
          ((CubeCat.snd K CubeCat.one) 0)) ≫
        cubeLift (σ ≫ CubeCat.wk I) := by
  apply CubeCat.prod_hom_ext
  · change (cubeLift σ ≫ CompStruct.connMeet I) ≫ CubeCat.wk I =
      (CubeCat.pair (CubeCat.wk K) _ ≫ cubeLift (σ ≫ CubeCat.wk I)) ≫ CubeCat.wk I
    have hwk : CompStruct.connMeet I ≫ CubeCat.wk I = CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I :=
      CubeCat.pair_fst ..
    have hpf : CubeCat.pair (CubeCat.wk K)
        (fun _ => FreeDM.inf ((CubeCat.wk K ≫ σ ≫ CubeCat.snd I CubeCat.one) 0)
          ((CubeCat.snd K CubeCat.one) 0)) ≫ CubeCat.wk K = CubeCat.wk K :=
      CubeCat.pair_fst ..
    rw [Category.assoc, hwk, ← Category.assoc, cubeLift_wk, Category.assoc, Category.assoc,
      cubeLift_wk, ← Category.assoc (CubeCat.pair (CubeCat.wk K) _), hpf]
  · rw [Category.assoc, Category.assoc]
    have hsndL : cubeLift (σ ≫ CubeCat.wk I) ≫ CubeCat.snd I CubeCat.one = CubeCat.snd K CubeCat.one :=
      CubeCat.pair_snd ..
    rw [hsndL, CubeCat.pair_snd]
    dsimp only [CompStruct.connMeet]
    rw [CubeCat.pair_snd]
    funext k; rcases k with ⟨k, hk⟩
    match k, hk with
    | 0, _ =>
      show FreeDM.subst (cubeLift σ) (FreeDM.inf _ _) = FreeDM.inf _ _
      rw [FreeDM.subst_inf]
      congr 1
      · have h1 : cubeLift σ ≫ CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.snd I CubeCat.one =
            CubeCat.wk K ≫ σ ≫ CubeCat.snd I CubeCat.one := by
          rw [← Category.assoc, cubeLift_wk, Category.assoc]
        exact congrFun h1 0
      · exact congrFun (CubeCat.pair_snd (CubeCat.wk K ≫ σ) (CubeCat.snd K CubeCat.one)) 0

/-- Cube morphism identity: when `(σ ≫ snd I 1) 0 = 0`, `cubeLift σ ≫ connMeet I` factors through `face0 I`. -/
theorem cubeLift_comp_connMeet_of_eq0 {K I : CubeCat} (σ : K ⟶ CubeCat.prod I CubeCat.one)
    (h0 : (Face.eq0 ((CubeCat.snd I CubeCat.one) 0)).holds σ) :
    cubeLift σ ≫ CompStruct.connMeet I = (CubeCat.wk K ≫ σ ≫ CubeCat.wk I) ≫ CubeCat.face0 I := by
  have hσ0 : (σ ≫ CubeCat.snd I CubeCat.one) 0 = FreeDM.bot := (Face.holds_eq0_iff _ _).mp h0
  apply CubeCat.prod_hom_ext
  · change (cubeLift σ ≫ CompStruct.connMeet I) ≫ CubeCat.wk I =
      ((CubeCat.wk K ≫ σ ≫ CubeCat.wk I) ≫ CubeCat.face0 I) ≫ CubeCat.wk I
    have hwk : CompStruct.connMeet I ≫ CubeCat.wk I = CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I :=
      CubeCat.pair_fst ..
    rw [Category.assoc, hwk, ← Category.assoc, cubeLift_wk, Category.assoc, Category.assoc,
      CubeCat.face0_wk, Category.comp_id]
  · rw [Category.assoc, Category.assoc]
    have hf0 : CubeCat.face0 I ≫ CubeCat.snd I CubeCat.one = CubeCat.toZero I ≫ CubeCat.i0 :=
      CubeCat.pair_snd ..
    rw [hf0]
    dsimp only [CompStruct.connMeet]
    rw [CubeCat.pair_snd]
    funext k; rcases k with ⟨k, hk⟩
    match k, hk with
    | 0, _ =>
      show FreeDM.subst (cubeLift σ) (FreeDM.inf _ _) = FreeDM.bot
      rw [FreeDM.subst_inf]
      have h1 : FreeDM.subst (cubeLift σ) ((CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.snd I CubeCat.one) 0) =
          FreeDM.bot := by
        have hp : cubeLift σ ≫ CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.snd I CubeCat.one =
            CubeCat.wk K ≫ σ ≫ CubeCat.snd I CubeCat.one := by
          rw [← Category.assoc, cubeLift_wk, Category.assoc]
        calc FreeDM.subst (cubeLift σ) ((CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.snd I CubeCat.one) 0)
            = (CubeCat.wk K ≫ σ ≫ CubeCat.snd I CubeCat.one) 0 := congrFun hp 0
          _ = FreeDM.subst (CubeCat.wk K) ((σ ≫ CubeCat.snd I CubeCat.one) 0) := rfl
          _ = FreeDM.subst (CubeCat.wk K) FreeDM.bot := by rw [hσ0]
          _ = FreeDM.bot := FreeDM.subst_bot _
      rw [h1, FreeDM.bot_inf]

/-- Swan's meet-connection element over `I × 1` from `a₀|_{wk I}` to `sw.1.1.1`,
    with cofibration `φ|_{wk I} ∨ (r = 0)`. -/
def swanConnElem {I : CubeCat} (A : HSFam.{v} I) (a₀ a₁ : A.fiber (𝟙 I))
    (sw : SwanIdElem A a₀ a₁ (𝟙 I)) :
    SwanIdElem (A.pull (CubeCat.wk I)) (A.restr (CubeCat.wk I) (𝟙 I) a₀) sw.1.1.1 (𝟙 (CubeCat.prod I CubeCat.one)) :=
  have hconn_wk : CompStruct.connMeet I ≫ CubeCat.wk I =
      CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I := by
    dsimp only [CompStruct.connMeet, CubeCat.wk]; exact CubeCat.pair_fst ..
  let sq : A.fiber (CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I) :=
    cast (congrArg A.fiber hconn_wk) (A.restr (CompStruct.connMeet I) (CubeCat.wk I) sw.1.1.1)
  have hsq0 : HEq (A.restr (CubeCat.face0 (CubeCat.prod I CubeCat.one))
        (CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I) sq)
      (A.restr (𝟙 (CubeCat.prod I CubeCat.one)) (CubeCat.wk I) (A.restr (CubeCat.wk I) (𝟙 I) a₀)) := by
    have hc : ∀ (g' : CubeCat.prod (CubeCat.prod I CubeCat.one) CubeCat.one ⟶ I)
        (hg' : CompStruct.connMeet I ≫ CubeCat.wk I = g'),
        HEq (A.restr (CubeCat.face0 (CubeCat.prod I CubeCat.one)) g'
          (cast (congrArg A.fiber hg') (A.restr (CompStruct.connMeet I) (CubeCat.wk I) sw.1.1.1)))
          (A.restr (CubeCat.face0 (CubeCat.prod I CubeCat.one)) (CompStruct.connMeet I ≫ CubeCat.wk I)
            (A.restr (CompStruct.connMeet I) (CubeCat.wk I) sw.1.1.1)) := by rintro _ rfl; rfl
    refine (hc _ hconn_wk).trans ?_
    refine (heq_of_eq (A.restr_comp (CubeCat.face0 (CubeCat.prod I CubeCat.one))
      (CompStruct.connMeet I) (CubeCat.wk I) sw.1.1.1).symm).trans ?_
    refine (A.restr_heq_of_eq (CompStruct.face0_connMeet I) (CubeCat.wk I) sw.1.1.1).trans ?_
    refine (heq_of_eq (A.restr_comp (CubeCat.wk I) (CubeCat.face0 I) (CubeCat.wk I) sw.1.1.1)).trans ?_
    have hp0 := sw.1.1.2.1
    have haux : ∀ (g₁ g₂ : I ⟶ I) (_ : g₁ = g₂) (z₁ : A.fiber g₁) (z₂ : A.fiber g₂),
        HEq z₁ z₂ → HEq (A.restr (CubeCat.wk I) g₁ z₁) (A.restr (CubeCat.wk I) g₂ z₂) := by
      rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
    refine (haux _ _ (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp]) _ _ hp0).trans ?_
    refine (heq_of_eq (A.restr_comp (CubeCat.wk I) (𝟙 I) (𝟙 I) a₀).symm).trans ?_
    refine (A.restr_heq_of_eq (Category.comp_id _) (𝟙 I) a₀).trans ?_
    exact (heq_of_eq (A.restr_id (CubeCat.wk I) (A.restr (CubeCat.wk I) (𝟙 I) a₀))).symm
  have hsq1 : HEq (A.restr (CubeCat.face1 (CubeCat.prod I CubeCat.one))
        (CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I) sq)
      (A.restr (𝟙 (CubeCat.prod I CubeCat.one)) (CubeCat.wk I) sw.1.1.1) := by
    have hc : ∀ (g' : CubeCat.prod (CubeCat.prod I CubeCat.one) CubeCat.one ⟶ I)
        (hg' : CompStruct.connMeet I ≫ CubeCat.wk I = g'),
        HEq (A.restr (CubeCat.face1 (CubeCat.prod I CubeCat.one)) g'
          (cast (congrArg A.fiber hg') (A.restr (CompStruct.connMeet I) (CubeCat.wk I) sw.1.1.1)))
          (A.restr (CubeCat.face1 (CubeCat.prod I CubeCat.one)) (CompStruct.connMeet I ≫ CubeCat.wk I)
            (A.restr (CompStruct.connMeet I) (CubeCat.wk I) sw.1.1.1)) := by rintro _ rfl; rfl
    refine (hc _ hconn_wk).trans ?_
    refine (heq_of_eq (A.restr_comp (CubeCat.face1 (CubeCat.prod I CubeCat.one))
      (CompStruct.connMeet I) (CubeCat.wk I) sw.1.1.1).symm).trans ?_
    refine (A.restr_heq_of_eq (CompStruct.face1_connMeet I) (CubeCat.wk I) sw.1.1.1).trans ?_
    exact heq_of_eq ((A.restr_id (CubeCat.wk I) sw.1.1.1).trans (A.restr_id (CubeCat.wk I) sw.1.1.1).symm)
  ⟨⟨⟨sq, ⟨hsq0, hsq1⟩⟩, Face.or (Face.subst (CubeCat.wk I) sw.1.2) (Face.eq0 ((CubeCat.snd I CubeCat.one) 0))⟩,
   fun {K} σ hσ => by
    have hc : ∀ (g' : CubeCat.prod (CubeCat.prod I CubeCat.one) CubeCat.one ⟶ I)
        (hg' : CompStruct.connMeet I ≫ CubeCat.wk I = g'),
        HEq (A.restr (cubeLift σ) g' (cast (congrArg A.fiber hg') (A.restr (CompStruct.connMeet I) (CubeCat.wk I) sw.1.1.1)))
          (A.restr (cubeLift σ) (CompStruct.connMeet I ≫ CubeCat.wk I) (A.restr (CompStruct.connMeet I) (CubeCat.wk I) sw.1.1.1)) := by
      rintro _ rfl; rfl
    refine (hc _ hconn_wk).trans ?_
    refine (heq_of_eq (A.restr_comp (cubeLift σ) (CompStruct.connMeet I) (CubeCat.wk I) sw.1.1.1).symm).trans ?_
    rw [Face.holds_or_iff] at hσ
    rcases hσ with hφ | h0
    · rw [Face.holds_subst_iff] at hφ
      let α : CubeCat.prod K CubeCat.one ⟶ CubeCat.prod K CubeCat.one :=
        CubeCat.pair (CubeCat.wk K)
          (fun _ => FreeDM.inf ((CubeCat.wk K ≫ σ ≫ CubeCat.snd I CubeCat.one) 0) ((CubeCat.snd K CubeCat.one) 0))
      refine (A.restr_heq_of_eq (cubeLift_comp_connMeet_factor σ) (CubeCat.wk I) sw.1.1.1).trans ?_
      refine (heq_of_eq (A.restr_comp α (cubeLift (σ ≫ CubeCat.wk I)) (CubeCat.wk I) sw.1.1.1)).trans ?_
      have hsw := sw.2 (σ ≫ CubeCat.wk I) hφ
      have haux : ∀ (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ I) (_ : g₁ = g₂) (z₁ : A.fiber g₁) (z₂ : A.fiber g₂),
          HEq z₁ z₂ → HEq (A.restr α g₁ z₁) (A.restr α g₂ z₂) := by
        rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
      refine (haux _ _ (by rw [← Category.assoc, cubeLift_wk, Category.assoc, Category.comp_id, Category.comp_id]) _ _ hsw).trans ?_
      refine (heq_of_eq (A.restr_comp α (CubeCat.wk K ≫ (σ ≫ CubeCat.wk I) ≫ 𝟙 I) (𝟙 I) a₀).symm).trans ?_
      have hα_wk : α ≫ CubeCat.wk K ≫ (σ ≫ CubeCat.wk I) ≫ 𝟙 I = (CubeCat.wk K ≫ σ ≫ 𝟙 _) ≫ CubeCat.wk I := by
        have hpf : α ≫ CubeCat.wk K = CubeCat.wk K := CubeCat.pair_fst ..
        rw [← Category.assoc, hpf]; simp [Category.assoc]
      refine (A.restr_heq_of_eq hα_wk (𝟙 I) a₀).trans ?_
      exact heq_of_eq (A.restr_comp (CubeCat.wk K ≫ σ ≫ 𝟙 _) (CubeCat.wk I) (𝟙 I) a₀)
    · refine (A.restr_heq_of_eq (cubeLift_comp_connMeet_of_eq0 σ h0) (CubeCat.wk I) sw.1.1.1).trans ?_
      refine (heq_of_eq (A.restr_comp (CubeCat.wk K ≫ σ ≫ CubeCat.wk I) (CubeCat.face0 I) (CubeCat.wk I) sw.1.1.1)).trans ?_
      have hp0 := sw.1.1.2.1
      have haux : ∀ (g₁ g₂ : I ⟶ I) (_ : g₁ = g₂) (z₁ : A.fiber g₁) (z₂ : A.fiber g₂),
          HEq z₁ z₂ → HEq (A.restr (CubeCat.wk K ≫ σ ≫ CubeCat.wk I) g₁ z₁)
            (A.restr (CubeCat.wk K ≫ σ ≫ CubeCat.wk I) g₂ z₂) := by
        rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
      refine (haux _ _ (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp]) _ _ hp0).trans ?_
      refine (heq_of_eq (A.restr_comp (CubeCat.wk K ≫ σ ≫ CubeCat.wk I) (𝟙 I) (𝟙 I) a₀).symm).trans ?_
      refine (A.restr_heq_of_eq (by rw [Category.comp_id, Category.comp_id, Category.assoc] :
        (CubeCat.wk K ≫ σ ≫ CubeCat.wk I) ≫ 𝟙 I = (CubeCat.wk K ≫ σ ≫ 𝟙 _) ≫ CubeCat.wk I) (𝟙 I) a₀).trans ?_
      exact heq_of_eq (A.restr_comp (CubeCat.wk K ≫ σ ≫ 𝟙 _) (CubeCat.wk I) (𝟙 I) a₀)⟩

theorem motiveCtx_weakenId_eq {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (a : Γ ⟶ fibUAt.{v, w}.Tm) (a_tp : a ≫ fibUAt.{v, w}.tp = A)
    {I : CubeCat} (p : (fibUAt.{v, w}.ext A).obj (op I)) :
    ((fibUAt_polyIdIntro.{v, w}.weakenId a a_tp).app (op I) p).down =
      fibSwanIdFam (A.app (op I) p.1).down
        (cast (congrArg (fun X : FibFam.{v} I => X.fam.fiber (𝟙 I))
          (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op I)) p.1)))
          (a.app (op I) p.1).down.2)
        p.2 := by
  dsimp only [PolymorphicIdIntro.weakenId, fibUAt_polyIdIntro, fibUAtId]
  have hA : ((fibUAt.{v, w}.disp A ≫ A).app (op I) p).down = (A.app (op I) p.1).down := rfl
  exact fibSwanIdFam_congr hA ((cast_heq _ _).trans (cast_heq _ _).symm) (cast_heq _ _)

/-- Extract the underlying `SwanIdElem` from a point `x : (fibUAt_polyIdIntro.motiveCtx a a_tp).obj (op I)`. -/
def motiveCtxSwanElem {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (a : Γ ⟶ fibUAt.{v, w}.Tm) (a_tp : a ≫ fibUAt.{v, w}.tp = A)
    {I : CubeCat} (x : (fibUAt_polyIdIntro.{v, w}.motiveCtx a a_tp).obj (op I)) :
    SwanIdElem (A.app (op I) x.1.1).down.fam
      (cast (congrArg (fun X : FibFam.{v} I => X.fam.fiber (𝟙 I))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op I)) x.1.1)))
        (a.app (op I) x.1.1).down.2)
      x.1.2 (𝟙 I) :=
  cast (congrArg (fun X : FibFam.{v} I => X.fam.fiber (𝟙 I)) (motiveCtx_weakenId_eq a a_tp x.1)) x.2

theorem motiveCtxSwanElem_heq {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (a : Γ ⟶ fibUAt.{v, w}.Tm) (a_tp : a ≫ fibUAt.{v, w}.tp = A)
    {I : CubeCat} (x : (fibUAt_polyIdIntro.{v, w}.motiveCtx a a_tp).obj (op I)) :
    HEq (motiveCtxSwanElem a a_tp x) x.2 := by
  dsimp only [motiveCtxSwanElem]
  exact cast_heq _ _

theorem swanJLine_weakenId_eq {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (a : Γ ⟶ fibUAt.{v, w}.Tm) (a_tp : a ≫ fibUAt.{v, w}.tp = A)
    {I : CubeCat} (x : (fibUAt_polyIdIntro.{v, w}.motiveCtx a a_tp).obj (op I)) :
    let γ := x.1.1
    let AI := (A.app (op I) γ).down
    let aγ : AI.fam.fiber (𝟙 I) :=
      cast (congrArg (fun X : FibFam.{v} I => X.fam.fiber (𝟙 I))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op I)) γ)))
        (a.app (op I) γ).down.2
    let sw := motiveCtxSwanElem a a_tp x
    let pt : (fibUAt.{v, w}.ext A).obj (op (CubeCat.prod I CubeCat.one)) :=
      fibUAtExtPt (A := A) γ (CubeCat.wk I) sw.1.1.1
    ((fibUAt_polyIdIntro.{v, w}.weakenId a a_tp).app (op (CubeCat.prod I CubeCat.one)) pt).down =
      fibSwanIdFam (AI.pull (CubeCat.wk I)) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ) sw.1.1.1 := by
  intro γ AI aγ sw pt
  dsimp only [PolymorphicIdIntro.weakenId, fibUAt_polyIdIntro, fibUAtId, pt, fibUAtExtPt]
  have hAi : (A.app (op (CubeCat.prod I CubeCat.one)) (Γ.map (CubeCat.wk I).op γ)).down =
      AI.pull (CubeCat.wk I) :=
    congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality (CubeCat.wk I).op) γ)
  have hnat_a := congrArg ULift.down (ConcreteCategory.congr_hom (a.naturality (CubeCat.wk I).op) γ)
  have htpI : (a.app (op I) γ).down.1 = AI :=
    show ((a ≫ fibUAt.{v, w}.tp).app (op I) γ).down = _ from
      congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op I)) γ)
  have hsnd : ∀ {p q : Σ X : FibFam.{v} (CubeCat.prod I CubeCat.one), X.fam.fiber (𝟙 _)}, p = q → HEq p.2 q.2 := by
    rintro _ _ rfl; rfl
  have haux : ∀ (X₁ X₂ : FibFam.{v} I) (_ : X₁ = X₂) (z : X₁.fam.fiber (𝟙 I)),
      HEq (X₁.fam.restr (CubeCat.wk I) (𝟙 I) z)
        (X₂.fam.restr (CubeCat.wk I) (𝟙 I)
          (cast (congrArg (fun Y : FibFam.{v} I => Y.fam.fiber (𝟙 I)) ‹X₁ = X₂›) z)) := by
    rintro _ _ rfl _; rfl
  exact fibSwanIdFam_congr hAi
    ((cast_heq _ _).trans ((hsnd hnat_a).trans (haux _ _ htpI (a.app (op I) γ).down.2)))
    ((cast_heq _ _).trans (cast_heq _ _))

/-- Swan's contracting line in `(fibUAt_polyIdIntro.motiveCtx a a_tp).obj (op (I × 1))`
    connecting `(reflInst a a_tp).app (op I) x.1.1` at `r = 0` to `x` at `r = 1`,
    and strictly constant at `reflInst a a_tp` on `φ|_{wk I}`. -/
def swanJLine {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (a : Γ ⟶ fibUAt.{v, w}.Tm) (a_tp : a ≫ fibUAt.{v, w}.tp = A)
    {I : CubeCat} (x : (fibUAt_polyIdIntro.{v, w}.motiveCtx a a_tp).obj (op I)) :
    (fibUAt_polyIdIntro.{v, w}.motiveCtx a a_tp).obj (op (CubeCat.prod I CubeCat.one)) :=
  let γ := x.1.1
  let AI := (A.app (op I) γ).down
  let aγ : AI.fam.fiber (𝟙 I) :=
    cast (congrArg (fun X : FibFam.{v} I => X.fam.fiber (𝟙 I))
      (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op I)) γ)))
      (a.app (op I) γ).down.2
  let sw := motiveCtxSwanElem a a_tp x
  let pt : (fibUAt.{v, w}.ext A).obj (op (CubeCat.prod I CubeCat.one)) :=
    fibUAtExtPt (A := A) γ (CubeCat.wk I) sw.1.1.1
  ⟨pt, cast (congrArg (fun X : FibFam.{v} (CubeCat.prod I CubeCat.one) => X.fam.fiber (𝟙 _))
    (swanJLine_weakenId_eq a a_tp x).symm) (swanConnElem AI.fam aγ x.1.2 sw)⟩

/-- Helper: `reflInst` at `(op K, γ)` has base `⟨γ, aγ⟩` and Swan element `swanReflElem`. -/
theorem reflInst_app_eq {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (a : Γ ⟶ fibUAt.{v, w}.Tm) (a_tp : a ≫ fibUAt.{v, w}.tp = A)
    {K : CubeCat} (γ : Γ.obj (op K)) :
    ((fibUAt_polyIdIntro.{v, w}.reflInst a a_tp).app (op K) γ).1 =
      ⟨γ, cast (congrArg (fun X : FibFam.{v} K => X.fam.fiber (𝟙 K))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op K)) γ)))
        (a.app (op K) γ).down.2⟩ ∧
    HEq ((fibUAt_polyIdIntro.{v, w}.reflInst a a_tp).app (op K) γ).2
      (swanReflElem (A.app (op K) γ).down.fam
        (cast (congrArg (fun X : FibFam.{v} K => X.fam.fiber (𝟙 K))
          (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op K)) γ)))
          (a.app (op K) γ).down.2)) := by
  let σa := fibUAt.{v, w}.substCons (𝟙 Γ) A a (by rw [Category.id_comp, a_tp])
  have hrefl_tp : fibUAt_polyIdIntro.{v, w}.refl a a_tp ≫ fibUAt.{v, w}.tp =
      σa ≫ fibUAt_polyIdIntro.{v, w}.weakenId a a_tp := by
    rw [PolymorphicIdIntro.refl_tp, PolymorphicIdIntro.weakenId, ← PolymorphicIdIntro.Id_comp]
    have h1 : σa ≫ fibUAt.{v, w}.disp A ≫ a = a := by
      rw [← Category.assoc, fibUAt.{v, w}.substCons_disp, Category.id_comp]
    have h2 : σa ≫ fibUAt.{v, w}.var A = a := fibUAt.{v, w}.substCons_var ..
    have h3 : σa ≫ fibUAt.{v, w}.disp A ≫ A = A := by
      rw [← Category.assoc, fibUAt.{v, w}.substCons_disp, Category.id_comp]
    congr 1
    · exact h3.symm
    · exact h1.symm
    · exact h2.symm
  have hdisp := ConcreteCategory.congr_hom
    (NatTrans.congr_app (fibUAt.{v, w}.substCons_disp σa (fibUAt_polyIdIntro.{v, w}.weakenId a a_tp)
      (fibUAt_polyIdIntro.{v, w}.refl a a_tp) hrefl_tp) (op K)) γ
  have hvar := ConcreteCategory.congr_hom
    (NatTrans.congr_app (fibUAt.{v, w}.substCons_var σa (fibUAt_polyIdIntro.{v, w}.weakenId a a_tp)
      (fibUAt_polyIdIntro.{v, w}.refl a a_tp) hrefl_tp) (op K)) γ
  have hdisp0 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (fibUAt.{v, w}.substCons_disp (𝟙 Γ) A a (by rw [Category.id_comp, a_tp])) (op K)) γ
  have hvar0 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (fibUAt.{v, w}.substCons_var (𝟙 Γ) A a (by rw [Category.id_comp, a_tp])) (op K)) γ
  have hsnd : ∀ {p q : Σ X : FibFam.{v} K, X.fam.fiber (𝟙 K)}, p = q → HEq p.2 q.2 := by
    rintro _ _ rfl; rfl
  constructor
  · refine hdisp.trans (Sigma.ext hdisp0 ?_)
    exact (hsnd (congrArg ULift.down hvar0)).trans (cast_heq _ _).symm
  · exact hsnd (congrArg ULift.down hvar)

/-- Helper: equality of two points in `(fibUAt_polyIdIntro.motiveCtx a a_tp).obj (op K)` from
    equality of their `.1`, path `.1.1.1`, and cofibration `.1.2`. -/
theorem motiveCtx_ext {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (a : Γ ⟶ fibUAt.{v, w}.Tm) (a_tp : a ≫ fibUAt.{v, w}.tp = A)
    {K : CubeCat} {x y : (fibUAt_polyIdIntro.{v, w}.motiveCtx a a_tp).obj (op K)}
    (h1 : x.1 = y.1)
    (hpath : HEq (motiveCtxSwanElem a a_tp x).1.1.1 (motiveCtxSwanElem a a_tp y).1.1.1)
    (hcof : (motiveCtxSwanElem a a_tp x).1.2 = (motiveCtxSwanElem a a_tp y).1.2) :
    x = y := by
  refine Sigma.ext h1 ?_
  have hsw : HEq (motiveCtxSwanElem a a_tp x) (motiveCtxSwanElem a a_tp y) := by
    have haux : ∀ (p₁ p₂ : (fibUAt.{v, w}.ext A).obj (op K)) (_ : p₁ = p₂)
        (s₁ : SwanIdElem (A.app (op K) p₁.1).down.fam
          (cast (congrArg (fun X : FibFam.{v} K => X.fam.fiber (𝟙 K))
            (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op K)) p₁.1)))
            (a.app (op K) p₁.1).down.2) p₁.2 (𝟙 K))
        (s₂ : SwanIdElem (A.app (op K) p₂.1).down.fam
          (cast (congrArg (fun X : FibFam.{v} K => X.fam.fiber (𝟙 K))
            (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op K)) p₂.1)))
            (a.app (op K) p₂.1).down.2) p₂.2 (𝟙 K)),
        HEq s₁.1.1.1 s₂.1.1.1 → s₁.1.2 = s₂.1.2 → HEq s₁ s₂ := by
      rintro _ _ rfl s₁ s₂ hp hc
      exact heq_of_eq (SwanIdElem.ext (eq_of_heq hp) hc)
    exact haux _ _ h1 _ _ hpath hcof
  exact (motiveCtxSwanElem_heq a a_tp x).symm.trans (hsw.trans (motiveCtxSwanElem_heq a a_tp y))

/-- Helper: restrict `swanJLine` along any `τ : K ⟶ I × 1` and read its `.1`, path, and cofibration. -/
theorem swanJLine_map_components {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (a : Γ ⟶ fibUAt.{v, w}.Tm) (a_tp : a ≫ fibUAt.{v, w}.tp = A)
    {K I : CubeCat} (τ : K ⟶ CubeCat.prod I CubeCat.one)
    (x : (fibUAt_polyIdIntro.{v, w}.motiveCtx a a_tp).obj (op I)) :
    let γ := x.1.1
    let AI := (A.app (op I) γ).down
    let sw := motiveCtxSwanElem a a_tp x
    let z := (fibUAt_polyIdIntro.{v, w}.motiveCtx a a_tp).map τ.op (swanJLine a a_tp x)
    z.1 = fibUAtExtPt (A := A) γ (τ ≫ CubeCat.wk I) (AI.fam.restr τ (CubeCat.wk I) sw.1.1.1) ∧
    HEq (motiveCtxSwanElem a a_tp z).1.1.1
      (AI.fam.restr (cubeLift τ ≫ CompStruct.connMeet I) (CubeCat.wk I) sw.1.1.1) ∧
    (motiveCtxSwanElem a a_tp z).1.2 =
      Face.subst τ (Face.or (Face.subst (CubeCat.wk I) sw.1.2) (Face.eq0 ((CubeCat.snd I CubeCat.one) 0))) := by
  intro γ AI sw z
  have h1 : z.1 = fibUAtExtPt (A := A) γ (τ ≫ CubeCat.wk I) (AI.fam.restr τ (CubeCat.wk I) sw.1.1.1) :=
    fibUAtExt_map_extPt (A := A) γ τ (CubeCat.wk I) sw.1.1.1
  have haγ_def : ∀ (X₁ X₂ : FibFam.{v} (CubeCat.prod I CubeCat.one)) (_ : X₁ = X₂)
      (u : X₂.fam.fiber (𝟙 _)),
      HEq (X₁.fam.restr τ (𝟙 _) (cast (congrArg (fun Y : FibFam.{v} _ => Y.fam.fiber (𝟙 _)) ‹X₁ = X₂›.symm) u))
          (X₂.fam.restr τ (𝟙 _) u) := by rintro _ _ rfl _; rfl
  let aγ : AI.fam.fiber (𝟙 I) :=
    cast (congrArg (fun X : FibFam.{v} I => X.fam.fiber (𝟙 I))
      (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op I)) γ)))
      (a.app (op I) γ).down.2
  have hres : HEq (motiveCtxSwanElem a a_tp z)
      ((fibSwanIdFam (AI.pull (CubeCat.wk I)) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ) sw.1.1.1).fam.restr τ (𝟙 _)
        (swanConnElem AI.fam aγ x.1.2 sw)) := by
    refine (motiveCtxSwanElem_heq a a_tp z).trans ?_
    dsimp only [z, swanJLine]
    refine (cast_heq _ _).trans ?_
    exact haγ_def _ (fibSwanIdFam (AI.pull (CubeCat.wk I)) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ) sw.1.1.1)
      (swanJLine_weakenId_eq a a_tp x) _
  have hA_eq : (A.app (op K) z.1.1).down = AI.pull (τ ≫ CubeCat.wk I) := by
    have hz1 : z.1.1 = Γ.map (τ ≫ CubeCat.wk I).op γ := congrArg Sigma.fst h1
    rw [hz1]
    exact congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality (τ ≫ CubeCat.wk I).op) γ)
  have ha_eq : HEq
      (cast (congrArg (fun X : FibFam.{v} K => X.fam.fiber (𝟙 K))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op K)) z.1.1)))
        (a.app (op K) z.1.1).down.2)
      (AI.fam.restr (τ ≫ CubeCat.wk I) (𝟙 I) aγ) := by
    have hz1 : z.1.1 = Γ.map (τ ≫ CubeCat.wk I).op γ := congrArg Sigma.fst h1
    have hnat := congrArg ULift.down (ConcreteCategory.congr_hom (a.naturality (τ ≫ CubeCat.wk I).op) γ)
    have htpI : (a.app (op I) γ).down.1 = AI :=
      show ((a ≫ fibUAt.{v, w}.tp).app (op I) γ).down = _ from
        congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op I)) γ)
    have hsnd : ∀ {p q : Σ X : FibFam.{v} K, X.fam.fiber (𝟙 K)}, p = q → HEq p.2 q.2 := by
      rintro _ _ rfl; rfl
    have haux : ∀ (X₁ X₂ : FibFam.{v} I) (_ : X₁ = X₂) (u : X₁.fam.fiber (𝟙 I)),
        HEq (X₁.fam.restr (τ ≫ CubeCat.wk I) (𝟙 I) u)
          (X₂.fam.restr (τ ≫ CubeCat.wk I) (𝟙 I)
            (cast (congrArg (fun Y : FibFam.{v} I => Y.fam.fiber (𝟙 I)) ‹X₁ = X₂›) u)) := by
      rintro _ _ rfl _; rfl
    have hcast_z : HEq
        (cast (congrArg (fun X : FibFam.{v} K => X.fam.fiber (𝟙 K))
          (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op K)) z.1.1)))
          (a.app (op K) z.1.1).down.2)
        (cast (congrArg (fun X : FibFam.{v} K => X.fam.fiber (𝟙 K))
          (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op K)) (Γ.map (τ ≫ CubeCat.wk I).op γ))))
          (a.app (op K) (Γ.map (τ ≫ CubeCat.wk I).op γ)).down.2) := by
      rw [hz1]
    exact hcast_z.trans ((cast_heq _ _).trans ((hsnd hnat).trans (haux _ _ htpI (a.app (op I) γ).down.2)))
  have hy_eq : HEq z.1.2 (AI.fam.restr τ (CubeCat.wk I) sw.1.1.1) := by
    have hsnd : ∀ {p q : (fibUAt.{v, w}.ext A).obj (op K)}, p = q → HEq p.2 q.2 := by
      rintro _ _ rfl; rfl
    exact (hsnd h1).trans (cast_heq _ _)
  have hproj : ∀ (X₁ X₂ : HSFam.{v} K) (_ : X₁ = X₂)
      (u₁ v₁' : X₁.fiber (𝟙 K)) (u₂ v₂' : X₂.fiber (𝟙 K))
      (_ : HEq u₁ u₂) (_ : HEq v₁' v₂')
      (s₁ : SwanIdElem X₁ u₁ v₁' (𝟙 K)) (s₂ : SwanIdElem X₂ u₂ v₂' (𝟙 K)),
      HEq s₁ s₂ → HEq s₁.1.1.1 s₂.1.1.1 ∧ s₁.1.2 = s₂.1.2 := by
    rintro _ _ rfl _ _ _ _ hu hv s₁ s₂ hs
    cases eq_of_heq hu; cases eq_of_heq hv; cases eq_of_heq hs; exact ⟨HEq.rfl, rfl⟩
  have hres_pull := swanIdElem_pull_heq_iff τ (AI.fam.pull (CubeCat.wk I))
    (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ) sw.1.1.1 (𝟙 K)
    ((fibSwanIdFam (AI.pull (CubeCat.wk I)) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ) sw.1.1.1).fam.restr τ (𝟙 _)
      (swanConnElem AI.fam aγ x.1.2 sw))
  let sw_cast : SwanIdElem ((AI.fam.pull (CubeCat.wk I)).pull τ)
      ((AI.fam.pull (CubeCat.wk I)).restr τ (𝟙 _) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ))
      ((AI.fam.pull (CubeCat.wk I)).restr τ (𝟙 _) sw.1.1.1) (𝟙 K) :=
    cast (congrArg (fun F : HSFam.{v} K => F.fiber (𝟙 K))
      (pull_pshSwanIdFam τ (AI.fam.pull (CubeCat.wk I)) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ) sw.1.1.1))
      ((fibSwanIdFam (AI.pull (CubeCat.wk I)) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ) sw.1.1.1).fam.restr τ (𝟙 _)
        (swanConnElem AI.fam aγ x.1.2 sw))
  have hres_norm : HEq (motiveCtxSwanElem a a_tp z) sw_cast :=
    hres.trans (cast_heq _ _).symm
  have hpair := hproj (A.app (op K) z.1.1).down.fam ((AI.fam.pull (CubeCat.wk I)).pull τ) (congrArg FibFam.fam hA_eq)
    _ _ _ _
    (ha_eq.trans (heq_of_eq (AI.fam.restr_comp τ (CubeCat.wk I) (𝟙 I) aγ))) hy_eq
    (motiveCtxSwanElem a a_tp z) sw_cast hres_norm
  have hpair2 := (hres_pull sw_cast).mp (cast_heq _ _).symm
  refine ⟨h1, ?_, hpair.2.trans hpair2.2.symm⟩
  have hsub_val : ∀ {α : Type v} {P₁ P₂ : α → Prop} (_ : P₁ = P₂)
      (u₁ : Subtype P₁) (u₂ : Subtype P₂), HEq u₁ u₂ → u₁.1 = u₂.1 := by
    rintro _ _ _ rfl _ _ h; cases eq_of_heq h; rfl
  have hpair2_1 : HEq sw_cast.1.1.1
      (((fibSwanIdFam (AI.pull (CubeCat.wk I)) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ) sw.1.1.1).fam.restr τ (𝟙 _)
        (swanConnElem AI.fam aγ x.1.2 sw)).1.1.1) := by
    have hP : (fun p : (AI.fam.pull (CubeCat.wk I)).fiber (CubeCat.wk K ≫ τ ≫ 𝟙 _) =>
        HEq ((AI.fam.pull (CubeCat.wk I)).restr (CubeCat.face0 K) _ p)
          ((AI.fam.pull (CubeCat.wk I)).restr (τ ≫ 𝟙 _) (𝟙 _) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ)) ∧
        HEq ((AI.fam.pull (CubeCat.wk I)).restr (CubeCat.face1 K) _ p)
          ((AI.fam.pull (CubeCat.wk I)).restr (τ ≫ 𝟙 _) (𝟙 _) sw.1.1.1)) =
        (fun p : (AI.fam.pull (CubeCat.wk I)).fiber (CubeCat.wk K ≫ τ ≫ 𝟙 _) =>
        HEq ((AI.fam.pull (CubeCat.wk I)).restr (CubeCat.face0 K) _ p)
          ((AI.fam.pull (CubeCat.wk I)).restr (𝟙 K) τ ((AI.fam.pull (CubeCat.wk I)).restr τ (𝟙 _) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ))) ∧
        HEq ((AI.fam.pull (CubeCat.wk I)).restr (CubeCat.face1 K) _ p)
          ((AI.fam.pull (CubeCat.wk I)).restr (𝟙 K) τ ((AI.fam.pull (CubeCat.wk I)).restr τ (𝟙 _) sw.1.1.1))) := by
      funext p
      rw [(AI.fam.pull (CubeCat.wk I)).restr_id, (AI.fam.pull (CubeCat.wk I)).restr_id]
      have h0 := (AI.fam.pull (CubeCat.wk I)).restr_heq_of_eq (Category.comp_id τ) (𝟙 _) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ)
      have h1' := (AI.fam.pull (CubeCat.wk I)).restr_heq_of_eq (Category.comp_id τ) (𝟙 _) sw.1.1.1
      exact propext ⟨fun ⟨a, b⟩ => ⟨a.trans h0, b.trans h1'⟩, fun ⟨a, b⟩ => ⟨a.trans h0.symm, b.trans h1'.symm⟩⟩
    exact heq_of_eq (hsub_val hP.symm _ _ hpair2.1.symm)
  refine hpair.1.trans (hpair2_1.trans ?_)
  dsimp only [fibSwanIdFam, pshSwanIdFam, pshPathFam, swanConnElem, HSFam.pull]
  refine (cast_heq _ _).trans ?_
  have hconn_wk : CompStruct.connMeet I ≫ CubeCat.wk I =
      CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I := by
    dsimp only [CompStruct.connMeet, CubeCat.wk]; exact CubeCat.pair_fst ..
  have hc : ∀ (g' : CubeCat.prod (CubeCat.prod I CubeCat.one) CubeCat.one ⟶ I)
      (hg' : CompStruct.connMeet I ≫ CubeCat.wk I = g'),
      HEq (AI.fam.restr (cubeLift τ) g' (cast (congrArg AI.fam.fiber hg') (AI.fam.restr (CompStruct.connMeet I) (CubeCat.wk I) sw.1.1.1)))
        (AI.fam.restr (cubeLift τ) (CompStruct.connMeet I ≫ CubeCat.wk I) (AI.fam.restr (CompStruct.connMeet I) (CubeCat.wk I) sw.1.1.1)) := by
    rintro _ rfl; rfl
  exact (hc _ hconn_wk).trans (heq_of_eq (AI.fam.restr_comp (cubeLift τ) (CompStruct.connMeet I) (CubeCat.wk I) sw.1.1.1).symm)

/-- **Endpoint 0 of `swanJLine`**: strictly equals `(reflInst a a_tp).app (op I) x.1.1`! -/
theorem swanJLine_face0 {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (a : Γ ⟶ fibUAt.{v, w}.Tm) (a_tp : a ≫ fibUAt.{v, w}.tp = A)
    {I : CubeCat} (x : (fibUAt_polyIdIntro.{v, w}.motiveCtx a a_tp).obj (op I)) :
    (fibUAt_polyIdIntro.{v, w}.motiveCtx a a_tp).map (CubeCat.face0 I).op (swanJLine a a_tp x) =
      (fibUAt_polyIdIntro.{v, w}.reflInst a a_tp).app (op I) x.1.1 := by
  have ⟨h1, hp, hc⟩ := swanJLine_map_components a a_tp (CubeCat.face0 I) x
  have ⟨hr1, hr2⟩ := reflInst_app_eq a a_tp x.1.1
  let γ := x.1.1
  let AI := (A.app (op I) γ).down
  let aγ : AI.fam.fiber (𝟙 I) :=
    cast (congrArg (fun X : FibFam.{v} I => X.fam.fiber (𝟙 I))
      (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op I)) γ)))
      (a.app (op I) γ).down.2
  let sw := motiveCtxSwanElem a a_tp x
  have hpt : ((fibUAt_polyIdIntro.{v, w}.motiveCtx a a_tp).map (CubeCat.face0 I).op (swanJLine a a_tp x)).1 =
      ((fibUAt_polyIdIntro.{v, w}.reflInst a a_tp).app (op I) γ).1 := by
    rw [h1, hr1]
    dsimp only [fibUAtExtPt]
    have hγ : Γ.map (CubeCat.face0 I ≫ CubeCat.wk I).op γ = γ := by
      rw [CubeCat.face0_wk]; exact ConcreteCategory.congr_hom (Γ.map_id (op I)) γ
    refine Sigma.ext hγ ?_
    exact (cast_heq _ _).trans (sw.1.1.2.1.trans (heq_of_eq (AI.fam.restr_id (𝟙 I) aγ)))
  refine motiveCtx_ext a a_tp hpt ?_ ?_
  · have hsw_r : HEq (motiveCtxSwanElem a a_tp ((fibUAt_polyIdIntro.{v, w}.reflInst a a_tp).app (op I) γ))
        (swanReflElem AI.fam aγ) := (motiveCtxSwanElem_heq a a_tp _).trans hr2
    have hproj_r : HEq (motiveCtxSwanElem a a_tp ((fibUAt_polyIdIntro.{v, w}.reflInst a a_tp).app (op I) γ)).1.1.1
        (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ) := by
      have haux : ∀ (p₁ p₂ : (fibUAt.{v, w}.ext A).obj (op I)) (_ : p₁ = p₂)
          (s₁ : SwanIdElem (A.app (op I) p₁.1).down.fam
            (cast (congrArg (fun X : FibFam.{v} I => X.fam.fiber (𝟙 I))
              (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op I)) p₁.1)))
              (a.app (op I) p₁.1).down.2) p₁.2 (𝟙 I))
          (s₂ : SwanIdElem (A.app (op I) p₂.1).down.fam
            (cast (congrArg (fun X : FibFam.{v} I => X.fam.fiber (𝟙 I))
              (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op I)) p₂.1)))
              (a.app (op I) p₂.1).down.2) p₂.2 (𝟙 I)),
          HEq s₁ s₂ → HEq s₁.1.1.1 s₂.1.1.1 := by
        rintro _ _ rfl _ _ hs; cases eq_of_heq hs; rfl
      exact haux _ _ hr1 _ _ hsw_r
    refine hp.trans ((?_ : HEq _ _).trans hproj_r.symm)
    have hf0_eq : (Face.eq0 ((CubeCat.snd I CubeCat.one) 0)).holds (CubeCat.face0 I) := by
      rw [Face.holds_eq0_iff]; exact congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i0)) 0
    refine (AI.fam.restr_heq_of_eq (cubeLift_comp_connMeet_of_eq0 (CubeCat.face0 I) hf0_eq) (CubeCat.wk I) sw.1.1.1).trans ?_
    refine (heq_of_eq (AI.fam.restr_comp (CubeCat.wk I ≫ CubeCat.face0 I ≫ CubeCat.wk I) (CubeCat.face0 I) (CubeCat.wk I) sw.1.1.1)).trans ?_
    have haux : ∀ (g₁ g₂ : I ⟶ I) (_ : g₁ = g₂) (z₁ : AI.fam.fiber g₁) (z₂ : AI.fam.fiber g₂),
        HEq z₁ z₂ → HEq (AI.fam.restr (CubeCat.wk I ≫ CubeCat.face0 I ≫ CubeCat.wk I) g₁ z₁)
          (AI.fam.restr (CubeCat.wk I ≫ CubeCat.face0 I ≫ CubeCat.wk I) g₂ z₂) := by
      rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
    refine (haux _ _ (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp]) _ _ sw.1.1.2.1).trans ?_
    refine (heq_of_eq (AI.fam.restr_comp _ (𝟙 I) (𝟙 I) aγ).symm).trans ?_
    exact AI.fam.restr_heq_of_eq (by rw [CubeCat.face0_wk, Category.comp_id, Category.comp_id]) (𝟙 I) aγ
  · have hsw_r : HEq (motiveCtxSwanElem a a_tp ((fibUAt_polyIdIntro.{v, w}.reflInst a a_tp).app (op I) γ))
        (swanReflElem AI.fam aγ) := (motiveCtxSwanElem_heq a a_tp _).trans hr2
    have hcof_r : (motiveCtxSwanElem a a_tp ((fibUAt_polyIdIntro.{v, w}.reflInst a a_tp).app (op I) γ)).1.2 = Face.top := by
      have haux : ∀ (p₁ p₂ : (fibUAt.{v, w}.ext A).obj (op I)) (_ : p₁ = p₂)
          (s₁ : SwanIdElem (A.app (op I) p₁.1).down.fam
            (cast (congrArg (fun X : FibFam.{v} I => X.fam.fiber (𝟙 I))
              (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op I)) p₁.1)))
              (a.app (op I) p₁.1).down.2) p₁.2 (𝟙 I))
          (s₂ : SwanIdElem (A.app (op I) p₂.1).down.fam
            (cast (congrArg (fun X : FibFam.{v} I => X.fam.fiber (𝟙 I))
              (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op I)) p₂.1)))
              (a.app (op I) p₂.1).down.2) p₂.2 (𝟙 I)),
          HEq s₁ s₂ → s₁.1.2 = s₂.1.2 := by
        rintro _ _ rfl _ _ hs; cases eq_of_heq hs; rfl
      exact haux _ _ hr1 _ _ hsw_r
    rw [hc, hcof_r]
    have h0 : Face.subst (CubeCat.face0 I) (Face.eq0 ((CubeCat.snd I CubeCat.one) 0)) = Face.top := by
      rw [← Face.holds, Face.holds_eq0_iff]
      exact congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i0)) 0
    rw [face_subst_or, h0]
    ext ρ; simp [Face.or, Face.top]

/-- **Endpoint 1 of `swanJLine`**: strictly equals `x`! -/
theorem swanJLine_face1 {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (a : Γ ⟶ fibUAt.{v, w}.Tm) (a_tp : a ≫ fibUAt.{v, w}.tp = A)
    {I : CubeCat} (x : (fibUAt_polyIdIntro.{v, w}.motiveCtx a a_tp).obj (op I)) :
    (fibUAt_polyIdIntro.{v, w}.motiveCtx a a_tp).map (CubeCat.face1 I).op (swanJLine a a_tp x) = x := by
  have ⟨h1, hp, hc⟩ := swanJLine_map_components a a_tp (CubeCat.face1 I) x
  let γ := x.1.1
  let AI := (A.app (op I) γ).down
  let sw := motiveCtxSwanElem a a_tp x
  have hpt : ((fibUAt_polyIdIntro.{v, w}.motiveCtx a a_tp).map (CubeCat.face1 I).op (swanJLine a a_tp x)).1 = x.1 := by
    rw [h1]
    dsimp only [fibUAtExtPt]
    have hγ : Γ.map (CubeCat.face1 I ≫ CubeCat.wk I).op γ = γ := by
      rw [CubeCat.face1_wk]; exact ConcreteCategory.congr_hom (Γ.map_id (op I)) γ
    refine Sigma.ext hγ ?_
    exact (cast_heq _ _).trans (sw.1.1.2.2.trans (heq_of_eq (AI.fam.restr_id (𝟙 I) x.1.2)))
  refine motiveCtx_ext a a_tp hpt ?_ ?_
  · refine hp.trans ?_
    have hf1_conn : cubeLift (CubeCat.face1 I) ≫ CompStruct.connMeet I = 𝟙 (CubeCat.prod I CubeCat.one) := by
      apply CubeCat.prod_hom_ext
      · change (cubeLift (CubeCat.face1 I) ≫ CompStruct.connMeet I) ≫ CubeCat.wk I = 𝟙 _ ≫ CubeCat.wk I
        have hwk : CompStruct.connMeet I ≫ CubeCat.wk I = CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I :=
          CubeCat.pair_fst ..
        rw [Category.assoc, hwk, ← Category.assoc, cubeLift_wk, Category.assoc, CubeCat.face1_wk,
          Category.comp_id, Category.id_comp]
      · rw [Category.assoc]
        dsimp only [CompStruct.connMeet]
        rw [CubeCat.pair_snd, Category.id_comp]
        funext k; rcases k with ⟨k, hk⟩
        match k, hk with
        | 0, _ =>
          show FreeDM.subst (cubeLift (CubeCat.face1 I)) (FreeDM.inf _ _) = _
          rw [FreeDM.subst_inf]
          have h1' : FreeDM.subst (cubeLift (CubeCat.face1 I))
              ((CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.snd I CubeCat.one) 0) = FreeDM.top := by
            have hp' : cubeLift (CubeCat.face1 I) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.snd I CubeCat.one =
                CubeCat.wk I ≫ CubeCat.face1 I ≫ CubeCat.snd I CubeCat.one := by
              rw [← Category.assoc, cubeLift_wk, Category.assoc]
            have hf1 : (CubeCat.face1 I ≫ CubeCat.snd I CubeCat.one) 0 = FreeDM.top :=
              congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i1)) 0
            calc _ = (CubeCat.wk I ≫ CubeCat.face1 I ≫ CubeCat.snd I CubeCat.one) 0 := congrFun hp' 0
              _ = FreeDM.subst (CubeCat.wk I) ((CubeCat.face1 I ≫ CubeCat.snd I CubeCat.one) 0) := rfl
              _ = FreeDM.subst (CubeCat.wk I) FreeDM.top := by rw [hf1]
              _ = FreeDM.top := FreeDM.subst_top _
          have h2' : FreeDM.subst (cubeLift (CubeCat.face1 I)) (CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one 0) =
              CubeCat.snd I CubeCat.one 0 :=
            congrFun (CubeCat.pair_snd (CubeCat.wk I ≫ CubeCat.face1 I) (CubeCat.snd I CubeCat.one)) 0
          rw [h1', h2', FreeDM.top_inf]
          rfl
    refine (AI.fam.restr_heq_of_eq hf1_conn (CubeCat.wk I) sw.1.1.1).trans ?_
    exact heq_of_eq (AI.fam.restr_id (CubeCat.wk I) sw.1.1.1)
  · rw [hc, face_subst_or, Face.subst_comp]
    have hf1_wk : (fun i => FreeDM.subst (CubeCat.face1 I) (CubeCat.wk I i)) = 𝟙 I := CubeCat.face1_wk I
    rw [hf1_wk, face_subst_id]
    have h1' : Face.subst (CubeCat.face1 I) (Face.eq0 ((CubeCat.snd I CubeCat.one) 0)) = Face.bot := by
      rw [face_subst_eq0]
      have hf1 : FreeDM.subst (CubeCat.face1 I) ((CubeCat.snd I CubeCat.one) 0) = FreeDM.top :=
        congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i1)) 0
      rw [hf1]; ext ρ; rfl
    rw [h1']
    ext ρ; simp [Face.or, Face.bot]

/-- **Tube constancy of `swanJLine`**: on `φ|_{wk I}`, `swanJLine` is strictly constant at `reflInst`! -/
theorem swanJLine_on_face {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (a : Γ ⟶ fibUAt.{v, w}.Tm) (a_tp : a ≫ fibUAt.{v, w}.tp = A)
    {K I : CubeCat} (x : (fibUAt_polyIdIntro.{v, w}.motiveCtx a a_tp).obj (op I))
    (τ : K ⟶ CubeCat.prod I CubeCat.one)
    (hτ : (Face.subst (CubeCat.wk I) (motiveCtxSwanElem a a_tp x).1.2).holds τ) :
    (fibUAt_polyIdIntro.{v, w}.motiveCtx a a_tp).map τ.op (swanJLine a a_tp x) =
      (fibUAt_polyIdIntro.{v, w}.reflInst a a_tp).app (op K) (Γ.map (τ ≫ CubeCat.wk I).op x.1.1) := by
  have ⟨h1, hp, hc⟩ := swanJLine_map_components a a_tp τ x
  have ⟨hr1, hr2⟩ := reflInst_app_eq a a_tp (Γ.map (τ ≫ CubeCat.wk I).op x.1.1)
  have hφ : (motiveCtxSwanElem a a_tp x).1.2.holds (τ ≫ CubeCat.wk I) :=
    (Face.holds_subst_iff _ _ _).mp hτ
  let γ := x.1.1
  let AI := (A.app (op I) γ).down
  let aγ : AI.fam.fiber (𝟙 I) :=
    cast (congrArg (fun X : FibFam.{v} I => X.fam.fiber (𝟙 I))
      (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op I)) γ)))
      (a.app (op I) γ).down.2
  let sw := motiveCtxSwanElem a a_tp x
  have hA : (A.app (op K) (Γ.map (τ ≫ CubeCat.wk I).op γ)).down = AI.pull (τ ≫ CubeCat.wk I) :=
    congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality (τ ≫ CubeCat.wk I).op) γ)
  have ha_K : HEq
      (cast (congrArg (fun X : FibFam.{v} K => X.fam.fiber (𝟙 K))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op K)) (Γ.map (τ ≫ CubeCat.wk I).op γ))))
        (a.app (op K) (Γ.map (τ ≫ CubeCat.wk I).op γ)).down.2)
      (AI.fam.restr (τ ≫ CubeCat.wk I) (𝟙 I) aγ) := by
    have hnat := congrArg ULift.down (ConcreteCategory.congr_hom (a.naturality (τ ≫ CubeCat.wk I).op) γ)
    have htpI : (a.app (op I) γ).down.1 = AI :=
      show ((a ≫ fibUAt.{v, w}.tp).app (op I) γ).down = _ from
        congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op I)) γ)
    have hsnd : ∀ {p q : Σ X : FibFam.{v} K, X.fam.fiber (𝟙 K)}, p = q → HEq p.2 q.2 := by
      rintro _ _ rfl; rfl
    have haux : ∀ (X₁ X₂ : FibFam.{v} I) (_ : X₁ = X₂) (u : X₁.fam.fiber (𝟙 I)),
        HEq (X₁.fam.restr (τ ≫ CubeCat.wk I) (𝟙 I) u)
          (X₂.fam.restr (τ ≫ CubeCat.wk I) (𝟙 I)
            (cast (congrArg (fun Y : FibFam.{v} I => Y.fam.fiber (𝟙 I)) ‹X₁ = X₂›) u)) := by
      rintro _ _ rfl _; rfl
    exact (cast_heq _ _).trans ((hsnd hnat).trans (haux _ _ htpI (a.app (op I) γ).down.2))
  have hτ_factor : τ = CubeCat.pair (𝟙 K) (τ ≫ CubeCat.snd I CubeCat.one) ≫ cubeLift (τ ≫ CubeCat.wk I) := by
    apply CubeCat.prod_hom_ext
    · change τ ≫ CubeCat.wk I = (CubeCat.pair (𝟙 K) _ ≫ cubeLift (τ ≫ CubeCat.wk I)) ≫ CubeCat.wk I
      have hpf : CubeCat.pair (𝟙 K) (τ ≫ CubeCat.snd I CubeCat.one) ≫ CubeCat.wk K = 𝟙 K :=
        CubeCat.pair_fst ..
      rw [Category.assoc, cubeLift_wk, ← Category.assoc, hpf, Category.id_comp]
    · rw [Category.assoc]
      have hsndL : cubeLift (τ ≫ CubeCat.wk I) ≫ CubeCat.snd I CubeCat.one = CubeCat.snd K CubeCat.one :=
        CubeCat.pair_snd ..
      rw [hsndL, CubeCat.pair_snd]
  have hpt : ((fibUAt_polyIdIntro.{v, w}.motiveCtx a a_tp).map τ.op (swanJLine a a_tp x)).1 =
      ((fibUAt_polyIdIntro.{v, w}.reflInst a a_tp).app (op K) (Γ.map (τ ≫ CubeCat.wk I).op γ)).1 := by
    rw [h1, hr1]
    dsimp only [fibUAtExtPt]
    refine Sigma.ext rfl ?_
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans ha_K.symm)
    let β : K ⟶ CubeCat.prod K CubeCat.one := CubeCat.pair (𝟙 K) (τ ≫ CubeCat.snd I CubeCat.one)
    refine (AI.fam.restr_heq_of_eq hτ_factor (CubeCat.wk I) sw.1.1.1).trans ?_
    refine (heq_of_eq (AI.fam.restr_comp β (cubeLift (τ ≫ CubeCat.wk I)) (CubeCat.wk I) sw.1.1.1)).trans ?_
    have hsw := sw.2 (τ ≫ CubeCat.wk I) hφ
    have haux : ∀ (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ I) (_ : g₁ = g₂) (z₁ : AI.fam.fiber g₁) (z₂ : AI.fam.fiber g₂),
        HEq z₁ z₂ → HEq (AI.fam.restr β g₁ z₁) (AI.fam.restr β g₂ z₂) := by
      rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
    refine (haux _ _ (by rw [← Category.assoc, cubeLift_wk, Category.assoc, Category.comp_id, Category.comp_id]) _ _ hsw).trans ?_
    refine (heq_of_eq (AI.fam.restr_comp β (CubeCat.wk K ≫ (τ ≫ CubeCat.wk I) ≫ 𝟙 I) (𝟙 I) aγ).symm).trans ?_
    have hβ_wk : β ≫ CubeCat.wk K = 𝟙 K := CubeCat.pair_fst ..
    exact AI.fam.restr_heq_of_eq (by rw [← Category.assoc, hβ_wk, Category.id_comp, Category.comp_id]) (𝟙 I) aγ
  refine motiveCtx_ext a a_tp hpt ?_ ?_
  · have hsw_r : HEq (motiveCtxSwanElem a a_tp ((fibUAt_polyIdIntro.{v, w}.reflInst a a_tp).app (op K) (Γ.map (τ ≫ CubeCat.wk I).op γ)))
        (swanReflElem (A.app (op K) (Γ.map (τ ≫ CubeCat.wk I).op γ)).down.fam
          (cast (congrArg (fun X : FibFam.{v} K => X.fam.fiber (𝟙 K))
            (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op K)) (Γ.map (τ ≫ CubeCat.wk I).op γ))))
            (a.app (op K) (Γ.map (τ ≫ CubeCat.wk I).op γ)).down.2)) :=
      (motiveCtxSwanElem_heq a a_tp _).trans hr2
    have hproj_r : HEq
        (motiveCtxSwanElem a a_tp ((fibUAt_polyIdIntro.{v, w}.reflInst a a_tp).app (op K) (Γ.map (τ ≫ CubeCat.wk I).op γ))).1.1.1
        (AI.fam.restr (CubeCat.wk K ≫ τ ≫ CubeCat.wk I) (𝟙 I) aγ) := by
      have haux : ∀ (p₁ p₂ : (fibUAt.{v, w}.ext A).obj (op K)) (_ : p₁ = p₂)
          (s₁ : SwanIdElem (A.app (op K) p₁.1).down.fam
            (cast (congrArg (fun X : FibFam.{v} K => X.fam.fiber (𝟙 K))
              (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op K)) p₁.1)))
              (a.app (op K) p₁.1).down.2) p₁.2 (𝟙 K))
          (s₂ : SwanIdElem (A.app (op K) p₂.1).down.fam
            (cast (congrArg (fun X : FibFam.{v} K => X.fam.fiber (𝟙 K))
              (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op K)) p₂.1)))
              (a.app (op K) p₂.1).down.2) p₂.2 (𝟙 K)),
          HEq s₁ s₂ → HEq s₁.1.1.1 s₂.1.1.1 := by
        rintro _ _ rfl _ _ hs; cases eq_of_heq hs; rfl
      refine (haux _ _ hr1 _ _ hsw_r).trans ?_
      have haux2 : ∀ (X₁ X₂ : FibFam.{v} K) (_ : X₁ = X₂) (u₁ : X₁.fam.fiber (𝟙 K)) (u₂ : X₂.fam.fiber (𝟙 K)),
          HEq u₁ u₂ → HEq (X₁.fam.restr (CubeCat.wk K) (𝟙 K) u₁) (X₂.fam.restr (CubeCat.wk K) (𝟙 K) u₂) := by
        rintro _ _ rfl _ _ hu; cases eq_of_heq hu; rfl
      exact (haux2 _ _ hA _ _ ha_K).trans (heq_of_eq (AI.fam.restr_comp (CubeCat.wk K) (τ ≫ CubeCat.wk I) (𝟙 I) aγ).symm)
    refine hp.trans ((?_ : HEq _ _).trans hproj_r.symm)
    let α : CubeCat.prod K CubeCat.one ⟶ CubeCat.prod K CubeCat.one :=
      CubeCat.pair (CubeCat.wk K)
        (fun _ => FreeDM.inf ((CubeCat.wk K ≫ τ ≫ CubeCat.snd I CubeCat.one) 0) ((CubeCat.snd K CubeCat.one) 0))
    refine (AI.fam.restr_heq_of_eq (cubeLift_comp_connMeet_factor τ) (CubeCat.wk I) sw.1.1.1).trans ?_
    refine (heq_of_eq (AI.fam.restr_comp α (cubeLift (τ ≫ CubeCat.wk I)) (CubeCat.wk I) sw.1.1.1)).trans ?_
    have hsw := sw.2 (τ ≫ CubeCat.wk I) hφ
    have haux : ∀ (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ I) (_ : g₁ = g₂) (z₁ : AI.fam.fiber g₁) (z₂ : AI.fam.fiber g₂),
        HEq z₁ z₂ → HEq (AI.fam.restr α g₁ z₁) (AI.fam.restr α g₂ z₂) := by
      rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
    refine (haux _ _ (by rw [← Category.assoc, cubeLift_wk, Category.assoc, Category.comp_id, Category.comp_id]) _ _ hsw).trans ?_
    refine (heq_of_eq (AI.fam.restr_comp α (CubeCat.wk K ≫ (τ ≫ CubeCat.wk I) ≫ 𝟙 I) (𝟙 I) aγ).symm).trans ?_
    have hα_wk : α ≫ CubeCat.wk K = CubeCat.wk K := CubeCat.pair_fst ..
    exact AI.fam.restr_heq_of_eq (by rw [← Category.assoc, hα_wk, Category.comp_id]) (𝟙 I) aγ
  · have hsw_r : HEq (motiveCtxSwanElem a a_tp ((fibUAt_polyIdIntro.{v, w}.reflInst a a_tp).app (op K) (Γ.map (τ ≫ CubeCat.wk I).op γ)))
        (swanReflElem (A.app (op K) (Γ.map (τ ≫ CubeCat.wk I).op γ)).down.fam
          (cast (congrArg (fun X : FibFam.{v} K => X.fam.fiber (𝟙 K))
            (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op K)) (Γ.map (τ ≫ CubeCat.wk I).op γ))))
            (a.app (op K) (Γ.map (τ ≫ CubeCat.wk I).op γ)).down.2)) :=
      (motiveCtxSwanElem_heq a a_tp _).trans hr2
    have hcof_r : (motiveCtxSwanElem a a_tp ((fibUAt_polyIdIntro.{v, w}.reflInst a a_tp).app (op K) (Γ.map (τ ≫ CubeCat.wk I).op γ))).1.2 = Face.top := by
      have haux : ∀ (p₁ p₂ : (fibUAt.{v, w}.ext A).obj (op K)) (_ : p₁ = p₂)
          (s₁ : SwanIdElem (A.app (op K) p₁.1).down.fam
            (cast (congrArg (fun X : FibFam.{v} K => X.fam.fiber (𝟙 K))
              (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op K)) p₁.1)))
              (a.app (op K) p₁.1).down.2) p₁.2 (𝟙 K))
          (s₂ : SwanIdElem (A.app (op K) p₂.1).down.fam
            (cast (congrArg (fun X : FibFam.{v} K => X.fam.fiber (𝟙 K))
              (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op K)) p₂.1)))
              (a.app (op K) p₂.1).down.2) p₂.2 (𝟙 K)),
          HEq s₁ s₂ → s₁.1.2 = s₂.1.2 := by
        rintro _ _ rfl _ _ hs; cases eq_of_heq hs; rfl
      exact haux _ _ hr1 _ _ hsw_r
    rw [hc, hcof_r, face_subst_or, hτ]
    ext ρ; simp [Face.or, Face.top]

/-- Naturality of `swanJLine` under cube morphisms `f : J ⟶ I`! -/
theorem swanJLine_natural {Γ : cSet.{max (v + 1) w}} {A : Γ ⟶ fibUAt.{v, w}.Ty}
    (a : Γ ⟶ fibUAt.{v, w}.Tm) (a_tp : a ≫ fibUAt.{v, w}.tp = A)
    {J I : CubeCat} (f : J ⟶ I)
    (x : (fibUAt_polyIdIntro.{v, w}.motiveCtx a a_tp).obj (op I)) :
    (fibUAt_polyIdIntro.{v, w}.motiveCtx a a_tp).map (cubeLift f).op (swanJLine a a_tp x) =
      swanJLine a a_tp ((fibUAt_polyIdIntro.{v, w}.motiveCtx a a_tp).map f.op x) := by
  have ⟨h1L, hpL, hcL⟩ := swanJLine_map_components a a_tp (cubeLift f) x
  let xJ := (fibUAt_polyIdIntro.{v, w}.motiveCtx a a_tp).map f.op x
  have ⟨h1R, hpR, hcR⟩ := swanJLine_map_components a a_tp (𝟙 (CubeCat.prod J CubeCat.one)) xJ
  have hidR : (fibUAt_polyIdIntro.{v, w}.motiveCtx a a_tp).map (𝟙 (CubeCat.prod J CubeCat.one)).op (swanJLine a a_tp xJ) =
      swanJLine a a_tp xJ :=
    ConcreteCategory.congr_hom ((fibUAt_polyIdIntro.{v, w}.motiveCtx a a_tp).map_id _) _
  rw [hidR] at h1R hpR hcR
  let γ := x.1.1
  let AI := (A.app (op I) γ).down
  let AJ := (A.app (op J) xJ.1.1).down
  let swI := motiveCtxSwanElem a a_tp x
  let swJ := motiveCtxSwanElem a a_tp xJ
  have hA : AJ = AI.pull f := congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality f.op) γ)
  have hsw_res : HEq swJ.1.1.1 (AI.fam.restr (cubeLift f) (CubeCat.wk I) swI.1.1.1) ∧
      swJ.1.2 = Face.subst f swI.1.2 := by
    let aγ : AI.fam.fiber (𝟙 I) :=
      cast (congrArg (fun X : FibFam.{v} I => X.fam.fiber (𝟙 I))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op I)) γ)))
        (a.app (op I) γ).down.2
    have hres : HEq swJ ((fibSwanIdFam AI aγ x.1.2).fam.restr f (𝟙 I) swI) := by
      refine (motiveCtxSwanElem_heq a a_tp xJ).trans ((cast_heq _ _).trans ?_)
      have haux : ∀ (X₁ X₂ : FibFam.{v} I) (_ : X₁ = X₂) (z : X₁.fam.fiber (𝟙 I)),
          HEq (X₁.fam.restr f (𝟙 I) z)
            (X₂.fam.restr f (𝟙 I) (cast (congrArg (fun Y : FibFam.{v} I => Y.fam.fiber (𝟙 I)) ‹X₁ = X₂›) z)) := by
        rintro _ _ rfl _; rfl
      exact haux _ _ (motiveCtx_weakenId_eq a a_tp x.1) x.2
    have ha_J : HEq
        (cast (congrArg (fun X : FibFam.{v} J => X.fam.fiber (𝟙 J))
          (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op J)) xJ.1.1)))
          (a.app (op J) xJ.1.1).down.2)
        (AI.fam.restr f (𝟙 I) aγ) := by
      have hnat := congrArg ULift.down (ConcreteCategory.congr_hom (a.naturality f.op) γ)
      have htpI : (a.app (op I) γ).down.1 = AI :=
        show ((a ≫ fibUAt.{v, w}.tp).app (op I) γ).down = _ from
          congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp (op I)) γ)
      have hsnd : ∀ {p q : Σ X : FibFam.{v} J, X.fam.fiber (𝟙 J)}, p = q → HEq p.2 q.2 := by
        rintro _ _ rfl; rfl
      have haux : ∀ (X₁ X₂ : FibFam.{v} I) (_ : X₁ = X₂) (u : X₁.fam.fiber (𝟙 I)),
          HEq (X₁.fam.restr f (𝟙 I) u)
            (X₂.fam.restr f (𝟙 I) (cast (congrArg (fun Y : FibFam.{v} I => Y.fam.fiber (𝟙 I)) ‹X₁ = X₂›) u)) := by
        rintro _ _ rfl _; rfl
      exact (cast_heq _ _).trans ((hsnd hnat).trans (haux _ _ htpI (a.app (op I) γ).down.2))
    have hy_J : HEq xJ.1.2 (AI.fam.restr f (𝟙 I) x.1.2) := cast_heq _ _
    have hproj : ∀ (X₁ X₂ : HSFam.{v} J) (_ : X₁ = X₂)
        (u₁ v₁' : X₁.fiber (𝟙 J)) (u₂ v₂' : X₂.fiber (𝟙 J))
        (_ : HEq u₁ u₂) (_ : HEq v₁' v₂')
        (s₁ : SwanIdElem X₁ u₁ v₁' (𝟙 J)) (s₂ : SwanIdElem X₂ u₂ v₂' (𝟙 J)),
        HEq s₁ s₂ → HEq s₁.1.1.1 s₂.1.1.1 ∧ s₁.1.2 = s₂.1.2 := by
      rintro _ _ rfl _ _ _ _ hu hv s₁ s₂ hs
      cases eq_of_heq hu; cases eq_of_heq hv; cases eq_of_heq hs; exact ⟨HEq.rfl, rfl⟩
    let sw_cast : SwanIdElem (AI.fam.pull f) (AI.fam.restr f (𝟙 I) aγ) (AI.fam.restr f (𝟙 I) x.1.2) (𝟙 J) :=
      cast (congrArg (fun F : HSFam.{v} J => F.fiber (𝟙 J)) (pull_pshSwanIdFam f AI.fam aγ x.1.2))
        ((fibSwanIdFam AI aγ x.1.2).fam.restr f (𝟙 I) swI)
    have hres_norm : HEq swJ sw_cast := hres.trans (cast_heq _ _).symm
    have hpair := hproj AJ.fam (AI.fam.pull f) (congrArg FibFam.fam hA) _ _ _ _ ha_J hy_J swJ sw_cast hres_norm
    have hpair2 := (swanIdElem_pull_heq_iff f AI.fam aγ x.1.2 (𝟙 J) _ sw_cast).mp (cast_heq _ _).symm
    have hsub_val : ∀ {α : Type v} {P₁ P₂ : α → Prop} (_ : P₁ = P₂)
        (u₁ : Subtype P₁) (u₂ : Subtype P₂), HEq u₁ u₂ → u₁.1 = u₂.1 := by
      rintro _ _ _ rfl _ _ h; cases eq_of_heq h; rfl
    have hpair2_1 : HEq sw_cast.1.1.1 (((fibSwanIdFam AI aγ x.1.2).fam.restr f (𝟙 I) swI).1.1.1) := by
      have hP : (fun p : AI.fam.fiber (CubeCat.wk J ≫ f ≫ 𝟙 I) =>
          HEq (AI.fam.restr (CubeCat.face0 J) _ p) (AI.fam.restr (f ≫ 𝟙 I) (𝟙 I) aγ) ∧
          HEq (AI.fam.restr (CubeCat.face1 J) _ p) (AI.fam.restr (f ≫ 𝟙 I) (𝟙 I) x.1.2)) =
          (fun p : AI.fam.fiber (CubeCat.wk J ≫ f ≫ 𝟙 I) =>
          HEq (AI.fam.restr (CubeCat.face0 J) _ p) (AI.fam.restr (𝟙 J) f (AI.fam.restr f (𝟙 I) aγ)) ∧
          HEq (AI.fam.restr (CubeCat.face1 J) _ p) (AI.fam.restr (𝟙 J) f (AI.fam.restr f (𝟙 I) x.1.2))) := by
        funext p
        rw [AI.fam.restr_id, AI.fam.restr_id]
        have h0 := AI.fam.restr_heq_of_eq (Category.comp_id f) (𝟙 I) aγ
        have h1' := AI.fam.restr_heq_of_eq (Category.comp_id f) (𝟙 I) x.1.2
        exact propext ⟨fun ⟨a, b⟩ => ⟨a.trans h0, b.trans h1'⟩, fun ⟨a, b⟩ => ⟨a.trans h0.symm, b.trans h1'.symm⟩⟩
      exact heq_of_eq (hsub_val hP.symm _ _ hpair2.1.symm)
    refine ⟨hpair.1.trans (hpair2_1.trans ?_), hpair.2.trans hpair2.2.symm⟩
    dsimp only [fibSwanIdFam, pshSwanIdFam, pshPathFam, HSFam.pull]
    exact cast_heq _ _
  have hpt : ((fibUAt_polyIdIntro.{v, w}.motiveCtx a a_tp).map (cubeLift f).op (swanJLine a a_tp x)).1 =
      (swanJLine a a_tp xJ).1 := by
    rw [h1L, h1R]
    dsimp only [fibUAtExtPt]
    have hγ : Γ.map (cubeLift f ≫ CubeCat.wk I).op γ = Γ.map (𝟙 _ ≫ CubeCat.wk J).op (Γ.map f.op γ) := by
      rw [cubeLift_wk, Category.id_comp]
      exact ConcreteCategory.congr_hom (Γ.map_comp f.op (CubeCat.wk J).op) γ
    refine Sigma.ext hγ ?_
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    exact hsw_res.1.symm.trans (heq_of_eq (AJ.fam.restr_id (CubeCat.wk J) swJ.1.1.1)).symm
  refine motiveCtx_ext a a_tp hpt ?_ ?_
  · refine hpL.trans ((?_ : HEq _ _).trans hpR.symm)
    have hconn_nat : cubeLift (cubeLift f) ≫ CompStruct.connMeet I = CompStruct.connMeet J ≫ cubeLift f := by
      apply CubeCat.prod_hom_ext
      · change (cubeLift (cubeLift f) ≫ CompStruct.connMeet I) ≫ CubeCat.wk I =
          (CompStruct.connMeet J ≫ cubeLift f) ≫ CubeCat.wk I
        have hwkI : CompStruct.connMeet I ≫ CubeCat.wk I = CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I :=
          CubeCat.pair_fst ..
        have hwkJ : CompStruct.connMeet J ≫ CubeCat.wk J = CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J :=
          CubeCat.pair_fst ..
        rw [Category.assoc, hwkI, ← Category.assoc, cubeLift_wk, Category.assoc, cubeLift_wk,
          Category.assoc, cubeLift_wk, ← Category.assoc (f := CompStruct.connMeet J), hwkJ, Category.assoc]
      · dsimp only [CompStruct.connMeet]
        rw [Category.assoc, CubeCat.pair_snd]
        have hLift_snd : cubeLift f ≫ CubeCat.snd I CubeCat.one = CubeCat.snd J CubeCat.one := CubeCat.pair_snd ..
        rw [Category.assoc, hLift_snd, CubeCat.pair_snd]
        funext k; rcases k with ⟨k, hk⟩
        match k, hk with
        | 0, _ =>
          show FreeDM.subst (cubeLift (cubeLift f)) (FreeDM.inf _ _) = FreeDM.inf _ _
          rw [FreeDM.subst_inf]
          congr 1
          · have hp : cubeLift (cubeLift f) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.snd I CubeCat.one =
                CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one := by
              rw [← Category.assoc, cubeLift_wk, Category.assoc, hLift_snd]
            exact congrFun hp 0
          · exact congrFun (CubeCat.pair_snd (CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ cubeLift f)
              (CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one)) 0
    refine (AI.fam.restr_heq_of_eq hconn_nat (CubeCat.wk I) swI.1.1.1).trans ?_
    refine (heq_of_eq (AI.fam.restr_comp (CompStruct.connMeet J) (cubeLift f) (CubeCat.wk I) swI.1.1.1)).trans ?_
    have haux : ∀ (X₁ X₂ : FibFam.{v} J) (_ : X₁ = X₂)
        (g₁ g₂ : CubeCat.prod J CubeCat.one ⟶ J) (_ : g₁ = g₂)
        (z₁ : X₁.fam.fiber g₁) (z₂ : X₂.fam.fiber g₂),
        HEq z₁ z₂ → HEq (X₁.fam.restr (CompStruct.connMeet J) g₁ z₁) (X₂.fam.restr (CompStruct.connMeet J) g₂ z₂) := by
      rintro _ _ rfl _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
    have h3 : HEq (AI.fam.restr (CompStruct.connMeet J) (cubeLift f ≫ CubeCat.wk I) (AI.fam.restr (cubeLift f) (CubeCat.wk I) swI.1.1.1))
        ((AI.pull f).fam.restr (CompStruct.connMeet J) (CubeCat.wk J)
          (cast (congrArg AI.fam.fiber (cubeLift_wk f)) (AI.fam.restr (cubeLift f) (CubeCat.wk I) swI.1.1.1))) := by
      have h4 : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I) (hg' : cubeLift f ≫ CubeCat.wk I = g'),
          HEq (AI.fam.restr (CompStruct.connMeet J) (cubeLift f ≫ CubeCat.wk I) (AI.fam.restr (cubeLift f) (CubeCat.wk I) swI.1.1.1))
            (AI.fam.restr (CompStruct.connMeet J) g' (cast (congrArg AI.fam.fiber hg') (AI.fam.restr (cubeLift f) (CubeCat.wk I) swI.1.1.1))) := by
        rintro _ rfl; rfl
      exact h4 (CubeCat.wk J ≫ f) (cubeLift_wk f)
    refine h3.trans ((haux (AI.pull f) AJ hA.symm (CubeCat.wk J) (CubeCat.wk J) rfl _ swJ.1.1.1
      ((cast_heq _ _).trans hsw_res.1.symm)).trans ?_)
    have hcl_id : cubeLift (𝟙 (CubeCat.prod J CubeCat.one)) = 𝟙 _ := by
      apply CubeCat.prod_hom_ext
      · change cubeLift (𝟙 _) ≫ CubeCat.wk _ = 𝟙 _ ≫ CubeCat.wk _
        rw [cubeLift_wk, Category.comp_id, Category.id_comp]
      · rw [Category.id_comp]; exact CubeCat.pair_snd ..
    exact (AJ.fam.restr_heq_of_eq (by rw [hcl_id, Category.id_comp]) (CubeCat.wk J) swJ.1.1.1).symm
  · rw [hcL, hcR, face_subst_id, face_subst_or, face_subst_comp, cubeLift_wk, ← face_subst_comp, hsw_res.2]
    congr 1
    rw [face_subst_eq0]
    have hLift_snd : FreeDM.subst (cubeLift f) ((CubeCat.snd I CubeCat.one) 0) = (CubeCat.snd J CubeCat.one) 0 :=
      congrFun (CubeCat.pair_snd (CubeCat.wk J ≫ f) (CubeCat.snd J CubeCat.one)) 0
    rw [hLift_snd]

end SwanIdIntro

/-! ## 2. Strict Paulin–Mohring `J` (`PolymorphicIdElim`) Across Universe Levels -/

section SwanIdElim

universe v₁ v₂ w

set_option maxHeartbeats 400000 in
/-- **Swan's Strict Paulin–Mohring `J` Eliminator** into `fibUAt.{v₂, max (v₁ + 1) w}`! -/
def swanJElim {Γ : cSet.{max (v₁ + 1) (v₂ + 1) w}} {A : Γ ⟶ fibUAt.{v₁, max (v₂ + 1) w}.Ty}
    (a : Γ ⟶ fibUAt.{v₁, max (v₂ + 1) w}.Tm) (a_tp : a ≫ fibUAt.{v₁, max (v₂ + 1) w}.tp = A)
    (C : fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.motiveCtx a a_tp ⟶ fibUAt.{v₂, max (v₁ + 1) w}.Ty)
    (c : Γ ⟶ fibUAt.{v₂, max (v₁ + 1) w}.Tm)
    (c_tp : c ≫ fibUAt.{v₂, max (v₁ + 1) w}.tp = fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.reflInst a a_tp ≫ C) :
    fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.motiveCtx a a_tp ⟶ fibUAt.{v₂, max (v₁ + 1) w}.Tm where
  app I := TypeCat.ofHom fun x =>
    let line := swanJLine a a_tp x
    let C_line : FibFam.{v₂} (CubeCat.prod I.unop CubeCat.one) :=
      (C.app (op (CubeCat.prod I.unop CubeCat.one)) line).down
    let φ : Face I.unop.dim := (motiveCtxSwanElem a a_tp x).1.2
    let u : Tube C_line.fam (𝟙 (CubeCat.prod I.unop CubeCat.one)) φ :=
      { val := fun {K} τ hτ =>
          let γK := Γ.map (τ ≫ CubeCat.wk I.unop).op x.1.1
          have hC_eq : (c.app (op K) γK).down.1 = C_line.pull τ := by
            have hcK : (c.app (op K) γK).down.1 =
                (C.app (op K) ((fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.reflInst a a_tp).app (op K) γK)).down :=
              show ((c ≫ fibUAt.{v₂, max (v₁ + 1) w}.tp).app (op K) γK).down = _ from
                congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app c_tp (op K)) γK)
            have hCnat : (C.app (op K) ((fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.motiveCtx a a_tp).map τ.op line)).down =
                C_line.pull τ :=
              congrArg ULift.down (ConcreteCategory.congr_hom (C.naturality τ.op) line)
            rw [hcK, ← swanJLine_on_face a a_tp x τ hτ, hCnat]
          cast (congrArg (fun X : FibFam.{v₂} K => X.fam.fiber (𝟙 K)) hC_eq) (c.app (op K) γK).down.2
        nat := fun {L K} h τ hτ => by
          refine eq_of_heq ((?_ : HEq _ _).trans (cast_heq _ _).symm)
          have hC_eq : (c.app (op K) (Γ.map (τ ≫ CubeCat.wk I.unop).op x.1.1)).down.1 = C_line.pull τ := by
            have hcK : (c.app (op K) (Γ.map (τ ≫ CubeCat.wk I.unop).op x.1.1)).down.1 =
                (C.app (op K) ((fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.reflInst a a_tp).app (op K)
                  (Γ.map (τ ≫ CubeCat.wk I.unop).op x.1.1))).down :=
              show ((c ≫ fibUAt.{v₂, max (v₁ + 1) w}.tp).app (op K) _).down = _ from
                congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app c_tp (op K)) _)
            have hCnat : (C.app (op K) ((fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.motiveCtx a a_tp).map τ.op line)).down =
                C_line.pull τ :=
              congrArg ULift.down (ConcreteCategory.congr_hom (C.naturality τ.op) line)
            rw [hcK, ← swanJLine_on_face a a_tp x τ hτ, hCnat]
          have haux : ∀ (X₁ X₂ : FibFam.{v₂} K) (_ : X₁ = X₂) (z : X₁.fam.fiber (𝟙 K)),
              HEq (X₂.fam.restr h (𝟙 K) (cast (congrArg (fun Y : FibFam.{v₂} K => Y.fam.fiber (𝟙 K)) ‹X₁ = X₂›) z))
                  (X₁.fam.restr h (𝟙 K) z) := by rintro _ _ rfl _; rfl
          refine (haux _ (C_line.pull τ) hC_eq _).trans ?_
          have hnat := congrArg ULift.down
            (ConcreteCategory.congr_hom (c.naturality h.op) (Γ.map (τ ≫ CubeCat.wk I.unop).op x.1.1))
          have hsnd : ∀ {p q : Σ X : FibFam.{v₂} L, X.fam.fiber (𝟙 L)}, p = q → HEq p.2 q.2 := by
            rintro _ _ rfl; rfl
          have hγ : Γ.map h.op (Γ.map (τ ≫ CubeCat.wk I.unop).op x.1.1) =
              Γ.map ((h ≫ τ) ≫ CubeCat.wk I.unop).op x.1.1 := by
            rw [Category.assoc]
            exact (ConcreteCategory.congr_hom (Γ.map_comp (τ ≫ CubeCat.wk I.unop).op h.op) x.1.1).symm
          refine (hsnd hnat).symm.trans ?_
          change HEq (c.app (op L) (Γ.map h.op (Γ.map (τ ≫ CubeCat.wk I.unop).op x.1.1))).down.2 _
          rw [hγ] }
    let b₀ : C_line.fam.fiber (CubeCat.face0 I.unop ≫ 𝟙 (CubeCat.prod I.unop CubeCat.one)) :=
      have hC0 : (c.app I x.1.1).down.1 = C_line.pull (CubeCat.face0 I.unop) := by
        have hcI : (c.app I x.1.1).down.1 =
            (C.app I ((fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.reflInst a a_tp).app I x.1.1)).down :=
          show ((c ≫ fibUAt.{v₂, max (v₁ + 1) w}.tp).app I x.1.1).down = _ from
            congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app c_tp I) x.1.1)
        have hCnat : (C.app I ((fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.motiveCtx a a_tp).map (CubeCat.face0 I.unop).op line)).down =
            C_line.pull (CubeCat.face0 I.unop) :=
          congrArg ULift.down (ConcreteCategory.congr_hom (C.naturality (CubeCat.face0 I.unop).op) line)
        rw [hcI, ← swanJLine_face0 a a_tp x, hCnat]
      cast (congrArg (fun X : FibFam.{v₂} I.unop => X.fam.fiber (𝟙 I.unop)) hC0) (c.app I x.1.1).down.2
    have hagree : ∀ {K : CubeCat} (σ : K ⟶ I.unop) (hσ : φ.holds σ),
        C_line.fam.restr σ (CubeCat.face0 I.unop ≫ 𝟙 (CubeCat.prod I.unop CubeCat.one)) b₀ = u.at0.val σ hσ := by
      intro K σ hσ
      refine eq_of_heq ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have hC0 : (c.app I x.1.1).down.1 = C_line.pull (CubeCat.face0 I.unop) := by
        have hcI : (c.app I x.1.1).down.1 =
            (C.app I ((fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.reflInst a a_tp).app I x.1.1)).down :=
          show ((c ≫ fibUAt.{v₂, max (v₁ + 1) w}.tp).app I x.1.1).down = _ from
            congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app c_tp I) x.1.1)
        have hCnat : (C.app I ((fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.motiveCtx a a_tp).map (CubeCat.face0 I.unop).op line)).down =
            C_line.pull (CubeCat.face0 I.unop) :=
          congrArg ULift.down (ConcreteCategory.congr_hom (C.naturality (CubeCat.face0 I.unop).op) line)
        rw [hcI, ← swanJLine_face0 a a_tp x, hCnat]
      have haux : ∀ (X₁ X₂ : FibFam.{v₂} I.unop) (_ : X₁ = X₂) (z : X₁.fam.fiber (𝟙 I.unop)),
          HEq (X₂.fam.restr σ (𝟙 I.unop) (cast (congrArg (fun Y : FibFam.{v₂} I.unop => Y.fam.fiber (𝟙 I.unop)) ‹X₁ = X₂›) z))
              (X₁.fam.restr σ (𝟙 I.unop) z) := by rintro _ _ rfl _; rfl
      refine (haux _ (C_line.pull (CubeCat.face0 I.unop)) hC0 _).trans ?_
      have hnat := congrArg ULift.down (ConcreteCategory.congr_hom (c.naturality σ.op) x.1.1)
      have hsnd : ∀ {p q : Σ X : FibFam.{v₂} K, X.fam.fiber (𝟙 K)}, p = q → HEq p.2 q.2 := by
        rintro _ _ rfl; rfl
      have hγ : Γ.map σ.op x.1.1 = Γ.map ((σ ≫ CubeCat.face0 I.unop) ≫ CubeCat.wk I.unop).op x.1.1 := by
        rw [Category.assoc, CubeCat.face0_wk, Category.comp_id]
      refine (hsnd hnat).symm.trans ?_
      change HEq (c.app (op K) (Γ.map σ.op x.1.1)).down.2 _
      rw [hγ]
    have hC1 : C_line.pull (CubeCat.face1 I.unop) = (C.app I x).down := by
      have hCnat : (C.app I ((fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.motiveCtx a a_tp).map (CubeCat.face1 I.unop).op line)).down =
          C_line.pull (CubeCat.face1 I.unop) :=
        congrArg ULift.down (ConcreteCategory.congr_hom (C.naturality (CubeCat.face1 I.unop).op) line)
      rw [← hCnat, swanJLine_face1 a a_tp x]
    ULift.up ⟨(C.app I x).down,
      cast (congrArg (fun X : FibFam.{v₂} I.unop => X.fam.fiber (𝟙 I.unop)) hC1)
        (C_line.comp.comp (𝟙 (CubeCat.prod I.unop CubeCat.one)) φ u b₀ hagree)⟩
  naturality I J f := by
    apply ConcreteCategory.hom_ext; intro x
    apply congrArg ULift.up
    have hCnat : (C.app J ((fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.motiveCtx a a_tp).map f x)).down =
        (C.app I x).down.pull f.unop :=
      congrArg ULift.down (ConcreteCategory.congr_hom (C.naturality f) x)
    refine Sigma.ext hCnat ?_
    refine (cast_heq _ _).trans ?_
    let lineI := swanJLine a a_tp x
    let xJ := (fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.motiveCtx a a_tp).map f x
    let lineJ := swanJLine a a_tp xJ
    let C_lineI := (C.app (op (CubeCat.prod I.unop CubeCat.one)) lineI).down
    let C_lineJ := (C.app (op (CubeCat.prod J.unop CubeCat.one)) lineJ).down
    have hC_pull : C_lineJ = C_lineI.pull (cubeLift f.unop) := by
      have hnat : (C.app (op (CubeCat.prod J.unop CubeCat.one))
          ((fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.motiveCtx a a_tp).map (cubeLift f.unop).op lineI)).down =
          C_lineI.pull (cubeLift f.unop) :=
        congrArg ULift.down (ConcreteCategory.congr_hom (C.naturality (cubeLift f.unop).op) lineI)
      rw [swanJLine_natural a a_tp f.unop x] at hnat
      exact hnat
    have hφJ : (motiveCtxSwanElem a a_tp xJ).1.2 = Face.subst f.unop (motiveCtxSwanElem a a_tp x).1.2 := by
      have hnat_l := swanJLine_natural a a_tp f.unop x
      have ⟨_, _, hcL⟩ := swanJLine_map_components a a_tp (cubeLift f.unop) x
      have ⟨_, _, hcR⟩ := swanJLine_map_components a a_tp (𝟙 (CubeCat.prod J.unop CubeCat.one)) xJ
      have hidR : (fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.motiveCtx a a_tp).map (𝟙 (CubeCat.prod J.unop CubeCat.one)).op lineJ = lineJ :=
        ConcreteCategory.congr_hom ((fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.motiveCtx a a_tp).map_id _) _
      rw [hidR, face_subst_id] at hcR
      have hline_cof : (motiveCtxSwanElem a a_tp ((fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.motiveCtx a a_tp).map (cubeLift f.unop).op (swanJLine a a_tp x))).1.2 =
          (motiveCtxSwanElem a a_tp (swanJLine a a_tp xJ)).1.2 :=
        congrArg (fun p => (motiveCtxSwanElem a a_tp p).1.2) hnat_l
      rw [hcL, hcR] at hline_cof
      have hf1 := congrArg (Face.subst (CubeCat.face1 J.unop)) hline_cof
      rw [face_subst_comp, face_subst_or, face_subst_or, face_subst_comp, face_subst_comp] at hf1
      have hwk_f : (CubeCat.face1 J.unop ≫ cubeLift f.unop) ≫ CubeCat.wk I.unop = f.unop := by
        rw [Category.assoc, cubeLift_wk, ← Category.assoc, CubeCat.face1_wk, Category.id_comp]
      have hf1_eq0L : Face.subst (CubeCat.face1 J.unop ≫ cubeLift f.unop) (Face.eq0 ((CubeCat.snd I.unop CubeCat.one) 0)) = Face.bot := by
        rw [face_subst_eq0]
        have hv : FreeDM.subst (CubeCat.face1 J.unop ≫ cubeLift f.unop) ((CubeCat.snd I.unop CubeCat.one) 0) = FreeDM.top := by
          have hsnd : cubeLift f.unop ≫ CubeCat.snd I.unop CubeCat.one = CubeCat.snd J.unop CubeCat.one := CubeCat.pair_snd ..
          have hp : (CubeCat.face1 J.unop ≫ cubeLift f.unop) ≫ CubeCat.snd I.unop CubeCat.one =
              CubeCat.face1 J.unop ≫ CubeCat.snd J.unop CubeCat.one := by rw [Category.assoc, hsnd]
          calc _ = (CubeCat.face1 J.unop ≫ CubeCat.snd J.unop CubeCat.one) 0 := congrFun hp 0
            _ = FreeDM.top := congrFun (CubeCat.pair_snd (𝟙 J.unop) (CubeCat.toZero J.unop ≫ CubeCat.i1)) 0
        rw [hv]; ext ρ; rfl
      have hf1_eq0R : Face.subst (CubeCat.face1 J.unop) (Face.eq0 ((CubeCat.snd J.unop CubeCat.one) 0)) = Face.bot := by
        rw [face_subst_eq0]
        have hv : FreeDM.subst (CubeCat.face1 J.unop) ((CubeCat.snd J.unop CubeCat.one) 0) = FreeDM.top :=
          congrFun (CubeCat.pair_snd (𝟙 J.unop) (CubeCat.toZero J.unop ≫ CubeCat.i1)) 0
        rw [hv]; ext ρ; rfl
      rw [hwk_f, CubeCat.face1_wk, face_subst_id, hf1_eq0L, hf1_eq0R] at hf1
      ext ρ
      have hρ := congrArg (fun φ : Face J.unop.dim => φ.1 ρ) hf1
      simp only [Face.or, Face.bot, Bool.or_false] at hρ
      exact hρ.symm
    have haux_r : ∀ (X₁ X₂ : FibFam.{v₂} I.unop) (_ : X₁ = X₂) (z : X₁.fam.fiber (𝟙 I.unop)),
        HEq (X₂.fam.restr f.unop (𝟙 I.unop) (cast (congrArg (fun Y : FibFam.{v₂} I.unop => Y.fam.fiber (𝟙 I.unop)) ‹X₁ = X₂›) z))
            (X₁.fam.restr f.unop (𝟙 I.unop) z) := by rintro _ _ rfl _; rfl
    have hC1I : C_lineI.pull (CubeCat.face1 I.unop) = (C.app I x).down := by
      have hCnat' : (C.app I ((fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.motiveCtx a a_tp).map (CubeCat.face1 I.unop).op lineI)).down =
          C_lineI.pull (CubeCat.face1 I.unop) :=
        congrArg ULift.down (ConcreteCategory.congr_hom (C.naturality (CubeCat.face1 I.unop).op) lineI)
      rw [← hCnat', swanJLine_face1 a a_tp x]
    change HEq _ ((C.app I x).down.fam.restr f.unop (𝟙 I.unop)
      (cast (congrArg (fun X : FibFam.{v₂} I.unop => X.fam.fiber (𝟙 I.unop)) hC1I) _))
    refine (?_ : HEq _ _).trans (haux_r (C_lineI.pull (CubeCat.face1 I.unop)) (C.app I x).down hC1I _).symm
    refine (?_ : HEq _ _).trans (C_lineI.comp.comp_natural f.unop (𝟙 (CubeCat.prod I.unop CubeCat.one))
      (motiveCtxSwanElem a a_tp x).1.2 _ _ _).symm
    have hcomp_eq : ∀ (X₁ : FibFam.{v₂} (CubeCat.prod J.unop CubeCat.one))
        (g₂ : CubeCat.prod J.unop CubeCat.one ⟶ CubeCat.prod I.unop CubeCat.one)
        (_ : X₁ = C_lineI.pull g₂)
        (φ₁ φ₂ : Face J.unop.dim) (_ : φ₁ = φ₂)
        (t₁ : Tube X₁.fam (𝟙 _) φ₁) (t₂ : Tube C_lineI.fam g₂ φ₂)
        (_ : ∀ {K} (τ : K ⟶ CubeCat.prod J.unop CubeCat.one) (h₁ : (Face.subst (CubeCat.wk J.unop) φ₁).holds τ)
          (h₂ : (Face.subst (CubeCat.wk J.unop) φ₂).holds τ), HEq (t₁.val τ h₁) (t₂.val τ h₂))
        (b₁ : X₁.fam.fiber (CubeCat.face0 J.unop ≫ 𝟙 _)) (b₂ : C_lineI.fam.fiber (CubeCat.face0 J.unop ≫ g₂))
        (_ : HEq b₁ b₂) ha₁ ha₂,
        HEq (X₁.comp.comp (𝟙 _) φ₁ t₁ b₁ ha₁) (C_lineI.comp.comp g₂ φ₂ t₂ b₂ ha₂) := by
      rintro _ g₂ rfl _ _ rfl t₁ t₂ ht b₁ b₂ hb _ _
      have ht' : t₁ = ⟨t₂.val, t₂.nat⟩ := PartialElem.ext fun τ hτ => eq_of_heq (ht τ hτ hτ)
      cases ht'; cases eq_of_heq hb; rfl
    have hC_pull' : C_lineJ = C_lineI.pull (cubeLift f.unop ≫ 𝟙 _) := by rw [Category.comp_id]; exact hC_pull
    refine hcomp_eq C_lineJ (cubeLift f.unop ≫ 𝟙 _) hC_pull' _ _ hφJ _ _ ?_ _ _ ?_ _ _
    · intro K τ h₁ h₂
      dsimp only [Tube.pull]
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have hγ : Γ.map (τ ≫ CubeCat.wk J.unop).op (Γ.map f x.1.1) =
          Γ.map ((τ ≫ cubeLift f.unop) ≫ CubeCat.wk I.unop).op x.1.1 := by
        rw [Category.assoc, cubeLift_wk]
        exact (ConcreteCategory.congr_hom (Γ.map_comp f (τ ≫ CubeCat.wk J.unop).op) x.1.1).symm
      change HEq (c.app (op K) (Γ.map (τ ≫ CubeCat.wk J.unop).op (Γ.map f x.1.1))).down.2 _
      rw [hγ]
    · refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have hC0I : (c.app I x.1.1).down.1 = C_lineI.pull (CubeCat.face0 I.unop) := by
        have hcI : (c.app I x.1.1).down.1 =
            (C.app I ((fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.reflInst a a_tp).app I x.1.1)).down :=
          show ((c ≫ fibUAt.{v₂, max (v₁ + 1) w}.tp).app I x.1.1).down = _ from
            congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app c_tp I) x.1.1)
        have hCnat' : (C.app I ((fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.motiveCtx a a_tp).map (CubeCat.face0 I.unop).op lineI)).down =
            C_lineI.pull (CubeCat.face0 I.unop) :=
          congrArg ULift.down (ConcreteCategory.congr_hom (C.naturality (CubeCat.face0 I.unop).op) lineI)
        rw [hcI, ← swanJLine_face0 a a_tp x, hCnat']
      have haux0 : ∀ (X₁ X₂ : FibFam.{v₂} I.unop) (_ : X₁ = X₂) (z : X₁.fam.fiber (𝟙 I.unop)),
          HEq (X₂.fam.restr f.unop (𝟙 I.unop) (cast (congrArg (fun Y : FibFam.{v₂} I.unop => Y.fam.fiber (𝟙 I.unop)) ‹X₁ = X₂›) z))
              (X₁.fam.restr f.unop (𝟙 I.unop) z) := by rintro _ _ rfl _; rfl
      refine (?_ : HEq _ _).trans (haux0 _ (C_lineI.pull (CubeCat.face0 I.unop)) hC0I _).symm
      have hnat := congrArg ULift.down (ConcreteCategory.congr_hom (c.naturality f) x.1.1)
      have hsnd : ∀ {p q : Σ X : FibFam.{v₂} J.unop, X.fam.fiber (𝟙 J.unop)}, p = q → HEq p.2 q.2 := by
        rintro _ _ rfl; rfl
      exact hsnd hnat

/-- **Strict β-rule (`reflSubst_jElim`)** for ALL fibrant motives `C` at ANY universe level `v₂`! -/
theorem swanJElim_refl {Γ : cSet.{max (v₁ + 1) (v₂ + 1) w}} {A : Γ ⟶ fibUAt.{v₁, max (v₂ + 1) w}.Ty}
    (a : Γ ⟶ fibUAt.{v₁, max (v₂ + 1) w}.Tm) (a_tp : a ≫ fibUAt.{v₁, max (v₂ + 1) w}.tp = A)
    (C : fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.motiveCtx a a_tp ⟶ fibUAt.{v₂, max (v₁ + 1) w}.Ty)
    (c : Γ ⟶ fibUAt.{v₂, max (v₁ + 1) w}.Tm)
    (c_tp : c ≫ fibUAt.{v₂, max (v₁ + 1) w}.tp = fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.reflInst a a_tp ≫ C) :
    fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.reflInst a a_tp ≫ swanJElim a a_tp C c c_tp = c := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro γ
  apply congrArg ULift.up
  dsimp only [swanJElim, NatTrans.comp_app, types_comp_apply]
  have hcI : (C.app I ((fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.reflInst a a_tp).app I γ)).down = (c.app I γ).down.1 :=
    show _ = ((c ≫ fibUAt.{v₂, max (v₁ + 1) w}.tp).app I γ).down from
      (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app c_tp I) γ)).symm
  refine Sigma.ext hcI ?_
  refine (cast_heq _ _).trans ?_
  let x := (fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.reflInst a a_tp).app I γ
  let line := swanJLine a a_tp x
  let C_line := (C.app (op (CubeCat.prod I.unop CubeCat.one)) line).down
  have ⟨hr1, hr2⟩ := reflInst_app_eq a a_tp γ
  have hφ_top : (motiveCtxSwanElem a a_tp x).1.2 = Face.top := by
    have hsw_r : HEq (motiveCtxSwanElem a a_tp x)
        (swanReflElem (A.app I γ).down.fam
          (cast (congrArg (fun X : FibFam.{v₁} I.unop => X.fam.fiber (𝟙 I.unop))
            (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp I) γ)))
            (a.app I γ).down.2)) := (motiveCtxSwanElem_heq a a_tp x).trans hr2
    have haux : ∀ (p₁ p₂ : (fibUAt.{v₁, max (v₂ + 1) w}.ext A).obj I) (_ : p₁ = p₂)
        (s₁ : SwanIdElem (A.app I p₁.1).down.fam
          (cast (congrArg (fun X : FibFam.{v₁} I.unop => X.fam.fiber (𝟙 I.unop))
            (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp I) p₁.1)))
            (a.app I p₁.1).down.2) p₁.2 (𝟙 I.unop))
        (s₂ : SwanIdElem (A.app I p₂.1).down.fam
          (cast (congrArg (fun X : FibFam.{v₁} I.unop => X.fam.fiber (𝟙 I.unop))
            (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp I) p₂.1)))
            (a.app I p₂.1).down.2) p₂.2 (𝟙 I.unop)),
        HEq s₁ s₂ → s₁.1.2 = s₂.1.2 := by
      rintro _ _ rfl _ _ hs; cases eq_of_heq hs; rfl
    exact haux _ _ hr1 _ _ hsw_r
  have hholds : (motiveCtxSwanElem a a_tp x).1.2.holds (𝟙 I.unop) := by
    rw [hφ_top]; exact Face.holds_top _
  refine (heq_of_eq (C_line.fam.restr_id (CubeCat.face1 I.unop ≫ 𝟙 (CubeCat.prod I.unop CubeCat.one)) _)).symm.trans ?_
  refine (heq_of_eq (C_line.comp.comp_face (𝟙 (CubeCat.prod I.unop CubeCat.one))
    (motiveCtxSwanElem a a_tp x).1.2 _ _ _ (𝟙 I.unop) hholds)).trans ?_
  dsimp only [Tube.at1]
  refine (cast_heq _ _).trans ?_
  have hx1 : x.1.1 = γ := congrArg Sigma.fst hr1
  have hγ : Γ.map ((𝟙 I.unop ≫ CubeCat.face1 I.unop) ≫ CubeCat.wk I.unop).op x.1.1 = γ := by
    rw [hx1, Category.id_comp, CubeCat.face1_wk]
    exact ConcreteCategory.congr_hom (Γ.map_id I) γ
  change HEq (c.app I (Γ.map ((𝟙 I.unop ≫ CubeCat.face1 I.unop) ≫ CubeCat.wk I.unop).op x.1.1)).down.2 (c.app I γ).down.2
  rw [hγ]

/-- **Substitution naturality (`jElim_comp`)** for Swan's `J`! -/
theorem swanJElim_comp {Γ Δ : cSet.{max (v₁ + 1) (v₂ + 1) w}} (σ : Δ ⟶ Γ)
    {A : Γ ⟶ fibUAt.{v₁, max (v₂ + 1) w}.Ty} (a : Γ ⟶ fibUAt.{v₁, max (v₂ + 1) w}.Tm)
    (a_tp : a ≫ fibUAt.{v₁, max (v₂ + 1) w}.tp = A)
    (C : fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.motiveCtx a a_tp ⟶ fibUAt.{v₂, max (v₁ + 1) w}.Ty)
    (c : Γ ⟶ fibUAt.{v₂, max (v₁ + 1) w}.Tm)
    (c_tp : c ≫ fibUAt.{v₂, max (v₁ + 1) w}.tp = fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.reflInst a a_tp ≫ C) :
    swanJElim.{v₁, v₂, w} (σ ≫ a) (by rw [Category.assoc, a_tp])
      (fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.motiveSubst σ a a_tp rfl ≫ C) (σ ≫ c)
      (by rw [Category.assoc, c_tp, ← Category.assoc, ← PolymorphicIdIntro.reflInst_comp_motiveSubst, Category.assoc]) =
    fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.motiveSubst σ a a_tp rfl ≫ swanJElim.{v₁, v₂, w} a a_tp C c c_tp := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro x
  apply congrArg ULift.up
  dsimp only [swanJElim, NatTrans.comp_app, types_comp_apply]
  refine Sigma.ext rfl ?_
  let ms := fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.motiveSubst σ a a_tp rfl
  let xΓ := ms.app I x
  have hweq : fibUAt.{v₁, max (v₂ + 1) w}.substWk σ A (σ ≫ A) rfl ≫ fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.weakenId a a_tp =
      fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.weakenId (σ ≫ a) (by rw [Category.assoc, a_tp]) :=
    (fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.weakenId_comp σ a a_tp).symm
  have hms1 : xΓ.1.1 = σ.app I x.1.1 ∧ HEq xΓ.1.2 x.1.2 ∧
      HEq (motiveCtxSwanElem a a_tp xΓ).1.1.1 (motiveCtxSwanElem (σ ≫ a) (by rw [Category.assoc, a_tp]) x).1.1.1 ∧
      (motiveCtxSwanElem a a_tp xΓ).1.2 = (motiveCtxSwanElem (σ ≫ a) (by rw [Category.assoc, a_tp]) x).1.2 := by
    have hdispM := ConcreteCategory.congr_hom
      (NatTrans.congr_app (fibUAt.{v₁, max (v₂ + 1) w}.substWk_disp (fibUAt.{v₁, max (v₂ + 1) w}.substWk σ A (σ ≫ A) rfl)
        (fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.weakenId a a_tp)
        (fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.weakenId (σ ≫ a) (by rw [Category.assoc, a_tp])) hweq) I) x
    have hvarM := ConcreteCategory.congr_hom
      (NatTrans.congr_app (fibUAt.{v₁, max (v₂ + 1) w}.substWk_var (fibUAt.{v₁, max (v₂ + 1) w}.substWk σ A (σ ≫ A) rfl)
        (fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.weakenId a a_tp)
        (fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.weakenId (σ ≫ a) (by rw [Category.assoc, a_tp])) hweq) I) x
    have hdispA := ConcreteCategory.congr_hom
      (NatTrans.congr_app (fibUAt.{v₁, max (v₂ + 1) w}.substWk_disp σ A (σ ≫ A) rfl) I) x.1
    have hvarA := ConcreteCategory.congr_hom
      (NatTrans.congr_app (fibUAt.{v₁, max (v₂ + 1) w}.substWk_var σ A (σ ≫ A) rfl) I) x.1
    have hsnd : ∀ {p q : Σ X : FibFam.{v₁} I.unop, X.fam.fiber (𝟙 I.unop)}, p = q → HEq p.2 q.2 := by
      rintro _ _ rfl; rfl
    have h1 : xΓ.1.1 = σ.app I x.1.1 := (congrArg Sigma.fst hdispM).trans hdispA
    have hdispM' : xΓ.1 = (fibUAt.{v₁, max (v₂ + 1) w}.substWk σ A (σ ≫ A) rfl).app I x.1 := hdispM
    have h2 : HEq xΓ.1.2 x.1.2 := by
      have h : HEq xΓ.1.2 ((fibUAt.{v₁, max (v₂ + 1) w}.substWk σ A (σ ≫ A) rfl).app I x.1).2 := by rw [hdispM']
      exact h.trans (hsnd (congrArg ULift.down hvarA))
    have hsw : HEq (motiveCtxSwanElem a a_tp xΓ) (motiveCtxSwanElem (σ ≫ a) (by rw [Category.assoc, a_tp]) x) :=
      (motiveCtxSwanElem_heq a a_tp xΓ).trans ((hsnd (congrArg ULift.down hvarM)).trans (motiveCtxSwanElem_heq (σ ≫ a) _ x).symm)
    have hproj : ∀ (X₁ X₂ : HSFam.{v₁} I.unop) (_ : X₁ = X₂)
        (u₁ v₁' : X₁.fiber (𝟙 I.unop)) (u₂ v₂' : X₂.fiber (𝟙 I.unop))
        (_ : HEq u₁ u₂) (_ : HEq v₁' v₂')
        (s₁ : SwanIdElem X₁ u₁ v₁' (𝟙 I.unop)) (s₂ : SwanIdElem X₂ u₂ v₂' (𝟙 I.unop)),
        HEq s₁ s₂ → HEq s₁.1.1.1 s₂.1.1.1 ∧ s₁.1.2 = s₂.1.2 := by
      rintro _ _ rfl _ _ _ _ hu hv s₁ s₂ hs
      cases eq_of_heq hu; cases eq_of_heq hv; cases eq_of_heq hs; exact ⟨HEq.rfl, rfl⟩
    have hA_eq : (A.app I xΓ.1.1).down = ((σ ≫ A).app I x.1.1).down := by rw [h1]; rfl
    have ha_eq : HEq
        (cast (congrArg (fun X : FibFam.{v₁} I.unop => X.fam.fiber (𝟙 I.unop))
          (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp I) xΓ.1.1)))
          (a.app I xΓ.1.1).down.2)
        (cast (congrArg (fun X : FibFam.{v₁} I.unop => X.fam.fiber (𝟙 I.unop))
          (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app (by simp [a_tp] : (σ ≫ a) ≫ fibUAt.{v₁, max (v₂ + 1) w}.tp = σ ≫ A) I) x.1.1)))
          ((σ ≫ a).app I x.1.1).down.2) := by
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      rw [h1]; rfl
    have hp := hproj _ _ (congrArg FibFam.fam hA_eq) _ _ _ _ ha_eq h2 _ _ hsw
    exact ⟨h1, h2, hp.1, hp.2⟩
  have hline : ms.app (op (CubeCat.prod I.unop CubeCat.one)) (swanJLine (σ ≫ a) (by rw [Category.assoc, a_tp]) x) =
      swanJLine a a_tp xΓ := by
    let lineL := ms.app (op (CubeCat.prod I.unop CubeCat.one)) (swanJLine (σ ≫ a) (by rw [Category.assoc, a_tp]) x)
    let lineR := swanJLine a a_tp xΓ
    have hdispM := ConcreteCategory.congr_hom
      (NatTrans.congr_app (fibUAt.{v₁, max (v₂ + 1) w}.substWk_disp (fibUAt.{v₁, max (v₂ + 1) w}.substWk σ A (σ ≫ A) rfl)
        (fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.weakenId a a_tp)
        (fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.weakenId (σ ≫ a) (by rw [Category.assoc, a_tp])) hweq)
        (op (CubeCat.prod I.unop CubeCat.one)))
      (swanJLine (σ ≫ a) (by rw [Category.assoc, a_tp]) x)
    have hvarM := ConcreteCategory.congr_hom
      (NatTrans.congr_app (fibUAt.{v₁, max (v₂ + 1) w}.substWk_var (fibUAt.{v₁, max (v₂ + 1) w}.substWk σ A (σ ≫ A) rfl)
        (fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.weakenId a a_tp)
        (fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w}.weakenId (σ ≫ a) (by rw [Category.assoc, a_tp])) hweq)
        (op (CubeCat.prod I.unop CubeCat.one)))
      (swanJLine (σ ≫ a) (by rw [Category.assoc, a_tp]) x)
    have hdispA := ConcreteCategory.congr_hom
      (NatTrans.congr_app (fibUAt.{v₁, max (v₂ + 1) w}.substWk_disp σ A (σ ≫ A) rfl) (op (CubeCat.prod I.unop CubeCat.one)))
      (swanJLine (σ ≫ a) (by rw [Category.assoc, a_tp]) x).1
    have hvarA := ConcreteCategory.congr_hom
      (NatTrans.congr_app (fibUAt.{v₁, max (v₂ + 1) w}.substWk_var σ A (σ ≫ A) rfl) (op (CubeCat.prod I.unop CubeCat.one)))
      (swanJLine (σ ≫ a) (by rw [Category.assoc, a_tp]) x).1
    have hsnd : ∀ {p q : Σ X : FibFam.{v₁} (CubeCat.prod I.unop CubeCat.one), X.fam.fiber (𝟙 _)}, p = q → HEq p.2 q.2 := by
      rintro _ _ rfl; rfl
    have hnatσ : σ.app (op (CubeCat.prod I.unop CubeCat.one)) (Δ.map (CubeCat.wk I.unop).op x.1.1) =
        Γ.map (CubeCat.wk I.unop).op xΓ.1.1 := by
      rw [hms1.1]
      exact ConcreteCategory.congr_hom (σ.naturality (CubeCat.wk I.unop).op) x.1.1
    have hdispM' : lineL.1 = (fibUAt.{v₁, max (v₂ + 1) w}.substWk σ A (σ ≫ A) rfl).app _ (swanJLine (σ ≫ a) (by rw [Category.assoc, a_tp]) x).1 := hdispM
    have hpt : lineL.1 = lineR.1 := by
      refine Sigma.ext ((congrArg Sigma.fst hdispM).trans (hdispA.trans hnatσ)) ?_
      have h : HEq lineL.1.2 ((fibUAt.{v₁, max (v₂ + 1) w}.substWk σ A (σ ≫ A) rfl).app _ (swanJLine (σ ≫ a) (by rw [Category.assoc, a_tp]) x).1).2 := by
        rw [hdispM']
      exact h.trans ((hsnd (congrArg ULift.down hvarA)).trans ((cast_heq _ _).trans (hms1.2.2.1.symm.trans (cast_heq _ _).symm)))
    have htot : HEq (motiveCtxSwanElem a a_tp lineL) (motiveCtxSwanElem a a_tp lineR) := by
      have hswL : HEq (motiveCtxSwanElem a a_tp lineL) (motiveCtxSwanElem (σ ≫ a) (by rw [Category.assoc, a_tp]) (swanJLine (σ ≫ a) (by rw [Category.assoc, a_tp]) x)) :=
        (motiveCtxSwanElem_heq a a_tp lineL).trans ((hsnd (congrArg ULift.down hvarM)).trans (motiveCtxSwanElem_heq (σ ≫ a) _ _).symm)
      have hswR : HEq (motiveCtxSwanElem a a_tp lineR)
          (swanConnElem (A.app I xΓ.1.1).down.fam _ xΓ.1.2 (motiveCtxSwanElem a a_tp xΓ)) :=
        (motiveCtxSwanElem_heq a a_tp lineR).trans (cast_heq _ _)
      have hswL0 : HEq (motiveCtxSwanElem (σ ≫ a) (by rw [Category.assoc, a_tp]) (swanJLine (σ ≫ a) (by rw [Category.assoc, a_tp]) x))
          (swanConnElem ((σ ≫ A).app I x.1.1).down.fam _ x.1.2 (motiveCtxSwanElem (σ ≫ a) (by rw [Category.assoc, a_tp]) x)) :=
        (motiveCtxSwanElem_heq (σ ≫ a) _ _).trans (cast_heq _ _)
      have hA_eq : (A.app I xΓ.1.1).down = ((σ ≫ A).app I x.1.1).down := by rw [hms1.1]; rfl
      have haux : ∀ (X₁ X₂ : HSFam.{v₁} I.unop) (_ : X₁ = X₂)
          (u₁ v₁' : X₁.fiber (𝟙 I.unop)) (u₂ v₂' : X₂.fiber (𝟙 I.unop))
          (_ : HEq u₁ u₂) (_ : HEq v₁' v₂')
          (s₁ : SwanIdElem X₁ u₁ v₁' (𝟙 I.unop)) (s₂ : SwanIdElem X₂ u₂ v₂' (𝟙 I.unop)),
          HEq s₁.1.1.1 s₂.1.1.1 → s₁.1.2 = s₂.1.2 →
          HEq (swanConnElem X₁ u₁ v₁' s₁) (swanConnElem X₂ u₂ v₂' s₂) := by
        rintro _ _ rfl _ _ _ _ hu hv s₁ s₂ hp hc
        cases eq_of_heq hu; cases eq_of_heq hv
        have hs : s₁ = s₂ := SwanIdElem.ext (eq_of_heq hp) hc
        subst hs; rfl
      have ha_eq : HEq
          (cast (congrArg (fun X : FibFam.{v₁} I.unop => X.fam.fiber (𝟙 I.unop))
            (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app (by simp [a_tp] : (σ ≫ a) ≫ fibUAt.{v₁, max (v₂ + 1) w}.tp = σ ≫ A) I) x.1.1)))
            ((σ ≫ a).app I x.1.1).down.2)
          (cast (congrArg (fun X : FibFam.{v₁} I.unop => X.fam.fiber (𝟙 I.unop))
            (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp I) xΓ.1.1)))
            (a.app I xΓ.1.1).down.2) := by
        refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
        rw [hms1.1]; rfl
      exact hswL.trans (hswL0.trans ((haux _ _ (congrArg FibFam.fam hA_eq.symm) _ _ _ _ ha_eq hms1.2.1.symm _ _ hms1.2.2.1.symm hms1.2.2.2.symm).trans hswR.symm))
    refine motiveCtx_ext a a_tp hpt ?_ ?_
    · have haux : ∀ (p₁ p₂ : (fibUAt.{v₁, max (v₂ + 1) w}.ext A).obj (op (CubeCat.prod I.unop CubeCat.one))) (_ : p₁ = p₂)
          (s₁ : SwanIdElem (A.app _ p₁.1).down.fam
            (cast (congrArg (fun X : FibFam.{v₁} _ => X.fam.fiber (𝟙 _))
              (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp _) p₁.1)))
              (a.app _ p₁.1).down.2) p₁.2 (𝟙 _))
          (s₂ : SwanIdElem (A.app _ p₂.1).down.fam
            (cast (congrArg (fun X : FibFam.{v₁} _ => X.fam.fiber (𝟙 _))
              (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp _) p₂.1)))
              (a.app _ p₂.1).down.2) p₂.2 (𝟙 _)),
          HEq s₁ s₂ → HEq s₁.1.1.1 s₂.1.1.1 := by
        rintro _ _ rfl _ _ hs; cases eq_of_heq hs; rfl
      exact haux _ _ hpt _ _ htot
    · have haux : ∀ (p₁ p₂ : (fibUAt.{v₁, max (v₂ + 1) w}.ext A).obj (op (CubeCat.prod I.unop CubeCat.one))) (_ : p₁ = p₂)
          (s₁ : SwanIdElem (A.app _ p₁.1).down.fam
            (cast (congrArg (fun X : FibFam.{v₁} _ => X.fam.fiber (𝟙 _))
              (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp _) p₁.1)))
              (a.app _ p₁.1).down.2) p₁.2 (𝟙 _))
          (s₂ : SwanIdElem (A.app _ p₂.1).down.fam
            (cast (congrArg (fun X : FibFam.{v₁} _ => X.fam.fiber (𝟙 _))
              (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a_tp _) p₂.1)))
              (a.app _ p₂.1).down.2) p₂.2 (𝟙 _)),
          HEq s₁ s₂ → s₁.1.2 = s₂.1.2 := by
        rintro _ _ rfl _ _ hs; cases eq_of_heq hs; rfl
      exact haux _ _ hpt _ _ htot
  refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
  have hC_eq : ((ms ≫ C).app (op (CubeCat.prod I.unop CubeCat.one)) (swanJLine (σ ≫ a) (by rw [Category.assoc, a_tp]) x)).down =
      (C.app (op (CubeCat.prod I.unop CubeCat.one)) (swanJLine a a_tp xΓ)).down := by
    change (C.app _ (ms.app _ (swanJLine (σ ≫ a) (by rw [Category.assoc, a_tp]) x))).down = _
    rw [hline]
  have hcomp_eq : ∀ (X₁ X₂ : FibFam.{v₂} (CubeCat.prod I.unop CubeCat.one)) (_ : X₁ = X₂)
      (φ₁ φ₂ : Face I.unop.dim) (_ : φ₁ = φ₂)
      (t₁ : Tube X₁.fam (𝟙 _) φ₁) (t₂ : Tube X₂.fam (𝟙 _) φ₂)
      (_ : ∀ {K} (τ : K ⟶ CubeCat.prod I.unop CubeCat.one) (h₁ : (Face.subst (CubeCat.wk I.unop) φ₁).holds τ)
        (h₂ : (Face.subst (CubeCat.wk I.unop) φ₂).holds τ), HEq (t₁.val τ h₁) (t₂.val τ h₂))
      (b₁ : X₁.fam.fiber (CubeCat.face0 I.unop ≫ 𝟙 _)) (b₂ : X₂.fam.fiber (CubeCat.face0 I.unop ≫ 𝟙 _))
      (_ : HEq b₁ b₂) ha₁ ha₂,
      HEq (X₁.comp.comp (𝟙 _) φ₁ t₁ b₁ ha₁) (X₂.comp.comp (𝟙 _) φ₂ t₂ b₂ ha₂) := by
    rintro _ _ rfl _ _ rfl t₁ t₂ ht b₁ b₂ hb _ _
    have ht' : t₁ = t₂ := PartialElem.ext fun τ hτ => eq_of_heq (ht τ hτ hτ)
    cases ht'; cases eq_of_heq hb; rfl
  refine hcomp_eq _ _ hC_eq _ _ hms1.2.2.2.symm _ _ ?_ _ _ ?_ _ _
  · intro K τ h₁ h₂
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have hnatσ : σ.app (op K) (Δ.map (τ ≫ CubeCat.wk I.unop).op x.1.1) =
        Γ.map (τ ≫ CubeCat.wk I.unop).op xΓ.1.1 := by
      rw [hms1.1]
      exact ConcreteCategory.congr_hom (σ.naturality (τ ≫ CubeCat.wk I.unop).op) x.1.1
    change HEq (c.app (op K) (σ.app (op K) (Δ.map (τ ≫ CubeCat.wk I.unop).op x.1.1))).down.2
      (c.app (op K) (Γ.map (τ ≫ CubeCat.wk I.unop).op xΓ.1.1)).down.2
    rw [hnatσ]
  · refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    change HEq (c.app I (σ.app I x.1.1)).down.2 (c.app I xΓ.1.1).down.2
    rw [hms1.1]

/-- **`PolymorphicIdElim`** on `fibUAt` via Swan's strict identity type! -/
def fibUAt_polyIdElim :
    PolymorphicIdElim fibUAt_polyIdIntro.{v₁, max (v₂ + 1) w} fibUAt.{v₂, max (v₁ + 1) w} where
  jElim a a_tp C c c_tp := swanJElim.{v₁, v₂, w} a a_tp C c c_tp
  jElim_comp {Γ Δ} σ {A} a a_tp C c c_tp := swanJElim_comp.{v₁, v₂, w} σ a a_tp C c c_tp
  jElim_tp a a_tp C c c_tp := by
    apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro x
    change ULift.up (C.app I x).down = C.app I x
    rfl
  reflSubst_jElim a a_tp C c c_tp := swanJElim_refl.{v₁, v₂, w} a a_tp C c c_tp

end SwanIdElim

/-! ## 3. `IdSeq` Instance on `cubicalUHomSeq` -/

/-- **`IdSeq` instance on `cubicalUHomSeq`** (all levels `i, j ∈ {0, 1, 2, 3}`,
    with strict Paulin–Mohring `J` computation for all fibrant motives)! -/
instance cubicalIdSeq : cubicalUHomSeq.IdSeq where
  idIntro i hi := match i with
    | 0 => fibUAt_polyIdIntro.{0, 4}
    | 1 => fibUAt_polyIdIntro.{1, 4}
    | 2 => fibUAt_polyIdIntro.{2, 4}
    | 3 => fibUAt_polyIdIntro.{3, 4}
    | _ + 4 => False.elim (by dsimp [cubicalUHomSeq] at hi; omega)
  idElim i j hi hj := match i, j with
    | 0, 0 => fibUAt_polyIdElim.{0, 0, 4}
    | 0, 1 => fibUAt_polyIdElim.{0, 1, 4}
    | 0, 2 => fibUAt_polyIdElim.{0, 2, 4}
    | 0, 3 => fibUAt_polyIdElim.{0, 3, 4}
    | 1, 0 => fibUAt_polyIdElim.{1, 0, 4}
    | 1, 1 => fibUAt_polyIdElim.{1, 1, 4}
    | 1, 2 => fibUAt_polyIdElim.{1, 2, 4}
    | 1, 3 => fibUAt_polyIdElim.{1, 3, 4}
    | 2, 0 => fibUAt_polyIdElim.{2, 0, 4}
    | 2, 1 => fibUAt_polyIdElim.{2, 1, 4}
    | 2, 2 => fibUAt_polyIdElim.{2, 2, 4}
    | 2, 3 => fibUAt_polyIdElim.{2, 3, 4}
    | 3, 0 => fibUAt_polyIdElim.{3, 0, 4}
    | 3, 1 => fibUAt_polyIdElim.{3, 1, 4}
    | 3, 2 => fibUAt_polyIdElim.{3, 2, 4}
    | 3, 3 => fibUAt_polyIdElim.{3, 3, 4}
    | _ + 4, _ => False.elim (by dsimp [cubicalUHomSeq] at hi; omega)
    | _, _ + 4 => False.elim (by dsimp [cubicalUHomSeq] at hj; omega)

end

end Cubical
