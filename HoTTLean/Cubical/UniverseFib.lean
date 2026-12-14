module

public import HoTTLean.Cubical.CoeEquiv
public import HoTTLean.Model.Unstructured.UHom

/-!
# Universe Fibrancy & Cumulative Cubical `UHomSeq` (`HoTTLean.Cubical.UniverseFib`)

Constructs:
1. **Strictified CCHM `Glue` (`strictGlueFam`)**: replaces `GlueElem D σ` with `D.tfiber σ h` on `φ`
   and a `Subtype`-based glued fiber off `φ`, preserving Kan composition (`CompStruct`) so that:
   - on `φ`, `(strictGlueFam D).pull σ = T σ hσ` **strictly** (both `fam` and `comp`, via
     `pshGlueFam_comp_face_of_holds`), and
   - `strictGlueFam` is **strictly natural** under base change `f : K ⟶ J`!
2. **Fibrancy of the cubical universe (`univFibFam.{u} I : FibFam.{u + 1} I`)**: equips the
   Hofmann–Streicher universe family `univHSFam.{u} I` (fiber `FibFam.{u} J`) with a uniform CCHM
   Kan composition structure via `strictGlueFam` + `coeBackEquiv`.
3. **Ambient-polymorphic fibrant universe `fibUAt.{v, w} : UnstructuredUniverse cSet.{max (v + 1) w}`**,
   universe lifting `FibFam.ulift`, Russell universe embeddings `fibUAt_uHom`, and the cumulative
   4-level cubical universe sequence **`cubicalUHomSeq : UHomSeq cSet.{4}`**!
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Model Model.UnstructuredUniverse

namespace Cubical

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe u v w

/-! ## 1. Strictified CCHM `Glue` Family (`strictGlueFam`) -/

section StrictGlue

/-- Off-face `Subtype` fiber of `StrictGlueFiber`, isomorphic to `GlueElem D σ`. -/
abbrev StrictGlueOffFiber {J : CubeCat} {B : FibFam.{u} J} {φ : Face J.dim}
    (D : GlueData B φ) {L : CubeCat} (σ : L ⟶ J) : Type u :=
  { p : B.fam.fiber σ × (∀ {M : CubeCat} (τ : M ⟶ L) (hτ : φ.holds (τ ≫ σ)), D.tfiber (τ ≫ σ) hτ) //
    (∀ {N M : CubeCat} (h : N ⟶ M) (τ : M ⟶ L) (hτ : φ.holds (τ ≫ σ)),
      D.trestr h (τ ≫ σ) hτ (p.2 τ hτ) = p.2 (h ≫ τ) (Face.holds_comp h hτ)) ∧
    (∀ {M : CubeCat} (τ : M ⟶ L) (hτ : φ.holds (τ ≫ σ)),
      D.emap (τ ≫ σ) hτ (p.2 τ hτ) = B.fam.restr τ σ p.1) }

/-- `Subtype`-based strictified Glue fiber over `σ : L ⟶ J`:
    - when `φ.holds σ`, literally `D.tfiber σ h` (so restriction to `φ` is strict!),
    - otherwise, `StrictGlueOffFiber D σ` (so pullback naturality is strict!). -/
abbrev StrictGlueFiber {J : CubeCat} {B : FibFam.{u} J} {φ : Face J.dim}
    (D : GlueData B φ) {L : CubeCat} (σ : L ⟶ J) : Type u :=
  if h : (Face.subst σ φ).1 (fun _ => .mid) = true then
    D.tfiber σ ((Face.eq_top_iff_mid _).mpr h)
  else
    StrictGlueOffFiber D σ

/-- Map from `StrictGlueFiber D σ` to `GlueElem D σ`. -/
def strictToGlue {J : CubeCat} {B : FibFam.{u} J} {φ : Face J.dim}
    (D : GlueData B φ) {L : CubeCat} (σ : L ⟶ J) (x : StrictGlueFiber D σ) : GlueElem D σ :=
  if h : (Face.subst σ φ).1 (fun _ => .mid) = true then
    glueOfFace D σ ((Face.eq_top_iff_mid _).mpr h)
      (cast (show StrictGlueFiber D σ = D.tfiber σ ((Face.eq_top_iff_mid _).mpr h) by
        dsimp only [StrictGlueFiber]; simp [h]) x)
  else
    let p : StrictGlueOffFiber D σ :=
      cast (show StrictGlueFiber D σ = StrictGlueOffFiber D σ by
        dsimp only [StrictGlueFiber]; simp [h]) x
    { base := p.1.1
      face := p.1.2
      face_nat := p.2.1
      coh := p.2.2 }

/-- Map from `GlueElem D σ` to `StrictGlueFiber D σ`. -/
def glueToStrict {J : CubeCat} {B : FibFam.{u} J} {φ : Face J.dim}
    (D : GlueData B φ) {L : CubeCat} (σ : L ⟶ J) (y : GlueElem D σ) : StrictGlueFiber D σ :=
  if h : (Face.subst σ φ).1 (fun _ => .mid) = true then
    cast (show D.tfiber σ ((Face.eq_top_iff_mid _).mpr h) = StrictGlueFiber D σ by
      dsimp only [StrictGlueFiber]; simp [h])
      (y.face (𝟙 L) (by rw [Category.id_comp]; exact (Face.eq_top_iff_mid _).mpr h))
  else
    cast (show StrictGlueOffFiber D σ = StrictGlueFiber D σ by
      dsimp only [StrictGlueFiber]; simp [h])
      (⟨(y.base, y.face), y.face_nat, y.coh⟩ : StrictGlueOffFiber D σ)

theorem strictToGlue_glueToStrict {J : CubeCat} {B : FibFam.{u} J} {φ : Face J.dim}
    (D : GlueData B φ) {L : CubeCat} (σ : L ⟶ J) (y : GlueElem D σ) :
    strictToGlue D σ (glueToStrict D σ y) = y := by
  dsimp only [strictToGlue, glueToStrict]
  split_ifs with h
  · simp only [cast_cast, cast_eq]
    exact glueOfFace_eta D σ ((Face.eq_top_iff_mid _).mpr h) y
  · rcases y with ⟨b, f, fn, c⟩
    simp only [cast_cast, cast_eq]

theorem glueToStrict_strictToGlue {J : CubeCat} {B : FibFam.{u} J} {φ : Face J.dim}
    (D : GlueData B φ) {L : CubeCat} (σ : L ⟶ J) (x : StrictGlueFiber D σ) :
    glueToStrict D σ (strictToGlue D σ x) = x := by
  dsimp only [strictToGlue, glueToStrict]
  by_cases h : (Face.subst σ φ).1 (fun _ => .mid) = true
  · simp only [h, ↓reduceDIte]
    dsimp only [glueOfFace]
    rw [D.trestr_id]
    have hcast : ∀ {α β : Type u} (heq₁ : α = β) (heq₂ : β = α) (a : α), cast heq₂ (cast heq₁ a) = a := by
      rintro _ _ rfl _ _; rfl
    exact hcast _ _ x
  · simp only [h]
    have hcast : ∀ {α β : Type u} (heq₁ : α = β) (heq₂ : β = α) (a : α), cast heq₂ (cast heq₁ a) = a := by
      rintro _ _ rfl _ _; rfl
    exact hcast _ _ x

/-- Strictified Glue presheaf family `strictGlueHSFam D : HSFam.{u} J`. -/
def strictGlueHSFam {J : CubeCat} {B : FibFam.{u} J} {φ : Face J.dim}
    (D : GlueData B φ) : HSFam.{u} J where
  fiber σ := StrictGlueFiber D σ
  restr f σ x := glueToStrict D (f ≫ σ) ((pshGlueFam D).restr f σ (strictToGlue D σ x))
  restr_id σ x :=
    (congrArg (glueToStrict D σ) ((pshGlueFam D).restr_id σ (strictToGlue D σ x))).trans
      (glueToStrict_strictToGlue D σ x)
  restr_comp h f σ x := by
    refine (congrArg (glueToStrict D ((h ≫ f) ≫ σ)) ((pshGlueFam D).restr_comp h f σ (strictToGlue D σ x))).trans ?_
    rw [strictToGlue_glueToStrict]
    rfl

theorem strictToGlue_restr {J M L : CubeCat} {B : FibFam.{u} J} {φ : Face J.dim}
    (D : GlueData B φ) (f : M ⟶ L) (σ : L ⟶ J) (x : StrictGlueFiber D σ) :
    strictToGlue D (f ≫ σ) ((strictGlueHSFam D).restr f σ x) =
      (pshGlueFam D).restr f σ (strictToGlue D σ x) :=
  strictToGlue_glueToStrict D (f ≫ σ) _

theorem glueToStrict_restr {J M L : CubeCat} {B : FibFam.{u} J} {φ : Face J.dim}
    (D : GlueData B φ) (f : M ⟶ L) (σ : L ⟶ J) (y : GlueElem D σ) :
    (strictGlueHSFam D).restr f σ (glueToStrict D σ y) =
      glueToStrict D (f ≫ σ) ((pshGlueFam D).restr f σ y) := by
  dsimp only [strictGlueHSFam]
  rw [strictToGlue_glueToStrict]

/-- Transported Kan composition structure on `strictGlueHSFam D`. -/
def strictGlueComp {J : CubeCat} {B : FibFam.{u} J} {φ : Face J.dim}
    (D : GlueData B φ) : CompStruct (strictGlueHSFam D) where
  comp {L} g ψ u base hagree :=
    let uG : Tube (pshGlueFam D) g ψ :=
      { val := fun τ hτ => strictToGlue D (τ ≫ g) (u.val τ hτ)
        nat := fun h τ hτ => by
          rw [← strictToGlue_restr D h (τ ≫ g) (u.val τ hτ), u.nat h τ hτ]; rfl }
    let baseG : GlueElem D (CubeCat.face0 L ≫ g) := strictToGlue D (CubeCat.face0 L ≫ g) base
    let hagreeG : ∀ {M : CubeCat} (τ : M ⟶ L) (hτ : ψ.holds τ),
        (pshGlueFam D).restr τ (CubeCat.face0 L ≫ g) baseG = uG.at0.val τ hτ := fun τ hτ => by
      rw [← strictToGlue_restr D τ (CubeCat.face0 L ≫ g) base, hagree τ hτ]; rfl
    glueToStrict D (CubeCat.face1 L ≫ g) ((pshGlueFam_comp D).comp g ψ uG baseG hagreeG)
  comp_face {L} g ψ u base hagree {M} σ hσ := by
    rw [glueToStrict_restr, (pshGlueFam_comp D).comp_face g ψ _ _ _ σ hσ]
    exact glueToStrict_strictToGlue D _ _
  comp_natural {M L} f g ψ u base hagree := by
    have h1 : f ≫ CubeCat.face1 L ≫ g = CubeCat.face1 M ≫ cubeLift f ≫ g := by
      rw [← Category.assoc, ← Category.assoc, face1_cubeLift_eq]
    have hf0 : f ≫ CubeCat.face0 L ≫ g = CubeCat.face0 M ≫ cubeLift f ≫ g := by
      rw [← Category.assoc, ← Category.assoc, face0_cubeLift_eq]
    have hnatG := (pshGlueFam_comp D).comp_natural f g ψ
      { val := fun τ hτ => strictToGlue D (τ ≫ g) (u.val τ hτ)
        nat := fun h τ hτ => by rw [← strictToGlue_restr D h (τ ≫ g) (u.val τ hτ), u.nat h τ hτ]; rfl }
      (strictToGlue D (CubeCat.face0 L ≫ g) base)
      (fun τ hτ => by rw [← strictToGlue_restr D τ (CubeCat.face0 L ≫ g) base, hagree τ hτ]; rfl)
    rw [glueToStrict_restr]
    have hglue_heq : ∀ {σ₁ σ₂ : M ⟶ J} (hσ : σ₁ = σ₂) (y₁ : GlueElem D σ₁) (y₂ : GlueElem D σ₂),
        HEq y₁ y₂ → HEq (glueToStrict D σ₁ y₁) (glueToStrict D σ₂ y₂) := by
      rintro _ _ rfl _ _ hy; cases eq_of_heq hy; rfl
    refine hglue_heq h1 _ _ (hnatG.trans (heq_of_eq ?_))
    have hbase_cast : ∀ {σ₁ σ₂ : M ⟶ J} (hσ : σ₁ = σ₂) (x : StrictGlueFiber D σ₁),
        strictToGlue D σ₂ (cast (congrArg (StrictGlueFiber D) hσ) x) =
          cast (congrArg (GlueElem D) hσ) (strictToGlue D σ₁ x) := by
      rintro _ _ rfl _; rfl
    have hbase_eq : cast (congrArg (pshGlueFam D).fiber hf0) ((pshGlueFam D).restr f (CubeCat.face0 L ≫ g) (strictToGlue D _ base)) =
        strictToGlue D (CubeCat.face0 M ≫ cubeLift f ≫ g)
          (cast (congrArg (strictGlueHSFam D).fiber hf0) ((strictGlueHSFam D).restr f (CubeCat.face0 L ≫ g) base)) := by
      rw [← strictToGlue_restr D f (CubeCat.face0 L ≫ g) base, hbase_cast hf0]
    have hcomp_eq : ∀ (t₁ t₂ : Tube (pshGlueFam D) (cubeLift f ≫ g) (Face.subst f ψ))
        (b₁ b₂ : GlueElem D (CubeCat.face0 M ≫ cubeLift f ≫ g)), t₁ = t₂ → b₁ = b₂ →
        ∀ ha₁ ha₂, (pshGlueFam_comp D).comp (cubeLift f ≫ g) (Face.subst f ψ) t₁ b₁ ha₁ =
          (pshGlueFam_comp D).comp (cubeLift f ≫ g) (Face.subst f ψ) t₂ b₂ ha₂ := by
      rintro _ _ _ _ rfl rfl _ _; rfl
    exact hcomp_eq _ _ _ _ (PartialElem.ext fun _ _ => rfl) hbase_eq _ _

/-- Strictified fibrant Glue family `strictGlueFam D : FibFam.{u} J`! -/
def strictGlueFam {J : CubeCat} {B : FibFam.{u} J} {φ : Face J.dim}
    (D : GlueData B φ) : FibFam.{u} J where
  fam := strictGlueHSFam D
  comp := strictGlueComp D

/-- **Strict Face Alignment**: when `φ.holds σ`, `(strictGlueFam D).pull σ` strictly equals
    `⟨D.toHSFam σ hσ, D.tcomp σ hσ⟩` (both underlying `HSFam` AND `CompStruct`)! -/
theorem strictGlueFam_pull_of_holds {K J : CubeCat} {B : FibFam.{u} J} {φ : Face J.dim}
    (D : GlueData B φ) (σ : K ⟶ J) (hσ : φ.holds σ) :
    (strictGlueFam D).pull σ = ⟨D.toHSFam σ hσ, D.tcomp σ hσ⟩ := by
  have hfam : (strictGlueHSFam D).pull σ = D.toHSFam σ hσ := by
    refine HSFam.ext (fun {L} τ => ?_) (fun {M L} f τ x y hxy => ?_)
    · dsimp only [HSFam.pull, strictGlueHSFam, StrictGlueFiber, GlueData.toHSFam]
      simp [(Face.eq_top_iff_mid _).mp (Face.holds_comp τ hσ)]
    · have hτ : (Face.subst (τ ≫ σ) φ).1 (fun _ => .mid) = true :=
        (Face.eq_top_iff_mid _).mp (Face.holds_comp τ hσ)
      have hfτ : (Face.subst (f ≫ τ ≫ σ) φ).1 (fun _ => .mid) = true :=
        (Face.eq_top_iff_mid _).mp (Face.holds_comp (f ≫ τ) hσ)
      dsimp only [HSFam.pull, strictGlueHSFam, glueToStrict, strictToGlue, GlueData.toHSFam]
      simp only [hτ, hfτ, ↓reduceDIte]
      refine (cast_heq _ _).trans ?_
      dsimp only [pshGlueFam, GlueElem.restr, glueOfFace]
      have hcast_x : HEq (cast (show StrictGlueFiber D (τ ≫ σ) = D.tfiber (τ ≫ σ) ((Face.eq_top_iff_mid _).mpr hτ) by
          dsimp only [StrictGlueFiber]; simp [hτ]) x) y :=
        (cast_heq _ _).trans hxy
      rw [eq_of_heq hcast_x]
      have h1 : ∀ (k : M ⟶ L), k = f → HEq (D.trestr k (τ ≫ σ) ((Face.eq_top_iff_mid _).mpr hτ) y)
          (D.trestr f (τ ≫ σ) ((Face.eq_top_iff_mid _).mpr hτ) y) := by rintro _ rfl; rfl
      exact h1 (𝟙 M ≫ f) (Category.id_comp f)
  have hfib_ext : ∀ (X Y : FibFam.{u} K) (hF : X.fam = Y.fam),
      (∀ {L} (g : CubeCat.prod L CubeCat.one ⟶ K) (ψ : Face L.dim)
        (u₁ : Tube X.fam g ψ) (u₂ : Tube Y.fam g ψ) (_hu : HEq u₁ u₂)
        (b₁ : X.fam.fiber (CubeCat.face0 L ≫ g)) (b₂ : Y.fam.fiber (CubeCat.face0 L ≫ g)) (_hb : HEq b₁ b₂)
        ha₁ ha₂, HEq (X.comp.comp g ψ u₁ b₁ ha₁) (Y.comp.comp g ψ u₂ b₂ ha₂)) → X = Y := by
    rintro ⟨F₁, c₁⟩ ⟨F₂, c₂⟩ rfl hc
    congr; rcases c₁ with ⟨f₁, _, _⟩; rcases c₂ with ⟨f₂, _, _⟩
    congr; funext L g ψ u b ha; exact eq_of_heq (hc g ψ u u HEq.rfl b b HEq.rfl ha ha)
  refine hfib_ext _ _ hfam ?_
  intro L g ψ u₁ u₂ hu base₁ base₂ hbase hagree₁ hagree₂
  have hφg : φ.holds (g ≫ σ) := Face.holds_comp g hσ
  have hφ1 : (Face.subst (CubeCat.face1 L ≫ g ≫ σ) φ).1 (fun _ => .mid) = true :=
    (Face.eq_top_iff_mid _).mp (Face.holds_comp (CubeCat.face1 L) hφg)
  dsimp only [strictGlueFam, FibFam.pull, CompStruct.pull, strictGlueComp, glueToStrict]
  simp only [hφ1, ↓reduceDIte]
  refine (cast_heq _ _).trans ?_
  have hface := pshGlueFam_comp_face_of_holds D (g ≫ σ) hφg ψ
    { val := fun τ hτ => strictToGlue D (τ ≫ g ≫ σ) (u₁.val τ hτ)
      nat := fun h τ hτ => (strictToGlue_restr D h (τ ≫ g ≫ σ) (u₁.val τ hτ)).symm.trans
        (congrArg (strictToGlue D ((h ≫ τ) ≫ g ≫ σ)) (u₁.nat h τ hτ)) }
    (strictToGlue D (CubeCat.face0 L ≫ g ≫ σ) base₁)
    (fun τ hτ => (strictToGlue_restr D τ (CubeCat.face0 L ≫ g ≫ σ) base₁).symm.trans
      (congrArg (strictToGlue D (τ ≫ CubeCat.face0 L ≫ g ≫ σ)) (hagree₁ τ hτ)))
  refine (heq_of_eq hface).trans ?_
  have hpull_comp : (D.tcomp σ hσ).pull g = D.tcomp (g ≫ σ) hφg := D.tcomp_natural g σ hσ
  have hcomp_eq : ∀ (c₁ c₂ : CompStruct (D.toHSFam (g ≫ σ) hφg)), c₁ = c₂ →
      ∀ (t₁ t₂ : Tube (D.toHSFam (g ≫ σ) hφg) (𝟙 (CubeCat.prod L CubeCat.one)) ψ)
        (b₁ b₂ : (D.toHSFam (g ≫ σ) hφg).fiber (CubeCat.face0 L ≫ 𝟙 (CubeCat.prod L CubeCat.one)))
        (ha₁ ha₂),
        (∀ {M} (τ : M ⟶ CubeCat.prod L CubeCat.one) (hτ : (Face.subst (CubeCat.wk L) ψ).holds τ),
          t₁.val τ hτ = t₂.val τ hτ) →
        b₁ = b₂ →
        c₁.comp (𝟙 (CubeCat.prod L CubeCat.one)) ψ t₁ b₁ ha₁ =
        c₂.comp (𝟙 (CubeCat.prod L CubeCat.one)) ψ t₂ b₂ ha₂ := by
    rintro _ _ rfl t₁ t₂ b₁ b₂ ha₁ ha₂ ht hb
    subst hb
    have : t₁ = t₂ := PartialElem.ext fun τ hτ => ht τ hτ
    subst this; rfl
  refine (heq_of_eq (hcomp_eq (D.tcomp (g ≫ σ) hφg) ((D.tcomp σ hσ).pull g) hpull_comp.symm _
    { val := fun τ hτ => u₂.val τ hτ
      nat := fun h τ hτ => u₂.nat h τ hτ }
    _ base₂ _ hagree₂ ?_ ?_)).trans (by
      have hid : 𝟙 (CubeCat.prod L CubeCat.one) ≫ g = g := Category.id_comp g
      have h2 : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ K), g₁ = g₂ →
          ∀ (t₁ : Tube (D.toHSFam σ hσ) g₁ ψ) (t₂ : Tube (D.toHSFam σ hσ) g₂ ψ),
          (∀ {M} (τ : M ⟶ CubeCat.prod L CubeCat.one) (hτ : (Face.subst (CubeCat.wk L) ψ).holds τ),
            HEq (t₁.val τ hτ) (t₂.val τ hτ)) →
          ∀ (b₁ : (D.toHSFam σ hσ).fiber (CubeCat.face0 L ≫ g₁))
            (b₂ : (D.toHSFam σ hσ).fiber (CubeCat.face0 L ≫ g₂)), HEq b₁ b₂ →
          ∀ ha₁ ha₂, HEq ((D.tcomp σ hσ).comp g₁ ψ t₁ b₁ ha₁) ((D.tcomp σ hσ).comp g₂ ψ t₂ b₂ ha₂) := by
        rintro _ _ rfl t₁ t₂ ht _ _ hb ha₁ ha₂
        cases eq_of_heq hb
        have : t₁ = t₂ := PartialElem.ext fun τ hτ => eq_of_heq (ht τ hτ)
        subst this; rfl
      exact h2 _ _ hid _ u₂ (fun _ _ => HEq.rfl) _ base₂ HEq.rfl _ hagree₂)
  · intro M τ hτ
    have hτφ : (Face.subst (τ ≫ g ≫ σ) φ).1 (fun _ => .mid) = true :=
      (Face.eq_top_iff_mid _).mp (Face.holds_comp τ hφg)
    dsimp only [strictToGlue]
    simp only [hτφ, ↓reduceDIte, glueOfFace]
    rw [D.trestr_id]
    have hval : ∀ {F₁ F₂ : HSFam.{u} K} (hF : F₁ = F₂) (t₁ : Tube F₁ g ψ) (t₂ : Tube F₂ g ψ),
        HEq t₁ t₂ → HEq (t₁.val τ hτ) (t₂.val τ hτ) := by
      rintro _ _ rfl _ _ ht; cases eq_of_heq ht; rfl
    exact eq_of_heq ((cast_heq _ _).trans (hval hfam u₁ u₂ hu))
  · have h0φ : (Face.subst (CubeCat.face0 L ≫ g ≫ σ) φ).1 (fun _ => .mid) = true :=
      (Face.eq_top_iff_mid _).mp (Face.holds_comp (CubeCat.face0 L) hφg)
    dsimp only [strictToGlue]
    simp only [h0φ, ↓reduceDIte, glueOfFace]
    rw [D.trestr_id]
    exact eq_of_heq ((cast_heq _ _).trans hbase)

end StrictGlue

/-! ## 2. Fibrancy of the Cubical Universe (`univFibFam`) -/

/-- The Hofmann–Streicher universe presheaf family `univHSFam.{u} I : HSFam.{u + 1} I`
    whose fiber over any `g : J ⟶ I` is `FibFam.{u} J`. -/
def univHSFam (I : CubeCat) : HSFam.{u + 1} I where
  fiber {J} _ := FibFam.{u} J
  restr f _ A := A.pull f
  restr_id _ _ := rfl
  restr_comp _ _ _ _ := rfl

def univTransportExtend {L : CubeCat} {F₁ F₂ B' : HSFam.{u} L}
    {m₁ : FamMap F₁ B'} {m₂ : FamMap F₂ B'} (_hF : F₁ = F₂) (_hm : HEq m₁ m₂)
    (b : B'.fiber (𝟙 L)) (ψ : Face L.dim)
    (f : PartialFiber F₂ B' m₂ (𝟙 L) b ψ → FiberElem F₂ B' m₂ (𝟙 L) b)
    (pf : PartialFiber F₁ B' m₁ (𝟙 L) b ψ) : FiberElem F₁ B' m₁ (𝟙 L) b := by
  subst _hF; cases eq_of_heq _hm; exact f pf

theorem univTransportExtend_heq {L : CubeCat} {A₁ A₂ : FibFam.{u} L} {B' : FibFam.{u} L}
    (_hA : A₁ = A₂) (e₁ : CubicalEquiv A₁ B') (e₂ : CubicalEquiv A₂ B') (_he : HEq e₁ e₂)
    {F₁ F₂ : HSFam.{u} L} {m₁ : FamMap F₁ B'.fam} {m₂ : FamMap F₂ B'.fam}
    (hF₁ : F₁ = A₁.fam) (hm₁ : HEq m₁ e₁.toMap) (hF₂ : F₂ = A₂.fam) (hm₂ : HEq m₂ e₂.toMap)
    (b : B'.fam.fiber (𝟙 L)) (ψ : Face L.dim)
    (u₁ : PartialFiber F₁ B'.fam m₁ (𝟙 L) b ψ) (u₂ : PartialFiber F₂ B'.fam m₂ (𝟙 L) b ψ) (_hu : HEq u₁ u₂) :
    HEq (univTransportExtend hF₁ hm₁ b ψ (e₁.extend (𝟙 L) b ψ) u₁)
        (univTransportExtend hF₂ hm₂ b ψ (e₂.extend (𝟙 L) b ψ) u₂) := by
  subst _hA; subst hF₁; subst hF₂
  cases eq_of_heq _he; cases eq_of_heq hm₁; cases eq_of_heq hm₂; cases eq_of_heq _hu; rfl

/-- Helper: given a Kan composition problem `(g, φ, u, B, hagree)` in `univHSFam.{u} I` over `J`,
    extracts the equivalence `u.at1(σ) ≃ B|_σ` via `coeBackEquiv`. -/
def univEquivAt {I J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (φ : Face J.dim)
    (u : Tube (univHSFam.{u} I) g φ) (B : FibFam.{u} J)
    (hagree : ∀ {L : CubeCat} (σ : L ⟶ J) (hσ : φ.holds σ), B.pull σ = u.at0.val σ hσ)
    {L : CubeCat} (σ : L ⟶ J) (hσ : φ.holds σ) :
    CubicalEquiv (u.at1.val σ hσ) (B.pull σ) :=
  have hline_holds : (Face.subst (CubeCat.wk J) φ).holds (cubeLift σ) := by
    rw [Face.holds_subst_iff, cubeLift_wk]; exact Face.holds_comp (CubeCat.wk L) hσ
  have hpull1 : (u.val (cubeLift σ) hline_holds).pull (CubeCat.face1 L) = u.at1.val σ hσ := by
    have hn := u.nat (CubeCat.face1 L) (cubeLift σ) hline_holds
    dsimp only [univHSFam, Tube.at1] at hn ⊢
    have h2 : ∀ (ρ₁ ρ₂ : L ⟶ CubeCat.prod J CubeCat.one), ρ₁ = ρ₂ →
        ∀ (h₁ : (Face.subst (CubeCat.wk J) φ).holds ρ₁) (h₂ : (Face.subst (CubeCat.wk J) φ).holds ρ₂),
        u.val ρ₁ h₁ = u.val ρ₂ h₂ := by rintro _ _ rfl _ _; rfl
    exact hn.trans (h2 _ _ (face1_cubeLift_eq σ) _ _)
  have hpull0 : (u.val (cubeLift σ) hline_holds).pull (CubeCat.face0 L) = B.pull σ := by
    have hn := u.nat (CubeCat.face0 L) (cubeLift σ) hline_holds
    dsimp only [univHSFam] at hn
    have h2 : ∀ (ρ₁ ρ₂ : L ⟶ CubeCat.prod J CubeCat.one), ρ₁ = ρ₂ →
        ∀ (h₁ : (Face.subst (CubeCat.wk J) φ).holds ρ₁) (h₂ : (Face.subst (CubeCat.wk J) φ).holds ρ₂),
        u.val ρ₁ h₁ = u.val ρ₂ h₂ := by rintro _ _ rfl _ _; rfl
    exact hn.trans ((h2 _ _ (face0_cubeLift_eq σ) _ _).trans (hagree σ hσ).symm)
  hpull1 ▸ hpull0 ▸ coeBackEquiv (u.val (cubeLift σ) hline_holds)

/-- Helper: given a Kan composition problem `(g, φ, u, B, hagree)` in `univHSFam.{u} I` over `J`,
    constructs `GlueData B φ` with `T(σ) = u.at1(σ)` and `e(σ) = coeBackEquiv (u(cubeLift σ))`. -/
def univGlueData {I J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (φ : Face J.dim)
    (u : Tube (univHSFam.{u} I) g φ) (B : FibFam.{u} J)
    (hagree : ∀ {L : CubeCat} (σ : L ⟶ J) (hσ : φ.holds σ), B.pull σ = u.at0.val σ hσ) :
    GlueData B φ :=
  have hline_holds : ∀ {L : CubeCat} (σ : L ⟶ J), φ.holds σ →
      (Face.subst (CubeCat.wk J) φ).holds (cubeLift σ) := fun {L} σ hσ => by
    rw [Face.holds_subst_iff, cubeLift_wk]; exact Face.holds_comp (CubeCat.wk L) hσ
  let equivAt : ∀ {L : CubeCat} (σ : L ⟶ J) (hσ : φ.holds σ),
      CubicalEquiv (u.at1.val σ hσ) (B.pull σ) := fun {L} σ hσ => univEquivAt g φ u B hagree σ hσ
  have equivAt_pull_heq : ∀ {M L : CubeCat} (τ : M ⟶ L) (σ : L ⟶ J) (hσ : φ.holds σ),
      HEq (equivAt (τ ≫ σ) (Face.holds_comp τ hσ)) ((equivAt σ hσ).pull τ) := fun {M L} τ σ hσ => by
    dsimp only [equivAt, univEquivAt]
    have hcast : ∀ {K : CubeCat} {A₁ A₂ B₁ B₂ : FibFam.{u} K} (hA : A₁ = A₂) (hB : B₁ = B₂)
        (e : CubicalEquiv A₁ B₁), HEq (hA ▸ hB ▸ e : CubicalEquiv A₂ B₂) e := by
      rintro _ _ _ _ _ rfl rfl _; rfl
    have hcast_pull : ∀ {A₁ A₂ B₁ B₂ : FibFam.{u} L} (hA : A₁ = A₂) (hB : B₁ = B₂)
        (e : CubicalEquiv A₁ B₁), HEq ((hA ▸ hB ▸ e : CubicalEquiv A₂ B₂).pull τ) (e.pull τ) := by
      rintro _ _ _ _ rfl rfl _; rfl
    have hunat : (u.val (cubeLift σ) (hline_holds σ hσ)).pull (cubeLift τ) =
        u.val (cubeLift (τ ≫ σ)) (hline_holds (τ ≫ σ) (Face.holds_comp τ hσ)) := by
      have hn := u.nat (cubeLift τ) (cubeLift σ) (hline_holds σ hσ)
      dsimp only [univHSFam] at hn
      have h2 : ∀ (ρ₁ ρ₂ : CubeCat.prod M CubeCat.one ⟶ CubeCat.prod J CubeCat.one), ρ₁ = ρ₂ →
          ∀ h₁ h₂, u.val ρ₁ h₁ = u.val ρ₂ h₂ := by rintro _ _ rfl _ _; rfl
      exact hn.trans (h2 _ _ (cubeLift_comp τ σ).symm _ _)
    have hcong : ∀ (E₁ E₂ : FibFam.{u} (CubeCat.prod M CubeCat.one)), E₁ = E₂ →
        HEq (coeBackEquiv E₁) (coeBackEquiv E₂) := by rintro _ _ rfl; rfl
    exact (hcast _ _ _).trans ((hcong _ _ hunat.symm).trans ((coeBackEquiv_pull τ _).trans (hcast_pull _ _ _).symm))
  have htrestr_id : ∀ {L : CubeCat} (σ : L ⟶ J) (hσ : φ.holds σ) (x : (u.at1.val σ hσ).fam.fiber (𝟙 L)),
      cast (congrArg (fun X : FibFam.{u} L => X.fam.fiber (𝟙 L)) (u.at1.nat (𝟙 L) σ hσ))
        ((u.at1.val σ hσ).fam.restr (𝟙 L) (𝟙 L) x) = x := fun {L} σ hσ x =>
    eq_of_heq ((cast_heq _ _).trans (heq_of_eq ((u.at1.val σ hσ).fam.restr_id (𝟙 L) x)))
  have htrestr_comp : ∀ {N M L : CubeCat} (τ₁ : N ⟶ M) (τ₂ : M ⟶ L) (σ : L ⟶ J) (hσ : φ.holds σ)
      (x : (u.at1.val σ hσ).fam.fiber (𝟙 L)),
      cast (congrArg (fun X : FibFam.{u} N => X.fam.fiber (𝟙 N)) (u.at1.nat (τ₁ ≫ τ₂) σ hσ))
        ((u.at1.val σ hσ).fam.restr (τ₁ ≫ τ₂) (𝟙 L) x) =
      cast (congrArg (fun X : FibFam.{u} N => X.fam.fiber (𝟙 N)) (u.at1.nat τ₁ (τ₂ ≫ σ) (Face.holds_comp τ₂ hσ)))
        ((u.at1.val (τ₂ ≫ σ) (Face.holds_comp τ₂ hσ)).fam.restr τ₁ (𝟙 M)
          (cast (congrArg (fun X : FibFam.{u} M => X.fam.fiber (𝟙 M)) (u.at1.nat τ₂ σ hσ))
            ((u.at1.val σ hσ).fam.restr τ₂ (𝟙 L) x))) := fun {N M L} τ₁ τ₂ σ hσ x => by
    refine eq_of_heq ((cast_heq _ _).trans ?_)
    have haux : ∀ (X : FibFam.{u} M) (hX : (u.at1.val σ hσ).pull τ₂ = X),
        HEq ((u.at1.val σ hσ).fam.restr (τ₁ ≫ τ₂) (𝟙 L) x)
          (X.fam.restr τ₁ (𝟙 M) (cast (congrArg (fun Y : FibFam.{u} M => Y.fam.fiber (𝟙 M)) hX)
            ((u.at1.val σ hσ).fam.restr τ₂ (𝟙 L) x))) := by
      rintro _ rfl; exact heq_of_eq ((u.at1.val σ hσ).fam.restr_comp τ₁ τ₂ (𝟙 L) x)
    exact (haux _ (u.at1.nat τ₂ σ hσ)).trans (cast_heq _ _).symm
  let tHSFam : ∀ {L : CubeCat} (σ : L ⟶ J) (hσ : φ.holds σ), HSFam.{u} L := fun {L} σ hσ =>
    { fiber := fun {M} τ => (u.at1.val (τ ≫ σ) (Face.holds_comp τ hσ)).fam.fiber (𝟙 M)
      restr := fun {N M} τ₁ τ₂ x =>
        cast (congrArg (fun X : FibFam.{u} N => X.fam.fiber (𝟙 N)) (u.at1.nat τ₁ (τ₂ ≫ σ) (Face.holds_comp τ₂ hσ)))
          ((u.at1.val (τ₂ ≫ σ) (Face.holds_comp τ₂ hσ)).fam.restr τ₁ (𝟙 M) x)
      restr_id := fun {M} τ x => htrestr_id (τ ≫ σ) (Face.holds_comp τ hσ) x
      restr_comp := fun {P N M} τ₁ τ₂ τ₃ x => htrestr_comp τ₁ τ₂ (τ₃ ≫ σ) (Face.holds_comp τ₃ hσ) x }
  have htHSFam : ∀ {L : CubeCat} (σ : L ⟶ J) (hσ : φ.holds σ),
      tHSFam σ hσ = (u.at1.val σ hσ).fam := fun {L} σ hσ => by
    refine HSFam.ext (fun {M} τ => ?_) (fun {N M} τ₁ τ₂ x y hxy => ?_)
    · change (u.at1.val (τ ≫ σ) (Face.holds_comp τ hσ)).fam.fiber (𝟙 M) = (u.at1.val σ hσ).fam.fiber τ
      rw [← u.at1.nat τ σ hσ]; rfl
    · refine (cast_heq _ _).trans ?_
      have haux : ∀ (X : FibFam.{u} M) (hX : (u.at1.val σ hσ).pull τ₂ = X)
          (x' : X.fam.fiber (𝟙 M)) (y' : (u.at1.val σ hσ).fam.fiber τ₂),
          HEq x' y' → HEq (X.fam.restr τ₁ (𝟙 M) x') ((u.at1.val σ hσ).fam.restr τ₁ τ₂ y') := by
        rintro _ rfl _ _ h; cases eq_of_heq h; rfl
      exact haux _ (u.at1.nat τ₂ σ hσ) x y hxy
  have hemap_restr : ∀ {M L : CubeCat} (τ : M ⟶ L) (σ : L ⟶ J) (hσ : φ.holds σ)
      (x : (u.at1.val σ hσ).fam.fiber (𝟙 L)),
      B.fam.restr τ σ ((equivAt σ hσ).toMap.map (𝟙 L) x) =
        (equivAt (τ ≫ σ) (Face.holds_comp τ hσ)).toMap.map (𝟙 M)
          (cast (congrArg (fun X : FibFam.{u} M => X.fam.fiber (𝟙 M)) (u.at1.nat τ σ hσ))
            ((u.at1.val σ hσ).fam.restr τ (𝟙 L) x)) := fun {M L} τ σ hσ x => by
    have hmr := (equivAt σ hσ).toMap.map_restr τ (𝟙 L) x
    refine hmr.trans ?_
    have h1 : ∀ {A₁ A₂ : FibFam.{u} M} (hA : A₁ = A₂)
        (e₁ : CubicalEquiv A₁ (B.pull (τ ≫ σ))) (e₂ : CubicalEquiv A₂ (B.pull (τ ≫ σ))),
        HEq e₁ e₂ → ∀ (a₁ : A₁.fam.fiber (𝟙 M)) (a₂ : A₂.fam.fiber (𝟙 M)), HEq a₁ a₂ →
        e₁.toMap.map (𝟙 M) a₁ = e₂.toMap.map (𝟙 M) a₂ := by
      rintro _ _ rfl _ _ he _ _ ha; cases eq_of_heq he; cases eq_of_heq ha; rfl
    exact h1 (u.at1.nat τ σ hσ) ((equivAt σ hσ).pull τ) (equivAt (τ ≫ σ) (Face.holds_comp τ hσ))
      (equivAt_pull_heq τ σ hσ).symm ((u.at1.val σ hσ).fam.restr τ (𝟙 L) x) _ (cast_heq _ _).symm
  let tFamMap : ∀ {L : CubeCat} (σ : L ⟶ J) (hσ : φ.holds σ), FamMap (tHSFam σ hσ) (B.fam.pull σ) :=
    fun {L} σ hσ =>
      { map := fun {M} τ x => (equivAt (τ ≫ σ) (Face.holds_comp τ hσ)).toMap.map (𝟙 M) x
        map_restr := fun τ₁ τ₂ x => hemap_restr τ₁ (τ₂ ≫ σ) (Face.holds_comp τ₂ hσ) x }
  have htFamMap : ∀ {L : CubeCat} (σ : L ⟶ J) (hσ : φ.holds σ),
      HEq (tFamMap σ hσ) (equivAt σ hσ).toMap := fun {L} σ hσ => by
    have haux : ∀ {F₁ F₂ : HSFam.{u} L} (hF : F₁ = F₂)
        (m₁ : FamMap F₁ (B.fam.pull σ)) (m₂ : FamMap F₂ (B.fam.pull σ)),
        (∀ {M} (τ : M ⟶ L) (x₁ : F₁.fiber τ) (x₂ : F₂.fiber τ), HEq x₁ x₂ → m₁.map τ x₁ = m₂.map τ x₂) →
        HEq m₁ m₂ := by
      rintro _ _ rfl ⟨f₁, _⟩ ⟨f₂, _⟩ hf
      apply heq_of_eq; congr; funext M τ x; exact hf τ x x HEq.rfl
    refine haux (htHSFam σ hσ) _ _ fun {M} τ x₁ x₂ hx => ?_
    have h1 : ∀ {A₁ A₂ : FibFam.{u} M} (hA : A₁ = A₂)
        (e₁ : CubicalEquiv A₁ (B.pull (τ ≫ σ))) (e₂ : CubicalEquiv A₂ (B.pull (τ ≫ σ))),
        HEq e₁ e₂ → ∀ (a₁ : A₁.fam.fiber (𝟙 M)) (a₂ : A₂.fam.fiber (𝟙 M)), HEq a₁ a₂ →
        e₁.toMap.map (𝟙 M) a₁ = e₂.toMap.map (𝟙 M) a₂ := by
      rintro _ _ rfl _ _ he _ _ ha; cases eq_of_heq he; cases eq_of_heq ha; rfl
    exact h1 (u.at1.nat τ σ hσ).symm (equivAt (τ ≫ σ) (Face.holds_comp τ hσ)) ((equivAt σ hσ).pull τ)
      (equivAt_pull_heq τ σ hσ) x₁ x₂ hx
  { tfiber := fun {L} σ hσ => (u.at1.val σ hσ).fam.fiber (𝟙 L)
    trestr := fun {M L} τ σ hσ x =>
      cast (congrArg (fun X : FibFam.{u} M => X.fam.fiber (𝟙 M)) (u.at1.nat τ σ hσ))
        ((u.at1.val σ hσ).fam.restr τ (𝟙 L) x)
    trestr_id := htrestr_id
    trestr_comp := htrestr_comp
    tcomp := fun {L} σ hσ => cast (congrArg CompStruct (htHSFam σ hσ).symm) (u.at1.val σ hσ).comp
    tcomp_natural := fun {M L} τ σ hσ => by
      refine eq_of_heq (?_ : HEq _ _)
      have h1 : ∀ (F₁ F₂ : HSFam.{u} M) (hF : F₁ = F₂) (c : CompStruct F₂),
          HEq (cast (congrArg CompStruct hF.symm) c) c := by rintro _ _ rfl _; rfl
      have h2 : ∀ (F₁ F₂ : HSFam.{u} L) (hF : F₁ = F₂) (c : CompStruct F₂),
          HEq ((cast (congrArg CompStruct hF.symm) c).pull τ) (c.pull τ) := by rintro _ _ rfl _; rfl
      refine (h2 _ _ (htHSFam σ hσ) (u.at1.val σ hσ).comp).trans
        ((?_ : HEq _ _).trans (h1 _ _ (htHSFam (τ ≫ σ) (Face.holds_comp τ hσ)) _).symm)
      have h3 : ∀ (X₁ X₂ : FibFam.{u} M), X₁ = X₂ → HEq X₁.comp X₂.comp := by rintro _ _ rfl; rfl
      exact h3 ((u.at1.val σ hσ).pull τ) (u.at1.val (τ ≫ σ) (Face.holds_comp τ hσ)) (u.at1.nat τ σ hσ)
    emap := fun {L} σ hσ x => (equivAt σ hσ).toMap.map (𝟙 L) x
    emap_restr := hemap_restr
    eextend := fun {L} σ hσ b ψ pf =>
      univTransportExtend (htHSFam σ hσ) (htFamMap σ hσ) b ψ ((equivAt σ hσ).extend (𝟙 L) b ψ) pf
    eextend_face := fun {L} σ hσ b ψ pf {M} τ hτ => by
      have haux : ∀ {F₁ F₂ : HSFam.{u} L} {m₁ : FamMap F₁ (B.fam.pull σ)} {m₂ : FamMap F₂ (B.fam.pull σ)}
          (hF : F₁ = F₂) (hm : HEq m₁ m₂)
          (f : PartialFiber F₂ (B.fam.pull σ) m₂ (𝟙 L) b ψ → FiberElem F₂ (B.fam.pull σ) m₂ (𝟙 L) b)
          (hface : ∀ (u' : PartialFiber F₂ (B.fam.pull σ) m₂ (𝟙 L) b ψ), (f u').restr τ = u'.val τ hτ)
          (u₁ : PartialFiber F₁ (B.fam.pull σ) m₁ (𝟙 L) b ψ),
          (univTransportExtend hF hm b ψ f u₁).restr τ = u₁.val τ hτ := by
        rintro _ _ _ _ rfl hm f hface u₁; cases eq_of_heq hm; exact hface u₁
      exact haux (htHSFam σ hσ) (htFamMap σ hσ) _ (fun u' => (equivAt σ hσ).extend_face (𝟙 L) b ψ u' τ hτ) pf
    eextend_natural := fun {M L} τ σ hσ b ψ pf => by
      have hmain : ∀ {A₁ : FibFam.{u} L} {F₁ : HSFam.{u} L} {m₁ : FamMap F₁ (B.fam.pull σ)}
          (hF₁ : F₁ = A₁.fam) (e₁ : CubicalEquiv A₁ (B.pull σ)) (hm₁ : HEq m₁ e₁.toMap)
          {A₂ : FibFam.{u} M} {F₂ : HSFam.{u} M} {m₂ : FamMap F₂ (B.fam.pull (τ ≫ σ))}
          (hF₂ : F₂ = A₂.fam) (e₂ : CubicalEquiv A₂ (B.pull (τ ≫ σ))) (hm₂ : HEq m₂ e₂.toMap)
          (hA : A₂ = A₁.pull τ) (he : HEq e₂ (e₁.pull τ))
          (u₁ : PartialFiber F₁ (B.fam.pull σ) m₁ (𝟙 L) b ψ)
          (u₂ : PartialFiber F₂ (B.fam.pull (τ ≫ σ)) m₂ (𝟙 M) (B.fam.restr τ σ b) (Face.subst τ ψ)),
          (∀ {N} (ρ : N ⟶ M) (hρ : (Face.subst τ ψ).holds ρ),
            HEq (u₁.val (ρ ≫ τ) ((Face.holds_subst_iff ψ τ ρ).mp hρ)).val (u₂.val ρ hρ).val ∧
            HEq (u₁.val (ρ ≫ τ) ((Face.holds_subst_iff ψ τ ρ).mp hρ)).path (u₂.val ρ hρ).path) →
          HEq (F₁.restr τ (𝟙 L) (univTransportExtend hF₁ hm₁ b ψ (e₁.extend (𝟙 L) b ψ) u₁).val)
              (univTransportExtend hF₂ hm₂ (B.fam.restr τ σ b) (Face.subst τ ψ)
                (e₂.extend (𝟙 M) (B.fam.restr τ σ b) (Face.subst τ ψ)) u₂).val ∧
          HEq (B.fam.restr (cubeLift τ) (CubeCat.wk L ≫ σ) (univTransportExtend hF₁ hm₁ b ψ (e₁.extend (𝟙 L) b ψ) u₁).path)
              (univTransportExtend hF₂ hm₂ (B.fam.restr τ σ b) (Face.subst τ ψ)
                (e₂.extend (𝟙 M) (B.fam.restr τ σ b) (Face.subst τ ψ)) u₂).path := by
        rintro A₁ _ _ rfl e₁ hm₁ A₂ _ _ rfl e₂ hm₂ rfl he u₁ u₂ hu
        cases eq_of_heq hm₁; cases eq_of_heq hm₂; cases eq_of_heq he
        have hueq : u₁.pull τ = CubicalEquiv.PartialFiber.unpull (B := B.fam.pull σ) τ u₂ := by
          rcases u₁ with ⟨v₁, _⟩; rcases u₂ with ⟨v₂, _⟩
          dsimp only [PartialFiber.pull, CubicalEquiv.PartialFiber.unpull]
          congr; funext N ρ hρ
          obtain ⟨hv, hp⟩ := hu ρ hρ
          exact FiberElem.ext (eq_of_heq hv) (eq_of_heq hp)
        have hn := e₁.extend_natural τ (𝟙 L) b ψ u₁
        dsimp only [CubicalEquiv.pull, CubicalEquiv.FiberElem.repull, FiberElem.restr] at hn ⊢
        rw [hueq] at hn
        have hpath_eq : HEq (e₁.extend (τ ≫ 𝟙 L) ((FibFam.pull σ B).fam.restr τ (𝟙 L) b) (Face.subst τ ψ)
              (CubicalEquiv.PartialFiber.unpull (B := B.fam.pull σ) τ u₂)).path
            (e₁.extend (𝟙 M ≫ τ) (B.fam.restr τ σ b) (Face.subst τ ψ)
              (CubicalEquiv.PartialFiber.unpull (B := B.fam.pull σ) τ u₂)).path := by
          have hg : τ ≫ 𝟙 L = 𝟙 M ≫ τ := by rw [Category.comp_id, Category.id_comp]
          have haux : ∀ (g₁ g₂ : M ⟶ L) (h : g₁ = g₂)
              (b₁ : (B.fam.pull σ).fiber g₁) (b₂ : (B.fam.pull σ).fiber g₂) (_hb : HEq b₁ b₂)
              (w₁ : PartialFiber A₁.fam (B.fam.pull σ) e₁.toMap g₁ b₁ (Face.subst τ ψ))
              (w₂ : PartialFiber A₁.fam (B.fam.pull σ) e₁.toMap g₂ b₂ (Face.subst τ ψ)) (_hw : HEq w₁ w₂),
              HEq (e₁.extend g₁ b₁ (Face.subst τ ψ) w₁).path (e₁.extend g₂ b₂ (Face.subst τ ψ) w₂).path := by
            rintro _ _ rfl _ _ hb _ _ hw; cases eq_of_heq hb; cases eq_of_heq hw; rfl
          exact haux _ _ hg _ _ HEq.rfl _ _ HEq.rfl
        refine ⟨heq_of_eq (congrArg FiberElem.val hn), ?_⟩
        dsimp only [univTransportExtend]
        exact ((cast_heq _ _).symm.trans (heq_of_eq (congrArg FiberElem.path hn))).trans
          (hpath_eq.trans (cast_heq _ _).symm)
      dsimp only [FiberElem.restr]
      refine (fun ⟨hval, hpath⟩ => ⟨eq_of_heq hval, eq_of_heq ((cast_heq _ _).trans hpath)⟩)
        (hmain (htHSFam σ hσ) (equivAt σ hσ) (htFamMap σ hσ)
          (htHSFam (τ ≫ σ) (Face.holds_comp τ hσ)) (equivAt (τ ≫ σ) (Face.holds_comp τ hσ))
          (htFamMap (τ ≫ σ) (Face.holds_comp τ hσ))
          (u.at1.nat τ σ hσ).symm (equivAt_pull_heq τ σ hσ) pf _
          (fun ρ hρ => ⟨HEq.rfl, HEq.rfl⟩)) }

/-- **Strict Pullback Naturality of `strictGlueFam`**: pulling back `strictGlueFam D` along
    `f : K ⟶ J` strictly equals `strictGlueFam (D.pull f)`! -/
theorem strictGlueFam_pull {K J : CubeCat} {B : FibFam.{u} J} {φ : Face J.dim}
    (f : K ⟶ J) (D : GlueData B φ) :
    (strictGlueFam D).pull f = strictGlueFam (D.pull f) := by
  -- Abstract `StrictGlueOffFiber` over the predicate `R : (M : CubeCat) → (M ⟶ L) → Prop`
  -- so `R₁ = R₂` (by `propext` + `Face.holds_subst_iff`) yields fiber equality AND `HEq` transport by `rfl`!
  have hoff_eq : ∀ {L : CubeCat} (σ : L ⟶ K),
      StrictGlueOffFiber D (σ ≫ f) = StrictGlueOffFiber (D.pull f) σ ∧
      (∀ (p : StrictGlueOffFiber D (σ ≫ f)) (q : StrictGlueOffFiber (D.pull f) σ), HEq p q →
        p.1.1 = q.1.1 ∧ ∀ {M : CubeCat} (τ : M ⟶ L) (hτ : φ.holds (τ ≫ σ ≫ f)),
          p.1.2 τ hτ = q.1.2 τ ((Face.holds_subst_iff φ f (τ ≫ σ)).mpr hτ)) ∧
      (∀ (y : GlueElem (D.pull f) σ),
        HEq (⟨((GlueElem.unpull D f y).base, (GlueElem.unpull D f y).face),
              (GlueElem.unpull D f y).face_nat, (GlueElem.unpull D f y).coh⟩ : StrictGlueOffFiber D (σ ≫ f))
            (⟨(y.base, y.face), y.face_nat, y.coh⟩ : StrictGlueOffFiber (D.pull f) σ)) := by
    intro L σ
    have hR : (fun (M : CubeCat) (τ : M ⟶ L) => φ.holds (τ ≫ σ ≫ f)) =
        (fun (M : CubeCat) (τ : M ⟶ L) => (Face.subst f φ).holds (τ ≫ σ)) :=
      funext fun _ => funext fun τ => propext (Face.holds_subst_iff φ f (τ ≫ σ)).symm
    have hgen : ∀ (R₁ R₂ : (M : CubeCat) → (M ⟶ L) → Prop) (_hR : R₁ = R₂)
        (T₁ : ∀ {M : CubeCat} (τ : M ⟶ L), R₁ M τ → Type u)
        (T₂ : ∀ {M : CubeCat} (τ : M ⟶ L), R₂ M τ → Type u) (_hT : HEq @T₁ @T₂)
        (c₁ : ∀ {N M : CubeCat} (h : N ⟶ M) (τ : M ⟶ L), R₁ M τ → R₁ N (h ≫ τ))
        (c₂ : ∀ {N M : CubeCat} (h : N ⟶ M) (τ : M ⟶ L), R₂ M τ → R₂ N (h ≫ τ))
        (tr₁ : ∀ {N M : CubeCat} (h : N ⟶ M) (τ : M ⟶ L) (hτ : R₁ M τ), T₁ τ hτ → T₁ (h ≫ τ) (c₁ h τ hτ))
        (tr₂ : ∀ {N M : CubeCat} (h : N ⟶ M) (τ : M ⟶ L) (hτ : R₂ M τ), T₂ τ hτ → T₂ (h ≫ τ) (c₂ h τ hτ))
        (_htr : HEq @tr₁ @tr₂)
        (em₁ : ∀ {M : CubeCat} (τ : M ⟶ L) (hτ : R₁ M τ), T₁ τ hτ → B.fam.fiber (τ ≫ σ ≫ f))
        (em₂ : ∀ {M : CubeCat} (τ : M ⟶ L) (hτ : R₂ M τ), T₂ τ hτ → B.fam.fiber (τ ≫ σ ≫ f))
        (_hem : HEq @em₁ @em₂),
        ({ p : B.fam.fiber (σ ≫ f) × (∀ {M : CubeCat} (τ : M ⟶ L) (hτ : R₁ M τ), T₁ τ hτ) //
           (∀ {N M : CubeCat} (h : N ⟶ M) (τ : M ⟶ L) (hτ : R₁ M τ), tr₁ h τ hτ (p.2 τ hτ) = p.2 (h ≫ τ) (c₁ h τ hτ)) ∧
           (∀ {M : CubeCat} (τ : M ⟶ L) (hτ : R₁ M τ), em₁ τ hτ (p.2 τ hτ) = B.fam.restr τ (σ ≫ f) p.1) } =
         { p : B.fam.fiber (σ ≫ f) × (∀ {M : CubeCat} (τ : M ⟶ L) (hτ : R₂ M τ), T₂ τ hτ) //
           (∀ {N M : CubeCat} (h : N ⟶ M) (τ : M ⟶ L) (hτ : R₂ M τ), tr₂ h τ hτ (p.2 τ hτ) = p.2 (h ≫ τ) (c₂ h τ hτ)) ∧
           (∀ {M : CubeCat} (τ : M ⟶ L) (hτ : R₂ M τ), em₂ τ hτ (p.2 τ hτ) = B.fam.restr τ (σ ≫ f) p.1) }) ∧
        (∀ (p : { p : B.fam.fiber (σ ≫ f) × (∀ {M : CubeCat} (τ : M ⟶ L) (hτ : R₁ M τ), T₁ τ hτ) //
             (∀ {N M : CubeCat} (h : N ⟶ M) (τ : M ⟶ L) (hτ : R₁ M τ), tr₁ h τ hτ (p.2 τ hτ) = p.2 (h ≫ τ) (c₁ h τ hτ)) ∧
             (∀ {M : CubeCat} (τ : M ⟶ L) (hτ : R₁ M τ), em₁ τ hτ (p.2 τ hτ) = B.fam.restr τ (σ ≫ f) p.1) })
           (q : { p : B.fam.fiber (σ ≫ f) × (∀ {M : CubeCat} (τ : M ⟶ L) (hτ : R₂ M τ), T₂ τ hτ) //
             (∀ {N M : CubeCat} (h : N ⟶ M) (τ : M ⟶ L) (hτ : R₂ M τ), tr₂ h τ hτ (p.2 τ hτ) = p.2 (h ≫ τ) (c₂ h τ hτ)) ∧
             (∀ {M : CubeCat} (τ : M ⟶ L) (hτ : R₂ M τ), em₂ τ hτ (p.2 τ hτ) = B.fam.restr τ (σ ≫ f) p.1) }),
          HEq p q → p.1.1 = q.1.1 ∧ ∀ {M : CubeCat} (τ : M ⟶ L) (h₁ : R₁ M τ) (h₂ : R₂ M τ),
            HEq (p.1.2 τ h₁) (q.1.2 τ h₂)) ∧
        (∀ (b : B.fam.fiber (σ ≫ f))
           (f₁ : ∀ {M : CubeCat} (τ : M ⟶ L) (hτ : R₁ M τ), T₁ τ hτ)
           (f₂ : ∀ {M : CubeCat} (τ : M ⟶ L) (hτ : R₂ M τ), T₂ τ hτ)
           (_hf : ∀ {M : CubeCat} (τ : M ⟶ L) (h₁ : R₁ M τ) (h₂ : R₂ M τ), HEq (f₁ τ h₁) (f₂ τ h₂))
           (hp₁ : (∀ {N M : CubeCat} (h : N ⟶ M) (τ : M ⟶ L) (hτ : R₁ M τ), tr₁ h τ hτ (f₁ τ hτ) = f₁ (h ≫ τ) (c₁ h τ hτ)) ∧
                  (∀ {M : CubeCat} (τ : M ⟶ L) (hτ : R₁ M τ), em₁ τ hτ (f₁ τ hτ) = B.fam.restr τ (σ ≫ f) b))
           (hp₂ : (∀ {N M : CubeCat} (h : N ⟶ M) (τ : M ⟶ L) (hτ : R₂ M τ), tr₂ h τ hτ (f₂ τ hτ) = f₂ (h ≫ τ) (c₂ h τ hτ)) ∧
                  (∀ {M : CubeCat} (τ : M ⟶ L) (hτ : R₂ M τ), em₂ τ hτ (f₂ τ hτ) = B.fam.restr τ (σ ≫ f) b)),
          HEq (⟨(b, f₁), hp₁⟩ : { p : B.fam.fiber (σ ≫ f) × (∀ {M : CubeCat} (τ : M ⟶ L) (hτ : R₁ M τ), T₁ τ hτ) //
                 (∀ {N M : CubeCat} (h : N ⟶ M) (τ : M ⟶ L) (hτ : R₁ M τ), tr₁ h τ hτ (p.2 τ hτ) = p.2 (h ≫ τ) (c₁ h τ hτ)) ∧
                 (∀ {M : CubeCat} (τ : M ⟶ L) (hτ : R₁ M τ), em₁ τ hτ (p.2 τ hτ) = B.fam.restr τ (σ ≫ f) p.1) })
              (⟨(b, f₂), hp₂⟩ : { p : B.fam.fiber (σ ≫ f) × (∀ {M : CubeCat} (τ : M ⟶ L) (hτ : R₂ M τ), T₂ τ hτ) //
                 (∀ {N M : CubeCat} (h : N ⟶ M) (τ : M ⟶ L) (hτ : R₂ M τ), tr₂ h τ hτ (p.2 τ hτ) = p.2 (h ≫ τ) (c₂ h τ hτ)) ∧
                 (∀ {M : CubeCat} (τ : M ⟶ L) (hτ : R₂ M τ), em₂ τ hτ (p.2 τ hτ) = B.fam.restr τ (σ ≫ f) p.1) })) := by
      rintro R₁ _ rfl T₁ _ hT c₁ c₂ tr₁ _ htr em₁ _ hem
      cases eq_of_heq hT; cases eq_of_heq htr; cases eq_of_heq hem
      refine ⟨rfl, fun p q hpq => by cases eq_of_heq hpq; exact ⟨rfl, fun _ _ _ => HEq.rfl⟩,
        fun b f₁ f₂ hf hp₁ hp₂ => ?_⟩
      have hfeq : @f₁ = @f₂ := funext fun M => funext fun τ => funext fun hτ => eq_of_heq (hf τ hτ hτ)
      subst hfeq; rfl
    have hT : HEq (fun {M : CubeCat} (τ : M ⟶ L) (hτ : φ.holds (τ ≫ σ ≫ f)) => D.tfiber (τ ≫ σ ≫ f) hτ)
        (fun {M : CubeCat} (τ : M ⟶ L) (hτ : (Face.subst f φ).holds (τ ≫ σ)) => (D.pull f).tfiber (τ ≫ σ) hτ) := by
      have haux : ∀ (R₁ R₂ : (M : CubeCat) → (M ⟶ L) → Prop) (_h : R₁ = R₂)
          (F₁ : ∀ {M : CubeCat} (τ : M ⟶ L), R₁ M τ → Type u)
          (F₂ : ∀ {M : CubeCat} (τ : M ⟶ L), R₂ M τ → Type u),
          (∀ {M} (τ : M ⟶ L) (h₁ : R₁ M τ) (h₂ : R₂ M τ), F₁ τ h₁ = F₂ τ h₂) → HEq @F₁ @F₂ := by
        rintro R₁ _ rfl F₁ F₂ hF; exact heq_of_eq (funext fun M => funext fun τ => funext fun h => hF τ h h)
      exact haux _ _ hR _ _ fun _ _ _ => rfl
    have htr : HEq (fun {N M : CubeCat} (h : N ⟶ M) (τ : M ⟶ L) (hτ : φ.holds (τ ≫ σ ≫ f)) => D.trestr h (τ ≫ σ ≫ f) hτ)
        (fun {N M : CubeCat} (h : N ⟶ M) (τ : M ⟶ L) (hτ : (Face.subst f φ).holds (τ ≫ σ)) => (D.pull f).trestr h (τ ≫ σ) hτ) := by
      have haux : ∀ (R₁ R₂ : (M : CubeCat) → (M ⟶ L) → Prop) (_hR : R₁ = R₂)
          (F₁ : ∀ {M : CubeCat} (τ : M ⟶ L), R₁ M τ → Type u)
          (F₂ : ∀ {M : CubeCat} (τ : M ⟶ L), R₂ M τ → Type u) (_hF : HEq @F₁ @F₂)
          (c₁ : ∀ {N M} (h : N ⟶ M) (τ : M ⟶ L), R₁ M τ → R₁ N (h ≫ τ))
          (c₂ : ∀ {N M} (h : N ⟶ M) (τ : M ⟶ L), R₂ M τ → R₂ N (h ≫ τ))
          (tr₁ : ∀ {N M} (h : N ⟶ M) (τ : M ⟶ L) (hτ : R₁ M τ), F₁ τ hτ → F₁ (h ≫ τ) (c₁ h τ hτ))
          (tr₂ : ∀ {N M} (h : N ⟶ M) (τ : M ⟶ L) (hτ : R₂ M τ), F₂ τ hτ → F₂ (h ≫ τ) (c₂ h τ hτ)),
          (∀ {N M} (h : N ⟶ M) (τ : M ⟶ L) (h₁ : R₁ M τ) (h₂ : R₂ M τ) (x₁ : F₁ τ h₁) (x₂ : F₂ τ h₂),
            HEq x₁ x₂ → HEq (tr₁ h τ h₁ x₁) (tr₂ h τ h₂ x₂)) → HEq @tr₁ @tr₂ := by
        rintro R₁ _ rfl F₁ _ hF c₁ c₂ tr₁ tr₂ htr
        cases eq_of_heq hF
        exact heq_of_eq (funext fun N => funext fun M => funext fun h => funext fun τ => funext fun hτ => funext fun x =>
          eq_of_heq (htr h τ hτ hτ x x HEq.rfl))
      exact haux _ _ hR _ _ hT _ _ _ _ fun _ _ _ _ _ _ hx => by cases eq_of_heq hx; rfl
    have hem : HEq (fun {M : CubeCat} (τ : M ⟶ L) (hτ : φ.holds (τ ≫ σ ≫ f)) => D.emap (τ ≫ σ ≫ f) hτ)
        (fun {M : CubeCat} (τ : M ⟶ L) (hτ : (Face.subst f φ).holds (τ ≫ σ)) => (D.pull f).emap (τ ≫ σ) hτ) := by
      have haux : ∀ (R₁ R₂ : (M : CubeCat) → (M ⟶ L) → Prop) (_hR : R₁ = R₂)
          (F₁ : ∀ {M : CubeCat} (τ : M ⟶ L), R₁ M τ → Type u)
          (F₂ : ∀ {M : CubeCat} (τ : M ⟶ L), R₂ M τ → Type u) (_hF : HEq @F₁ @F₂)
          (em₁ : ∀ {M} (τ : M ⟶ L) (hτ : R₁ M τ), F₁ τ hτ → B.fam.fiber (τ ≫ σ ≫ f))
          (em₂ : ∀ {M} (τ : M ⟶ L) (hτ : R₂ M τ), F₂ τ hτ → B.fam.fiber (τ ≫ σ ≫ f)),
          (∀ {M} (τ : M ⟶ L) (h₁ : R₁ M τ) (h₂ : R₂ M τ) (x₁ : F₁ τ h₁) (x₂ : F₂ τ h₂),
            HEq x₁ x₂ → em₁ τ h₁ x₁ = em₂ τ h₂ x₂) → HEq @em₁ @em₂ := by
        rintro R₁ _ rfl F₁ _ hF em₁ em₂ hem
        cases eq_of_heq hF
        exact heq_of_eq (funext fun M => funext fun τ => funext fun hτ => funext fun x => hem τ hτ hτ x x HEq.rfl)
      exact haux _ _ hR _ _ hT _ _ fun _ _ _ _ _ hx => by cases eq_of_heq hx; rfl
    obtain ⟨h1, h2, h3⟩ := hgen _ _ hR _ _ hT
      (fun h _ hτ => Face.holds_comp h hτ) (fun h _ hτ => Face.holds_comp h hτ)
      _ _ htr _ _ hem
    exact ⟨h1, fun p q hpq => ⟨(h2 p q hpq).1, fun τ hτ => eq_of_heq ((h2 p q hpq).2 τ hτ _)⟩,
      fun y => h3 y.base (GlueElem.unpull D f y).face y.face (fun _ _ _ => HEq.rfl)
        ⟨(GlueElem.unpull D f y).face_nat, (GlueElem.unpull D f y).coh⟩ ⟨y.face_nat, y.coh⟩⟩
  have hcond_fn : ∀ {L : CubeCat} (σ : L ⟶ K),
      (Face.subst (σ ≫ f) φ).1 (fun _ => .mid) = (Face.subst σ (Face.subst f φ)).1 (fun _ => .mid) := fun σ => by
    have h := Face.holds_subst_iff φ f σ
    cases h1' : (Face.subst (σ ≫ f) φ).1 (fun _ => .mid) <;>
      cases h2' : (Face.subst σ (Face.subst f φ)).1 (fun _ => .mid)
    · rfl
    · exact False.elim (by
        have ht : (Face.subst (σ ≫ f) φ).1 (fun _ => .mid) = true :=
          (Face.eq_top_iff_mid _).mp (h.mp ((Face.eq_top_iff_mid _).mpr h2'))
        rw [h1'] at ht; cases ht)
    · exact False.elim (by
        have ht : (Face.subst σ (Face.subst f φ)).1 (fun _ => .mid) = true :=
          (Face.eq_top_iff_mid _).mp (h.mpr ((Face.eq_top_iff_mid _).mpr h1'))
        rw [h2'] at ht; cases ht)
    · rfl
  have hfiber_eq : ∀ {L : CubeCat} (σ : L ⟶ K),
      StrictGlueFiber D (σ ≫ f) = StrictGlueFiber (D.pull f) σ := by
    intro L σ
    dsimp only [StrictGlueFiber]
    have hcond := hcond_fn σ
    split_ifs with h h1 h2
    · rfl
    · exact False.elim (h1 (hcond ▸ h))
    · exact False.elim (h (hcond.symm ▸ h2))
    · exact (hoff_eq σ).1
  have hstrict_unpull : ∀ {L : CubeCat} (σ : L ⟶ K)
      (x : StrictGlueFiber D (σ ≫ f)) (y : StrictGlueFiber (D.pull f) σ),
      HEq x y → strictToGlue D (σ ≫ f) x = GlueElem.unpull D f (strictToGlue (D.pull f) σ y) := by
    intro L σ x y hxy
    dsimp only [strictToGlue, GlueElem.unpull]
    have hcond := hcond_fn σ
    split_ifs with h h1 h2
    · apply GlueElem.ext
      · dsimp only [glueOfFace, GlueData.pull]
        exact congrArg (D.emap (σ ≫ f) _) (eq_of_heq ((cast_heq _ _).trans (hxy.trans (cast_heq _ _).symm)))
      · intro M τ hτ
        dsimp only [glueOfFace, GlueData.pull]
        exact congrArg (D.trestr τ (σ ≫ f) _) (eq_of_heq ((cast_heq _ _).trans (hxy.trans (cast_heq _ _).symm)))
    · exact False.elim (h1 (hcond ▸ h))
    · exact False.elim (h (hcond.symm ▸ h2))
    · have hxy' : HEq (cast (show StrictGlueFiber D (σ ≫ f) = StrictGlueOffFiber D (σ ≫ f) by
            dsimp only [StrictGlueFiber]; simp [h]) x)
          (cast (show StrictGlueFiber (D.pull f) σ = StrictGlueOffFiber (D.pull f) σ by
            dsimp only [StrictGlueFiber]; simp [h2]) y) :=
        (cast_heq _ _).trans (hxy.trans (cast_heq _ _).symm)
      obtain ⟨hb, hf⟩ := (hoff_eq σ).2.1 _ _ hxy'
      exact GlueElem.ext hb (fun τ hτ => hf τ hτ)
  have hglue_unpull : ∀ {L : CubeCat} (σ : L ⟶ K) (y : GlueElem (D.pull f) σ),
      HEq (glueToStrict D (σ ≫ f) (GlueElem.unpull D f y)) (glueToStrict (D.pull f) σ y) := by
    intro L σ y
    dsimp only [glueToStrict, GlueElem.unpull]
    have hcond := hcond_fn σ
    split_ifs with h h1 h2
    · exact (cast_heq _ _).trans (cast_heq _ _).symm
    · exact False.elim (h1 (hcond ▸ h))
    · exact False.elim (h (hcond.symm ▸ h2))
    · exact (cast_heq _ _).trans (((hoff_eq σ).2.2 y).trans (cast_heq _ _).symm)
  have hfam : (strictGlueHSFam D).pull f = strictGlueHSFam (D.pull f) := by
    refine HSFam.ext (fun σ => hfiber_eq σ) fun h σ x y hxy => ?_
    dsimp only [HSFam.pull, strictGlueHSFam]
    rw [hstrict_unpull σ x y hxy]
    exact hglue_unpull (h ≫ σ) ((pshGlueFam (D.pull f)).restr h σ (strictToGlue (D.pull f) σ y))
  have hfib_ext : ∀ (X Y : FibFam.{u} K) (_hF : X.fam = Y.fam),
      (∀ {L} (g : CubeCat.prod L CubeCat.one ⟶ K) (ψ : Face L.dim)
        (u₁ : Tube X.fam g ψ) (u₂ : Tube Y.fam g ψ) (_hu : HEq u₁ u₂)
        (b₁ : X.fam.fiber (CubeCat.face0 L ≫ g)) (b₂ : Y.fam.fiber (CubeCat.face0 L ≫ g)) (_hb : HEq b₁ b₂)
        ha₁ ha₂, HEq (X.comp.comp g ψ u₁ b₁ ha₁) (Y.comp.comp g ψ u₂ b₂ ha₂)) → X = Y := by
    rintro ⟨F₁, c₁⟩ ⟨F₂, c₂⟩ rfl hc
    congr; rcases c₁ with ⟨f₁, _, _⟩; rcases c₂ with ⟨f₂, _, _⟩
    congr; funext L g ψ u b ha; exact eq_of_heq (hc g ψ u u HEq.rfl b b HEq.rfl ha ha)
  refine hfib_ext _ _ hfam fun {L} g ψ u₁ u₂ hu b₁ b₂ hb ha₁ ha₂ => ?_
  dsimp only [strictGlueFam, FibFam.pull, CompStruct.pull, strictGlueComp]
  have hcomp_pull := pshGlueFam_comp_pull D f g ψ
    { val := fun τ hτ => strictToGlue (D.pull f) (τ ≫ g) (u₂.val τ hτ)
      nat := fun h τ hτ => (strictToGlue_restr (D.pull f) h (τ ≫ g) (u₂.val τ hτ)).symm.trans
        (congrArg (strictToGlue (D.pull f) ((h ≫ τ) ≫ g)) (u₂.nat h τ hτ)) }
    (strictToGlue (D.pull f) (CubeCat.face0 L ≫ g) b₂)
    (fun τ hτ => (strictToGlue_restr (D.pull f) τ (CubeCat.face0 L ≫ g) b₂).symm.trans
      (congrArg (strictToGlue (D.pull f) (τ ≫ CubeCat.face0 L ≫ g)) (ha₂ τ hτ)))
  have hbase_eq : strictToGlue D (CubeCat.face0 L ≫ g ≫ f) b₁ =
      GlueElem.unpull D f (strictToGlue (D.pull f) (CubeCat.face0 L ≫ g) b₂) :=
    hstrict_unpull (CubeCat.face0 L ≫ g) b₁ b₂ hb
  have hcc : ∀ (t₁ t₂ : Tube (pshGlueFam D) (g ≫ f) ψ) (_ht : t₁ = t₂)
      (a₁ a₂ : GlueElem D (CubeCat.face0 L ≫ g ≫ f)) (_ha : a₁ = a₂) (h1 h2),
      (pshGlueFam_comp D).comp (g ≫ f) ψ t₁ a₁ h1 = (pshGlueFam_comp D).comp (g ≫ f) ψ t₂ a₂ h2 := by
    rintro _ _ rfl _ _ rfl _ _; rfl
  refine (heq_of_eq (congrArg (glueToStrict D (CubeCat.face1 L ≫ g ≫ f))
    ((hcc _ _ ?_ _ _ hbase_eq _ _).trans hcomp_pull.symm))).trans (hglue_unpull (CubeCat.face1 L ≫ g) _)
  apply PartialElem.ext; intro M τ hτ
  have hval : ∀ {F₁ F₂ : HSFam.{u} K} (_hF : F₁ = F₂) (t₁ : Tube F₁ g ψ) (t₂ : Tube F₂ g ψ),
      HEq t₁ t₂ → HEq (t₁.val τ hτ) (t₂.val τ hτ) := by
    rintro _ _ rfl _ _ ht; cases eq_of_heq ht; rfl
  exact hstrict_unpull (τ ≫ g) (u₁.val τ hτ) (u₂.val τ hτ) (hval hfam u₁ u₂ hu)

/-- Naturality of `univGlueData` under base change `f : K ⟶ J`:
    `(univGlueData g φ u B hagree).pull f = univGlueData (cubeLift f ≫ g) (Face.subst f φ) (u.pull f) (B.pull f) _`. -/
private theorem univGlueData_pull {I K J : CubeCat} (f : K ⟶ J)
    (g : CubeCat.prod J CubeCat.one ⟶ I) (φ : Face J.dim)
    (u : Tube (univHSFam.{u} I) g φ) (B : FibFam.{u} J)
    (hagree : ∀ {L : CubeCat} (σ : L ⟶ J) (hσ : φ.holds σ), B.pull σ = u.at0.val σ hσ)
    (hagree' : ∀ {L : CubeCat} (σ : L ⟶ K) (hσ : (Face.subst f φ).holds σ),
      (B.pull f).pull σ = (u.pull f).at0.val σ hσ) :
    (univGlueData g φ u B hagree).pull f =
      univGlueData (cubeLift f ≫ g) (Face.subst f φ) (u.pull f) (B.pull f) hagree' := by
  have hat1 : ∀ {L : CubeCat} (σ : L ⟶ K) (hσ : (Face.subst f φ).holds σ),
      u.at1.val (σ ≫ f) ((Face.holds_subst_iff φ f σ).mp hσ) = (u.pull f).at1.val σ hσ := by
    intro L σ hσ
    dsimp only [Tube.at1, Tube.pull]
    have h1 : (σ ≫ f) ≫ CubeCat.face1 J = (σ ≫ CubeCat.face1 K) ≫ cubeLift f := by
      rw [Category.assoc, ← face1_cubeLift_eq, ← Category.assoc]
    have h2 : ∀ (ρ₁ ρ₂ : L ⟶ CubeCat.prod J CubeCat.one), ρ₁ = ρ₂ →
        ∀ h₁ h₂, u.val ρ₁ h₁ = u.val ρ₂ h₂ := by rintro _ _ rfl _ _; rfl
    exact h2 _ _ h1 _ _
  have hline : ∀ {L : CubeCat} (σ : L ⟶ K) (hσ : (Face.subst f φ).holds σ) h₁ h₂,
      u.val (cubeLift (σ ≫ f)) h₁ = (u.pull f).val (cubeLift σ) h₂ := by
    intro L σ hσ h₁ h₂
    dsimp only [Tube.pull]
    have h2 : ∀ (ρ₁ ρ₂ : CubeCat.prod L CubeCat.one ⟶ CubeCat.prod J CubeCat.one), ρ₁ = ρ₂ →
        ∀ h₁' h₂', u.val ρ₁ h₁' = u.val ρ₂ h₂' := by rintro _ _ rfl _ _; rfl
    exact h2 _ _ (cubeLift_comp σ f) _ _
  have hgd_ext : ∀ (D₁ D₂ : GlueData (B.pull f) (Face.subst f φ)),
      (∀ {L} (σ : L ⟶ K) (hσ : (Face.subst f φ).holds σ), D₁.tfiber σ hσ = D₂.tfiber σ hσ) →
      (∀ {M L} (τ : M ⟶ L) (σ : L ⟶ K) (hσ : (Face.subst f φ).holds σ)
        (x₁ : D₁.tfiber σ hσ) (x₂ : D₂.tfiber σ hσ), HEq x₁ x₂ →
        HEq (D₁.trestr τ σ hσ x₁) (D₂.trestr τ σ hσ x₂)) →
      (∀ {L} (σ : L ⟶ K) (hσ : (Face.subst f φ).holds σ), HEq (D₁.tcomp σ hσ) (D₂.tcomp σ hσ)) →
      (∀ {L} (σ : L ⟶ K) (hσ : (Face.subst f φ).holds σ) (x₁ : D₁.tfiber σ hσ) (x₂ : D₂.tfiber σ hσ),
        HEq x₁ x₂ → D₁.emap σ hσ x₁ = D₂.emap σ hσ x₂) →
      (∀ {L} (σ : L ⟶ K) (hσ : (Face.subst f φ).holds σ) (b : (B.pull f).fam.fiber σ) (ψ : Face L.dim)
        (pf₁ : PartialFiber (D₁.toHSFam σ hσ) ((B.pull f).fam.pull σ)
          { map := fun τ x => D₁.emap (τ ≫ σ) (Face.holds_comp τ hσ) x
            map_restr := fun τ₁ τ₂ x => D₁.emap_restr τ₁ (τ₂ ≫ σ) (Face.holds_comp τ₂ hσ) x } (𝟙 L) b ψ)
        (pf₂ : PartialFiber (D₂.toHSFam σ hσ) ((B.pull f).fam.pull σ)
          { map := fun τ x => D₂.emap (τ ≫ σ) (Face.holds_comp τ hσ) x
            map_restr := fun τ₁ τ₂ x => D₂.emap_restr τ₁ (τ₂ ≫ σ) (Face.holds_comp τ₂ hσ) x } (𝟙 L) b ψ),
        HEq pf₁ pf₂ → HEq (D₁.eextend σ hσ b ψ pf₁) (D₂.eextend σ hσ b ψ pf₂)) →
      D₁ = D₂ := by
    rintro ⟨tf₁, tr₁, tri₁, trc₁, tc₁, tcn₁, em₁, emr₁, ee₁, eef₁, een₁⟩
           ⟨tf₂, tr₂, tri₂, trc₂, tc₂, tcn₂, em₂, emr₂, ee₂, eef₂, een₂⟩ htf htr htc hem hee
    dsimp only at htf htr htc hem hee
    have htf_eq : @tf₁ = @tf₂ := funext fun L => funext fun σ => funext fun hσ => htf σ hσ
    subst htf_eq
    have htr_eq : @tr₁ = @tr₂ := funext fun M => funext fun L => funext fun τ => funext fun σ =>
      funext fun hσ => funext fun x => eq_of_heq (htr τ σ hσ x x HEq.rfl)
    subst htr_eq
    have htc_eq : @tc₁ = @tc₂ := funext fun L => funext fun σ => funext fun hσ => eq_of_heq (htc σ hσ)
    subst htc_eq
    have hem_eq : @em₁ = @em₂ := funext fun L => funext fun σ => funext fun hσ => funext fun x => hem σ hσ x x HEq.rfl
    subst hem_eq
    have hee_eq : @ee₁ = @ee₂ := funext fun L => funext fun σ => funext fun hσ => funext fun b =>
      funext fun ψ => funext fun pf => eq_of_heq (hee σ hσ b ψ pf pf HEq.rfl)
    subst hee_eq; rfl
  refine hgd_ext _ _ (fun {L} σ hσ => ?_) (fun {M L} τ σ hσ x₁ x₂ hx => ?_) (fun {L} σ hσ => ?_)
    (fun {L} σ hσ x₁ x₂ hx => ?_) (fun {L} σ hσ b ψ pf₁ pf₂ hpf => ?_)
  · dsimp only [GlueData.pull, univGlueData]
    rw [hat1 σ hσ]
  · dsimp only [GlueData.pull, univGlueData]
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have haux : ∀ (X₁ X₂ : FibFam.{u} L) (_hX : X₁ = X₂) (y₁ : X₁.fam.fiber (𝟙 L)) (y₂ : X₂.fam.fiber (𝟙 L)),
        HEq y₁ y₂ → HEq (X₁.fam.restr τ (𝟙 L) y₁) (X₂.fam.restr τ (𝟙 L) y₂) := by
      rintro _ _ rfl _ _ hy; cases eq_of_heq hy; rfl
    exact haux _ _ (hat1 σ hσ) x₁ x₂ hx
  · dsimp only [GlueData.pull, univGlueData]
    have h2 : ∀ (X₁ X₂ : FibFam.{u} L), X₁ = X₂ → HEq X₁.comp X₂.comp := by rintro _ _ rfl; rfl
    exact (cast_heq _ _).trans ((h2 _ _ (hat1 σ hσ)).trans (cast_heq _ _).symm)
  · dsimp only [GlueData.pull, univGlueData]
    have hmap : ∀ {A₁ A₂ : FibFam.{u} L} (_hA : A₁ = A₂)
        (e₁ : CubicalEquiv A₁ ((B.pull f).pull σ)) (e₂ : CubicalEquiv A₂ ((B.pull f).pull σ)),
        HEq e₁ e₂ → ∀ (y₁ : A₁.fam.fiber (𝟙 L)) (y₂ : A₂.fam.fiber (𝟙 L)), HEq y₁ y₂ →
        e₁.toMap.map (𝟙 L) y₁ = e₂.toMap.map (𝟙 L) y₂ := by
      rintro _ _ rfl _ _ he _ _ hy; cases eq_of_heq he; cases eq_of_heq hy; rfl
    refine hmap (hat1 σ hσ) (univEquivAt g φ u B hagree (σ ≫ f) ((Face.holds_subst_iff φ f σ).mp hσ))
      (univEquivAt (cubeLift f ≫ g) (Face.subst f φ) (u.pull f) (B.pull f) hagree' σ hσ) ?_ x₁ x₂ hx
    dsimp only [univEquivAt]
    have hcast : ∀ {A₁ A₂ B₁ B₂ : FibFam.{u} L} (_hA : A₁ = A₂) (_hB : B₁ = B₂)
        (e : CubicalEquiv A₁ B₁), HEq (_hA ▸ _hB ▸ e : CubicalEquiv A₂ B₂) e := by
      rintro _ _ _ _ rfl rfl _; rfl
    have hcong : ∀ (E₁ E₂ : FibFam.{u} (CubeCat.prod L CubeCat.one)), E₁ = E₂ →
        HEq (coeBackEquiv E₁) (coeBackEquiv E₂) := by rintro _ _ rfl; rfl
    exact (hcast _ _ (coeBackEquiv _)).trans ((hcong _ _ (hline σ hσ _ _)).trans (hcast _ _ (coeBackEquiv _)).symm)
  · dsimp only [GlueData.pull, univGlueData]
    refine univTransportExtend_heq (hat1 σ hσ)
      (univEquivAt g φ u B hagree (σ ≫ f) ((Face.holds_subst_iff φ f σ).mp hσ))
      (univEquivAt (cubeLift f ≫ g) (Face.subst f φ) (u.pull f) (B.pull f) hagree' σ hσ) ?_
      _ _ _ _ b ψ pf₁ pf₂ hpf
    dsimp only [univEquivAt]
    have hcast : ∀ {A₁ A₂ B₁ B₂ : FibFam.{u} L} (_hA : A₁ = A₂) (_hB : B₁ = B₂)
        (e : CubicalEquiv A₁ B₁), HEq (_hA ▸ _hB ▸ e : CubicalEquiv A₂ B₂) e := by
      rintro _ _ _ _ rfl rfl _; rfl
    have hcong : ∀ (E₁ E₂ : FibFam.{u} (CubeCat.prod L CubeCat.one)), E₁ = E₂ →
        HEq (coeBackEquiv E₁) (coeBackEquiv E₂) := by rintro _ _ rfl; rfl
    exact (hcast _ _ (coeBackEquiv _)).trans ((hcong _ _ (hline σ hσ _ _)).trans (hcast _ _ (coeBackEquiv _)).symm)

/-- CCHM Kan composition structure on the universe family `univHSFam.{u} I`! -/
def univFibFam_comp (I : CubeCat) : CompStruct (univHSFam.{u} I) where
  comp {J} g φ u B hagree := strictGlueFam (univGlueData g φ u B hagree)
  comp_face {J} g φ u B hagree {K} σ hσ := by
    dsimp only [univHSFam]
    rw [strictGlueFam_pull_of_holds (univGlueData g φ u B hagree) σ hσ]
    dsimp only [univGlueData]
    have haux : ∀ (F₁ : HSFam.{u} K) (X : FibFam.{u} K) (hF : F₁ = X.fam),
        (⟨F₁, cast (congrArg CompStruct hF.symm) X.comp⟩ : FibFam.{u} K) = X := by
      rintro F₁ ⟨F, c⟩ hF; dsimp only at hF; subst hF; rfl
    refine haux _ (u.at1.val σ hσ) (HSFam.ext (fun {M} τ => ?_) (fun {N M} τ₁ τ₂ x y hxy => ?_))
    · change (u.at1.val (τ ≫ σ) (Face.holds_comp τ hσ)).fam.fiber (𝟙 M) = (u.at1.val σ hσ).fam.fiber τ
      rw [← u.at1.nat τ σ hσ]; rfl
    · refine (cast_heq _ _).trans ?_
      have h1 : ∀ (X : FibFam.{u} M) (hX : (u.at1.val σ hσ).pull τ₂ = X)
          (x' : X.fam.fiber (𝟙 M)) (y' : (u.at1.val σ hσ).fam.fiber τ₂),
          HEq x' y' → HEq (X.fam.restr τ₁ (𝟙 M) x') ((u.at1.val σ hσ).fam.restr τ₁ τ₂ y') := by
        rintro _ rfl _ _ h; cases eq_of_heq h; rfl
      exact h1 _ (u.at1.nat τ₂ σ hσ) x y hxy
  comp_natural {K J} f g φ u B hagree := by
    dsimp only [univHSFam]
    refine heq_of_eq ((strictGlueFam_pull f (univGlueData g φ u B hagree)).trans ?_)
    exact congrArg strictGlueFam (univGlueData_pull f g φ u B hagree _)

/-- **Fibrancy of the Cubical Universe**: `univFibFam.{u} I : FibFam.{u + 1} I`! -/
def univFibFam (I : CubeCat) : FibFam.{u + 1} I :=
  ⟨univHSFam.{u} I, univFibFam_comp.{u} I⟩

theorem univFibFam_pull {K J : CubeCat} (f : K ⟶ J) :
    (univFibFam.{u} J).pull f = univFibFam.{u} K := by
  dsimp only [univFibFam, FibFam.pull, univFibFam_comp, CompStruct.pull]
  rfl

/-! ## 3. Cumulative Ambient-Polymorphic `fibUAt` & `cubicalUHomSeq : UHomSeq cSet.{4}` -/

/-- `ChosenTerminal` instance on `cSet.{u}` via the constant presheaf `PUnit`. -/
instance cSetChosenTerminal : ChosenTerminal cSet.{u} where
  terminal := (Functor.const CubeCatᵒᵖ).obj PUnit
  isTerminal := IsTerminal.ofUniqueHom
    (fun _ => { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit, naturality := fun _ _ _ => rfl })
    (fun _ _ => by ext _ _; rfl)

/-- Universe-lift a fibrant family `A : FibFam.{u} I` to `FibFam.{max u v} I`. -/
def FibFam.ulift {I : CubeCat} (A : FibFam.{u} I) : FibFam.{max u v} I where
  fam :=
    { fiber := fun g => ULift.{v, u} (A.fam.fiber g)
      restr := fun f g x => ULift.up (A.fam.restr f g x.down)
      restr_id := fun g x => congrArg ULift.up (A.fam.restr_id g x.down)
      restr_comp := fun h f g x => congrArg ULift.up (A.fam.restr_comp h f g x.down) }
  comp :=
    { comp := fun g φ u a₀ hagree =>
        ULift.up (A.comp.comp g φ
          { val := fun τ hτ => (u.val τ hτ).down
            nat := fun h τ hτ => congrArg ULift.down (u.nat h τ hτ) }
          a₀.down
          (fun τ hτ => congrArg ULift.down (hagree τ hτ)))
      comp_face := fun {J} g φ u a₀ hagree {K} σ hσ =>
        congrArg ULift.up (A.comp.comp_face g φ
          { val := fun τ hτ => (u.val τ hτ).down
            nat := fun h τ hτ => congrArg ULift.down (u.nat h τ hτ) }
          a₀.down (fun τ hτ => congrArg ULift.down (hagree τ hτ)) σ hσ)
      comp_natural := fun f g φ u a₀ hagree => by
        have hn := A.comp.comp_natural f g φ
          { val := fun τ hτ => (u.val τ hτ).down
            nat := fun h τ hτ => congrArg ULift.down (u.nat h τ hτ) }
          a₀.down
          (fun τ hτ => congrArg ULift.down (hagree τ hτ))
        have hup : ∀ {J : CubeCat} {σ₁ σ₂ : J ⟶ I} (_h : σ₁ = σ₂)
            (x₁ : A.fam.fiber σ₁) (x₂ : A.fam.fiber σ₂),
            HEq x₁ x₂ → HEq (ULift.up.{v} x₁) (ULift.up.{v} x₂) := by
          rintro _ _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
        have h1 : f ≫ CubeCat.face1 _ ≫ g = CubeCat.face1 _ ≫ cubeLift f ≫ g := by
          rw [← Category.assoc, ← Category.assoc, face1_cubeLift_eq]
        have hf0 : f ≫ CubeCat.face0 _ ≫ g = CubeCat.face0 _ ≫ cubeLift f ≫ g := by
          rw [← Category.assoc, ← Category.assoc, face0_cubeLift_eq]
        refine hup h1 _ _ (hn.trans (heq_of_eq ?_))
        have hcast_down : ∀ {J : CubeCat} {σ₁ σ₂ : J ⟶ I} (h : σ₁ = σ₂) (x : A.fam.fiber σ₁),
            cast (congrArg A.fam.fiber h) x = (cast (congrArg (fun τ => ULift.{v} (A.fam.fiber τ)) h) (ULift.up x)).down := by
          rintro _ _ _ rfl _; rfl
        have hcc : ∀ (t₁ t₂ : Tube A.fam (cubeLift f ≫ g) (Face.subst f φ)) (_ht : t₁ = t₂)
            (b₁ b₂ : A.fam.fiber (CubeCat.face0 _ ≫ cubeLift f ≫ g)) (_hb : b₁ = b₂) ha₁ ha₂,
            A.comp.comp (cubeLift f ≫ g) (Face.subst f φ) t₁ b₁ ha₁ =
            A.comp.comp (cubeLift f ≫ g) (Face.subst f φ) t₂ b₂ ha₂ := by
          rintro _ _ rfl _ _ rfl _ _; rfl
        exact hcc _ _ (PartialElem.ext fun _ _ => rfl) _ _ (hcast_down hf0 _) _ _ }

theorem FibFam.ulift_pull {K J : CubeCat} (f : K ⟶ J) (A : FibFam.{u} J) :
    (A.ulift.{u, v}).pull f = (A.pull f).ulift.{u, v} := by
  dsimp only [FibFam.ulift, FibFam.pull, CompStruct.pull]
  rfl

set_option linter.checkUnivs false in
/-- Ambient-polymorphic fibrant cubical universe `fibUAt.{v, w} : UnstructuredUniverse cSet.{max (v + 1) w}`
    classifying fibrant families in `Type v` inside `cSet.{max (v + 1) w}`! -/
abbrev fibUAt : UnstructuredUniverse cSet.{max (v + 1) w} where
  Ty :=
    { obj := fun I => ULift.{w, v + 1} (FibFam.{v} I.unop)
      map := fun f => TypeCat.ofHom fun A => ULift.up (A.down.pull f.unop)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  Tm :=
    { obj := fun I => ULift.{w, v + 1} (Σ A : FibFam.{v} I.unop, A.fam.fiber (𝟙 I.unop))
      map := fun f => TypeCat.ofHom fun x => ULift.up ⟨x.down.1.pull f.unop, x.down.1.fam.restr f.unop (𝟙 _) x.down.2⟩
      map_id := fun I => by
        apply ConcreteCategory.hom_ext; rintro ⟨⟨A, a⟩⟩
        apply congrArg ULift.up; exact Sigma.ext (FibFam.pull_id A) (heq_of_eq (A.fam.restr_id (𝟙 I.unop) a))
      map_comp := fun f g => by
        apply ConcreteCategory.hom_ext; rintro ⟨⟨A, a⟩⟩
        apply congrArg ULift.up; exact Sigma.ext (FibFam.pull_comp g.unop f.unop A).symm
          (heq_of_eq (A.fam.restr_comp g.unop f.unop (𝟙 _) a)) }
  tp :=
    { app := fun _ => TypeCat.ofHom fun x => ULift.up x.down.1
      naturality := fun _ _ _ => rfl }
  ext {Γ} A :=
    { obj := fun I => Σ γ : Γ.obj I, (A.app I γ).down.fam.fiber (𝟙 I.unop)
      map := fun {I J} f => TypeCat.ofHom fun p =>
        ⟨Γ.map f p.1,
          cast (congrArg (fun X : ULift.{w, v + 1} (FibFam.{v} J.unop) => X.down.fam.fiber (𝟙 J.unop))
            (ConcreteCategory.congr_hom (A.naturality f) p.1).symm)
            ((A.app I p.1).down.fam.restr f.unop (𝟙 I.unop) p.2)⟩
      map_id := fun I => by
        apply ConcreteCategory.hom_ext; rintro ⟨γ, a⟩
        have hγ : Γ.map (𝟙 I) γ = γ := ConcreteCategory.congr_hom (Γ.map_id I) γ
        apply Sigma.ext hγ
        exact (cast_heq _ _).trans (heq_of_eq ((A.app I γ).down.fam.restr_id (𝟙 I.unop) a))
      map_comp := fun {I J K} f g => by
        apply ConcreteCategory.hom_ext; rintro ⟨γ, a⟩
        have hγ : Γ.map (f ≫ g) γ = Γ.map g (Γ.map f γ) := ConcreteCategory.congr_hom (Γ.map_comp f g) γ
        apply Sigma.ext hγ
        refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
        have hnat := ConcreteCategory.congr_hom (A.naturality f) γ
        have haux : ∀ (X : ULift.{w, v + 1} (FibFam.{v} J.unop))
            (hX : ULift.up ((A.app I γ).down.pull f.unop) = X),
            HEq ((A.app I γ).down.fam.restr (g.unop ≫ f.unop) (𝟙 I.unop) a)
              (X.down.fam.restr g.unop (𝟙 J.unop)
                (cast (congrArg (fun Y : ULift.{w, v + 1} (FibFam.{v} J.unop) => Y.down.fam.fiber (𝟙 J.unop)) hX)
                  ((A.app I γ).down.fam.restr f.unop (𝟙 I.unop) a))) := by
          rintro _ rfl; exact heq_of_eq ((A.app I γ).down.fam.restr_comp g.unop f.unop (𝟙 I.unop) a)
        exact haux (A.app J (Γ.map f γ)) hnat.symm }
  disp {Γ} A :=
    { app := fun _ => TypeCat.ofHom fun p => p.1
      naturality := fun _ _ _ => rfl }
  var {Γ} A :=
    { app := fun _ => TypeCat.ofHom fun p => ULift.up ⟨(A.app _ p.1).down, p.2⟩
      naturality := fun {I J} f => by
        apply ConcreteCategory.hom_ext; rintro ⟨γ, a⟩
        apply congrArg ULift.up
        have hnat := ConcreteCategory.congr_hom (A.naturality f) γ
        have h1 : (A.app J (Γ.map f γ)).down = (A.app I γ).down.pull f.unop := congrArg ULift.down hnat
        exact Sigma.ext h1 (cast_heq _ _) }
  disp_pullback {Γ} A :=
    { w := by ext I ⟨γ, a⟩; rfl
      isLimit' := ⟨PullbackCone.IsLimit.mk _
        (fun s =>
          { app := fun I => TypeCat.ofHom fun x =>
              ⟨s.snd.app I x,
                cast (congrArg (fun X : ULift.{w, v + 1} (FibFam.{v} I.unop) => X.down.fam.fiber (𝟙 I.unop))
                  (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition I) x))
                  (s.fst.app I x).down.2⟩
            naturality := fun {I J} f => by
              apply ConcreteCategory.hom_ext; intro x
              have hsnd := ConcreteCategory.congr_hom (s.snd.naturality f) x
              apply Sigma.ext hsnd
              refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
              have hfst := ConcreteCategory.congr_hom (s.fst.naturality f) x
              have hval : HEq ((s.fst.app J (s.pt.map f x)).down.2)
                  ((s.fst.app I x).down.1.fam.restr f.unop (𝟙 I.unop) (s.fst.app I x).down.2) := by
                have h := congrArg ULift.down hfst
                have hs : ∀ {p q : Σ X : FibFam.{v} J.unop, X.fam.fiber (𝟙 J.unop)}, p = q → HEq p.2 q.2 := by
                  rintro _ _ rfl; rfl
                exact hs h
              have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition I) x
              have haux : ∀ (X₁ X₂ : ULift.{w, v + 1} (FibFam.{v} I.unop)) (_hX : X₁ = X₂)
                  (a₁ : X₁.down.fam.fiber (𝟙 I.unop)) (a₂ : X₂.down.fam.fiber (𝟙 I.unop)), HEq a₁ a₂ →
                  HEq (X₁.down.fam.restr f.unop (𝟙 I.unop) a₁) (X₂.down.fam.restr f.unop (𝟙 I.unop) a₂) := by
                rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
              exact hval.trans (haux _ _ hcond _ _ (cast_heq _ _).symm) })
        (fun s => by
          apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro x
          change ULift.up _ = s.fst.app I x
          apply congrArg ULift.up
          have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition I) x
          exact Sigma.ext (congrArg ULift.down hcond).symm (cast_heq _ _))
        (fun s => by ext I x; rfl)
        (fun s m hm1 hm2 => by
          apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro x
          have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hm2 I) x
          apply Sigma.ext h2
          have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hm1 I) x
          have h1' : (⟨(A.app I (m.app I x).1).down, (m.app I x).2⟩ :
              Σ X : FibFam.{v} I.unop, X.fam.fiber (𝟙 I.unop)) = (s.fst.app I x).down :=
            congrArg ULift.down h1
          have hs : ∀ {p q : Σ X : FibFam.{v} I.unop, X.fam.fiber (𝟙 I.unop)}, p = q → HEq p.2 q.2 := by
            rintro _ _ rfl; rfl
          exact (hs h1').trans (cast_heq _ _).symm)⟩ }

/-- Cumulative universe lift `Hom fibUAt.{v, max (v + 2) w} fibUAt.{v + 1, max (v + 2) w}` via `FibFam.ulift`. -/
def fibUAt_hom :
    Hom fibUAt.{v, max (v + 2) w} fibUAt.{v + 1, max (v + 2) w} where
  mapTy :=
    { app := fun I => TypeCat.ofHom fun (A : ULift.{max (v + 2) w, v + 1} (FibFam.{v} I.unop)) =>
        (ULift.up (A.down.ulift.{v, v + 1}) : ULift.{max (v + 2) w, v + 2} (FibFam.{v + 1} I.unop))
      naturality := fun _ _ f => by
        apply ConcreteCategory.hom_ext; intro A
        exact congrArg ULift.up (FibFam.ulift_pull f.unop A.down).symm }
  mapTm :=
    { app := fun I => TypeCat.ofHom fun (x : ULift.{max (v + 2) w, v + 1} (Σ A : FibFam.{v} I.unop, A.fam.fiber (𝟙 I.unop))) =>
        (ULift.up ⟨x.down.1.ulift.{v, v + 1}, ULift.up x.down.2⟩ :
          ULift.{max (v + 2) w, v + 2} (Σ A : FibFam.{v + 1} I.unop, A.fam.fiber (𝟙 I.unop)))
      naturality := fun _ _ f => by
        apply ConcreteCategory.hom_ext; rintro ⟨⟨A, a⟩⟩
        apply congrArg ULift.up
        exact Sigma.ext (FibFam.ulift_pull f.unop A).symm HEq.rfl }
  pb :=
    { w := by ext _ _; rfl
      isLimit' := ⟨PullbackCone.IsLimit.mk _
        (fun s =>
          { app := fun I => TypeCat.ofHom fun x =>
              (ULift.up ⟨(s.snd.app I x).down,
                (cast (congrArg (fun X : ULift.{max (v + 2) w, v + 2} (FibFam.{v + 1} I.unop) => X.down.fam.fiber (𝟙 I.unop))
                  (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition I) x))
                  (s.fst.app I x).down.2).down⟩ :
                ULift.{max (v + 2) w, v + 1} (Σ A : FibFam.{v} I.unop, A.fam.fiber (𝟙 I.unop)))
            naturality := fun {I J} f => by
              apply ConcreteCategory.hom_ext; intro x
              apply congrArg ULift.up
              have hsnd := ConcreteCategory.congr_hom (s.snd.naturality f) x
              apply Sigma.ext (congrArg ULift.down hsnd)
              have hfst := ConcreteCategory.congr_hom (s.fst.naturality f) x
              have hval : HEq (s.fst.app J (s.pt.map f x)).down.2
                  ((s.fst.app I x).down.1.fam.restr f.unop (𝟙 I.unop) (s.fst.app I x).down.2) := by
                have h := congrArg ULift.down hfst
                have hs : ∀ {p q : Σ X : FibFam.{v + 1} J.unop, X.fam.fiber (𝟙 J.unop)}, p = q → HEq p.2 q.2 := by
                  rintro _ _ rfl; rfl
                exact hs h
              have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition I) x
              have hcondJ := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition J) (s.pt.map f x)
              have haux : ∀ (X : FibFam.{v + 1} I.unop) (A : FibFam.{v} I.unop) (hX : X = A.ulift.{v, v + 1})
                  (a : X.fam.fiber (𝟙 I.unop))
                  (Y : FibFam.{v + 1} J.unop) (B' : FibFam.{v} J.unop) (hY : Y = B'.ulift.{v, v + 1})
                  (b : Y.fam.fiber (𝟙 J.unop))
                  (hAB : B' = A.pull f.unop)
                  (hab : HEq b (X.fam.restr f.unop (𝟙 I.unop) a)),
                  HEq (cast (congrArg (fun Z : FibFam.{v + 1} J.unop => Z.fam.fiber (𝟙 J.unop)) hY) b).down
                      (A.fam.restr f.unop (𝟙 I.unop) (cast (congrArg (fun Z : FibFam.{v + 1} I.unop => Z.fam.fiber (𝟙 I.unop)) hX) a).down) := by
                rintro _ A rfl a _ _ rfl b rfl hab
                cases eq_of_heq hab; rfl
              exact haux _ _ (congrArg ULift.down hcond) (s.fst.app I x).down.2
                _ _ (congrArg ULift.down hcondJ) (s.fst.app J (s.pt.map f x)).down.2
                (congrArg ULift.down hsnd) hval })
        (fun s => by
          apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro x
          change ULift.up _ = s.fst.app I x
          apply congrArg ULift.up
          have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition I) x
          exact Sigma.ext (congrArg ULift.down hcond).symm (by
            have haux : ∀ (X : FibFam.{v + 1} I.unop) (A : FibFam.{v} I.unop) (hX : X = A.ulift.{v, v + 1})
                (a : X.fam.fiber (𝟙 I.unop)),
                HEq (ULift.up.{v + 1, v} (cast (congrArg (fun Z : FibFam.{v + 1} I.unop => Z.fam.fiber (𝟙 I.unop)) hX) a).down) a := by
              rintro _ A rfl ⟨a⟩; rfl
            exact haux _ _ (congrArg ULift.down hcond) (s.fst.app I x).down.2))
        (fun s => by ext; rfl)
        (fun s m hm1 hm2 => by
          apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro x
          change ULift.up _ = ULift.up _
          apply congrArg ULift.up
          have h2 := congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hm2 I) x)
          apply Sigma.ext h2
          have h1 := congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hm1 I) x)
          have hcond := congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition I) x)
          have haux : ∀ (A₁ A₂ : FibFam.{v} I.unop) (_hA : A₁ = A₂) (X : FibFam.{v + 1} I.unop)
              (hX : X = A₂.ulift.{v, v + 1}) (a : A₁.fam.fiber (𝟙 I.unop)) (b : X.fam.fiber (𝟙 I.unop)),
              HEq (ULift.up.{v + 1, v} a) b →
              HEq a (cast (congrArg (fun Z : FibFam.{v + 1} I.unop => Z.fam.fiber (𝟙 I.unop)) hX) b).down := by
            rintro A₁ _ rfl _ rfl a ⟨b⟩ hab; cases eq_of_heq hab; rfl
          have hs : ∀ {p q : Σ X : FibFam.{v + 1} I.unop, X.fam.fiber (𝟙 I.unop)}, p = q → HEq p.2 q.2 := by
            rintro _ _ rfl; rfl
          exact haux _ _ h2 _ hcond (m.app I x).down.2 (s.fst.app I x).down.2 (hs h1))⟩ }

/-- **Russell Universe Embedding** `fibUAt_uHom : UHom fibUAt.{v, max (v + 2) w} fibUAt.{v + 1, max (v + 2) w}`,
    using universe fibrancy `univFibFam.{v}` to classify `fibUAt.{v}.Ty` as a type in `fibUAt.{v + 1}`! -/
def fibUAt_uHom :
    UHom fibUAt.{v, max (v + 2) w} fibUAt.{v + 1, max (v + 2) w} :=
  UHom.ofTyIsoExt fibUAt_hom.{v, w}
    (U := { app := fun I => TypeCat.ofHom fun _ =>
              (ULift.up (univFibFam.{v} I.unop) : ULift.{max (v + 2) w, v + 2} (FibFam.{v + 1} I.unop)),
            naturality := fun _ _ f => by
              apply ConcreteCategory.hom_ext; intro _
              exact congrArg ULift.up (univFibFam_pull f.unop).symm })
    { hom := { app := fun I => TypeCat.ofHom fun (A : ULift.{max (v + 2) w, v + 1} (FibFam.{v} I.unop)) =>
                 ⟨PUnit.unit, A.down⟩,
               naturality := fun _ _ f => by
                 apply ConcreteCategory.hom_ext; intro A
                 apply Sigma.ext rfl
                 exact HEq.rfl }
      inv := { app := fun I => TypeCat.ofHom fun p =>
                 (ULift.up p.2 : ULift.{max (v + 2) w, v + 1} (FibFam.{v} I.unop)),
               naturality := fun _ _ f => by
                 apply ConcreteCategory.hom_ext; intro p
                 apply congrArg ULift.up
                 exact eq_of_heq (cast_heq (by rfl) (p.2.pull f.unop)) }
      hom_inv_id := by ext; rfl
      inv_hom_id := by
        apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; rintro ⟨⟨⟩, _⟩; rfl }

/-- **Cumulative 4-Level Cubical Universe Sequence** `cubicalUHomSeq : UHomSeq cSet.{4}`
    (`length := 3`, levels `0, 1, 2, 3`, all inside `cSet.{4}`)! -/
def cubicalUHomSeq : UHomSeq cSet.{4} where
  length := 3
  univMax_le := by decide
  objs i h := match i with
    | 0 => fibUAt.{0, 4}
    | 1 => fibUAt.{1, 4}
    | 2 => fibUAt.{2, 4}
    | 3 => fibUAt.{3, 4}
    | _ + 4 => False.elim (by omega)
  homSucc' i h := match i with
    | 0 => fibUAt_uHom.{0, 4}
    | 1 => fibUAt_uHom.{1, 4}
    | 2 => fibUAt_uHom.{2, 4}
    | _ + 3 => False.elim (by omega)

end

end Cubical
