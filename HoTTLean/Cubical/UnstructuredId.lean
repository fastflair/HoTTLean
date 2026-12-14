module

public import HoTTLean.Cubical.Unstructured
public import HoTTLean.Cubical.Univalence

/-!
# Unstructured Identity Types (`PolymorphicIdIntro`) & Cubical Path-J on `fibU`

Wires cubical `Path` types (`fibPathFam`) into `Model.UnstructuredUniverse` on `fibU.{u}`:
1. **`fibPathFam_pull`**: exact naturality of `fibPathFam` under cube pullback `σ : K ⟶ I`.
2. **`fibU_polyIdIntro : Model.UnstructuredUniverse.PolymorphicIdIntro fibU.{u} fibU.{u}`**:
   strict `Id`, `refl`, `Id_comp`, `refl_comp`, `refl_tp` on `fibU.{u}`.
3. **Cubical Path-J Eliminator (`fibU_pathJ`)**:
   uses the De Morgan meet connection `CompStruct.connMeet` to build the contracting line
   `i ↦ (p(i), λ j. p(i ∧ j))` from `(a, refl a)` to `(y, p)` in `motiveCtx`, and transports `c`
   along `C` via Kan coercion (`CompStruct.coe`), giving:
   - strict typing (`fibU_pathJ_tp : fibU_pathJ ... ≫ fibU.tp = C`),
   - strict naturality (`fibU_pathJ_comp`),
   - exact discrete β-rule (`fibU_pathJ_refl_ofDiscrete`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Model Model.UnstructuredUniverse

namespace Cubical

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe u

/-! ## 1. Pullback Naturality of `fibPathFam` -/

theorem pshPathFam_pull {K I : CubeCat} (σ : K ⟶ I)
    (A : HSFam.{u} I) (a₀ a₁ : A.fiber (𝟙 I)) :
    (pshPathFam A a₀ a₁).pull σ =
      pshPathFam (A.pull σ) (A.restr σ (𝟙 I) a₀) (A.restr σ (𝟙 I) a₁) := by
  apply HSFam.ext
  · intro J g
    dsimp only [HSFam.pull, pshPathFam]
    congr 1
    funext p
    have h0 : A.restr (g ≫ σ) (𝟙 I) a₀ = A.restr g σ (A.restr σ (𝟙 I) a₀) := A.restr_comp g σ (𝟙 I) a₀
    have h1 : A.restr (g ≫ σ) (𝟙 I) a₁ = A.restr g σ (A.restr σ (𝟙 I) a₁) := A.restr_comp g σ (𝟙 I) a₁
    rw [h0, h1]; rfl
  · intro L J f g x₁ x₂ hx
    dsimp only [HSFam.pull, pshPathFam]
    have hsub : ∀ {α : Type u} {P₁ P₂ : α → Prop} (hP : P₁ = P₂)
        (u₁ : Subtype P₁) (u₂ : Subtype P₂), HEq u₁ u₂ → u₁.1 = u₂.1 := by
      rintro _ _ _ rfl _ _ hu; cases eq_of_heq hu; rfl
    have hsub_heq : ∀ {α : Type u} {P₁ P₂ : α → Prop} (hP : P₁ = P₂)
        (u₁ : Subtype P₁) (u₂ : Subtype P₂), u₁.1 = u₂.1 → HEq u₁ u₂ := by
      rintro _ _ _ rfl ⟨v₁, _⟩ ⟨v₂, _⟩ hv; cases hv; rfl
    have hP : (fun p : A.fiber (CubeCat.wk J ≫ g ≫ σ) =>
        HEq (A.restr (CubeCat.face0 J) (CubeCat.wk J ≫ g ≫ σ) p) (A.restr (g ≫ σ) (𝟙 I) a₀) ∧
        HEq (A.restr (CubeCat.face1 J) (CubeCat.wk J ≫ g ≫ σ) p) (A.restr (g ≫ σ) (𝟙 I) a₁)) =
        (fun p : A.fiber (CubeCat.wk J ≫ g ≫ σ) =>
        HEq (A.restr (CubeCat.face0 J) (CubeCat.wk J ≫ g ≫ σ) p) (A.restr g σ (A.restr σ (𝟙 I) a₀)) ∧
        HEq (A.restr (CubeCat.face1 J) (CubeCat.wk J ≫ g ≫ σ) p) (A.restr g σ (A.restr σ (𝟙 I) a₁))) := by
      funext p; rw [A.restr_comp g σ (𝟙 I) a₀, A.restr_comp g σ (𝟙 I) a₁]; rfl
    have hPL : (fun p : A.fiber (CubeCat.wk L ≫ (f ≫ g) ≫ σ) =>
        HEq (A.restr (CubeCat.face0 L) (CubeCat.wk L ≫ (f ≫ g) ≫ σ) p) (A.restr ((f ≫ g) ≫ σ) (𝟙 I) a₀) ∧
        HEq (A.restr (CubeCat.face1 L) (CubeCat.wk L ≫ (f ≫ g) ≫ σ) p) (A.restr ((f ≫ g) ≫ σ) (𝟙 I) a₁)) =
        (fun p : A.fiber (CubeCat.wk L ≫ (f ≫ g) ≫ σ) =>
        HEq (A.restr (CubeCat.face0 L) (CubeCat.wk L ≫ (f ≫ g) ≫ σ) p) (A.restr (f ≫ g) σ (A.restr σ (𝟙 I) a₀)) ∧
        HEq (A.restr (CubeCat.face1 L) (CubeCat.wk L ≫ (f ≫ g) ≫ σ) p) (A.restr (f ≫ g) σ (A.restr σ (𝟙 I) a₁))) := by
      funext p; rw [A.restr_comp (f ≫ g) σ (𝟙 I) a₀, A.restr_comp (f ≫ g) σ (𝟙 I) a₁]; rfl
    have hv := hsub hP x₁ x₂ hx
    refine hsub_heq hPL _ _ ?_
    dsimp only
    rw [hv]; rfl

theorem fibPathFam_pull {K I : CubeCat} (σ : K ⟶ I)
    (A : FibFam.{u} I) (a₀ a₁ : A.fam.fiber (𝟙 I)) :
    (fibPathFam A a₀ a₁).pull σ =
      fibPathFam (A.pull σ) (A.fam.restr σ (𝟙 I) a₀) (A.fam.restr σ (𝟙 I) a₁) := by
  refine fibFam_ext (pshPathFam_pull σ A.fam a₀ a₁) ?_
  intro J g φ u₁ u₂ hu p₁ p₂ hp h₁ h₂
  have hsub_heq : ∀ {α : Type u} {P₁ P₂ : α → Prop} (hP : P₁ = P₂)
      (x₁ : Subtype P₁) (x₂ : Subtype P₂), x₁.1 = x₂.1 → HEq x₁ x₂ := by
    rintro _ _ _ rfl ⟨v₁, _⟩ ⟨v₂, _⟩ hv; cases hv; rfl
  have hP : (fun p : A.fam.fiber (CubeCat.wk J ≫ CubeCat.face1 J ≫ g ≫ σ) =>
      HEq (A.fam.restr (CubeCat.face0 J) (CubeCat.wk J ≫ CubeCat.face1 J ≫ g ≫ σ) p) (A.fam.restr (CubeCat.face1 J ≫ g ≫ σ) (𝟙 I) a₀) ∧
      HEq (A.fam.restr (CubeCat.face1 J) (CubeCat.wk J ≫ CubeCat.face1 J ≫ g ≫ σ) p) (A.fam.restr (CubeCat.face1 J ≫ g ≫ σ) (𝟙 I) a₁)) =
      (fun p : A.fam.fiber (CubeCat.wk J ≫ CubeCat.face1 J ≫ g ≫ σ) =>
      HEq (A.fam.restr (CubeCat.face0 J) (CubeCat.wk J ≫ CubeCat.face1 J ≫ g ≫ σ) p) (A.fam.restr (CubeCat.face1 J ≫ g) σ (A.fam.restr σ (𝟙 I) a₀)) ∧
      HEq (A.fam.restr (CubeCat.face1 J) (CubeCat.wk J ≫ CubeCat.face1 J ≫ g ≫ σ) p) (A.fam.restr (CubeCat.face1 J ≫ g) σ (A.fam.restr σ (𝟙 I) a₁))) := by
    funext p
    have h0 : A.fam.restr (CubeCat.face1 J ≫ g ≫ σ) (𝟙 I) a₀ =
        A.fam.restr (CubeCat.face1 J ≫ g) σ (A.fam.restr σ (𝟙 I) a₀) :=
      A.fam.restr_comp (CubeCat.face1 J ≫ g) σ (𝟙 I) a₀
    have h1 : A.fam.restr (CubeCat.face1 J ≫ g ≫ σ) (𝟙 I) a₁ =
        A.fam.restr (CubeCat.face1 J ≫ g) σ (A.fam.restr σ (𝟙 I) a₁) :=
      A.fam.restr_comp (CubeCat.face1 J ≫ g) σ (𝟙 I) a₁
    rw [h0, h1]
  refine hsub_heq hP _ _ ?_
  dsimp only [FibFam.pull, fibPathFam, CompStruct.pull, pshPathFam_comp]
  refine eq_of_heq ((cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm))
  have hcomp_cong : ∀ (t₁ t₂ : Tube A.fam (cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ g ≫ σ)
      (Face.or (Face.subst (CubeCat.wk J) φ) (Face.or (Face.eq0 ((CubeCat.snd J CubeCat.one) 0)) (Face.eq1 ((CubeCat.snd J CubeCat.one) 0)))))
      (_ : ∀ {M} (τ : M ⟶ CubeCat.prod (CubeCat.prod J CubeCat.one) CubeCat.one) hτ, t₁.val τ hτ = t₂.val τ hτ)
      (b₁ b₂ : A.fam.fiber (CubeCat.face0 (CubeCat.prod J CubeCat.one) ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ g ≫ σ))
      (_ : b₁ = b₂) h₁' h₂',
      HEq (A.comp.comp _ _ t₁ b₁ h₁') (A.comp.comp _ _ t₂ b₂ h₂') := by
    rintro t₁ t₂ ht b₁ b₂ hb _ _
    have ht' : t₁ = t₂ := PartialElem.ext fun τ hτ => ht τ hτ
    cases ht'; cases hb; rfl
  refine hcomp_cong _ _ ?_ _ _ ?_ _ _
  · intro M τ hτ
    dsimp only [PartialElem.union]
    by_cases hφ : (Face.subst τ (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.subst (CubeCat.wk J) φ))).1 (fun _ => .mid) = true
    · simp only [hφ, ↓reduceDIte]
      have hu_val : ∀ (F₁ F₂ : HSFam.{u} K) (hF : F₁ = F₂) (v₁ : Tube F₁ g φ) (v₂ : Tube F₂ g φ),
          HEq v₁ v₂ →
          ∀ (hτ₁ : (Face.subst (CubeCat.wk J) φ).holds (τ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one))),
          HEq (v₁.val (τ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) hτ₁)
            (v₂.val (τ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) hτ₁) := by
        rintro _ _ rfl _ _ hv _; cases eq_of_heq hv; rfl
      have hsub_val : ∀ {α : Type u} {P₁ P₂ : α → Prop} (hP : P₁ = P₂)
          (x₁ : Subtype P₁) (x₂ : Subtype P₂), HEq x₁ x₂ → x₁.1 = x₂.1 := by
        rintro _ _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      have hPτ : (fun p : A.fam.fiber (CubeCat.wk M ≫ (τ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) ≫ g ≫ σ) =>
          HEq (A.fam.restr (CubeCat.face0 M) _ p) (A.fam.restr ((τ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) ≫ g ≫ σ) (𝟙 I) a₀) ∧
          HEq (A.fam.restr (CubeCat.face1 M) _ p) (A.fam.restr ((τ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) ≫ g ≫ σ) (𝟙 I) a₁)) =
          (fun p : A.fam.fiber (CubeCat.wk M ≫ (τ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) ≫ g ≫ σ) =>
          HEq (A.fam.restr (CubeCat.face0 M) _ p) (A.fam.restr ((τ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) ≫ g) σ (A.fam.restr σ (𝟙 I) a₀)) ∧
          HEq (A.fam.restr (CubeCat.face1 M) _ p) (A.fam.restr ((τ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) ≫ g) σ (A.fam.restr σ (𝟙 I) a₁))) := by
        funext p
        have h0 : A.fam.restr ((τ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) ≫ g ≫ σ) (𝟙 I) a₀ =
            A.fam.restr ((τ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) ≫ g) σ (A.fam.restr σ (𝟙 I) a₀) :=
          A.fam.restr_comp ((τ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) ≫ g) σ (𝟙 I) a₀
        have h1 : A.fam.restr ((τ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) ≫ g ≫ σ) (𝟙 I) a₁ =
            A.fam.restr ((τ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) ≫ g) σ (A.fam.restr σ (𝟙 I) a₁) :=
          A.fam.restr_comp ((τ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) ≫ g) σ (𝟙 I) a₁
        rw [h0, h1]
      have hτ₁ : (Face.subst (CubeCat.wk J) φ).holds (τ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) := by
        have h1 : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.subst (CubeCat.wk J) φ)).holds τ :=
          (Face.eq_top_iff_mid _).mpr hφ
        rw [Face.holds_subst_iff, Category.assoc]
        have hw : cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J =
            CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J := by
          dsimp only [cubeSwap, CubeCat.wk]
          rw [← Category.assoc, CubeCat.pair_fst, CubeCat.pair_fst]
        rw [Category.assoc, hw, ← Category.assoc]
        rw [Face.holds_subst_iff, Face.holds_subst_iff] at h1; exact h1
      have hvu := hu_val _ _ (pshPathFam_pull σ A.fam a₀ a₁) u₁ u₂ hu hτ₁
      have h1 := hsub_val hPτ _ _ hvu
      exact eq_of_heq ((cast_heq _ _).trans ((heq_of_eq (congrArg (A.fam.restr _ _) h1)).trans (cast_heq _ _).symm))
    · simp only [hφ, Bool.false_eq_true, ↓reduceDIte]
      by_cases h0 : (Face.subst τ (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq0 ((CubeCat.snd J CubeCat.one) 0)))).1 (fun _ => .mid) = true
      · simp only [h0, ↓reduceDIte]
        exact A.fam.restr_comp (τ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ g) σ (𝟙 I) a₀
      · simp only [h0, Bool.false_eq_true, ↓reduceDIte]
        exact A.fam.restr_comp (τ ≫ cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ g) σ (𝟙 I) a₁
  · have hsub_val : ∀ {α : Type u} {P₁ P₂ : α → Prop} (hP : P₁ = P₂)
        (x₁ : Subtype P₁) (x₂ : Subtype P₂), HEq x₁ x₂ → x₁.1 = x₂.1 := by
      rintro _ _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
    have hP0 : (fun p : A.fam.fiber (CubeCat.wk J ≫ CubeCat.face0 J ≫ g ≫ σ) =>
        HEq (A.fam.restr (CubeCat.face0 J) _ p) (A.fam.restr (CubeCat.face0 J ≫ g ≫ σ) (𝟙 I) a₀) ∧
        HEq (A.fam.restr (CubeCat.face1 J) _ p) (A.fam.restr (CubeCat.face0 J ≫ g ≫ σ) (𝟙 I) a₁)) =
        (fun p : A.fam.fiber (CubeCat.wk J ≫ CubeCat.face0 J ≫ g ≫ σ) =>
        HEq (A.fam.restr (CubeCat.face0 J) _ p) (A.fam.restr (CubeCat.face0 J ≫ g) σ (A.fam.restr σ (𝟙 I) a₀)) ∧
        HEq (A.fam.restr (CubeCat.face1 J) _ p) (A.fam.restr (CubeCat.face0 J ≫ g) σ (A.fam.restr σ (𝟙 I) a₁))) := by
      funext p
      have h0 : A.fam.restr (CubeCat.face0 J ≫ g ≫ σ) (𝟙 I) a₀ =
          A.fam.restr (CubeCat.face0 J ≫ g) σ (A.fam.restr σ (𝟙 I) a₀) :=
        A.fam.restr_comp (CubeCat.face0 J ≫ g) σ (𝟙 I) a₀
      have h1 : A.fam.restr (CubeCat.face0 J ≫ g ≫ σ) (𝟙 I) a₁ =
          A.fam.restr (CubeCat.face0 J ≫ g) σ (A.fam.restr σ (𝟙 I) a₁) :=
        A.fam.restr_comp (CubeCat.face0 J ≫ g) σ (𝟙 I) a₁
      rw [h0, h1]
    have hpv := hsub_val hP0 p₁ p₂ hp
    exact eq_of_heq ((cast_heq _ _).trans ((heq_of_eq hpv).trans (cast_heq _ _).symm))

theorem fibPathFam_congr {I : CubeCat} {A₁ A₂ : FibFam.{u} I} (hA : A₁ = A₂)
    {a₀ a₀' : A₁.fam.fiber (𝟙 I)} {b₀ b₀' : A₂.fam.fiber (𝟙 I)}
    (h0 : HEq a₀ b₀) (h1 : HEq a₀' b₀') :
    fibPathFam A₁ a₀ a₀' = fibPathFam A₂ b₀ b₀' := by
  subst hA; cases eq_of_heq h0; cases eq_of_heq h1; rfl

/-! ## 2. `PolymorphicIdIntro` on `fibU` -/

/-- Semantic cubical `Path` type `fibId a₀ a₁ h₀ h₁ : Γ ⟶ fibU.Ty`. -/
def fibId {Γ : cSet.{u + 1}} {A : Γ ⟶ fibU.{u}.Ty}
    (a₀ a₁ : Γ ⟶ fibU.{u}.Tm) (h₀ : a₀ ≫ fibU.{u}.tp = A) (h₁ : a₁ ≫ fibU.{u}.tp = A) :
    Γ ⟶ fibU.{u}.Ty where
  app I := TypeCat.ofHom (fun γ =>
    fibPathFam (A.app I γ)
      (cast (congrArg (fun X : FibFam.{u} I.unop => X.fam.fiber (𝟙 I.unop))
        (congrArg (fun h => h γ) (NatTrans.congr_app h₀ I))) (a₀.app I γ).2)
      (cast (congrArg (fun X : FibFam.{u} I.unop => X.fam.fiber (𝟙 I.unop))
        (congrArg (fun h => h γ) (NatTrans.congr_app h₁ I))) (a₁.app I γ).2))
  naturality I J f := type_hom_ext fun γ => by
    change fibPathFam (A.app J (Γ.map f γ)) _ _ = (fibPathFam (A.app I γ) _ _).pull f.unop
    rw [fibPathFam_pull]
    have hsnd : ∀ {α : Type (u + 1)} {β : α → Type u} {x y : Sigma β}, x = y → HEq x.2 y.2 := by
      rintro _ _ _ _ rfl; rfl
    have hnat0 : a₀.app J (Γ.map f γ) = fibTm.map f (a₀.app I γ) := congrArg (fun h => h γ) (a₀.naturality f)
    have hnat1 : a₁.app J (Γ.map f γ) = fibTm.map f (a₁.app I γ) := congrArg (fun h => h γ) (a₁.naturality f)
    have haux : ∀ (X₁ X₂ : FibFam.{u} I.unop) (hX : X₁ = X₂) (x : X₁.fam.fiber (𝟙 I.unop)),
        HEq (X₁.fam.restr f.unop (𝟙 I.unop) x)
          (X₂.fam.restr f.unop (𝟙 I.unop) (cast (congrArg (fun Y : FibFam.{u} I.unop => Y.fam.fiber (𝟙 I.unop)) hX) x)) := by
      rintro _ _ rfl _; rfl
    refine fibPathFam_congr (congrArg (fun h => h γ) (A.naturality f)) ?_ ?_
    · exact (cast_heq _ _).trans ((hsnd hnat0).trans (haux _ _ (congrArg (fun h => h γ) (NatTrans.congr_app h₀ I)) _))
    · exact (cast_heq _ _).trans ((hsnd hnat1).trans (haux _ _ (congrArg (fun h => h γ) (NatTrans.congr_app h₁ I)) _))

/-- Constant cubical path `fibRefl a ha : Γ ⟶ fibU.Tm`. -/
def fibRefl {Γ : cSet.{u + 1}} {A : Γ ⟶ fibU.{u}.Ty}
    (a : Γ ⟶ fibU.{u}.Tm) (ha : a ≫ fibU.{u}.tp = A) : Γ ⟶ fibU.{u}.Tm where
  app I := TypeCat.ofHom (fun γ =>
    let aγ : (A.app I γ).fam.fiber (𝟙 I.unop) :=
      cast (congrArg (fun X : FibFam.{u} I.unop => X.fam.fiber (𝟙 I.unop))
        (congrArg (fun h => h γ) (NatTrans.congr_app ha I))) (a.app I γ).2
    ⟨fibPathFam (A.app I γ) aγ aγ,
      ⟨(A.app I γ).fam.restr (CubeCat.wk I.unop) (𝟙 I.unop) aγ,
        ⟨(heq_of_eq ((A.app I γ).fam.restr_comp (CubeCat.face0 I.unop) (CubeCat.wk I.unop) (𝟙 I.unop) aγ).symm).trans
            ((A.app I γ).fam.restr_heq_of_eq (CubeCat.face0_wk I.unop) (𝟙 I.unop) aγ),
          (heq_of_eq ((A.app I γ).fam.restr_comp (CubeCat.face1 I.unop) (CubeCat.wk I.unop) (𝟙 I.unop) aγ).symm).trans
            ((A.app I γ).fam.restr_heq_of_eq (CubeCat.face1_wk I.unop) (𝟙 I.unop) aγ)⟩⟩⟩)
  naturality I J f := type_hom_ext fun γ => by
    have hty : (fibId a a ha ha).app J (Γ.map f γ) = ((fibId a a ha ha).app I γ).pull f.unop :=
      congrArg (fun h => h γ) ((fibId a a ha ha).naturality f)
    refine Sigma.ext hty ?_
    have hsnd : ∀ {α : Type (u + 1)} {β : α → Type u} {x y : Sigma β}, x = y → HEq x.2 y.2 := by
      rintro _ _ _ _ rfl; rfl
    have hnat : a.app J (Γ.map f γ) = fibTm.map f (a.app I γ) := congrArg (fun h => h γ) (a.naturality f)
    have haux : ∀ (X₁ X₂ : FibFam.{u} I.unop) (hX : X₁ = X₂) (x : X₁.fam.fiber (𝟙 I.unop)),
        HEq (X₁.fam.restr f.unop (𝟙 I.unop) x)
          (X₂.fam.restr f.unop (𝟙 I.unop) (cast (congrArg (fun Y : FibFam.{u} I.unop => Y.fam.fiber (𝟙 I.unop)) hX) x)) := by
      rintro _ _ rfl _; rfl
    have ha_eq : HEq
        (cast (congrArg (fun X : FibFam.{u} J.unop => X.fam.fiber (𝟙 J.unop))
          (congrArg (fun h => h (Γ.map f γ)) (NatTrans.congr_app ha J))) (a.app J (Γ.map f γ)).2)
        ((A.app I γ).fam.restr f.unop (𝟙 I.unop)
          (cast (congrArg (fun X : FibFam.{u} I.unop => X.fam.fiber (𝟙 I.unop))
            (congrArg (fun h => h γ) (NatTrans.congr_app ha I))) (a.app I γ).2)) :=
      (cast_heq _ _).trans ((hsnd hnat).trans (haux _ _ (congrArg (fun h => h γ) (NatTrans.congr_app ha I)) _))
    have hsub : ∀ (X₁ X₂ : FibFam.{u} J.unop) (hX : X₁ = X₂)
        (x₁ : X₁.fam.fiber (𝟙 J.unop)) (x₂ : X₂.fam.fiber (𝟙 J.unop)) (_ : HEq x₁ x₂)
        (p₁ : (fibPathFam X₁ x₁ x₁).fam.fiber (𝟙 J.unop))
        (p₂ : (fibPathFam X₂ x₂ x₂).fam.fiber (𝟙 J.unop)),
        HEq p₁.1 p₂.1 → HEq p₁ p₂ := by
      rintro _ _ rfl _ _ hx ⟨v₁, _⟩ ⟨v₂, _⟩ hv
      cases eq_of_heq hx; cases eq_of_heq hv; rfl
    let aI := cast (congrArg (fun X : FibFam.{u} I.unop => X.fam.fiber (𝟙 I.unop))
      (congrArg (fun h => h γ) (NatTrans.congr_app ha I))) (a.app I γ).2
    have hsub_pull : ∀ (p₁ : ((fibPathFam (A.app I γ) aI aI).pull f.unop).fam.fiber (𝟙 J.unop))
        (p₂ : (fibPathFam ((A.app I γ).pull f.unop) ((A.app I γ).fam.restr f.unop (𝟙 I.unop) aI)
          ((A.app I γ).fam.restr f.unop (𝟙 I.unop) aI)).fam.fiber (𝟙 J.unop)),
        HEq p₁.1 p₂.1 → HEq p₁ p₂ := by
      intro p₁ p₂ hv
      have hP : (fun p : (A.app I γ).fam.fiber (CubeCat.wk J.unop ≫ f.unop) =>
          HEq ((A.app I γ).fam.restr (CubeCat.face0 J.unop) _ p) ((A.app I γ).fam.restr f.unop (𝟙 I.unop) aI) ∧
          HEq ((A.app I γ).fam.restr (CubeCat.face1 J.unop) _ p) ((A.app I γ).fam.restr f.unop (𝟙 I.unop) aI)) =
          (fun p : (A.app I γ).fam.fiber (CubeCat.wk J.unop ≫ f.unop) =>
          HEq ((A.app I γ).fam.restr (CubeCat.face0 J.unop) _ p) ((A.app I γ).fam.restr (𝟙 J.unop) f.unop ((A.app I γ).fam.restr f.unop (𝟙 I.unop) aI)) ∧
          HEq ((A.app I γ).fam.restr (CubeCat.face1 J.unop) _ p) ((A.app I γ).fam.restr (𝟙 J.unop) f.unop ((A.app I γ).fam.restr f.unop (𝟙 I.unop) aI))) := by
        funext p; rw [(A.app I γ).fam.restr_id f.unop]
      have haux2 : ∀ {α : Type u} {P₁ P₂ : α → Prop} (hP' : P₁ = P₂)
          (u₁ : Subtype P₁) (u₂ : Subtype P₂), HEq u₁.1 u₂.1 → HEq u₁ u₂ := by
        rintro _ _ _ rfl ⟨_, _⟩ ⟨_, _⟩ h; cases eq_of_heq h; rfl
      exact haux2 hP p₁ p₂ hv
    have hA : A.app J (Γ.map f γ) = (A.app I γ).pull f.unop := congrArg (fun h => h γ) (A.naturality f)
    have hval_A : ∀ (X₁ X₂ : FibFam.{u} J.unop) (hX : X₁ = X₂)
        (x₁ : X₁.fam.fiber (𝟙 J.unop)) (x₂ : X₂.fam.fiber (𝟙 J.unop)),
        HEq x₁ x₂ → HEq (X₁.fam.restr (CubeCat.wk J.unop) (𝟙 J.unop) x₁)
          (X₂.fam.restr (CubeCat.wk J.unop) (𝟙 J.unop) x₂) := by
      rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
    let p_mid : (fibPathFam ((A.app I γ).pull f.unop) ((A.app I γ).fam.restr f.unop (𝟙 I.unop) aI)
        ((A.app I γ).fam.restr f.unop (𝟙 I.unop) aI)).fam.fiber (𝟙 J.unop) :=
      ⟨((A.app I γ).pull f.unop).fam.restr (CubeCat.wk J.unop) (𝟙 J.unop) ((A.app I γ).fam.restr f.unop (𝟙 I.unop) aI),
        ⟨(heq_of_eq (((A.app I γ).pull f.unop).fam.restr_comp (CubeCat.face0 J.unop) (CubeCat.wk J.unop) (𝟙 J.unop) _).symm).trans
            (((A.app I γ).pull f.unop).fam.restr_heq_of_eq (CubeCat.face0_wk J.unop) (𝟙 J.unop) _),
          (heq_of_eq (((A.app I γ).pull f.unop).fam.restr_comp (CubeCat.face1 J.unop) (CubeCat.wk J.unop) (𝟙 J.unop) _).symm).trans
            (((A.app I γ).pull f.unop).fam.restr_heq_of_eq (CubeCat.face1_wk J.unop) (𝟙 J.unop) _)⟩⟩
    refine (hsub _ _ hA _ _ ha_eq _ p_mid (hval_A _ _ hA _ _ ha_eq)).trans ?_
    refine (hsub_pull _ p_mid ?_).symm
    dsimp only [fibPathFam, pshPathFam, p_mid, FibFam.pull, HSFam.pull]
    refine (cast_heq _ _).trans ?_
    refine (heq_of_eq ((A.app I γ).fam.restr_comp (cubeLift f.unop) (CubeCat.wk I.unop) (𝟙 I.unop) aI).symm).trans ?_
    refine ((A.app I γ).fam.restr_heq_of_eq (cubeLift_wk f.unop) (𝟙 I.unop) aI).trans ?_
    exact heq_of_eq ((A.app I γ).fam.restr_comp (CubeCat.wk J.unop) f.unop (𝟙 I.unop) aI)

/-- `PolymorphicIdIntro` structure on the fibrant cubical universe `fibU.{u}` via `fibPathFam`! -/
def fibU_polyIdIntro : PolymorphicIdIntro fibU.{u} fibU.{u} where
  Id a₀ a₁ h₀ h₁ := fibId a₀ a₁ h₀ h₁
  Id_comp {Γ Δ} σ {A} a₀ a₁ h₀ h₁ := by
    refine NatTrans.ext (funext fun I => type_hom_ext fun δ => ?_)
    exact fibPathFam_congr rfl (cast_heq _ _ |>.trans (cast_heq _ _).symm)
      (cast_heq _ _ |>.trans (cast_heq _ _).symm)
  refl a ha := fibRefl a ha
  refl_comp {Γ Δ} σ {A} a ha := by
    refine NatTrans.ext (funext fun I => type_hom_ext fun δ => ?_)
    have hty : (fibId (A := σ ≫ A) (σ ≫ a) (σ ≫ a) (by simp [ha]) (by simp [ha])).app I δ =
        (fibId a a ha ha).app I (σ.app I δ) :=
      fibPathFam_congr rfl (cast_heq _ _ |>.trans (cast_heq _ _).symm)
        (cast_heq _ _ |>.trans (cast_heq _ _).symm)
    refine Sigma.ext hty ?_
    have hsub : ∀ (X : FibFam.{u} I.unop) (x₁ x₂ : X.fam.fiber (𝟙 I.unop)) (_ : x₁ = x₂)
        (p₁ : (fibPathFam X x₁ x₁).fam.fiber (𝟙 I.unop))
        (p₂ : (fibPathFam X x₂ x₂).fam.fiber (𝟙 I.unop)),
        p₁.1 = p₂.1 → HEq p₁ p₂ := by
      rintro _ _ _ rfl ⟨_, _⟩ ⟨_, _⟩ hv; cases hv; rfl
    have ha_eq : cast (congrArg (fun X : FibFam.{u} I.unop => X.fam.fiber (𝟙 I.unop))
        (congrArg (fun h => h δ) (NatTrans.congr_app (by simp [ha] : (σ ≫ a) ≫ fibU.{u}.tp = σ ≫ A) I)))
        ((σ ≫ a).app I δ).2 =
        cast (congrArg (fun X : FibFam.{u} I.unop => X.fam.fiber (𝟙 I.unop))
          (congrArg (fun h => h (σ.app I δ)) (NatTrans.congr_app ha I))) (a.app I (σ.app I δ)).2 :=
      eq_of_heq ((cast_heq _ _).trans (cast_heq _ _).symm)
    exact hsub _ _ _ ha_eq _ _ (congrArg ((A.app I (σ.app I δ)).fam.restr (CubeCat.wk I.unop) (𝟙 I.unop)) ha_eq)
  refl_tp _ _ := NatTrans.ext (funext fun _ => type_hom_ext fun _ => rfl)

/-! ## 3. Cubical Path-J Eliminator (`fibU_pathJ`) via Meet Connection -/

/-- Helper: contracting line in `fibU_polyIdIntro.motiveCtx a a_tp` over `I × 1`
    connecting `reflInst(γ)` (at `i = 0`) to `⟨⟨γ, y⟩, p⟩` (at `i = 1`) via `CompStruct.connMeet I`! -/
def pathJLine {Γ : cSet.{u + 1}} {A : Γ ⟶ fibU.{u}.Ty}
    (a : Γ ⟶ fibU.{u}.Tm) (a_tp : a ≫ fibU.{u}.tp = A)
    {I : CubeCat} (x : (fibU_polyIdIntro.motiveCtx a a_tp).obj (op I)) :
    (fibU_polyIdIntro.motiveCtx a a_tp).obj (op (CubeCat.prod I CubeCat.one)) :=
  let γ := x.1.1
  let y := x.1.2
  let p := x.2
  let AI := A.app (op I) γ
  let aγ : AI.fam.fiber (𝟙 I) :=
    cast (congrArg (fun X : FibFam.{u} I => X.fam.fiber (𝟙 I))
      (congrArg (fun h => h γ) (NatTrans.congr_app a_tp (op I)))) (a.app (op I) γ).2
  have hp_ty : (fibU_polyIdIntro.weakenId a a_tp).app (op I) ⟨γ, y⟩ = fibPathFam AI aγ y := by
    dsimp only [PolymorphicIdIntro.weakenId, fibU_polyIdIntro, fibId]
    refine fibPathFam_congr rfl ?_ ?_
    · exact (cast_heq _ _).trans (cast_heq _ _).symm
    · exact cast_heq _ _
  let p' : (fibPathFam AI aγ y).fam.fiber (𝟙 I) :=
    cast (congrArg (fun X : FibFam.{u} I => X.fam.fiber (𝟙 I)) hp_ty) p
  -- Point in `fibExt A` over `I × 1`: `(Γ.map wk γ, p'.1)`
  let ptA : (fibExt A).obj (op (CubeCat.prod I CubeCat.one)) :=
    fibExtPt (A := A) γ (CubeCat.wk I) p'.1
  -- Square `λ j. p(i ∧ j)` over `(I × 1) × 1`
  let sq : AI.fam.fiber (CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I) :=
    cast (congrArg AI.fam.fiber (by dsimp only [CompStruct.connMeet, CubeCat.wk]; exact CubeCat.pair_fst ..))
      (AI.fam.restr (CompStruct.connMeet I) (CubeCat.wk I) p'.1)
  have hsq0 : HEq (AI.fam.restr (CubeCat.face0 (CubeCat.prod I CubeCat.one))
      (CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I) sq)
      (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ) := by
    dsimp only [sq]
    have hcast : ∀ (g' : CubeCat.prod (CubeCat.prod I CubeCat.one) CubeCat.one ⟶ I)
        (hg' : CompStruct.connMeet I ≫ CubeCat.wk I = g'),
        HEq (AI.fam.restr (CubeCat.face0 (CubeCat.prod I CubeCat.one)) g'
          (cast (congrArg AI.fam.fiber hg') (AI.fam.restr (CompStruct.connMeet I) (CubeCat.wk I) p'.1)))
          (AI.fam.restr (CubeCat.face0 (CubeCat.prod I CubeCat.one)) (CompStruct.connMeet I ≫ CubeCat.wk I)
            (AI.fam.restr (CompStruct.connMeet I) (CubeCat.wk I) p'.1)) := by rintro _ rfl; rfl
    have hconn_wk : CompStruct.connMeet I ≫ CubeCat.wk I = CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I := by
      dsimp only [CompStruct.connMeet, CubeCat.wk]; exact CubeCat.pair_fst ..
    refine (hcast _ hconn_wk).trans ?_
    rw [← AI.fam.restr_comp]
    refine (AI.fam.restr_heq_of_eq (CompStruct.face0_connMeet I) (CubeCat.wk I) p'.1).trans ?_
    rw [AI.fam.restr_comp]
    have haux : ∀ (x₁ x₂ : AI.fam.fiber (𝟙 I)), HEq x₁ x₂ →
        HEq (AI.fam.restr (CubeCat.wk I) (𝟙 I) x₁) (AI.fam.restr (CubeCat.wk I) (𝟙 I) x₂) := by
      rintro _ _ hx; cases eq_of_heq hx; rfl
    have hp0 := p'.2.1
    have h0 : HEq (AI.fam.restr (CubeCat.face0 I) (CubeCat.wk I) p'.1) aγ :=
      hp0.trans (heq_of_eq (AI.fam.restr_id (𝟙 I) aγ))
    have h1 : ∀ (g₁ g₂ : I ⟶ I) (hg : g₁ = g₂) (x₁ : AI.fam.fiber g₁) (x₂ : AI.fam.fiber g₂),
        HEq x₁ x₂ → HEq (AI.fam.restr (CubeCat.wk I) g₁ x₁) (AI.fam.restr (CubeCat.wk I) g₂ x₂) := by
      rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
    exact h1 (CubeCat.face0 I ≫ CubeCat.wk I) (𝟙 I) (CubeCat.face0_wk I) _ aγ h0
  have hsq1 : HEq (AI.fam.restr (CubeCat.face1 (CubeCat.prod I CubeCat.one))
      (CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I) sq) p'.1 := by
    dsimp only [sq]
    have hcast : ∀ (g' : CubeCat.prod (CubeCat.prod I CubeCat.one) CubeCat.one ⟶ I)
        (hg' : CompStruct.connMeet I ≫ CubeCat.wk I = g'),
        HEq (AI.fam.restr (CubeCat.face1 (CubeCat.prod I CubeCat.one)) g'
          (cast (congrArg AI.fam.fiber hg') (AI.fam.restr (CompStruct.connMeet I) (CubeCat.wk I) p'.1)))
          (AI.fam.restr (CubeCat.face1 (CubeCat.prod I CubeCat.one)) (CompStruct.connMeet I ≫ CubeCat.wk I)
            (AI.fam.restr (CompStruct.connMeet I) (CubeCat.wk I) p'.1)) := by rintro _ rfl; rfl
    have hconn_wk : CompStruct.connMeet I ≫ CubeCat.wk I = CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I := by
      dsimp only [CompStruct.connMeet, CubeCat.wk]; exact CubeCat.pair_fst ..
    refine (hcast _ hconn_wk).trans ?_
    rw [← AI.fam.restr_comp]
    refine (AI.fam.restr_heq_of_eq (CompStruct.face1_connMeet I) (CubeCat.wk I) p'.1).trans ?_
    exact heq_of_eq (AI.fam.restr_id (CubeCat.wk I) p'.1)
  have hpath_eq : (fibU_polyIdIntro.weakenId a a_tp).app (op (CubeCat.prod I CubeCat.one)) ptA =
      fibPathFam (AI.pull (CubeCat.wk I)) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ) p'.1 := by
    dsimp only [PolymorphicIdIntro.weakenId, fibU_polyIdIntro, fibId, ptA, fibExtPt]
    have hA : A.app (op (CubeCat.prod I CubeCat.one)) (Γ.map (CubeCat.wk I).op γ) = AI.pull (CubeCat.wk I) :=
      congrArg (fun h => h γ) (A.naturality (CubeCat.wk I).op)
    have hsnd : ∀ {α : Type (u + 1)} {β : α → Type u} {x y : Sigma β}, x = y → HEq x.2 y.2 := by
      rintro _ _ _ _ rfl; rfl
    have hnat_a := congrArg (fun h => h γ) (a.naturality (CubeCat.wk I).op)
    have haux : ∀ (X₁ X₂ : FibFam.{u} I) (hX : X₁ = X₂) (z : X₁.fam.fiber (𝟙 I)),
        HEq (X₁.fam.restr (CubeCat.wk I) (𝟙 I) z)
          (X₂.fam.restr (CubeCat.wk I) (𝟙 I) (cast (congrArg (fun Y : FibFam.{u} I => Y.fam.fiber (𝟙 I)) hX) z)) := by
      rintro _ _ rfl _; rfl
    refine fibPathFam_congr hA ?_ ?_
    · exact (cast_heq _ _).trans ((hsnd hnat_a).trans (haux _ _ (congrArg (fun h => h γ) (NatTrans.congr_app a_tp (op I))) _))
    · exact (cast_heq _ _).trans (cast_heq _ _)
  let sqElem : (fibPathFam (AI.pull (CubeCat.wk I)) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ) p'.1).fam.fiber
      (𝟙 (CubeCat.prod I CubeCat.one)) :=
    ⟨sq, ⟨hsq0.trans (heq_of_eq (AI.fam.restr_id (CubeCat.wk I) _).symm),
      hsq1.trans (heq_of_eq (AI.fam.restr_id (CubeCat.wk I) p'.1).symm)⟩⟩
  ⟨ptA, cast (congrArg (fun X : FibFam.{u} (CubeCat.prod I CubeCat.one) => X.fam.fiber (𝟙 _)) hpath_eq.symm) sqElem⟩

theorem pathJLine_face0 {Γ : cSet.{u + 1}} {A : Γ ⟶ fibU.{u}.Ty}
    (a : Γ ⟶ fibU.{u}.Tm) (a_tp : a ≫ fibU.{u}.tp = A)
    {I : CubeCat} (x : (fibU_polyIdIntro.motiveCtx a a_tp).obj (op I)) :
    (fibU_polyIdIntro.motiveCtx a a_tp).map (CubeCat.face0 I).op (pathJLine a a_tp x) =
      (fibU_polyIdIntro.reflInst a a_tp).app (op I) x.1.1 := by
  let γ := x.1.1
  let y := x.1.2
  let AI := A.app (op I) γ
  let aγ : AI.fam.fiber (𝟙 I) :=
    cast (congrArg (fun X : FibFam.{u} I => X.fam.fiber (𝟙 I))
      (congrArg (fun h => h γ) (NatTrans.congr_app a_tp (op I)))) (a.app (op I) γ).2
  have hp_ty : (fibU_polyIdIntro.weakenId a a_tp).app (op I) ⟨γ, y⟩ = fibPathFam AI aγ y := by
    dsimp only [PolymorphicIdIntro.weakenId, fibU_polyIdIntro, fibId]
    exact fibPathFam_congr rfl ((cast_heq _ _).trans (cast_heq _ _).symm) (cast_heq _ _)
  let p_val : (fibPathFam AI aγ y).fam.fiber (𝟙 I) :=
    cast (congrArg (fun X : FibFam.{u} I => X.fam.fiber (𝟙 I)) hp_ty) x.2
  have hpt0 : (fibExt A).map (CubeCat.face0 I).op (pathJLine a a_tp x).1 = ⟨γ, aγ⟩ := by
    dsimp only [pathJLine]
    rw [fibExt_map_fibExtPt]
    have h0 : HEq (AI.fam.restr (CubeCat.face0 I) (CubeCat.wk I) p_val.1) aγ :=
      p_val.2.1.trans (heq_of_eq (AI.fam.restr_id (𝟙 I) aγ))
    dsimp only [fibExtPt]
    have hγ : Γ.map (CubeCat.face0 I ≫ CubeCat.wk I).op γ = γ := by
      rw [CubeCat.face0_wk]; exact congrArg (fun h => h γ) (Γ.map_id (op I))
    exact Sigma.ext hγ ((cast_heq _ _).trans h0)
  have hrefl_fst : ((fibU_polyIdIntro.reflInst a a_tp).app (op I) γ).1 = ⟨γ, aγ⟩ := by
    have h1 := congrArg (fun h => h γ) (NatTrans.congr_app
      (fibU.{u}.substCons_disp (fibU.{u}.substCons (𝟙 Γ) A a (by simp [a_tp]))
        (fibU_polyIdIntro.weakenId a a_tp) (fibU_polyIdIntro.refl a a_tp)
        (by simp [← fibU_polyIdIntro.Id_comp])) (op I))
    have h2 := congrArg (fun h => h γ) (NatTrans.congr_app
      (fibU.{u}.substCons_disp (𝟙 Γ) A a (by simp [a_tp])) (op I))
    have h3 := congrArg (fun h => h γ) (NatTrans.congr_app
      (fibU.{u}.substCons_var (𝟙 Γ) A a (by simp [a_tp])) (op I))
    have hsnd : ∀ {α : Type (u + 1)} {β : α → Type u} {u v : Sigma β}, u = v → HEq u.2 v.2 := by
      rintro _ _ _ _ rfl; rfl
    refine h1.trans (Sigma.ext h2 ?_)
    exact (hsnd h3).trans (cast_heq _ _).symm
  refine Sigma.ext (hpt0.trans hrefl_fst.symm) ?_
  have hrefl_var := congrArg (fun h => h γ) (NatTrans.congr_app
    (fibU.{u}.substCons_var (fibU.{u}.substCons (𝟙 Γ) A a (by simp [a_tp]))
      (fibU_polyIdIntro.weakenId a a_tp) (fibU_polyIdIntro.refl a a_tp)
      (by simp [← fibU_polyIdIntro.Id_comp])) (op I))
  have hsnd : ∀ {α : Type (u + 1)} {β : α → Type u} {u v : Sigma β}, u = v → HEq u.2 v.2 := by
    rintro _ _ _ _ rfl; rfl
  refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (hsnd hrefl_var).symm)
  -- Compare underlying `AI.fam.fiber (CubeCat.wk I)` of `restr (face0 I) sqElem` and `fibRefl a a_tp`:
  have hA_eq : (fibU_polyIdIntro.weakenId a a_tp).app (op (CubeCat.prod I CubeCat.one)) (pathJLine a a_tp x).1 =
      fibPathFam (AI.pull (CubeCat.wk I)) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ) p_val.1 := by
    dsimp only [pathJLine, PolymorphicIdIntro.weakenId, fibU_polyIdIntro, fibId, fibExtPt]
    have hA := congrArg (fun h => h γ) (A.naturality (CubeCat.wk I).op)
    have hnat_a := congrArg (fun h => h γ) (a.naturality (CubeCat.wk I).op)
    have haux : ∀ (X₁ X₂ : FibFam.{u} I) (hX : X₁ = X₂) (z : X₁.fam.fiber (𝟙 I)),
        HEq (X₁.fam.restr (CubeCat.wk I) (𝟙 I) z)
          (X₂.fam.restr (CubeCat.wk I) (𝟙 I) (cast (congrArg (fun Y : FibFam.{u} I => Y.fam.fiber (𝟙 I)) hX) z)) := by
      rintro _ _ rfl _; rfl
    exact fibPathFam_congr hA ((cast_heq _ _).trans ((hsnd hnat_a).trans
        (haux _ _ (congrArg (fun h => h γ) (NatTrans.congr_app a_tp (op I))) _)))
      ((cast_heq _ _).trans (cast_heq _ _))
  have haux_r : ∀ (X₁ X₂ : FibFam.{u} (CubeCat.prod I CubeCat.one)) (hX : X₁ = X₂)
      (z : X₂.fam.fiber (𝟙 _)),
      HEq (X₁.fam.restr (CubeCat.face0 I) (𝟙 _) (cast (congrArg (fun Y : FibFam.{u} _ => Y.fam.fiber (𝟙 _)) hX.symm) z))
        (X₂.fam.restr (CubeCat.face0 I) (𝟙 _) z) := by rintro _ _ rfl _; rfl
  refine (haux_r _ _ hA_eq _).trans ?_
  -- Now compare `((fibPathFam (AI.pull wk) ...).fam.restr (face0 I) (𝟙 _) sqElem)` with `(fibRefl a a_tp).app (op I) γ |>.2`!
  have hsub : ∀ (g₁ g₂ : I ⟶ I) (hg : g₁ = g₂)
      (x₁ : AI.fam.fiber g₁) (x₂ : AI.fam.fiber g₂) (_ : HEq x₁ x₂)
      (y₁ : AI.fam.fiber g₁) (y₂ : AI.fam.fiber g₂) (_ : HEq y₁ y₂)
      (p₁ : (fibPathFam (AI.pull g₁) x₁ y₁).fam.fiber (𝟙 I))
      (p₂ : (fibPathFam (AI.pull g₂) x₂ y₂).fam.fiber (𝟙 I)),
      HEq p₁.1 p₂.1 → HEq p₁ p₂ := by
    rintro _ _ rfl _ _ hx _ _ hy ⟨_, _⟩ ⟨_, _⟩ hv
    cases eq_of_heq hx; cases eq_of_heq hy; cases eq_of_heq hv; rfl
  have hpull_eq : ∀ (p₁ : ((fibPathFam (AI.pull (CubeCat.wk I)) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ) p_val.1).pull (CubeCat.face0 I)).fam.fiber (𝟙 I))
      (p₂ : (fibPathFam (AI.pull (CubeCat.face0 I ≫ CubeCat.wk I))
        (AI.fam.restr (CubeCat.face0 I) (CubeCat.wk I) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ))
        (AI.fam.restr (CubeCat.face0 I) (CubeCat.wk I) p_val.1)).fam.fiber (𝟙 I)),
      HEq p₁.1 p₂.1 → HEq p₁ p₂ := by
    intro p₁ p₂ hv
    have hP : (fun p : AI.fam.fiber (CubeCat.wk I ≫ CubeCat.face0 I ≫ CubeCat.wk I) =>
        HEq (AI.fam.restr (CubeCat.face0 I) _ p) (AI.fam.restr (CubeCat.face0 I) (CubeCat.wk I) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ)) ∧
        HEq (AI.fam.restr (CubeCat.face1 I) _ p) (AI.fam.restr (CubeCat.face0 I) (CubeCat.wk I) p_val.1)) =
        (fun p : AI.fam.fiber (CubeCat.wk I ≫ CubeCat.face0 I ≫ CubeCat.wk I) =>
        HEq (AI.fam.restr (CubeCat.face0 I) _ p) (AI.fam.restr (𝟙 I) (CubeCat.face0 I ≫ CubeCat.wk I) (AI.fam.restr (CubeCat.face0 I) (CubeCat.wk I) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ))) ∧
        HEq (AI.fam.restr (CubeCat.face1 I) _ p) (AI.fam.restr (𝟙 I) (CubeCat.face0 I ≫ CubeCat.wk I) (AI.fam.restr (CubeCat.face0 I) (CubeCat.wk I) p_val.1))) := by
      funext p
      rw [AI.fam.restr_id (CubeCat.face0 I ≫ CubeCat.wk I), AI.fam.restr_id (CubeCat.face0 I ≫ CubeCat.wk I)]
    have hsub2 : ∀ {α : Type u} {P₁ P₂ : α → Prop} (hP' : P₁ = P₂)
        (u₁ : Subtype P₁) (u₂ : Subtype P₂), HEq u₁.1 u₂.1 → HEq u₁ u₂ := by
      rintro _ _ _ rfl ⟨_, _⟩ ⟨_, _⟩ h; cases eq_of_heq h; rfl
    exact hsub2 hP p₁ p₂ hv
  have ha0 : HEq (AI.fam.restr (CubeCat.face0 I) (CubeCat.wk I) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ)) aγ :=
    (heq_of_eq (AI.fam.restr_comp (CubeCat.face0 I) (CubeCat.wk I) (𝟙 I) aγ).symm).trans
      ((AI.fam.restr_heq_of_eq (CubeCat.face0_wk I) (𝟙 I) aγ).trans (heq_of_eq (AI.fam.restr_id (𝟙 I) aγ)))
  have hp0 : HEq (AI.fam.restr (CubeCat.face0 I) (CubeCat.wk I) p_val.1) aγ :=
    p_val.2.1.trans (heq_of_eq (AI.fam.restr_id (𝟙 I) aγ))
  have hconn_wk : CompStruct.connMeet I ≫ CubeCat.wk I = CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I := by
    dsimp only [CompStruct.connMeet, CubeCat.wk]; exact CubeCat.pair_fst ..
  have hval : ∀ (qI : (fibPathFam (AI.pull (CubeCat.wk I)) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ) p_val.1).fam.fiber (𝟙 (CubeCat.prod I CubeCat.one))),
      qI.1 = cast (congrArg AI.fam.fiber hconn_wk) (AI.fam.restr (CompStruct.connMeet I) (CubeCat.wk I) p_val.1) →
      HEq ((fibPathFam (AI.pull (CubeCat.wk I)) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ) p_val.1).fam.restr
        (CubeCat.face0 I) (𝟙 (CubeCat.prod I CubeCat.one)) qI).1
      (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ) := by
    intro qI hqI
    dsimp only [fibPathFam, pshPathFam, FibFam.pull, HSFam.pull]
    refine (cast_heq _ _).trans ?_
    rw [hqI]
    have hcast : ∀ (g' : CubeCat.prod (CubeCat.prod I CubeCat.one) CubeCat.one ⟶ I)
        (hg' : CompStruct.connMeet I ≫ CubeCat.wk I = g'),
        HEq (AI.fam.restr (cubeLift (CubeCat.face0 I)) g'
          (cast (congrArg AI.fam.fiber hg') (AI.fam.restr (CompStruct.connMeet I) (CubeCat.wk I) p_val.1)))
          (AI.fam.restr (cubeLift (CubeCat.face0 I)) (CompStruct.connMeet I ≫ CubeCat.wk I)
            (AI.fam.restr (CompStruct.connMeet I) (CubeCat.wk I) p_val.1)) := by rintro _ rfl; rfl
    refine (hcast _ hconn_wk).trans ?_
    refine (heq_of_eq (AI.fam.restr_comp (cubeLift (CubeCat.face0 I)) (CompStruct.connMeet I) (CubeCat.wk I) p_val.1).symm).trans ?_
    have hconn0 : cubeLift (CubeCat.face0 I) ≫ CompStruct.connMeet I = CubeCat.wk I ≫ CubeCat.face0 I := by
      apply CubeCat.prod_hom_ext
      · dsimp only [cubeLift, CompStruct.connMeet, CubeCat.face0, CubeCat.wk]
        rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.pair_fst, Category.assoc,
          CubeCat.pair_fst, Category.comp_id]
      · dsimp only [CompStruct.connMeet]
        rw [Category.assoc, CubeCat.pair_snd, Category.assoc, CubeCat.face0, CubeCat.pair_snd]
        funext _
        have h1 : FreeDM.subst (cubeLift (CubeCat.face0 I))
            ((CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.snd I CubeCat.one) 0) = FreeDM.bot := by
          have hp : cubeLift (CubeCat.face0 I) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.snd I CubeCat.one =
              CubeCat.wk I ≫ CubeCat.toZero I ≫ CubeCat.i0 := by
            rw [← Category.assoc, cubeLift_wk, Category.assoc, CubeCat.face0, CubeCat.pair_snd]
          exact congrFun hp 0
        show FreeDM.subst (cubeLift (CubeCat.face0 I)) (FreeDM.inf _ _) = FreeDM.bot
        rw [FreeDM.subst_inf, h1, FreeDM.bot_inf]
    refine (AI.fam.restr_heq_of_eq hconn0 (CubeCat.wk I) p_val.1).trans ?_
    refine (heq_of_eq (AI.fam.restr_comp (CubeCat.wk I) (CubeCat.face0 I) (CubeCat.wk I) p_val.1)).trans ?_
    have h1 : ∀ (g₁ g₂ : I ⟶ I) (hg : g₁ = g₂) (z₁ : AI.fam.fiber g₁) (z₂ : AI.fam.fiber g₂),
        HEq z₁ z₂ → HEq (AI.fam.restr (CubeCat.wk I) g₁ z₁) (AI.fam.restr (CubeCat.wk I) g₂ z₂) := by
      rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
    exact h1 (CubeCat.face0 I ≫ CubeCat.wk I) (𝟙 I) (CubeCat.face0_wk I) _ aγ hp0
  let hmid : (fibPathFam (AI.pull (CubeCat.face0 I ≫ CubeCat.wk I))
      (AI.fam.restr (CubeCat.face0 I) (CubeCat.wk I) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ))
      (AI.fam.restr (CubeCat.face0 I) (CubeCat.wk I) p_val.1)).fam.fiber (𝟙 I) :=
    ⟨cast (congrArg AI.fam.fiber (by rw [CubeCat.face0_wk, Category.comp_id]; rfl)) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ),
      ⟨by
          have haux : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I) (hg' : CubeCat.wk I = g'),
              HEq (AI.fam.restr (CubeCat.face0 I) g' (cast (congrArg AI.fam.fiber hg') (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ)))
                (AI.fam.restr (CubeCat.face0 I) (CubeCat.wk I) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ)) := by
            rintro _ rfl; rfl
          exact (haux _ (by rw [CubeCat.face0_wk, Category.comp_id]; rfl)).trans (heq_of_eq (AI.fam.restr_id _ _).symm),
        by
          have haux : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I) (hg' : CubeCat.wk I = g'),
              HEq (AI.fam.restr (CubeCat.face1 I) g' (cast (congrArg AI.fam.fiber hg') (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ)))
                (AI.fam.restr (CubeCat.face1 I) (CubeCat.wk I) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ)) := by
            rintro _ rfl; rfl
          refine (haux _ (by rw [CubeCat.face0_wk, Category.comp_id]; rfl)).trans ?_
          refine (heq_of_eq (AI.fam.restr_comp (CubeCat.face1 I) (CubeCat.wk I) (𝟙 I) aγ).symm).trans ?_
          exact ((AI.fam.restr_heq_of_eq (CubeCat.face1_wk I) (𝟙 I) aγ).trans
            (heq_of_eq (AI.fam.restr_id (𝟙 I) aγ))).trans (hp0.symm.trans (heq_of_eq (AI.fam.restr_id _ _).symm))⟩⟩
  exact (hpull_eq _ hmid ((hval _ rfl).trans (cast_heq _ _).symm)).trans
    (hsub (CubeCat.face0 I ≫ CubeCat.wk I) (𝟙 I) (CubeCat.face0_wk I) _ aγ ha0 _ aγ hp0 hmid _ (cast_heq _ _))

theorem pathJLine_face1 {Γ : cSet.{u + 1}} {A : Γ ⟶ fibU.{u}.Ty}
    (a : Γ ⟶ fibU.{u}.Tm) (a_tp : a ≫ fibU.{u}.tp = A)
    {I : CubeCat} (x : (fibU_polyIdIntro.motiveCtx a a_tp).obj (op I)) :
    (fibU_polyIdIntro.motiveCtx a a_tp).map (CubeCat.face1 I).op (pathJLine a a_tp x) = x := by
  let γ := x.1.1
  let y := x.1.2
  let AI := A.app (op I) γ
  let aγ : AI.fam.fiber (𝟙 I) :=
    cast (congrArg (fun X : FibFam.{u} I => X.fam.fiber (𝟙 I))
      (congrArg (fun h => h γ) (NatTrans.congr_app a_tp (op I)))) (a.app (op I) γ).2
  have hp_ty : (fibU_polyIdIntro.weakenId a a_tp).app (op I) ⟨γ, y⟩ = fibPathFam AI aγ y := by
    dsimp only [PolymorphicIdIntro.weakenId, fibU_polyIdIntro, fibId]
    exact fibPathFam_congr rfl ((cast_heq _ _).trans (cast_heq _ _).symm) (cast_heq _ _)
  let p_val : (fibPathFam AI aγ y).fam.fiber (𝟙 I) :=
    cast (congrArg (fun X : FibFam.{u} I => X.fam.fiber (𝟙 I)) hp_ty) x.2
  have hpt1 : (fibExt A).map (CubeCat.face1 I).op (pathJLine a a_tp x).1 = ⟨γ, y⟩ := by
    dsimp only [pathJLine]
    rw [fibExt_map_fibExtPt]
    have h1 : HEq (AI.fam.restr (CubeCat.face1 I) (CubeCat.wk I) p_val.1) y :=
      p_val.2.2.trans (heq_of_eq (AI.fam.restr_id (𝟙 I) y))
    dsimp only [fibExtPt]
    have hγ : Γ.map (CubeCat.face1 I ≫ CubeCat.wk I).op γ = γ := by
      rw [CubeCat.face1_wk]; exact congrArg (fun h => h γ) (Γ.map_id (op I))
    exact Sigma.ext hγ ((cast_heq _ _).trans h1)
  refine Sigma.ext hpt1 ?_
  refine (cast_heq _ _).trans ?_
  have hA_eq : (fibU_polyIdIntro.weakenId a a_tp).app (op (CubeCat.prod I CubeCat.one)) (pathJLine a a_tp x).1 =
      fibPathFam (AI.pull (CubeCat.wk I)) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ) p_val.1 := by
    dsimp only [pathJLine, PolymorphicIdIntro.weakenId, fibU_polyIdIntro, fibId, fibExtPt]
    have hA := congrArg (fun h => h γ) (A.naturality (CubeCat.wk I).op)
    have hsnd : ∀ {α : Type (u + 1)} {β : α → Type u} {u v : Sigma β}, u = v → HEq u.2 v.2 := by
      rintro _ _ _ _ rfl; rfl
    have hnat_a := congrArg (fun h => h γ) (a.naturality (CubeCat.wk I).op)
    have haux : ∀ (X₁ X₂ : FibFam.{u} I) (hX : X₁ = X₂) (z : X₁.fam.fiber (𝟙 I)),
        HEq (X₁.fam.restr (CubeCat.wk I) (𝟙 I) z)
          (X₂.fam.restr (CubeCat.wk I) (𝟙 I) (cast (congrArg (fun Y : FibFam.{u} I => Y.fam.fiber (𝟙 I)) hX) z)) := by
      rintro _ _ rfl _; rfl
    exact fibPathFam_congr hA ((cast_heq _ _).trans ((hsnd hnat_a).trans
        (haux _ _ (congrArg (fun h => h γ) (NatTrans.congr_app a_tp (op I))) _)))
      ((cast_heq _ _).trans (cast_heq _ _))
  have haux_r : ∀ (X₁ X₂ : FibFam.{u} (CubeCat.prod I CubeCat.one)) (hX : X₁ = X₂)
      (z : X₂.fam.fiber (𝟙 _)),
      HEq (X₁.fam.restr (CubeCat.face1 I) (𝟙 _) (cast (congrArg (fun Y : FibFam.{u} _ => Y.fam.fiber (𝟙 _)) hX.symm) z))
        (X₂.fam.restr (CubeCat.face1 I) (𝟙 _) z) := by rintro _ _ rfl _; rfl
  refine (haux_r _ _ hA_eq _).trans ((?_ : HEq _ p_val).trans (cast_heq _ _))
  have hsub : ∀ (g₁ g₂ : I ⟶ I) (hg : g₁ = g₂)
      (x₁ : AI.fam.fiber g₁) (x₂ : AI.fam.fiber g₂) (_ : HEq x₁ x₂)
      (y₁ : AI.fam.fiber g₁) (y₂ : AI.fam.fiber g₂) (_ : HEq y₁ y₂)
      (p₁ : (fibPathFam (AI.pull g₁) x₁ y₁).fam.fiber (𝟙 I))
      (p₂ : (fibPathFam (AI.pull g₂) x₂ y₂).fam.fiber (𝟙 I)),
      HEq p₁.1 p₂.1 → HEq p₁ p₂ := by
    rintro _ _ rfl _ _ hx _ _ hy ⟨_, _⟩ ⟨_, _⟩ hv
    cases eq_of_heq hx; cases eq_of_heq hy; cases eq_of_heq hv; rfl
  have hpull_eq : ∀ (p₁ : ((fibPathFam (AI.pull (CubeCat.wk I)) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ) p_val.1).pull (CubeCat.face1 I)).fam.fiber (𝟙 I))
      (p₂ : (fibPathFam (AI.pull (CubeCat.face1 I ≫ CubeCat.wk I))
        (AI.fam.restr (CubeCat.face1 I) (CubeCat.wk I) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ))
        (AI.fam.restr (CubeCat.face1 I) (CubeCat.wk I) p_val.1)).fam.fiber (𝟙 I)),
      HEq p₁.1 p₂.1 → HEq p₁ p₂ := by
    intro p₁ p₂ hv
    have hP : (fun p : AI.fam.fiber (CubeCat.wk I ≫ CubeCat.face1 I ≫ CubeCat.wk I) =>
        HEq (AI.fam.restr (CubeCat.face0 I) _ p) (AI.fam.restr (CubeCat.face1 I) (CubeCat.wk I) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ)) ∧
        HEq (AI.fam.restr (CubeCat.face1 I) _ p) (AI.fam.restr (CubeCat.face1 I) (CubeCat.wk I) p_val.1)) =
        (fun p : AI.fam.fiber (CubeCat.wk I ≫ CubeCat.face1 I ≫ CubeCat.wk I) =>
        HEq (AI.fam.restr (CubeCat.face0 I) _ p) (AI.fam.restr (𝟙 I) (CubeCat.face1 I ≫ CubeCat.wk I) (AI.fam.restr (CubeCat.face1 I) (CubeCat.wk I) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ))) ∧
        HEq (AI.fam.restr (CubeCat.face1 I) _ p) (AI.fam.restr (𝟙 I) (CubeCat.face1 I ≫ CubeCat.wk I) (AI.fam.restr (CubeCat.face1 I) (CubeCat.wk I) p_val.1))) := by
      funext p
      rw [AI.fam.restr_id (CubeCat.face1 I ≫ CubeCat.wk I), AI.fam.restr_id (CubeCat.face1 I ≫ CubeCat.wk I)]
    have hsub2 : ∀ {α : Type u} {P₁ P₂ : α → Prop} (hP' : P₁ = P₂)
        (u₁ : Subtype P₁) (u₂ : Subtype P₂), HEq u₁.1 u₂.1 → HEq u₁ u₂ := by
      rintro _ _ _ rfl ⟨_, _⟩ ⟨_, _⟩ h; cases eq_of_heq h; rfl
    exact hsub2 hP p₁ p₂ hv
  have ha1 : HEq (AI.fam.restr (CubeCat.face1 I) (CubeCat.wk I) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ)) aγ :=
    (heq_of_eq (AI.fam.restr_comp (CubeCat.face1 I) (CubeCat.wk I) (𝟙 I) aγ).symm).trans
      ((AI.fam.restr_heq_of_eq (CubeCat.face1_wk I) (𝟙 I) aγ).trans (heq_of_eq (AI.fam.restr_id (𝟙 I) aγ)))
  have hp1 : HEq (AI.fam.restr (CubeCat.face1 I) (CubeCat.wk I) p_val.1) y :=
    p_val.2.2.trans (heq_of_eq (AI.fam.restr_id (𝟙 I) y))
  have hconn_wk : CompStruct.connMeet I ≫ CubeCat.wk I = CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I := by
    dsimp only [CompStruct.connMeet, CubeCat.wk]; exact CubeCat.pair_fst ..
  have hval : ∀ (qI : (fibPathFam (AI.pull (CubeCat.wk I)) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ) p_val.1).fam.fiber (𝟙 (CubeCat.prod I CubeCat.one))),
      qI.1 = cast (congrArg AI.fam.fiber hconn_wk) (AI.fam.restr (CompStruct.connMeet I) (CubeCat.wk I) p_val.1) →
      HEq ((fibPathFam (AI.pull (CubeCat.wk I)) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ) p_val.1).fam.restr
        (CubeCat.face1 I) (𝟙 (CubeCat.prod I CubeCat.one)) qI).1
      p_val.1 := by
    intro qI hqI
    dsimp only [fibPathFam, pshPathFam, FibFam.pull, HSFam.pull]
    refine (cast_heq _ _).trans ?_
    rw [hqI]
    have hcast : ∀ (g' : CubeCat.prod (CubeCat.prod I CubeCat.one) CubeCat.one ⟶ I)
        (hg' : CompStruct.connMeet I ≫ CubeCat.wk I = g'),
        HEq (AI.fam.restr (cubeLift (CubeCat.face1 I)) g'
          (cast (congrArg AI.fam.fiber hg') (AI.fam.restr (CompStruct.connMeet I) (CubeCat.wk I) p_val.1)))
          (AI.fam.restr (cubeLift (CubeCat.face1 I)) (CompStruct.connMeet I ≫ CubeCat.wk I)
            (AI.fam.restr (CompStruct.connMeet I) (CubeCat.wk I) p_val.1)) := by rintro _ rfl; rfl
    refine (hcast _ hconn_wk).trans ?_
    refine (heq_of_eq (AI.fam.restr_comp (cubeLift (CubeCat.face1 I)) (CompStruct.connMeet I) (CubeCat.wk I) p_val.1).symm).trans ?_
    have hconn1 : cubeLift (CubeCat.face1 I) ≫ CompStruct.connMeet I = 𝟙 (CubeCat.prod I CubeCat.one) := by
      apply CubeCat.prod_hom_ext
      · dsimp only [cubeLift, CompStruct.connMeet, CubeCat.face1, CubeCat.wk]
        rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.pair_fst, Category.assoc,
          CubeCat.pair_fst, Category.comp_id]; rfl
      · dsimp only [CompStruct.connMeet]
        rw [Category.assoc, CubeCat.pair_snd, Category.id_comp]
        funext k; rcases k with ⟨k, hk⟩
        match k, hk with
        | 0, hk =>
          have h1 : FreeDM.subst (cubeLift (CubeCat.face1 I))
              ((CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.snd I CubeCat.one) 0) = FreeDM.top := by
            have hp : cubeLift (CubeCat.face1 I) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.snd I CubeCat.one =
                CubeCat.wk I ≫ CubeCat.toZero I ≫ CubeCat.i1 := by
              rw [← Category.assoc, cubeLift_wk, Category.assoc, CubeCat.face1, CubeCat.pair_snd]
            exact congrFun hp 0
          have h2 : FreeDM.subst (cubeLift (CubeCat.face1 I))
              (CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one 0) = CubeCat.snd I CubeCat.one 0 :=
            congrFun (CubeCat.pair_snd (CubeCat.wk I ≫ CubeCat.face1 I) (CubeCat.snd I CubeCat.one)) 0
          show FreeDM.subst (cubeLift (CubeCat.face1 I)) (FreeDM.inf _ _) = CubeCat.snd I CubeCat.one ⟨0, hk⟩
          rw [FreeDM.subst_inf, h1, h2, FreeDM.top_inf]; rfl
    refine (AI.fam.restr_heq_of_eq hconn1 (CubeCat.wk I) p_val.1).trans ?_
    exact heq_of_eq (AI.fam.restr_id (CubeCat.wk I) p_val.1)
  let hmid : (fibPathFam (AI.pull (CubeCat.face1 I ≫ CubeCat.wk I))
      (AI.fam.restr (CubeCat.face1 I) (CubeCat.wk I) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ))
      (AI.fam.restr (CubeCat.face1 I) (CubeCat.wk I) p_val.1)).fam.fiber (𝟙 I) :=
    ⟨cast (congrArg AI.fam.fiber (by rw [CubeCat.face1_wk, Category.comp_id]; rfl)) p_val.1,
      ⟨by
          have haux : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I) (hg' : CubeCat.wk I = g'),
              HEq (AI.fam.restr (CubeCat.face0 I) g' (cast (congrArg AI.fam.fiber hg') p_val.1))
                (AI.fam.restr (CubeCat.face0 I) (CubeCat.wk I) p_val.1) := by rintro _ rfl; rfl
          exact (haux _ (by rw [CubeCat.face1_wk, Category.comp_id]; rfl)).trans (p_val.2.1.trans ((heq_of_eq (AI.fam.restr_id (𝟙 I) aγ)).trans
            (ha1.symm.trans (heq_of_eq (AI.fam.restr_id _ _).symm)))),
        by
          have haux : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I) (hg' : CubeCat.wk I = g'),
              HEq (AI.fam.restr (CubeCat.face1 I) g' (cast (congrArg AI.fam.fiber hg') p_val.1))
                (AI.fam.restr (CubeCat.face1 I) (CubeCat.wk I) p_val.1) := by rintro _ rfl; rfl
          exact (haux _ (by rw [CubeCat.face1_wk, Category.comp_id]; rfl)).trans (heq_of_eq (AI.fam.restr_id _ _).symm)⟩⟩
  exact (hpull_eq _ hmid ((hval _ rfl).trans (cast_heq _ _).symm)).trans
    (hsub (CubeCat.face1 I ≫ CubeCat.wk I) (𝟙 I) (CubeCat.face1_wk I) _ aγ ha1 _ y hp1 hmid p_val (cast_heq _ _))

theorem pathJLine_natural {Γ : cSet.{u + 1}} {A : Γ ⟶ fibU.{u}.Ty}
    (a : Γ ⟶ fibU.{u}.Tm) (a_tp : a ≫ fibU.{u}.tp = A)
    {J I : CubeCat} (f : J ⟶ I) (x : (fibU_polyIdIntro.motiveCtx a a_tp).obj (op I)) :
    (fibU_polyIdIntro.motiveCtx a a_tp).map (cubeLift f).op (pathJLine a a_tp x) =
      pathJLine a a_tp ((fibU_polyIdIntro.motiveCtx a a_tp).map f.op x) := by
  let γ := x.1.1
  let y := x.1.2
  let AI := A.app (op I) γ
  let AJ := A.app (op J) (Γ.map f.op γ)
  have hA : AJ = AI.pull f := congrArg (fun h => h γ) (A.naturality f.op)
  let aγ : AI.fam.fiber (𝟙 I) :=
    cast (congrArg (fun X : FibFam.{u} I => X.fam.fiber (𝟙 I))
      (congrArg (fun h => h γ) (NatTrans.congr_app a_tp (op I)))) (a.app (op I) γ).2
  have hp_tyI : (fibU_polyIdIntro.weakenId a a_tp).app (op I) ⟨γ, y⟩ = fibPathFam AI aγ y := by
    dsimp only [PolymorphicIdIntro.weakenId, fibU_polyIdIntro, fibId]
    exact fibPathFam_congr rfl ((cast_heq _ _).trans (cast_heq _ _).symm) (cast_heq _ _)
  let pI : (fibPathFam AI aγ y).fam.fiber (𝟙 I) :=
    cast (congrArg (fun X : FibFam.{u} I => X.fam.fiber (𝟙 I)) hp_tyI) x.2
  let aJ : AJ.fam.fiber (𝟙 J) :=
    cast (congrArg (fun X : FibFam.{u} J => X.fam.fiber (𝟙 J))
      (congrArg (fun h => h (Γ.map f.op γ)) (NatTrans.congr_app a_tp (op J)))) (a.app (op J) (Γ.map f.op γ)).2
  let yJ : AJ.fam.fiber (𝟙 J) := ((fibU_polyIdIntro.motiveCtx a a_tp).map f.op x).1.2
  have hp_tyJ : (fibU_polyIdIntro.weakenId a a_tp).app (op J) ((fibU_polyIdIntro.motiveCtx a a_tp).map f.op x).1 =
      fibPathFam AJ aJ yJ := by
    dsimp only [PolymorphicIdIntro.weakenId, fibU_polyIdIntro, fibId]
    exact fibPathFam_congr rfl ((cast_heq _ _).trans (cast_heq _ _).symm) (cast_heq _ _)
  let pJ : (fibPathFam AJ aJ yJ).fam.fiber (𝟙 J) :=
    cast (congrArg (fun X : FibFam.{u} J => X.fam.fiber (𝟙 J)) hp_tyJ) ((fibU_polyIdIntro.motiveCtx a a_tp).map f.op x).2
  have hpt : (fibExt A).map (cubeLift f).op (pathJLine a a_tp x).1 =
      (pathJLine a a_tp ((fibU_polyIdIntro.motiveCtx a a_tp).map f.op x)).1 := by
    dsimp only [pathJLine]
    rw [fibExt_map_fibExtPt]
    dsimp only [fibExtPt]
    have hγ : Γ.map (cubeLift f ≫ CubeCat.wk I).op γ = Γ.map (CubeCat.wk J).op (Γ.map f.op γ) := by
      rw [cubeLift_wk]
      exact congrArg (fun h => h γ) (Γ.map_comp f.op (CubeCat.wk J).op)
    refine Sigma.ext hγ ?_
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    -- `AI.fam.restr (cubeLift f) (wk I) pI.1 ≍ pJ.1`
    have hsub_val : ∀ (B₁ B₂ : FibFam.{u} J) (hB : B₂ = B₁)
        (X₁ X₂ : FibFam.{u} J) (hX : X₁ = X₂)
        (z₁ : X₁.fam.fiber (𝟙 J)) (z₂ : X₂.fam.fiber (𝟙 J)),
        HEq z₁ z₂ → ∀ (a₁ b₁ : B₁.fam.fiber (𝟙 J)) (a₂ b₂ : B₂.fam.fiber (𝟙 J)),
        HEq a₁ a₂ → HEq b₁ b₂ →
        ∀ (h1 : X₁ = fibPathFam B₁ a₁ b₁) (h2 : X₂ = fibPathFam B₂ a₂ b₂),
        HEq (cast (congrArg (fun Y : FibFam.{u} J => Y.fam.fiber (𝟙 J)) h1) z₁).1
          (cast (congrArg (fun Y : FibFam.{u} J => Y.fam.fiber (𝟙 J)) h2) z₂).1 := by
      rintro _ _ rfl _ _ rfl _ _ hz _ _ _ _ ha hb h1 h2
      subst h1; cases eq_of_heq hz; cases eq_of_heq ha; cases eq_of_heq hb; rfl
    have hnat_w := congrArg (fun h => h ⟨γ, y⟩) ((fibU_polyIdIntro.weakenId a a_tp).naturality f.op)
    have haux_w : ∀ (X₁ X₂ : FibFam.{u} I) (hX : X₁ = X₂) (z : X₁.fam.fiber (𝟙 I)),
        HEq (X₁.fam.restr f (𝟙 I) z)
          (X₂.fam.restr f (𝟙 I) (cast (congrArg (fun Y : FibFam.{u} I => Y.fam.fiber (𝟙 I)) hX) z)) := by
      rintro _ _ rfl _; rfl
    have hres_heq : HEq ((fibPathFam AI aγ y).fam.restr f (𝟙 I) pI)
        ((fibU_polyIdIntro.motiveCtx a a_tp).map f.op x).2 :=
      (haux_w _ _ hp_tyI x.2).symm.trans (cast_heq _ _).symm
    have hsnd : ∀ {α : Type (u + 1)} {β : α → Type u} {u v : Sigma β}, u = v → HEq u.2 v.2 := by
      rintro _ _ _ _ rfl; rfl
    have hnat_a := congrArg (fun h => h γ) (a.naturality f.op)
    have haux_a : ∀ (X₁ X₂ : FibFam.{u} I) (hX : X₁ = X₂) (z : X₁.fam.fiber (𝟙 I)),
        HEq (X₁.fam.restr f (𝟙 I) z)
          (X₂.fam.restr f (𝟙 I) (cast (congrArg (fun Y : FibFam.{u} I => Y.fam.fiber (𝟙 I)) hX) z)) := by
      rintro _ _ rfl _; rfl
    have haJ : HEq (AI.fam.restr f (𝟙 I) aγ)
        (cast (congrArg (fun X : FibFam.{u} J => X.fam.fiber (𝟙 J))
          (congrArg (fun h => h (Γ.map f.op γ)) (NatTrans.congr_app a_tp (op J)))) (a.app (op J) (Γ.map f.op γ)).2) :=
      ((cast_heq _ _).trans ((hsnd hnat_a).trans
        (haux_a _ _ (congrArg (fun h => h γ) (NatTrans.congr_app a_tp (op I))) _))).symm
    have hres_val : HEq (AI.fam.restr (cubeLift f) (CubeCat.wk I) pI.1)
        ((fibPathFam AI aγ y).fam.restr f (𝟙 I) pI).1 := by
      dsimp only [fibPathFam, pshPathFam]; exact (cast_heq _ _).symm
    have hp_pull : ((fibPathFam AI aγ y).pull f) = fibPathFam (AI.pull f) (AI.fam.restr f (𝟙 I) aγ) (AI.fam.restr f (𝟙 I) y) :=
      fibPathFam_pull f AI aγ y
    have hcast_p1 : HEq ((fibPathFam AI aγ y).fam.restr f (𝟙 I) pI).1
        (cast (congrArg (fun X : FibFam.{u} J => X.fam.fiber (𝟙 J)) hp_pull) ((fibPathFam AI aγ y).fam.restr f (𝟙 I) pI)).1 := by
      have hP : ∀ (X₁ X₂ : FibFam.{u} J) (hX : X₁ = X₂) (z : X₁.fam.fiber (𝟙 J)),
          HEq z (cast (congrArg (fun Y : FibFam.{u} J => Y.fam.fiber (𝟙 J)) hX) z) := by
        rintro _ _ rfl _; rfl
      have hsub2 : ∀ {α : Type u} {P₁ P₂ : α → Prop} (hP' : P₁ = P₂)
          (u₁ : Subtype P₁) (u₂ : Subtype P₂), HEq u₁ u₂ → u₁.1 = u₂.1 := by
        rintro _ _ _ rfl _ _ h; cases eq_of_heq h; rfl
      have hP_eq : (fun p : AI.fam.fiber (CubeCat.wk J ≫ f) =>
          HEq (AI.fam.restr (CubeCat.face0 J) _ p) (AI.fam.restr f (𝟙 I) aγ) ∧
          HEq (AI.fam.restr (CubeCat.face1 J) _ p) (AI.fam.restr f (𝟙 I) y)) =
          (fun p : AI.fam.fiber (CubeCat.wk J ≫ f) =>
          HEq (AI.fam.restr (CubeCat.face0 J) _ p) (AI.fam.restr (𝟙 J) f (AI.fam.restr f (𝟙 I) aγ)) ∧
          HEq (AI.fam.restr (CubeCat.face1 J) _ p) (AI.fam.restr (𝟙 J) f (AI.fam.restr f (𝟙 I) y))) := by
        funext p; rw [AI.fam.restr_id, AI.fam.restr_id]
      exact heq_of_eq (hsub2 hP_eq _ _ (hP _ _ hp_pull _))
    refine hres_val.trans (hcast_p1.trans ?_)
    exact hsub_val (AI.pull f) AJ hA _ _
      (hp_pull.symm.trans (congrArg (FibFam.pull f) hp_tyI.symm |>.trans hnat_w.symm))
      _ _ ((cast_heq _ _).trans hres_heq) _ _ _ _ haJ (cast_heq _ _).symm rfl hp_tyJ
  refine Sigma.ext hpt ?_
  -- Compare the `sq` components over `(J × 1) × 1` via `connMeet_natural`!
  refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
  have hsnd : ∀ {α : Type (u + 1)} {β : α → Type u} {u v : Sigma β}, u = v → HEq u.2 v.2 := by
    rintro _ _ _ _ rfl; rfl
  have hA_eqI : (fibU_polyIdIntro.weakenId a a_tp).app (op (CubeCat.prod I CubeCat.one)) (pathJLine a a_tp x).1 =
      fibPathFam (AI.pull (CubeCat.wk I)) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ) pI.1 := by
    dsimp only [pathJLine, PolymorphicIdIntro.weakenId, fibU_polyIdIntro, fibId, fibExtPt]
    have hAi := congrArg (fun h => h γ) (A.naturality (CubeCat.wk I).op)
    have hnat_a := congrArg (fun h => h γ) (a.naturality (CubeCat.wk I).op)
    have haux : ∀ (X₁ X₂ : FibFam.{u} I) (hX : X₁ = X₂) (z : X₁.fam.fiber (𝟙 I)),
        HEq (X₁.fam.restr (CubeCat.wk I) (𝟙 I) z)
          (X₂.fam.restr (CubeCat.wk I) (𝟙 I) (cast (congrArg (fun Y : FibFam.{u} I => Y.fam.fiber (𝟙 I)) hX) z)) := by
      rintro _ _ rfl _; rfl
    exact fibPathFam_congr hAi ((cast_heq _ _).trans ((hsnd hnat_a).trans
        (haux _ _ (congrArg (fun h => h γ) (NatTrans.congr_app a_tp (op I))) _)))
      ((cast_heq _ _).trans (cast_heq _ _))
  have haux_r : ∀ (X₁ X₂ : FibFam.{u} (CubeCat.prod I CubeCat.one)) (hX : X₁ = X₂)
      (z : X₂.fam.fiber (𝟙 _)),
      HEq (X₁.fam.restr (cubeLift f) (𝟙 _) (cast (congrArg (fun Y : FibFam.{u} _ => Y.fam.fiber (𝟙 _)) hX.symm) z))
        (X₂.fam.restr (cubeLift f) (𝟙 _) z) := by rintro _ _ rfl _; rfl
  refine (haux_r _ _ hA_eqI _).trans ?_
  -- Both sides are subtypes of `fibPathFam`; compare their `.1` via `connMeet_natural`!
  have hA_pull : (AI.pull (CubeCat.wk I)).pull (cubeLift f) = AJ.pull (CubeCat.wk J) := by
    rw [hA, ← FibFam.pull_comp, ← FibFam.pull_comp, cubeLift_wk]
  have hp_eq : HEq (AI.fam.restr (cubeLift f) (CubeCat.wk I) pI.1) pJ.1 := by
    have hpt_snd := hsnd hpt
    dsimp only [pathJLine] at hpt_snd
    rw [fibExt_map_fibExtPt] at hpt_snd
    dsimp only [fibExtPt] at hpt_snd
    exact (cast_heq _ _).symm.trans (hpt_snd.trans (cast_heq _ _))
  have hconn_nat : cubeLift (cubeLift f) ≫ CompStruct.connMeet I = CompStruct.connMeet J ≫ cubeLift f := by
    apply CubeCat.prod_hom_ext
    · have hwkI : CompStruct.connMeet I ≫ CubeCat.wk I = CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I :=
        CubeCat.pair_fst ..
      have hwkJ : CompStruct.connMeet J ≫ CubeCat.wk J = CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J :=
        CubeCat.pair_fst ..
      change (cubeLift (cubeLift f) ≫ CompStruct.connMeet I) ≫ CubeCat.wk I = (CompStruct.connMeet J ≫ cubeLift f) ≫ CubeCat.wk I
      rw [Category.assoc, hwkI, ← Category.assoc, cubeLift_wk, Category.assoc, cubeLift_wk,
        Category.assoc, cubeLift_wk, ← Category.assoc (f := CompStruct.connMeet J), hwkJ, Category.assoc]
    · dsimp only [CompStruct.connMeet]
      rw [Category.assoc, CubeCat.pair_snd]
      have hLift_snd : cubeLift f ≫ CubeCat.snd I CubeCat.one = CubeCat.snd J CubeCat.one := CubeCat.pair_snd ..
      rw [Category.assoc, hLift_snd, CubeCat.pair_snd]
      funext k; rcases k with ⟨k, hk⟩
      match k, hk with
      | 0, hk =>
        have h1 : FreeDM.subst (cubeLift (cubeLift f))
            ((CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.snd I CubeCat.one) 0) =
            (CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one) 0 := by
          have hp : cubeLift (cubeLift f) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.snd I CubeCat.one =
              CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one := by
            rw [← Category.assoc, cubeLift_wk, Category.assoc, hLift_snd]
          exact congrFun hp 0
        have h2 : FreeDM.subst (cubeLift (cubeLift f))
            (CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one 0) =
            CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one 0 :=
          congrFun (CubeCat.pair_snd (CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ cubeLift f)
            (CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one)) 0
        show FreeDM.subst (cubeLift (cubeLift f)) (FreeDM.inf _ _) = FreeDM.inf _ _
        rw [FreeDM.subst_inf, h1, h2]
  have hconn_wkI : CompStruct.connMeet I ≫ CubeCat.wk I = CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I := by
    dsimp only [CompStruct.connMeet, CubeCat.wk]; exact CubeCat.pair_fst ..
  have hsq_val : ∀ (qI : (fibPathFam (AI.pull (CubeCat.wk I)) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ) pI.1).fam.fiber (𝟙 (CubeCat.prod I CubeCat.one))),
      qI.1 = cast (congrArg AI.fam.fiber hconn_wkI) (AI.fam.restr (CompStruct.connMeet I) (CubeCat.wk I) pI.1) →
      HEq (((fibPathFam (AI.pull (CubeCat.wk I)) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ) pI.1).fam.restr
        (cubeLift f) (𝟙 (CubeCat.prod I CubeCat.one)) qI).1)
      (AJ.fam.restr (CompStruct.connMeet J) (CubeCat.wk J) pJ.1) := by
    intro qI hqI
    dsimp only [fibPathFam, pshPathFam, FibFam.pull, HSFam.pull]
    refine (cast_heq _ _).trans ?_
    rw [hqI]
    have hcast : ∀ (g' : CubeCat.prod (CubeCat.prod I CubeCat.one) CubeCat.one ⟶ I)
        (hg' : CompStruct.connMeet I ≫ CubeCat.wk I = g'),
        HEq (AI.fam.restr (cubeLift (cubeLift f)) g'
          (cast (congrArg AI.fam.fiber hg') (AI.fam.restr (CompStruct.connMeet I) (CubeCat.wk I) pI.1)))
          (AI.fam.restr (cubeLift (cubeLift f)) (CompStruct.connMeet I ≫ CubeCat.wk I)
            (AI.fam.restr (CompStruct.connMeet I) (CubeCat.wk I) pI.1)) := by rintro _ rfl; rfl
    refine (hcast _ hconn_wkI).trans ?_
    refine (heq_of_eq (AI.fam.restr_comp (cubeLift (cubeLift f)) (CompStruct.connMeet I) (CubeCat.wk I) pI.1).symm).trans ?_
    refine (AI.fam.restr_heq_of_eq hconn_nat (CubeCat.wk I) pI.1).trans ?_
    refine (heq_of_eq (AI.fam.restr_comp (CompStruct.connMeet J) (cubeLift f) (CubeCat.wk I) pI.1)).trans ?_
    have haux2 : ∀ (X₁ X₂ : FibFam.{u} J) (hX : X₁ = X₂)
        (g₁ g₂ : CubeCat.prod J CubeCat.one ⟶ J) (hg : g₁ = g₂)
        (z₁ : X₁.fam.fiber g₁) (z₂ : X₂.fam.fiber g₂),
        HEq z₁ z₂ → HEq (X₁.fam.restr (CompStruct.connMeet J) g₁ z₁)
          (X₂.fam.restr (CompStruct.connMeet J) g₂ z₂) := by
      rintro _ _ rfl _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
    have h3 : HEq (AI.fam.restr (CompStruct.connMeet J) (cubeLift f ≫ CubeCat.wk I) (AI.fam.restr (cubeLift f) (CubeCat.wk I) pI.1))
        ((AI.pull f).fam.restr (CompStruct.connMeet J) (CubeCat.wk J)
          (cast (congrArg AI.fam.fiber (cubeLift_wk f)) (AI.fam.restr (cubeLift f) (CubeCat.wk I) pI.1))) := by
      have h4 : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I) (hg' : cubeLift f ≫ CubeCat.wk I = g'),
          HEq (AI.fam.restr (CompStruct.connMeet J) (cubeLift f ≫ CubeCat.wk I) (AI.fam.restr (cubeLift f) (CubeCat.wk I) pI.1))
            (AI.fam.restr (CompStruct.connMeet J) g' (cast (congrArg AI.fam.fiber hg') (AI.fam.restr (cubeLift f) (CubeCat.wk I) pI.1))) := by
        rintro _ rfl; rfl
      exact h4 (CubeCat.wk J ≫ f) (cubeLift_wk f)
    exact h3.trans (haux2 (AI.pull f) AJ hA.symm (CubeCat.wk J) (CubeCat.wk J) rfl _ pJ.1
      ((cast_heq _ _).trans hp_eq))
  -- Lift `.1` equality to `HEq` on `fibPathFam` subtypes:
  have hsub_final : ∀ (X₁ X₂ : FibFam.{u} (CubeCat.prod J CubeCat.one)) (hX : X₁ = X₂)
      (a₁ b₁ : X₁.fam.fiber (𝟙 _)) (a₂ b₂ : X₂.fam.fiber (𝟙 _))
      (_ : HEq a₁ a₂) (_ : HEq b₁ b₂)
      (q₁ : (fibPathFam X₁ a₁ b₁).fam.fiber (𝟙 _)) (q₂ : (fibPathFam X₂ a₂ b₂).fam.fiber (𝟙 _)),
      HEq q₁.1 q₂.1 → HEq q₁ q₂ := by
    rintro _ _ rfl _ _ _ _ ha hb ⟨_, _⟩ ⟨_, _⟩ hv
    cases eq_of_heq ha; cases eq_of_heq hb; cases eq_of_heq hv; rfl
  have hpull_eq : ∀ (q₁ : ((fibPathFam (AI.pull (CubeCat.wk I)) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ) pI.1).pull (cubeLift f)).fam.fiber (𝟙 _))
      (q₂ : (fibPathFam ((AI.pull (CubeCat.wk I)).pull (cubeLift f))
        (AI.fam.restr (cubeLift f) (CubeCat.wk I) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ))
        (AI.fam.restr (cubeLift f) (CubeCat.wk I) pI.1)).fam.fiber (𝟙 _)),
      HEq q₁.1 q₂.1 → HEq q₁ q₂ := by
    intro q₁ q₂ hv
    have hP : (fun p : AI.fam.fiber (CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ cubeLift f ≫ CubeCat.wk I) =>
        HEq (AI.fam.restr (CubeCat.face0 _) _ p) (AI.fam.restr (cubeLift f) (CubeCat.wk I) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ)) ∧
        HEq (AI.fam.restr (CubeCat.face1 _) _ p) (AI.fam.restr (cubeLift f) (CubeCat.wk I) pI.1)) =
        (fun p : AI.fam.fiber (CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ cubeLift f ≫ CubeCat.wk I) =>
        HEq (AI.fam.restr (CubeCat.face0 _) _ p) (AI.fam.restr (𝟙 _) (cubeLift f ≫ CubeCat.wk I) (AI.fam.restr (cubeLift f) (CubeCat.wk I) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ))) ∧
        HEq (AI.fam.restr (CubeCat.face1 _) _ p) (AI.fam.restr (𝟙 _) (cubeLift f ≫ CubeCat.wk I) (AI.fam.restr (cubeLift f) (CubeCat.wk I) pI.1))) := by
      funext p
      rw [AI.fam.restr_id (cubeLift f ≫ CubeCat.wk I), AI.fam.restr_id (cubeLift f ≫ CubeCat.wk I)]
    have hsub2 : ∀ {α : Type u} {P₁ P₂ : α → Prop} (hP' : P₁ = P₂)
        (u₁ : Subtype P₁) (u₂ : Subtype P₂), HEq u₁.1 u₂.1 → HEq u₁ u₂ := by
      rintro _ _ _ rfl ⟨_, _⟩ ⟨_, _⟩ h; cases eq_of_heq h; rfl
    exact hsub2 hP q₁ q₂ hv
  have ha_eqJ : HEq (AI.fam.restr (cubeLift f) (CubeCat.wk I) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ))
      (AJ.fam.restr (CubeCat.wk J) (𝟙 J) aJ) := by
    refine (heq_of_eq (AI.fam.restr_comp (cubeLift f) (CubeCat.wk I) (𝟙 I) aγ).symm).trans ?_
    refine (AI.fam.restr_heq_of_eq (cubeLift_wk f) (𝟙 I) aγ).trans ?_
    refine (heq_of_eq (AI.fam.restr_comp (CubeCat.wk J) f (𝟙 I) aγ)).trans ?_
    have hnat_a := congrArg (fun h => h γ) (a.naturality f.op)
    have haux_a : ∀ (X₁ X₂ : FibFam.{u} I) (hX : X₁ = X₂) (z : X₁.fam.fiber (𝟙 I)),
        HEq (X₁.fam.restr f (𝟙 I) z)
          (X₂.fam.restr f (𝟙 I) (cast (congrArg (fun Y : FibFam.{u} I => Y.fam.fiber (𝟙 I)) hX) z)) := by
      rintro _ _ rfl _; rfl
    have haJ : HEq (AI.fam.restr f (𝟙 I) aγ)
        (cast (congrArg (fun X : FibFam.{u} J => X.fam.fiber (𝟙 J))
          (congrArg (fun h => h (Γ.map f.op γ)) (NatTrans.congr_app a_tp (op J)))) (a.app (op J) (Γ.map f.op γ)).2) :=
      ((cast_heq _ _).trans ((hsnd hnat_a).trans
        (haux_a _ _ (congrArg (fun h => h γ) (NatTrans.congr_app a_tp (op I))) _))).symm
    have haux2 : ∀ (X₁ X₂ : FibFam.{u} J) (hX : X₁ = X₂)
        (z₁ : X₁.fam.fiber (𝟙 J)) (z₂ : X₂.fam.fiber (𝟙 J)),
        HEq z₁ z₂ → HEq (X₁.fam.restr (CubeCat.wk J) (𝟙 J) z₁) (X₂.fam.restr (CubeCat.wk J) (𝟙 J) z₂) := by
      rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
    exact haux2 (AI.pull f) AJ hA.symm _ _ haJ
  have hbridge : ∀ (q₁ : ((fibPathFam (AI.pull (CubeCat.wk I)) (AI.fam.restr (CubeCat.wk I) (𝟙 I) aγ) pI.1).pull (cubeLift f)).fam.fiber (𝟙 _))
      (q₂ : (fibPathFam (AJ.pull (CubeCat.wk J)) (AJ.fam.restr (CubeCat.wk J) (𝟙 J) aJ) pJ.1).fam.fiber (𝟙 _)),
      HEq q₁.1 q₂.1 → HEq q₁ q₂ := fun q₁ q₂ hv => by
    let qm := cast (congrArg (fun X : FibFam.{u} (CubeCat.prod J CubeCat.one) => X.fam.fiber (𝟙 _))
      (fibPathFam_congr hA_pull ha_eqJ hp_eq).symm) q₂
    have hsub3 : ∀ (X₁ X₂ : FibFam.{u} (CubeCat.prod J CubeCat.one)) (hX : X₁ = X₂)
        (a₁ b₁ : X₁.fam.fiber (𝟙 _)) (a₂ b₂ : X₂.fam.fiber (𝟙 _))
        (ha : HEq a₁ a₂) (hb : HEq b₁ b₂) (q : (fibPathFam X₂ a₂ b₂).fam.fiber (𝟙 _)),
        HEq q.1 (cast (congrArg (fun Y : FibFam.{u} _ => Y.fam.fiber (𝟙 _)) (fibPathFam_congr hX ha hb).symm) q).1 := by
      rintro _ _ rfl _ _ _ _ ha hb _; cases eq_of_heq ha; cases eq_of_heq hb; rfl
    exact (hpull_eq q₁ qm (hv.trans (hsub3 _ _ hA_pull _ _ _ _ ha_eqJ hp_eq q₂))).trans (cast_heq _ _)
  exact hbridge _ _ ((hsq_val _ rfl).trans (cast_heq _ _).symm)

/-- **Cubical Path-J eliminator** on `fibU.{u}`: transports `c` along `C` over the meet-connection
    line `pathJLine` from `(a, refl a)` to `(y, p)` via Kan coercion `CompStruct.coe`! -/
def fibU_pathJ {Γ : cSet.{u + 1}} {A : Γ ⟶ fibU.{u}.Ty}
    (a : Γ ⟶ fibU.{u}.Tm) (a_tp : a ≫ fibU.{u}.tp = A)
    (C : fibU_polyIdIntro.motiveCtx a a_tp ⟶ fibU.{u}.Ty)
    (c : Γ ⟶ fibU.{u}.Tm) (c_tp : c ≫ fibU.{u}.tp = fibU_polyIdIntro.reflInst a a_tp ≫ C) :
    fibU_polyIdIntro.motiveCtx a a_tp ⟶ fibU.{u}.Tm where
  app I := TypeCat.ofHom (fun x =>
    let line := pathJLine a a_tp x
    let C_line : FibFam.{u} (CubeCat.prod I.unop CubeCat.one) := C.app (op (CubeCat.prod I.unop CubeCat.one)) line
    have h0 : (c.app I x.1.1).1 = C_line.pull (CubeCat.face0 I.unop) := by
      have hc := congrArg (fun h => h x.1.1) (NatTrans.congr_app c_tp I)
      have hnat := congrArg (fun h => h line) (C.naturality (CubeCat.face0 I.unop).op)
      exact hc.trans ((congrArg (C.app I) (pathJLine_face0 a a_tp x).symm).trans hnat)
    have h1 : C_line.pull (CubeCat.face1 I.unop) = C.app I x := by
      have hnat := congrArg (fun h => h line) (C.naturality (CubeCat.face1 I.unop).op)
      exact hnat.symm.trans (congrArg (C.app I) (pathJLine_face1 a a_tp x))
    let c₀ : C_line.fam.fiber (CubeCat.face0 I.unop ≫ 𝟙 (CubeCat.prod I.unop CubeCat.one)) :=
      cast (congrArg (fun X : FibFam.{u} I.unop => X.fam.fiber (𝟙 I.unop)) h0) (c.app I x.1.1).2
    ⟨C.app I x,
      cast (congrArg (fun X : FibFam.{u} I.unop => X.fam.fiber (𝟙 I.unop)) h1)
        (C_line.comp.coe (𝟙 (CubeCat.prod I.unop CubeCat.one)) c₀)⟩)
  naturality I J f := type_hom_ext fun x => by
    have hC : C.app J ((fibU_polyIdIntro.motiveCtx a a_tp).map f x) = (C.app I x).pull f.unop :=
      congrArg (fun h => h x) (C.naturality f)
    refine Sigma.ext hC ?_
    refine (cast_heq _ _).trans ?_
    let lineI := pathJLine a a_tp x
    let lineJ := pathJLine a a_tp ((fibU_polyIdIntro.motiveCtx a a_tp).map f x)
    let CI := C.app (op (CubeCat.prod I.unop CubeCat.one)) lineI
    let CJ := C.app (op (CubeCat.prod J.unop CubeCat.one)) lineJ
    have hCJ : CJ = CI.pull (cubeLift f.unop) := by
      have hnat := congrArg (fun h => h lineI) (C.naturality (cubeLift f.unop).op)
      exact (congrArg (C.app (op (CubeCat.prod J.unop CubeCat.one))) (pathJLine_natural a a_tp f.unop x).symm).trans hnat
    have haux1 : ∀ (X : FibFam.{u} I.unop) (hX : CI.pull (CubeCat.face1 I.unop) = X)
        (z : CI.fam.fiber (CubeCat.face1 I.unop)),
        HEq (X.fam.restr f.unop (𝟙 I.unop) (cast (congrArg (fun Y : FibFam.{u} I.unop => Y.fam.fiber (𝟙 I.unop)) hX) z))
          (CI.fam.restr f.unop (CubeCat.face1 I.unop) z) := by rintro _ rfl _; rfl
    have h1I : CI.pull (CubeCat.face1 I.unop) = C.app I x := by
      have hnat := congrArg (fun h => h lineI) (C.naturality (CubeCat.face1 I.unop).op)
      exact hnat.symm.trans (congrArg (C.app I) (pathJLine_face1 a a_tp x))
    have h0I : (c.app I x.1.1).1 = CI.pull (CubeCat.face0 I.unop) := by
      have hc := congrArg (fun h => h x.1.1) (NatTrans.congr_app c_tp I)
      have hnat := congrArg (fun h => h lineI) (C.naturality (CubeCat.face0 I.unop).op)
      exact hc.trans ((congrArg (C.app I) (pathJLine_face0 a a_tp x).symm).trans hnat)
    let c₀I : CI.fam.fiber (CubeCat.face0 I.unop ≫ 𝟙 (CubeCat.prod I.unop CubeCat.one)) :=
      cast (congrArg (fun X : FibFam.{u} I.unop => X.fam.fiber (𝟙 I.unop)) h0I) (c.app I x.1.1).2
    refine (?_ : HEq _ _).trans (haux1 _ h1I _).symm
    refine ((?_ : HEq _ _).trans (CI.comp.comp_natural f.unop (𝟙 (CubeCat.prod I.unop CubeCat.one)) Face.bot
      (PartialElem.bot CI.fam (𝟙 (CubeCat.prod I.unop CubeCat.one))) c₀I
      (fun _ h => False.elim (Face.not_holds_bot h))).symm)
    have hcoe_eq : ∀ (X : FibFam.{u} (CubeCat.prod J.unop CubeCat.one))
        (hX : X = CI.pull (cubeLift f.unop))
        (z₁ : X.fam.fiber (CubeCat.face0 J.unop ≫ 𝟙 _))
        (z₂ : CI.fam.fiber (CubeCat.face0 J.unop ≫ cubeLift f.unop ≫ 𝟙 (CubeCat.prod I.unop CubeCat.one))),
        HEq z₁ z₂ →
        HEq (X.comp.coe (𝟙 (CubeCat.prod J.unop CubeCat.one)) z₁)
          (CI.comp.comp (cubeLift f.unop ≫ 𝟙 (CubeCat.prod I.unop CubeCat.one)) (Face.subst f.unop Face.bot)
            (Tube.pull f.unop (PartialElem.bot CI.fam (𝟙 (CubeCat.prod I.unop CubeCat.one))))
            z₂ (fun _ h => False.elim (Face.not_holds_bot ((Face.holds_subst_iff Face.bot f.unop _).mp h)))) := by
      rintro _ rfl z₁ z₂ hz
      cases eq_of_heq hz
      dsimp only [CompStruct.coe, FibFam.pull, CompStruct.pull]
      have hbot : Face.subst f.unop Face.bot = Face.bot := rfl
      have hcomp_c : ∀ (φ₁ φ₂ : Face J.unop.dim) (hφ : φ₁ = φ₂)
          (t₁ : Tube CI.fam (cubeLift f.unop) φ₁) (t₂ : Tube CI.fam (cubeLift f.unop) φ₂)
          (_ : ∀ {L} (σ : L ⟶ CubeCat.prod J.unop CubeCat.one) (h₁ : (Face.subst (CubeCat.wk J.unop) φ₁).holds σ)
            (h₂ : (Face.subst (CubeCat.wk J.unop) φ₂).holds σ), t₁.val σ h₁ = t₂.val σ h₂)
          h₁' h₂',
          HEq (CI.comp.comp (cubeLift f.unop) φ₁ t₁ z₁ h₁') (CI.comp.comp (cubeLift f.unop) φ₂ t₂ z₁ h₂') := by
        rintro _ _ rfl t₁ t₂ ht _ _
        have ht' : t₁ = t₂ := PartialElem.ext fun σ hσ => ht σ hσ hσ
        cases ht'; rfl
      exact hcomp_c Face.bot (Face.subst f.unop Face.bot) hbot.symm _ _
        (fun _ h => False.elim (Face.not_holds_bot ((Face.holds_subst_iff Face.bot _ _).mp h))) _ _
    refine hcoe_eq CJ hCJ _ _ ?_
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have hsnd : ∀ {α : Type (u + 1)} {β : α → Type u} {u v : Sigma β}, u = v → HEq u.2 v.2 := by
      rintro _ _ _ _ rfl; rfl
    have hnat_c := congrArg (fun h => h x.1.1) (c.naturality f)
    have haux0 : ∀ (X₁ X₂ : FibFam.{u} I.unop) (hX : X₁ = X₂) (z : X₁.fam.fiber (𝟙 I.unop)),
        HEq (X₁.fam.restr f.unop (𝟙 I.unop) z)
          (X₂.fam.restr f.unop (𝟙 I.unop) (cast (congrArg (fun Y : FibFam.{u} I.unop => Y.fam.fiber (𝟙 I.unop)) hX) z)) := by
      rintro _ _ rfl _; rfl
    exact (hsnd hnat_c).trans (haux0 _ _ h0I _)

/-- Strict typing of `fibU_pathJ`: `fibU_pathJ a a_tp C c c_tp ≫ fibU.tp = C`. -/
theorem fibU_pathJ_tp {Γ : cSet.{u + 1}} {A : Γ ⟶ fibU.{u}.Ty}
    (a : Γ ⟶ fibU.{u}.Tm) (a_tp : a ≫ fibU.{u}.tp = A)
    (C : fibU_polyIdIntro.motiveCtx a a_tp ⟶ fibU.{u}.Ty)
    (c : Γ ⟶ fibU.{u}.Tm) (c_tp : c ≫ fibU.{u}.tp = fibU_polyIdIntro.reflInst a a_tp ≫ C) :
    fibU_pathJ a a_tp C c c_tp ≫ fibU.{u}.tp = C :=
  NatTrans.ext (funext fun _ => type_hom_ext fun _ => rfl)

/-- **Exact β-rule of `fibU_pathJ` for discrete motives `C`**:
    whenever `C` is a constant discrete family `FibFam.ofDiscrete Y`, `reflInst ≫ fibU_pathJ = c` on the nose! -/
theorem fibU_pathJ_refl_ofDiscrete {Γ : cSet.{u + 1}} {A : Γ ⟶ fibU.{u}.Ty}
    (a : Γ ⟶ fibU.{u}.Tm) (a_tp : a ≫ fibU.{u}.tp = A)
    (Y : Type u)
    (C : fibU_polyIdIntro.motiveCtx a a_tp ⟶ fibU.{u}.Ty)
    (hC : ∀ (I : CubeCat) (x : (fibU_polyIdIntro.motiveCtx a a_tp).obj (op I)),
      C.app (op I) x = FibFam.ofDiscrete Y I)
    (c : Γ ⟶ fibU.{u}.Tm) (c_tp : c ≫ fibU.{u}.tp = fibU_polyIdIntro.reflInst a a_tp ≫ C) :
    fibU_polyIdIntro.reflInst a a_tp ≫ fibU_pathJ a a_tp C c c_tp = c := by
  refine NatTrans.ext (funext fun I => type_hom_ext fun γ => ?_)
  have hc_ty : C.app I ((fibU_polyIdIntro.reflInst a a_tp).app I γ) = (c.app I γ).1 :=
    (congrArg (fun h => h γ) (NatTrans.congr_app c_tp I)).symm
  refine Sigma.ext hc_ty ?_
  dsimp only [fibU_pathJ]
  refine (cast_heq _ _).trans ?_
  have hCD : C.app (op (CubeCat.prod I.unop CubeCat.one))
      (pathJLine a a_tp ((fibU_polyIdIntro.reflInst a a_tp).app I γ)) =
      FibFam.ofDiscrete Y (CubeCat.prod I.unop CubeCat.one) := hC _ _
  have hcoe : ∀ (X : FibFam.{u} (CubeCat.prod I.unop CubeCat.one))
      (hX : X = FibFam.ofDiscrete Y (CubeCat.prod I.unop CubeCat.one))
      (z : X.fam.fiber (CubeCat.face0 I.unop ≫ 𝟙 _)),
      HEq (X.comp.coe (𝟙 (CubeCat.prod I.unop CubeCat.one)) z) z := by
    rintro _ rfl _; rfl
  have hrefl_γ : ((fibU_polyIdIntro.reflInst a a_tp).app I γ).1.1 = γ := by
    have h1 := congrArg (fun h => h γ) (NatTrans.congr_app
      (fibU.{u}.substCons_disp (fibU.{u}.substCons (𝟙 Γ) A a (by simp [a_tp]))
        (fibU_polyIdIntro.weakenId a a_tp) (fibU_polyIdIntro.refl a a_tp)
        (by simp [← fibU_polyIdIntro.Id_comp])) I)
    have h2 := congrArg (fun h => h γ) (NatTrans.congr_app
      (fibU.{u}.substCons_disp (𝟙 Γ) A a (by simp [a_tp])) I)
    exact (congrArg Sigma.fst h1).trans h2
  have hsnd : ∀ {α : Type (u + 1)} {β : α → Type u} {u v : Sigma β}, u = v → HEq u.2 v.2 := by
    rintro _ _ _ _ rfl; rfl
  exact (hcoe _ hCD _).trans ((cast_heq _ _).trans (hsnd (congrArg (c.app I) hrefl_γ)))

end

end Cubical
