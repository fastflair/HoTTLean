module

public import HoTTLean.Cubical.Fibrations

/-!
# Cubical Kan Closure Under Dependent Sums (`Σ`) and Dependent Products (`Π`)

This module extends the CCHM Kan fibration layer (`HoTTLean.Cubical.Fibrations`) with:
1. Auxiliary filler lemmas: `CompStruct.fill_tube`, `CompStruct.fill_natural`, and
   interval-reversed filling `CompStruct.revFill` (with `revFill_face1` and `revFill_natural`).
2. Dependent Hofmann–Streicher families `DepHSFam` and dependent Kan composition structures
   `DepCompStruct` / `DepFibFam` over a fibrant base `A : FibFam I`.
3. **Closure of `FibFam` under `Σ`-types (`pshSigmaFam`, `fibSigmaFam`)**:
   composes the base via `A.comp.comp`, fills the base line via `A.comp.fill`, and composes
   the fiber along that filled line via `B.comp.comp`.
4. **Closure of `FibFam` under `Π`-types (`pshPiFam`, `fibPiFam`)**:
   given an input `a₁` at `i = 1`, fills backward to a line `a_line` via `A.comp.revFill`,
   transports/composes the output along `a_line` via `B.comp.comp`.

Zero `sorry`, zero custom axioms.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Cubical

open CategoryTheory

universe u

/-! ## 1. Filler Tube/Naturality & Reverse Filling -/

namespace CompStruct

private theorem cubeLift_comp {L K J : CubeCat} (h : L ⟶ K) (f : K ⟶ J) :
    cubeLift h ≫ cubeLift f = cubeLift (h ≫ f) := by
  apply CubeCat.prod_hom_ext
  · change (cubeLift h ≫ cubeLift f) ≫ CubeCat.wk J = cubeLift (h ≫ f) ≫ CubeCat.wk J
    rw [Category.assoc, cubeLift_wk, ← Category.assoc, cubeLift_wk, Category.assoc, cubeLift_wk]
  · have h1 : cubeLift f ≫ CubeCat.snd J CubeCat.one = CubeCat.snd K CubeCat.one := CubeCat.pair_snd ..
    have h2 : cubeLift h ≫ CubeCat.snd K CubeCat.one = CubeCat.snd L CubeCat.one := CubeCat.pair_snd ..
    have h3 : cubeLift (h ≫ f) ≫ CubeCat.snd J CubeCat.one = CubeCat.snd L CubeCat.one := CubeCat.pair_snd ..
    rw [Category.assoc, h1, h2, h3]

/-- On the face `wk* φ`, `c.fill g φ u a₀ hagree` agrees with the tube `u`! -/
theorem fill_tube {I J : CubeCat} {A : HSFam.{u} I} (c : CompStruct A)
    (g : CubeCat.prod J CubeCat.one ⟶ I) (φ : Face J.dim)
    (u : Tube A g φ) (a₀ : A.fiber (CubeCat.face0 J ≫ g))
    (hagree : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
      A.restr σ (CubeCat.face0 J ≫ g) a₀ = u.at0.val σ hσ)
    {K : CubeCat} (σ : K ⟶ CubeCat.prod J CubeCat.one)
    (hσ : (Face.subst (CubeCat.wk J) φ).holds σ) :
    A.restr σ g (c.fill g φ u a₀ hagree) = u.val σ hσ := by
  dsimp only [fill]
  have hσ_fill : (Face.or (Face.subst (CubeCat.wk J) φ) (Face.eq0 ((CubeCat.snd J CubeCat.one) 0))).holds σ := by
    rw [Face.holds_or_iff]; left; exact hσ
  have hcast : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I)
      (hg' : CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ connMeet J ≫ g = g')
      (x : A.fiber (CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ connMeet J ≫ g)),
      HEq (A.restr σ g' (cast (congrArg A.fiber hg') x))
        (A.restr σ (CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ connMeet J ≫ g) x) := by
    rintro _ rfl _; rfl
  refine eq_of_heq ((hcast g (by rw [← Category.assoc, face1_connMeet, Category.id_comp]) _).trans ?_)
  rw [c.comp_face _ _ _ _ _ σ hσ_fill]
  dsimp only [Tube.at1]
  have hφ_sub : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.subst (CubeCat.wk J) φ)).holds
      (σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) := by
    rw [Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id]; exact hσ
  have hleft := PartialElem.union_left (fillTubeLeft g φ u) (fillTubeRight g a₀)
    (fillTubeCompat g φ u a₀ hagree) (σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) hφ_sub
  refine (heq_of_eq hleft).trans ?_
  dsimp only [fillTubeLeft]
  have h2 : ∀ (τ₁ τ₂ : K ⟶ CubeCat.prod J CubeCat.one) (hτ : τ₁ = τ₂)
      (h₁ : (Face.subst (CubeCat.wk J) φ).holds τ₁) (h₂ : (Face.subst (CubeCat.wk J) φ).holds τ₂),
      HEq (u.val τ₁ h₁) (u.val τ₂ h₂) := by rintro _ _ rfl _ _; rfl
  exact h2 ((σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ connMeet J) σ
    (by rw [Category.assoc, face1_connMeet, Category.comp_id]) _ hσ

private theorem connMeet_natural {K J : CubeCat} (f : K ⟶ J) :
    cubeLift (cubeLift f) ≫ connMeet J = connMeet K ≫ cubeLift f := by
  apply CubeCat.prod_hom_ext
  · have hwkJ : connMeet J ≫ CubeCat.wk J = CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J :=
      CubeCat.pair_fst ..
    have hwkK : connMeet K ≫ CubeCat.wk K = CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ CubeCat.wk K :=
      CubeCat.pair_fst ..
    change (cubeLift (cubeLift f) ≫ connMeet J) ≫ CubeCat.wk J = (connMeet K ≫ cubeLift f) ≫ CubeCat.wk J
    rw [Category.assoc, hwkJ, ← Category.assoc, cubeLift_wk, Category.assoc, cubeLift_wk,
      Category.assoc, cubeLift_wk, ← Category.assoc (f := connMeet K), hwkK, Category.assoc]
  · dsimp only [connMeet]
    rw [Category.assoc, CubeCat.pair_snd]
    have hLift_snd : cubeLift f ≫ CubeCat.snd J CubeCat.one = CubeCat.snd K CubeCat.one :=
      CubeCat.pair_snd ..
    rw [Category.assoc, hLift_snd, CubeCat.pair_snd]
    funext k
    rcases k with ⟨k, hk⟩
    match k, hk with
    | 0, hk =>
      have h1 : FreeDM.subst (cubeLift (cubeLift f))
          ((CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one) 0) =
          (CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ CubeCat.snd K CubeCat.one) 0 := by
        have hp : cubeLift (cubeLift f) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one =
            CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ CubeCat.snd K CubeCat.one := by
          rw [← Category.assoc, cubeLift_wk, Category.assoc, hLift_snd]
        exact congrFun hp 0
      have h2 : FreeDM.subst (cubeLift (cubeLift f)) (CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one 0) =
          CubeCat.snd (CubeCat.prod K CubeCat.one) CubeCat.one 0 :=
        congrFun (CubeCat.pair_snd (CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ cubeLift f)
          (CubeCat.snd (CubeCat.prod K CubeCat.one) CubeCat.one)) 0
      show FreeDM.subst (cubeLift (cubeLift f)) (FreeDM.inf _ _) = FreeDM.inf _ _
      rw [FreeDM.subst_inf, h1, h2]

/-- Naturality of `CompStruct.fill` under base change `f : K ⟶ J`. -/
theorem fill_natural {I K J : CubeCat} {A : HSFam.{u} I} (c : CompStruct A)
    (f : K ⟶ J) (g : CubeCat.prod J CubeCat.one ⟶ I) (φ : Face J.dim)
    (u : Tube A g φ) (a₀ : A.fiber (CubeCat.face0 J ≫ g))
    (hagree : ∀ {L : CubeCat} (σ : L ⟶ J) (hσ : φ.holds σ),
      A.restr σ (CubeCat.face0 J ≫ g) a₀ = u.at0.val σ hσ) :
    A.restr (cubeLift f) g (c.fill g φ u a₀ hagree) =
      c.fill (cubeLift f ≫ g) (Face.subst f φ) (u.pull f)
        (cast (congrArg A.fiber (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc]))
          (A.restr f (CubeCat.face0 J ≫ g) a₀))
        (fun {L} σ hσ => by
          have h0 : φ.holds (σ ≫ f) := (Face.holds_subst_iff φ f σ).mp hσ
          have hcast : ∀ (g' : K ⟶ I) (hg' : f ≫ CubeCat.face0 J ≫ g = g'),
              A.restr σ g' (cast (congrArg A.fiber hg') (A.restr f (CubeCat.face0 J ≫ g) a₀)) =
                cast (congrArg A.fiber (by rw [Category.assoc, hg'])) (A.restr (σ ≫ f) (CubeCat.face0 J ≫ g) a₀) := by
            rintro _ rfl; exact (A.restr_comp σ f (CubeCat.face0 J ≫ g) a₀).symm
          have h1 := hcast (CubeCat.face0 K ≫ cubeLift f ≫ g)
            (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc])
          rw [h1, hagree (σ ≫ f) h0]
          dsimp only [Tube.at0, Tube.pull]
          have h2 : ∀ (τ₁ τ₂ : L ⟶ CubeCat.prod J CubeCat.one) (hτ : τ₁ = τ₂)
              (h₁ : (Face.subst (CubeCat.wk J) φ).holds τ₁) (h₂ : (Face.subst (CubeCat.wk J) φ).holds τ₂),
              cast (congrArg A.fiber (by rw [hτ])) (u.val τ₁ h₁) = u.val τ₂ h₂ := by
            rintro _ _ rfl _ _; rfl
          exact h2 ((σ ≫ f) ≫ CubeCat.face0 J) ((σ ≫ CubeCat.face0 K) ≫ cubeLift f)
            (by rw [Category.assoc, ← face0_cubeLift, ← Category.assoc]) _ _) := by
  dsimp only [fill]
  have hcast : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I)
      (hg' : CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ connMeet J ≫ g = g')
      (x : A.fiber (CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ connMeet J ≫ g)),
      HEq (A.restr (cubeLift f) g' (cast (congrArg A.fiber hg') x))
        (A.restr (cubeLift f) (CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ connMeet J ≫ g) x) := by
    rintro _ rfl _; rfl
  refine eq_of_heq ((hcast g (by rw [← Category.assoc, face1_connMeet, Category.id_comp]) _).trans ?_)
  refine (c.comp_natural (cubeLift f) (connMeet J ≫ g) _ _ _ _).trans ?_
  refine (?_ : HEq _ _).trans (cast_heq _ _).symm
  have hg_eq : cubeLift (cubeLift f) ≫ connMeet J ≫ g = connMeet K ≫ cubeLift f ≫ g := by
    rw [← Category.assoc, connMeet_natural f, Category.assoc]
  have hφ_eq : Face.subst (cubeLift f)
      (Face.or (Face.subst (CubeCat.wk J) φ) (Face.eq0 ((CubeCat.snd J CubeCat.one) 0))) =
      Face.or (Face.subst (CubeCat.wk K) (Face.subst f φ)) (Face.eq0 ((CubeCat.snd K CubeCat.one) 0)) := by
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
    change ((Face.subst (cubeLift f) (Face.subst (CubeCat.wk J) φ)).1 ρ ||
      (Face.subst (cubeLift f) (Face.eq0 ((CubeCat.snd J CubeCat.one) 0))).1 ρ) = _
    rw [h1, h2]; rfl
  have hcomp_cong : ∀ (g₁ g₂ : CubeCat.prod (CubeCat.prod K CubeCat.one) CubeCat.one ⟶ I) (hg : g₁ = g₂)
      (φ₁ φ₂ : Face (CubeCat.prod K CubeCat.one).dim) (hφ : φ₁ = φ₂)
      (u₁ : Tube A g₁ φ₁) (u₂ : Tube A g₂ φ₂) (hu : HEq u₁ u₂)
      (b₁ : A.fiber (CubeCat.face0 (CubeCat.prod K CubeCat.one) ≫ g₁))
      (b₂ : A.fiber (CubeCat.face0 (CubeCat.prod K CubeCat.one) ≫ g₂)) (hb : HEq b₁ b₂)
      h₁ h₂, HEq (c.comp g₁ φ₁ u₁ b₁ h₁) (c.comp g₂ φ₂ u₂ b₂ h₂) := by
    rintro _ _ rfl _ _ rfl _ _ hu _ _ hb _ _
    cases eq_of_heq hu; cases eq_of_heq hb; rfl
  refine hcomp_cong _ _ hg_eq _ _ hφ_eq _ _ ?_ _ _ ?_ _ _
  · have htube : ∀ (g₁ g₂ : CubeCat.prod (CubeCat.prod K CubeCat.one) CubeCat.one ⟶ I) (hg : g₁ = g₂)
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
    rcases h₂ with hφ₂ | h0₂
    · have hφ₁ : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.subst (CubeCat.wk J) φ)).holds
          (σ ≫ cubeLift (cubeLift f)) := by
        rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc,
          Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc]
        rw [Face.holds_subst_iff, Face.holds_subst_iff] at hφ₂; exact hφ₂
      have hφ₂' : (Face.subst (CubeCat.wk (CubeCat.prod K CubeCat.one)) (Face.subst (CubeCat.wk K) (Face.subst f φ))).holds σ :=
        (Face.holds_subst_iff _ _ _).mpr hφ₂
      dsimp only [Tube.pull]
      refine (heq_of_eq (PartialElem.union_left (fillTubeLeft g φ u) (fillTubeRight g a₀)
        (fillTubeCompat g φ u a₀ hagree) (σ ≫ cubeLift (cubeLift f)) hφ₁)).trans ?_
      refine (?_ : HEq _ _).trans (heq_of_eq (PartialElem.union_left (fillTubeLeft _ _ _) (fillTubeRight _ _)
        (fillTubeCompat _ _ _ _ (fun {L} σ hσ => by
          have h0 : φ.holds (σ ≫ f) := (Face.holds_subst_iff φ f σ).mp hσ
          have hcast : ∀ (g' : K ⟶ I) (hg' : f ≫ CubeCat.face0 J ≫ g = g'),
              A.restr σ g' (cast (congrArg A.fiber hg') (A.restr f (CubeCat.face0 J ≫ g) a₀)) =
                cast (congrArg A.fiber (by rw [Category.assoc, hg'])) (A.restr (σ ≫ f) (CubeCat.face0 J ≫ g) a₀) := by
            rintro _ rfl; exact (A.restr_comp σ f (CubeCat.face0 J ≫ g) a₀).symm
          have h1 := hcast (CubeCat.face0 K ≫ cubeLift f ≫ g)
            (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc])
          rw [h1, hagree (σ ≫ f) h0]
          dsimp only [Tube.at0, Tube.pull]
          have h2 : ∀ (τ₁ τ₂ : L ⟶ CubeCat.prod J CubeCat.one) (hτ : τ₁ = τ₂)
              (h₁ : (Face.subst (CubeCat.wk J) φ).holds τ₁) (h₂ : (Face.subst (CubeCat.wk J) φ).holds τ₂),
              cast (congrArg A.fiber (by rw [hτ])) (u.val τ₁ h₁) = u.val τ₂ h₂ := by
            rintro _ _ rfl _ _; rfl
          exact h2 ((σ ≫ f) ≫ CubeCat.face0 J) ((σ ≫ CubeCat.face0 K) ≫ cubeLift f)
            (by rw [Category.assoc, ← face0_cubeLift, ← Category.assoc]) _ _)) σ hφ₂')).symm
      dsimp only [fillTubeLeft, Tube.pull]
      have h2 : ∀ (τ₁ τ₂ : L ⟶ CubeCat.prod J CubeCat.one) (hτ : τ₁ = τ₂)
          (h₁' : (Face.subst (CubeCat.wk J) φ).holds τ₁) (h₂' : (Face.subst (CubeCat.wk J) φ).holds τ₂),
          HEq (u.val τ₁ h₁') (u.val τ₂ h₂') := by rintro _ _ rfl _ _; rfl
      exact h2 ((σ ≫ cubeLift (cubeLift f)) ≫ connMeet J) ((σ ≫ connMeet K) ≫ cubeLift f)
        (by rw [Category.assoc, connMeet_natural f, ← Category.assoc]) _ _
    · have hLift_snd : ((σ ≫ CubeCat.wk (CubeCat.prod K CubeCat.one)) ≫ cubeLift f) ≫ CubeCat.snd J CubeCat.one =
          (σ ≫ CubeCat.wk (CubeCat.prod K CubeCat.one)) ≫ CubeCat.snd K CubeCat.one := by
        rw [Category.assoc]; exact congrArg _ (CubeCat.pair_snd ..)
      have h0₁ : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq0 ((CubeCat.snd J CubeCat.one) 0))).holds
          (σ ≫ cubeLift (cubeLift f)) := by
        rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc, Face.holds_eq0_iff]
        rw [Face.holds_eq0_iff] at h0₂; exact (congrFun hLift_snd 0).trans h0₂
      have h0₂' : (Face.subst (CubeCat.wk (CubeCat.prod K CubeCat.one)) (Face.eq0 ((CubeCat.snd K CubeCat.one) 0))).holds σ :=
        (Face.holds_subst_iff _ _ _).mpr h0₂
      dsimp only [Tube.pull]
      refine (heq_of_eq (PartialElem.union_right (fillTubeLeft g φ u) (fillTubeRight g a₀)
        (fillTubeCompat g φ u a₀ hagree) (σ ≫ cubeLift (cubeLift f)) h0₁)).trans ?_
      refine (?_ : HEq _ _).trans (heq_of_eq (PartialElem.union_right (fillTubeLeft _ _ _) (fillTubeRight _ _)
        (fillTubeCompat _ _ _ _ (fun {L} σ hσ => by
          have h0 : φ.holds (σ ≫ f) := (Face.holds_subst_iff φ f σ).mp hσ
          have hcast : ∀ (g' : K ⟶ I) (hg' : f ≫ CubeCat.face0 J ≫ g = g'),
              A.restr σ g' (cast (congrArg A.fiber hg') (A.restr f (CubeCat.face0 J ≫ g) a₀)) =
                cast (congrArg A.fiber (by rw [Category.assoc, hg'])) (A.restr (σ ≫ f) (CubeCat.face0 J ≫ g) a₀) := by
            rintro _ rfl; exact (A.restr_comp σ f (CubeCat.face0 J ≫ g) a₀).symm
          have h1 := hcast (CubeCat.face0 K ≫ cubeLift f ≫ g)
            (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc])
          rw [h1, hagree (σ ≫ f) h0]
          dsimp only [Tube.at0, Tube.pull]
          have h2 : ∀ (τ₁ τ₂ : L ⟶ CubeCat.prod J CubeCat.one) (hτ : τ₁ = τ₂)
              (h₁ : (Face.subst (CubeCat.wk J) φ).holds τ₁) (h₂ : (Face.subst (CubeCat.wk J) φ).holds τ₂),
              cast (congrArg A.fiber (by rw [hτ])) (u.val τ₁ h₁) = u.val τ₂ h₂ := by
            rintro _ _ rfl _ _; rfl
          exact h2 ((σ ≫ f) ≫ CubeCat.face0 J) ((σ ≫ CubeCat.face0 K) ≫ cubeLift f)
            (by rw [Category.assoc, ← face0_cubeLift, ← Category.assoc]) _ _)) σ h0₂')).symm
      dsimp only [fillTubeRight]
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have hcast2 : ∀ (g' : K ⟶ I) (hg' : f ≫ CubeCat.face0 J ≫ g = g'),
          HEq (A.restr ((σ ≫ cubeLift (cubeLift f)) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J)
              (CubeCat.face0 J ≫ g) a₀)
            (A.restr (σ ≫ CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ CubeCat.wk K) g'
              (cast (congrArg A.fiber hg') (A.restr f (CubeCat.face0 J ≫ g) a₀))) := by
        rintro _ rfl
        refine (A.restr_heq_of_eq ?_ (CubeCat.face0 J ≫ g) a₀).trans
          (heq_of_eq (A.restr_comp _ f (CubeCat.face0 J ≫ g) a₀))
        rw [Category.assoc, ← Category.assoc (f := cubeLift (cubeLift f)), cubeLift_wk,
          Category.assoc, cubeLift_wk, ← Category.assoc, ← Category.assoc]; simp only [Category.assoc]
      exact hcast2 _ (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc])
  · -- Base equality under `cubeLift f`
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have h1 : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I) (hg' : CubeCat.wk J ≫ CubeCat.face0 J ≫ g = g'),
        HEq (A.restr (cubeLift f) g' (cast (congrArg A.fiber hg') (A.restr (CubeCat.wk J) (CubeCat.face0 J ≫ g) a₀)))
          (A.restr (CubeCat.wk K) (CubeCat.face0 K ≫ cubeLift f ≫ g)
            (cast (congrArg A.fiber (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc]))
              (A.restr f (CubeCat.face0 J ≫ g) a₀))) := by
      rintro _ rfl
      have h2 : ∀ (g'' : K ⟶ I) (hg'' : f ≫ CubeCat.face0 J ≫ g = g''),
          HEq (A.restr (cubeLift f) (CubeCat.wk J ≫ CubeCat.face0 J ≫ g) (A.restr (CubeCat.wk J) (CubeCat.face0 J ≫ g) a₀))
            (A.restr (CubeCat.wk K) g'' (cast (congrArg A.fiber hg'') (A.restr f (CubeCat.face0 J ≫ g) a₀))) := by
        rintro _ rfl
        refine (heq_of_eq (A.restr_comp (cubeLift f) (CubeCat.wk J) (CubeCat.face0 J ≫ g) a₀).symm).trans ?_
        exact (A.restr_heq_of_eq (cubeLift_wk f) (CubeCat.face0 J ≫ g) a₀).trans
          (heq_of_eq (A.restr_comp (CubeCat.wk K) f (CubeCat.face0 J ≫ g) a₀))
      exact h2 _ (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc])
    exact h1 _ (by rw [← Category.assoc, ← face0_connMeet, Category.assoc])

/-- Reverse the interval coordinate `(γ, i) ↦ (γ, 1 - i)` on `J × 1`. -/
def cubeRev (J : CubeCat) : CubeCat.prod J CubeCat.one ⟶ CubeCat.prod J CubeCat.one :=
  CubeCat.pair (CubeCat.wk J) (CubeCat.snd J CubeCat.one ≫ CubeCat.rev)

theorem cubeRev_invol (J : CubeCat) : cubeRev J ≫ cubeRev J = 𝟙 (CubeCat.prod J CubeCat.one) := by
  apply CubeCat.prod_hom_ext
  · dsimp only [cubeRev, CubeCat.wk]; rw [Category.assoc, CubeCat.pair_fst, CubeCat.pair_fst, Category.id_comp]
  · dsimp only [cubeRev, CubeCat.wk]
    rw [Category.assoc, CubeCat.pair_snd, ← Category.assoc, CubeCat.pair_snd, Category.assoc,
      CubeCat.rev_rev, Category.comp_id, Category.id_comp]

theorem face0_cubeRev (J : CubeCat) : CubeCat.face0 J ≫ cubeRev J = CubeCat.face1 J := by
  apply CubeCat.prod_hom_ext
  · dsimp only [cubeRev, CubeCat.face0, CubeCat.face1, CubeCat.wk]
    rw [Category.assoc, CubeCat.pair_fst, CubeCat.pair_fst, CubeCat.pair_fst]
  · dsimp only [cubeRev, CubeCat.face0, CubeCat.face1, CubeCat.wk]
    rw [Category.assoc, CubeCat.pair_snd, ← Category.assoc, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd]
    funext k; rcases k with ⟨k, hk⟩; match k, hk with | 0, _ => rfl

theorem face1_cubeRev (J : CubeCat) : CubeCat.face1 J ≫ cubeRev J = CubeCat.face0 J := by
  apply CubeCat.prod_hom_ext
  · dsimp only [cubeRev, CubeCat.face0, CubeCat.face1, CubeCat.wk]
    rw [Category.assoc, CubeCat.pair_fst, CubeCat.pair_fst, CubeCat.pair_fst]
  · dsimp only [cubeRev, CubeCat.face0, CubeCat.face1, CubeCat.wk]
    rw [Category.assoc, CubeCat.pair_snd, ← Category.assoc, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd]
    funext k; rcases k with ⟨k, hk⟩; match k, hk with | 0, _ => rfl

theorem cubeRev_natural {K J : CubeCat} (f : K ⟶ J) :
    cubeLift f ≫ cubeRev J = cubeRev K ≫ cubeLift f := by
  apply CubeCat.prod_hom_ext
  · dsimp only [cubeRev, cubeLift, CubeCat.wk]
    rw [Category.assoc, CubeCat.pair_fst, CubeCat.pair_fst, Category.assoc, CubeCat.pair_fst,
      ← Category.assoc, CubeCat.pair_fst]
  · dsimp only [cubeRev, cubeLift, CubeCat.wk]
    rw [Category.assoc, CubeCat.pair_snd, ← Category.assoc, CubeCat.pair_snd, Category.assoc,
      CubeCat.pair_snd, CubeCat.pair_snd]

/-- Reverse filling (with empty tube `φ = ⊥`): given `a₁` at `i = 1`, produces a full line
    `revFill g a₁ : A.fiber g` over `J × 1` whose restriction at `i = 1` is `a₁`! -/
def revFill {I J : CubeCat} {A : HSFam.{u} I} (c : CompStruct A)
    (g : CubeCat.prod J CubeCat.one ⟶ I) (a₁ : A.fiber (CubeCat.face1 J ≫ g)) :
    A.fiber g :=
  let a₀' : A.fiber (CubeCat.face0 J ≫ cubeRev J ≫ g) :=
    cast (congrArg A.fiber (by rw [← Category.assoc, face0_cubeRev])) a₁
  cast (congrArg A.fiber (by rw [← Category.assoc, cubeRev_invol, Category.id_comp]))
    (A.restr (cubeRev J) (cubeRev J ≫ g)
      (c.fill (cubeRev J ≫ g) Face.bot (PartialElem.bot A (cubeRev J ≫ g)) a₀'
        (fun _ h => False.elim (Face.not_holds_bot h))))

/-- At `i = 1`, `revFill g a₁` restricts back to `a₁`! -/
theorem revFill_face1 {I J : CubeCat} {A : HSFam.{u} I} (c : CompStruct A)
    (g : CubeCat.prod J CubeCat.one ⟶ I) (a₁ : A.fiber (CubeCat.face1 J ≫ g)) :
    A.restr (CubeCat.face1 J) g (c.revFill g a₁) = a₁ := by
  dsimp only [revFill]
  have hcast : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I) (hg' : cubeRev J ≫ cubeRev J ≫ g = g')
      (x : A.fiber (cubeRev J ≫ cubeRev J ≫ g)),
      HEq (A.restr (CubeCat.face1 J) g' (cast (congrArg A.fiber hg') x))
        (A.restr (CubeCat.face1 J) (cubeRev J ≫ cubeRev J ≫ g) x) := by
    rintro _ rfl _; rfl
  refine eq_of_heq ((hcast g (by rw [← Category.assoc, cubeRev_invol, Category.id_comp]) _).trans ?_)
  refine (heq_of_eq (A.restr_comp (CubeCat.face1 J) (cubeRev J) (cubeRev J ≫ g) _).symm).trans ?_
  refine (A.restr_heq_of_eq (face1_cubeRev J) (cubeRev J ≫ g) _).trans ?_
  exact (heq_of_eq (c.fill_face0 (cubeRev J ≫ g) Face.bot (PartialElem.bot A (cubeRev J ≫ g))
    (cast (congrArg A.fiber (by rw [← Category.assoc, face0_cubeRev])) a₁)
    (fun _ h => False.elim (Face.not_holds_bot h)))).trans (cast_heq _ _)

/-- Naturality of `revFill` under `f : K ⟶ J`. -/
theorem revFill_natural {I K J : CubeCat} {A : HSFam.{u} I} (c : CompStruct A)
    (f : K ⟶ J) (g : CubeCat.prod J CubeCat.one ⟶ I) (a₁ : A.fiber (CubeCat.face1 J ≫ g)) :
    A.restr (cubeLift f) g (c.revFill g a₁) =
      c.revFill (cubeLift f ≫ g)
        (cast (congrArg A.fiber (by rw [← Category.assoc, ← face1_cubeLift, Category.assoc]))
          (A.restr f (CubeCat.face1 J ≫ g) a₁)) := by
  dsimp only [revFill]
  have hcast : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I) (hg' : cubeRev J ≫ cubeRev J ≫ g = g')
      (x : A.fiber (cubeRev J ≫ cubeRev J ≫ g)),
      HEq (A.restr (cubeLift f) g' (cast (congrArg A.fiber hg') x))
        (A.restr (cubeLift f) (cubeRev J ≫ cubeRev J ≫ g) x) := by
    rintro _ rfl _; rfl
  refine eq_of_heq ((hcast g (by rw [← Category.assoc, cubeRev_invol, Category.id_comp]) _).trans ?_)
  refine (?_ : HEq _ _).trans (cast_heq _ _).symm
  refine (heq_of_eq (A.restr_comp (cubeLift f) (cubeRev J) (cubeRev J ≫ g) _).symm).trans ?_
  refine (A.restr_heq_of_eq (cubeRev_natural f) (cubeRev J ≫ g) _).trans ?_
  refine (heq_of_eq (A.restr_comp (cubeRev K) (cubeLift f) (cubeRev J ≫ g) _)).trans ?_
  rw [c.fill_natural f (cubeRev J ≫ g) Face.bot (PartialElem.bot A (cubeRev J ≫ g))
    (cast (congrArg A.fiber (by rw [← Category.assoc, face0_cubeRev])) a₁)
    (fun _ h => False.elim (Face.not_holds_bot h))]
  have hfill_cong : ∀ (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ I) (hg : g₁ = g₂)
      (φ₁ φ₂ : Face K.dim) (hφ : φ₁ = φ₂)
      (u₁ : Tube A g₁ φ₁) (u₂ : Tube A g₂ φ₂) (hu : HEq u₁ u₂)
      (b₁ : A.fiber (CubeCat.face0 K ≫ g₁)) (b₂ : A.fiber (CubeCat.face0 K ≫ g₂)) (hb : HEq b₁ b₂)
      h₁ h₂, HEq (A.restr (cubeRev K) g₁ (c.fill g₁ φ₁ u₁ b₁ h₁))
        (A.restr (cubeRev K) g₂ (c.fill g₂ φ₂ u₂ b₂ h₂)) := by
    rintro _ _ rfl _ _ rfl _ _ hu _ _ hb _ _
    cases eq_of_heq hu; cases eq_of_heq hb; rfl
  have hg_eq : cubeLift f ≫ cubeRev J ≫ g = cubeRev K ≫ cubeLift f ≫ g := by
    rw [← Category.assoc, cubeRev_natural f, Category.assoc]
  have hφ_bot : Face.subst f Face.bot = Face.bot := by ext ρ; rfl
  refine hfill_cong _ _ hg_eq _ _ hφ_bot _ _ ?_ _ _ ?_ _ _
  · have htube : ∀ (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ I) (hg : g₁ = g₂)
        (φ₁ φ₂ : Face K.dim) (hφ : φ₁ = φ₂) (t₁ : Tube A g₁ φ₁) (t₂ : Tube A g₂ φ₂),
        (∀ {L} (σ : L ⟶ CubeCat.prod K CubeCat.one)
          (h₁ : (Face.subst (CubeCat.wk K) φ₁).holds σ) (h₂ : (Face.subst (CubeCat.wk K) φ₂).holds σ),
          HEq (t₁.val σ h₁) (t₂.val σ h₂)) → HEq t₁ t₂ := by
      rintro _ _ rfl _ _ rfl t₁ t₂ hv
      exact heq_of_eq (PartialElem.ext fun σ hσ => eq_of_heq (hv σ hσ hσ))
    exact htube _ _ hg_eq _ _ hφ_bot _ _ fun _ h₁ h₂ =>
      False.elim (Face.not_holds_bot ((Face.holds_subst_iff ..).mp h₂))
  · refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    refine (?_ : HEq _ _).trans (cast_heq _ _).symm
    have h1 : ∀ (g' : J ⟶ I) (hg' : CubeCat.face1 J ≫ g = g'),
        HEq (A.restr f g' (cast (congrArg A.fiber hg') a₁))
          (A.restr f (CubeCat.face1 J ≫ g) a₁) := by rintro _ rfl; rfl
    exact h1 _ (by rw [← Category.assoc, face0_cubeRev])

end CompStruct

/-! ## 2. Dependent Hofmann–Streicher & Kan Fibrant Families -/

/-- A dependent Hofmann–Streicher family `B` over `A : HSFam.{u} I`. -/
structure DepHSFam {I : CubeCat} (A : HSFam.{u} I) : Type (u + 1) where
  fiber : ∀ {J : CubeCat} (g : J ⟶ I), A.fiber g → Type u
  restr : ∀ {K J : CubeCat} (f : K ⟶ J) (g : J ⟶ I) {a : A.fiber g},
    fiber g a → fiber (f ≫ g) (A.restr f g a)
  restr_id : ∀ {J : CubeCat} (g : J ⟶ I) (a : A.fiber g) (b : fiber g a),
    HEq (restr (𝟙 J) g b) b
  restr_comp : ∀ {L K J : CubeCat} (h : L ⟶ K) (f : K ⟶ J) (g : J ⟶ I)
    (a : A.fiber g) (b : fiber g a),
    HEq (restr (h ≫ f) g b) (restr h (f ≫ g) (restr f g b))

namespace DepHSFam

/-- Pulling a dependent family back along `σ : K ⟶ I` (strictly functorial by `rfl`!). -/
def pull {K I : CubeCat} (σ : K ⟶ I) {A : HSFam.{u} I} (B : DepHSFam.{u} A) :
    DepHSFam.{u} (A.pull σ) where
  fiber g a := B.fiber (g ≫ σ) a
  restr := fun {_ _} f g {_} b => B.restr f (g ≫ σ) b
  restr_id g a b := B.restr_id (g ≫ σ) a b
  restr_comp h f g a b := B.restr_comp h f (g ≫ σ) a b

/-- A constant (non-dependent) family `B : HSFam I` viewed as a `DepHSFam A`. -/
def const {I : CubeCat} (A : HSFam.{u} I) (B : HSFam.{u} I) : DepHSFam.{u} A where
  fiber g _ := B.fiber g
  restr := fun {_ _} f g {_} b => B.restr f g b
  restr_id g _ b := heq_of_eq (B.restr_id g b)
  restr_comp h f g _ b := heq_of_eq (B.restr_comp h f g b)

theorem restr_heq_of_eq {I K J : CubeCat} {A : HSFam.{u} I} (B : DepHSFam.{u} A)
    {f₁ f₂ : K ⟶ J} (hf : f₁ = f₂) (g : J ⟶ I) {a : A.fiber g} (b : B.fiber g a) :
    HEq (B.restr f₁ g b) (B.restr f₂ g b) := by
  subst hf; rfl

theorem restr_heq_of_heq {I K J : CubeCat} {A : HSFam.{u} I} (B : DepHSFam.{u} A)
    (f : K ⟶ J) {g₁ g₂ : J ⟶ I} (hg : g₁ = g₂)
    {a₁ : A.fiber g₁} {a₂ : A.fiber g₂} (ha : HEq a₁ a₂)
    {b₁ : B.fiber g₁ a₁} {b₂ : B.fiber g₂ a₂} (hb : HEq b₁ b₂) :
    HEq (B.restr f g₁ b₁) (B.restr f g₂ b₂) := by
  subst hg; cases eq_of_heq ha; cases eq_of_heq hb; rfl

end DepHSFam

/-- A partial element in a dependent family `B : DepHSFam A` over `(g, a)` defined on `φ`. -/
structure DepPartialElem {I J : CubeCat} {A : HSFam.{u} I} (B : DepHSFam.{u} A)
    (g : J ⟶ I) (a : A.fiber g) (φ : Face J.dim) : Type u where
  val : ∀ {K : CubeCat} (σ : K ⟶ J), φ.holds σ → B.fiber (σ ≫ g) (A.restr σ g a)
  nat : ∀ {L K : CubeCat} (h : L ⟶ K) (σ : K ⟶ J) (hσ : φ.holds σ),
    HEq (B.restr h (σ ≫ g) (val σ hσ)) (val (h ≫ σ) (Face.holds_comp h hσ))

theorem DepPartialElem.ext {I J : CubeCat} {A : HSFam.{u} I} {B : DepHSFam.{u} A}
    {g : J ⟶ I} {a : A.fiber g} {φ : Face J.dim}
    {u v : DepPartialElem B g a φ}
    (h : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ), u.val σ hσ = v.val σ hσ) : u = v := by
  cases u; cases v; congr; funext K σ hσ; exact h σ hσ

/-- A dependent tube over a line `(g : J × 1 ⟶ I, a : A.fiber g)` and face `φ : Face J.dim`. -/
abbrev DepTube {I J : CubeCat} {A : HSFam.{u} I} (B : DepHSFam.{u} A)
    (g : CubeCat.prod J CubeCat.one ⟶ I) (a : A.fiber g) (φ : Face J.dim) :=
  DepPartialElem B g a (Face.subst (CubeCat.wk J) φ)

namespace DepTube

def at0 {I J : CubeCat} {A : HSFam.{u} I} {B : DepHSFam.{u} A}
    {g : CubeCat.prod J CubeCat.one ⟶ I} {a : A.fiber g} {φ : Face J.dim}
    (u : DepTube B g a φ) {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ) :
    B.fiber ((σ ≫ CubeCat.face0 J) ≫ g) (A.restr (σ ≫ CubeCat.face0 J) g a) :=
  u.val (σ ≫ CubeCat.face0 J) (by rw [Face.holds_subst_iff, Category.assoc, CubeCat.face0_wk, Category.comp_id]; exact hσ)

def at1 {I J : CubeCat} {A : HSFam.{u} I} {B : DepHSFam.{u} A}
    {g : CubeCat.prod J CubeCat.one ⟶ I} {a : A.fiber g} {φ : Face J.dim}
    (u : DepTube B g a φ) {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ) :
    B.fiber ((σ ≫ CubeCat.face1 J) ≫ g) (A.restr (σ ≫ CubeCat.face1 J) g a) :=
  u.val (σ ≫ CubeCat.face1 J) (by rw [Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id]; exact hσ)

def pull {I K J : CubeCat} {A : HSFam.{u} I} {B : DepHSFam.{u} A}
    {g : CubeCat.prod J CubeCat.one ⟶ I} {a : A.fiber g} {φ : Face J.dim}
    (f : K ⟶ J) (u : DepTube B g a φ) :
    DepTube B (cubeLift f ≫ g) (A.restr (cubeLift f) g a) (Face.subst f φ) where
  val {L} σ hσ :=
    cast (by
      have hg : (σ ≫ cubeLift f) ≫ g = σ ≫ cubeLift f ≫ g := Category.assoc ..
      have ha : HEq (A.restr (σ ≫ cubeLift f) g a) (A.restr σ (cubeLift f ≫ g) (A.restr (cubeLift f) g a)) :=
        heq_of_eq (A.restr_comp σ (cubeLift f) g a)
      have hfib : ∀ (g₁ g₂ : L ⟶ I) (hg' : g₁ = g₂) (a₁ : A.fiber g₁) (a₂ : A.fiber g₂),
          HEq a₁ a₂ → B.fiber g₁ a₁ = B.fiber g₂ a₂ := by
        rintro _ _ rfl _ _ ha'; cases eq_of_heq ha'; rfl
      exact hfib _ _ hg _ _ ha)
      (u.val (σ ≫ cubeLift f) (by
        rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc]
        rw [Face.holds_subst_iff, Face.holds_subst_iff] at hσ; exact hσ))
  nat {M L} h σ hσ := by
    refine (?_ : HEq _ _).trans (cast_heq _ _).symm
    have h1 : ∀ (g₁ g₂ : L ⟶ I) (hg : g₁ = g₂) (a₁ : A.fiber g₁) (a₂ : A.fiber g₂)
        (ha : HEq a₁ a₂) (x : B.fiber g₁ a₁),
        HEq (B.restr h g₂ (cast (by subst hg; cases eq_of_heq ha; rfl : B.fiber g₁ a₁ = B.fiber g₂ a₂) x))
          (B.restr h g₁ x) := by
      rintro _ _ rfl _ _ ha _; cases eq_of_heq ha; rfl
    refine (h1 _ _ (Category.assoc ..) _ _ (heq_of_eq (A.restr_comp σ (cubeLift f) g a)) _).trans ?_
    refine (u.nat h (σ ≫ cubeLift f) _).trans ?_
    have h2 : ∀ (τ₁ τ₂ : M ⟶ CubeCat.prod J CubeCat.one) (hτ : τ₁ = τ₂)
        (h₁ : (Face.subst (CubeCat.wk J) φ).holds τ₁) (h₂ : (Face.subst (CubeCat.wk J) φ).holds τ₂),
        HEq (u.val τ₁ h₁) (u.val τ₂ h₂) := by rintro _ _ rfl _ _; rfl
    exact h2 (h ≫ σ ≫ cubeLift f) ((h ≫ σ) ≫ cubeLift f) (Category.assoc ..).symm _ _

end DepTube

/-- A Kan composition structure on a dependent family `B : DepHSFam A`. -/
structure DepCompStruct {I : CubeCat} {A : HSFam.{u} I} (B : DepHSFam.{u} A) : Type (u + 1) where
  comp : ∀ {J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (a : A.fiber g) (φ : Face J.dim)
    (u : DepTube B g a φ)
    (b₀ : B.fiber (CubeCat.face0 J ≫ g) (A.restr (CubeCat.face0 J) g a)),
    (∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
      HEq (B.restr σ (CubeCat.face0 J ≫ g) b₀) (u.at0 σ hσ)) →
    B.fiber (CubeCat.face1 J ≫ g) (A.restr (CubeCat.face1 J) g a)
  comp_face : ∀ {J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (a : A.fiber g) (φ : Face J.dim)
    (u : DepTube B g a φ)
    (b₀ : B.fiber (CubeCat.face0 J ≫ g) (A.restr (CubeCat.face0 J) g a))
    (hagree : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
      HEq (B.restr σ (CubeCat.face0 J ≫ g) b₀) (u.at0 σ hσ))
    {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
    HEq (B.restr σ (CubeCat.face1 J ≫ g) (comp g a φ u b₀ hagree)) (u.at1 σ hσ)
  comp_natural : ∀ {K J : CubeCat} (f : K ⟶ J) (g : CubeCat.prod J CubeCat.one ⟶ I)
    (a : A.fiber g) (φ : Face J.dim) (u : DepTube B g a φ)
    (b₀ : B.fiber (CubeCat.face0 J ≫ g) (A.restr (CubeCat.face0 J) g a))
    (hagree : ∀ {L : CubeCat} (σ : L ⟶ J) (hσ : φ.holds σ),
      HEq (B.restr σ (CubeCat.face0 J ≫ g) b₀) (u.at0 σ hσ))
    (b₀' : B.fiber (CubeCat.face0 K ≫ cubeLift f ≫ g) (A.restr (CubeCat.face0 K) (cubeLift f ≫ g) (A.restr (cubeLift f) g a)))
    (_hb₀' : HEq b₀' (B.restr f (CubeCat.face0 J ≫ g) b₀))
    (hagree' : ∀ {L : CubeCat} (σ : L ⟶ K) (hσ : (Face.subst f φ).holds σ),
      HEq (B.restr σ (CubeCat.face0 K ≫ cubeLift f ≫ g) b₀') ((u.pull f).at0 σ hσ)),
    HEq (B.restr f (CubeCat.face1 J ≫ g) (comp g a φ u b₀ hagree))
      (comp (cubeLift f ≫ g) (A.restr (cubeLift f) g a) (Face.subst f φ) (u.pull f) b₀' hagree')

namespace DepCompStruct

/-- A constant fibrant family `B` gives a `DepCompStruct (DepHSFam.const A B)`. -/
def const {I : CubeCat} (A : HSFam.{u} I) {B : HSFam.{u} I} (cB : CompStruct B) :
    DepCompStruct (DepHSFam.const A B) where
  comp g _ φ u b₀ hagree :=
    cB.comp g φ
      { val := fun σ hσ => u.val σ hσ
        nat := fun h σ hσ => eq_of_heq (u.nat h σ hσ) }
      b₀ (fun σ hσ => eq_of_heq (hagree σ hσ))
  comp_face {J} g _ φ u b₀ hagree {K} σ hσ :=
    heq_of_eq (cB.comp_face g φ
      { val := fun τ hτ => u.val τ hτ
        nat := fun h τ hτ => eq_of_heq (u.nat h τ hτ) }
      b₀ (fun τ hτ => eq_of_heq (hagree τ hτ)) σ hσ)
  comp_natural {K J} f g _ φ u b₀ hagree b₀' hb₀' hagree' := by
    refine (cB.comp_natural f g φ
      { val := fun τ hτ => u.val τ hτ
        nat := fun h τ hτ => eq_of_heq (u.nat h τ hτ) }
      b₀ (fun τ hτ => eq_of_heq (hagree τ hτ))).trans ?_
    have hcomp_cong : ∀ (t₁ t₂ : Tube B (cubeLift f ≫ g) (Face.subst f φ)) (ht : t₁ = t₂)
        (x₁ x₂ : B.fiber (CubeCat.face0 K ≫ cubeLift f ≫ g)) (hx : x₁ = x₂) h₁ h₂,
        HEq (cB.comp (cubeLift f ≫ g) (Face.subst f φ) t₁ x₁ h₁)
          (cB.comp (cubeLift f ≫ g) (Face.subst f φ) t₂ x₂ h₂) := by
      rintro _ _ rfl _ _ rfl _ _; rfl
    refine hcomp_cong _ _ (PartialElem.ext fun σ hσ => ?_) _ _ ?_ _ _
    · dsimp only [Tube.pull, DepTube.pull]
      exact eq_of_heq (cast_heq _ _).symm
    · exact eq_of_heq ((cast_heq _ _).trans hb₀'.symm)

end DepCompStruct

/-- A dependent fibrant family `B` over a fibrant base `A : FibFam.{u} I`. -/
structure DepFibFam {I : CubeCat} (A : FibFam.{u} I) : Type (u + 1) where
  fam : DepHSFam.{u} A.fam
  comp : DepCompStruct fam

/-! ## 3. Closure of `FibFam` Under Dependent Sums (`Σ`) -/

/-- The presheaf `Σ`-type `pshSigmaFam A B : HSFam I`. -/
def pshSigmaFam {I : CubeCat} (A : HSFam.{u} I) (B : DepHSFam.{u} A) : HSFam.{u} I where
  fiber g := Σ (a : A.fiber g), B.fiber g a
  restr f g p := ⟨A.restr f g p.1, B.restr f g p.2⟩
  restr_id g p := by
    cases p with
    | mk a b =>
      refine Sigma.ext (A.restr_id g a) ?_
      exact B.restr_id g a b
  restr_comp h f g p := by
    cases p with
    | mk a b =>
      refine Sigma.ext (A.restr_comp h f g a) ?_
      exact B.restr_comp h f g a b

/-- Kan composition structure on `pshSigmaFam A B` from `cA : CompStruct A` and
    `cB : DepCompStruct B`! -/
def pshSigmaFam_comp {I : CubeCat} {A : HSFam.{u} I} {B : DepHSFam.{u} A}
    (cA : CompStruct A) (cB : DepCompStruct B) : CompStruct (pshSigmaFam A B) where
  comp {J} g φ u p₀ hagree :=
    let u₁ : Tube A g φ :=
      { val := fun σ hσ => (u.val σ hσ).1
        nat := fun h σ hσ => congrArg Sigma.fst (u.nat h σ hσ) }
    have hagree₁ : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
        A.restr σ (CubeCat.face0 J ≫ g) p₀.1 = u₁.at0.val σ hσ :=
      fun σ hσ => congrArg Sigma.fst (hagree σ hσ)
    let a_line : A.fiber g := cA.fill g φ u₁ p₀.1 hagree₁
    have hline_tube : ∀ {K : CubeCat} (σ : K ⟶ CubeCat.prod J CubeCat.one)
        (hσ : (Face.subst (CubeCat.wk J) φ).holds σ),
        A.restr σ g a_line = (u.val σ hσ).1 :=
      fun σ hσ => cA.fill_tube g φ u₁ p₀.1 hagree₁ σ hσ
    let u₂ : DepTube B g a_line φ :=
      { val := fun σ hσ => cast (congrArg (B.fiber (σ ≫ g)) (hline_tube σ hσ).symm) (u.val σ hσ).2
        nat := fun {L K} h σ hσ => by
          refine (?_ : HEq _ _).trans (cast_heq _ _).symm
          have h1 : HEq (B.restr h (σ ≫ g) (cast (congrArg (B.fiber (σ ≫ g)) (hline_tube σ hσ).symm) (u.val σ hσ).2))
              (B.restr h (σ ≫ g) (u.val σ hσ).2) :=
            B.restr_heq_of_heq h rfl (heq_of_eq (hline_tube σ hσ)) (cast_heq _ _)
          refine h1.trans ?_
          have hun := u.nat h σ hσ
          have h2 : ∀ {α : Type u} {P : α → Type u} {x y : Sigma P}, x = y → HEq x.2 y.2 := by
            rintro _ _ _ _ rfl; rfl
          exact h2 hun }
    let b₀' : B.fiber (CubeCat.face0 J ≫ g) (A.restr (CubeCat.face0 J) g a_line) :=
      cast (congrArg (B.fiber (CubeCat.face0 J ≫ g)) (cA.fill_face0 g φ u₁ p₀.1 hagree₁).symm) p₀.2
    have hagree₂ : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
        HEq (B.restr σ (CubeCat.face0 J ≫ g) b₀') (u₂.at0 σ hσ) := fun {K} σ hσ => by
      dsimp only [DepTube.at0, u₂, b₀']
      refine (B.restr_heq_of_heq σ rfl (heq_of_eq (cA.fill_face0 g φ u₁ p₀.1 hagree₁)) (cast_heq _ _)).trans ?_
      refine (?_ : HEq _ _).trans (cast_heq _ _).symm
      have h2 : ∀ {α : Type u} {P : α → Type u} {x y : Sigma P}, x = y → HEq x.2 y.2 := by
        rintro _ _ _ _ rfl; rfl
      exact h2 (hagree σ hσ)
    let b₁ := cB.comp g a_line φ u₂ b₀' hagree₂
    ⟨cA.comp g φ u₁ p₀.1 hagree₁,
      cast (congrArg (B.fiber (CubeCat.face1 J ≫ g)) (cA.fill_face1 g φ u₁ p₀.1 hagree₁)) b₁⟩
  comp_face {J} g φ u p₀ hagree {K} σ hσ := by
    let u₁ : Tube A g φ :=
      { val := fun τ hτ => (u.val τ hτ).1
        nat := fun h τ hτ => congrArg Sigma.fst (u.nat h τ hτ) }
    have hagree₁ : ∀ {L : CubeCat} (τ : L ⟶ J) (hτ : φ.holds τ),
        A.restr τ (CubeCat.face0 J ≫ g) p₀.1 = u₁.at0.val τ hτ :=
      fun τ hτ => congrArg Sigma.fst (hagree τ hτ)
    refine Sigma.ext (cA.comp_face g φ u₁ p₀.1 hagree₁ σ hσ) ?_
    dsimp only [pshSigmaFam]
    refine (B.restr_heq_of_heq σ rfl (heq_of_eq (cA.fill_face1 g φ u₁ p₀.1 hagree₁).symm) (cast_heq _ _)).trans ?_
    refine (cB.comp_face g (cA.fill g φ u₁ p₀.1 hagree₁) φ _ _ _ σ hσ).trans ?_
    exact cast_heq _ _
  comp_natural {K J} f g φ u p₀ hagree := by
    have hsig : ∀ {α₁ α₂ : Type u} {P₁ : α₁ → Type u} {P₂ : α₂ → Type u}
        (hα : α₁ = α₂) (hP : HEq P₁ P₂) (x₁ : Sigma P₁) (x₂ : Sigma P₂),
        HEq x₁.1 x₂.1 → HEq x₁.2 x₂.2 → HEq x₁ x₂ := by
      rintro _ _ _ _ rfl hP ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ha hb
      cases eq_of_heq hP; cases eq_of_heq ha; cases eq_of_heq hb; rfl
    have hg_eq : f ≫ CubeCat.face1 J ≫ g = CubeCat.face1 K ≫ cubeLift f ≫ g := by
      rw [← Category.assoc, ← face1_cubeLift, Category.assoc]
    have hP_eq : HEq (B.fiber (f ≫ CubeCat.face1 J ≫ g)) (B.fiber (CubeCat.face1 K ≫ cubeLift f ≫ g)) := by
      have h2 : ∀ (g₁ g₂ : K ⟶ I), g₁ = g₂ → HEq (B.fiber g₁) (B.fiber g₂) := by rintro _ _ rfl; rfl
      exact h2 _ _ hg_eq
    refine hsig (congrArg A.fiber hg_eq) hP_eq _ _ ?_ ?_
    · -- First component: `cA.comp_natural`
      dsimp only [pshSigmaFam]
      let u₁ : Tube A g φ :=
        { val := fun σ hσ => (u.val σ hσ).1
          nat := fun h σ hσ => congrArg Sigma.fst (u.nat h σ hσ) }
      have hagree₁ : ∀ {L : CubeCat} (σ : L ⟶ J) (hσ : φ.holds σ),
          A.restr σ (CubeCat.face0 J ≫ g) p₀.1 = u₁.at0.val σ hσ :=
        fun σ hσ => congrArg Sigma.fst (hagree σ hσ)
      refine (cA.comp_natural f g φ u₁ p₀.1 hagree₁).trans ?_
      have hcomp_cong : ∀ (x₁ x₂ : A.fiber (CubeCat.face0 K ≫ cubeLift f ≫ g)) (hx : x₁ = x₂)
          (h₁ : ∀ {L : CubeCat} (σ : L ⟶ K) (hσ : (Face.subst f φ).holds σ),
            A.restr σ (CubeCat.face0 K ≫ cubeLift f ≫ g) x₁ = (u₁.pull f).at0.val σ hσ)
          (h₂ : ∀ {L : CubeCat} (σ : L ⟶ K) (hσ : (Face.subst f φ).holds σ),
            A.restr σ (CubeCat.face0 K ≫ cubeLift f ≫ g) x₂ = (u₁.pull f).at0.val σ hσ),
          HEq (cA.comp (cubeLift f ≫ g) (Face.subst f φ) (u₁.pull f) x₁ h₁)
            (cA.comp (cubeLift f ≫ g) (Face.subst f φ) (u₁.pull f) x₂ h₂) := by
        rintro _ _ rfl _ _; rfl
      refine hcomp_cong _ _ ?_ _ _
      exact eq_of_heq ((cast_heq _ _).trans (by
        have h1 : ∀ (g₁ g₂ : K ⟶ I) (hg : g₁ = g₂) (x : (pshSigmaFam A B).fiber g₁),
            HEq x.1 (cast (congrArg (pshSigmaFam A B).fiber hg) x).1 := by rintro _ _ rfl _; rfl
        exact h1 (f ≫ CubeCat.face0 J ≫ g) (CubeCat.face0 K ≫ cubeLift f ≫ g)
          (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc])
          ((pshSigmaFam A B).restr f (CubeCat.face0 J ≫ g) p₀)))
    · -- Second component: `cB.comp_natural` + `cA.fill_natural`
      dsimp only [pshSigmaFam]
      let u₁ : Tube A g φ :=
        { val := fun σ hσ => (u.val σ hσ).1
          nat := fun h σ hσ => congrArg Sigma.fst (u.nat h σ hσ) }
      have hagree₁ : ∀ {L : CubeCat} (σ : L ⟶ J) (hσ : φ.holds σ),
          A.restr σ (CubeCat.face0 J ≫ g) p₀.1 = u₁.at0.val σ hσ :=
        fun σ hσ => congrArg Sigma.fst (hagree σ hσ)
      let p₀' := cast (congrArg (pshSigmaFam A B).fiber (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc]))
        ((pshSigmaFam A B).restr f (CubeCat.face0 J ≫ g) p₀)
      have hagree₁' : ∀ {L : CubeCat} (σ : L ⟶ K) (hσ : (Face.subst f φ).holds σ),
          A.restr σ (CubeCat.face0 K ≫ cubeLift f ≫ g) p₀'.1 = (u₁.pull f).at0.val σ hσ := by
        intro L σ hσ
        have h0 : φ.holds (σ ≫ f) := (Face.holds_subst_iff φ f σ).mp hσ
        have h1 : HEq (A.restr σ (CubeCat.face0 K ≫ cubeLift f ≫ g) p₀'.1)
            (A.restr σ (f ≫ CubeCat.face0 J ≫ g) (A.restr f (CubeCat.face0 J ≫ g) p₀.1)) := by
          have haux : ∀ (g₁ g₂ : K ⟶ I) (hg : g₁ = g₂) (x : (pshSigmaFam A B).fiber g₁),
              HEq (A.restr σ g₂ (cast (congrArg (pshSigmaFam A B).fiber hg) x).1)
                (A.restr σ g₁ x.1) := by rintro _ _ rfl _; rfl
          exact haux (f ≫ CubeCat.face0 J ≫ g) (CubeCat.face0 K ≫ cubeLift f ≫ g)
            (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc])
            ((pshSigmaFam A B).restr f (CubeCat.face0 J ≫ g) p₀)
        refine eq_of_heq (h1.trans ((heq_of_eq (A.restr_comp σ f (CubeCat.face0 J ≫ g) p₀.1).symm).trans ?_))
        rw [hagree₁ (σ ≫ f) h0]
        dsimp only [Tube.at0, Tube.pull]
        have h2 : ∀ (τ₁ τ₂ : L ⟶ CubeCat.prod J CubeCat.one) (hτ : τ₁ = τ₂)
            (h₁ : (Face.subst (CubeCat.wk J) φ).holds τ₁) (h₂ : (Face.subst (CubeCat.wk J) φ).holds τ₂),
            HEq (u₁.val τ₁ h₁) (u₁.val τ₂ h₂) := by rintro _ _ rfl _ _; rfl
        exact h2 ((σ ≫ f) ≫ CubeCat.face0 J) ((σ ≫ CubeCat.face0 K) ≫ cubeLift f)
          (by rw [Category.assoc, ← face0_cubeLift, ← Category.assoc]) _ _
      refine (B.restr_heq_of_heq f rfl (heq_of_eq (cA.fill_face1 g φ u₁ p₀.1 hagree₁).symm) (cast_heq _ _)).trans ?_
      refine (?_ : HEq _ _).trans (cast_heq _ _).symm
      have hfill_nat := cA.fill_natural f g φ u₁ p₀.1 hagree₁
      have hb₀_eq : HEq
          (cast (congrArg (B.fiber (CubeCat.face0 K ≫ cubeLift f ≫ g))
            (cA.fill_face0 (cubeLift f ≫ g) (Face.subst f φ) (u₁.pull f) p₀'.1 hagree₁').symm) p₀'.2)
          (B.restr f (CubeCat.face0 J ≫ g)
            (cast (congrArg (B.fiber (CubeCat.face0 J ≫ g)) (cA.fill_face0 g φ u₁ p₀.1 hagree₁).symm) p₀.2)) := by
        refine (cast_heq _ _).trans ?_
        have h1 : ∀ (g₁ g₂ : K ⟶ I) (hg : g₁ = g₂) (x : (pshSigmaFam A B).fiber g₁),
            HEq (cast (congrArg (pshSigmaFam A B).fiber hg) x).2 x.2 := by rintro _ _ rfl _; rfl
        refine (h1 (f ≫ CubeCat.face0 J ≫ g) (CubeCat.face0 K ≫ cubeLift f ≫ g)
          (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc])
          ((pshSigmaFam A B).restr f (CubeCat.face0 J ≫ g) p₀)).trans ?_
        exact (B.restr_heq_of_heq f rfl (heq_of_eq (cA.fill_face0 g φ u₁ p₀.1 hagree₁)) (cast_heq _ _)).symm
      have ha_eq : A.restr (cubeLift f) g (cA.fill g φ u₁ p₀.1 hagree₁) =
          cA.fill (cubeLift f ≫ g) (Face.subst f φ) (u₁.pull f) p₀'.1 hagree₁' := by
        rw [hfill_nat]
        have hfill_cong : ∀ (x₁ x₂ : A.fiber (CubeCat.face0 K ≫ cubeLift f ≫ g)) (hx : x₁ = x₂)
            (h₁ : ∀ {L : CubeCat} (σ : L ⟶ K) (hσ : (Face.subst f φ).holds σ),
              A.restr σ (CubeCat.face0 K ≫ cubeLift f ≫ g) x₁ = (u₁.pull f).at0.val σ hσ)
            (h₂ : ∀ {L : CubeCat} (σ : L ⟶ K) (hσ : (Face.subst f φ).holds σ),
              A.restr σ (CubeCat.face0 K ≫ cubeLift f ≫ g) x₂ = (u₁.pull f).at0.val σ hσ),
            cA.fill (cubeLift f ≫ g) (Face.subst f φ) (u₁.pull f) x₁ h₁ =
              cA.fill (cubeLift f ≫ g) (Face.subst f φ) (u₁.pull f) x₂ h₂ := by
          rintro _ _ rfl _ _; rfl
        refine hfill_cong _ _ ?_ _ _
        exact eq_of_heq ((cast_heq _ _).trans (by
          have h1 : ∀ (g₁ g₂ : K ⟶ I) (hg : g₁ = g₂) (x : (pshSigmaFam A B).fiber g₁),
              HEq x.1 (cast (congrArg (pshSigmaFam A B).fiber hg) x).1 := by rintro _ _ rfl _; rfl
          exact h1 (f ≫ CubeCat.face0 J ≫ g) (CubeCat.face0 K ≫ cubeLift f ≫ g)
            (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc])
            ((pshSigmaFam A B).restr f (CubeCat.face0 J ≫ g) p₀)))
      let hb₀_lifted : B.fiber (CubeCat.face0 K ≫ cubeLift f ≫ g)
          (A.restr (CubeCat.face0 K) (cubeLift f ≫ g)
            (A.restr (cubeLift f) g (cA.fill g φ u₁ p₀.1 hagree₁))) :=
        cast (congrArg (fun x => B.fiber (CubeCat.face0 K ≫ cubeLift f ≫ g) (A.restr (CubeCat.face0 K) (cubeLift f ≫ g) x))
          ha_eq.symm)
          (cast (congrArg (B.fiber (CubeCat.face0 K ≫ cubeLift f ≫ g))
            (cA.fill_face0 (cubeLift f ≫ g) (Face.subst f φ) (u₁.pull f) p₀'.1 hagree₁').symm) p₀'.2)
      have hb₀_lifted_heq : HEq hb₀_lifted (B.restr f (CubeCat.face0 J ≫ g)
          (cast (congrArg (B.fiber (CubeCat.face0 J ≫ g)) (cA.fill_face0 g φ u₁ p₀.1 hagree₁).symm) p₀.2)) :=
        (cast_heq _ _).trans hb₀_eq
      refine (cB.comp_natural f g (cA.fill g φ u₁ p₀.1 hagree₁) φ _ _ _ hb₀_lifted hb₀_lifted_heq ?_).trans ?_
      · intro L σ hσ
        refine (B.restr_heq_of_heq σ rfl (by
            have h1 : ∀ (a₁ a₂ : A.fiber (cubeLift f ≫ g)), a₁ = a₂ →
                HEq (A.restr (CubeCat.face0 K) (cubeLift f ≫ g) a₁) (A.restr (CubeCat.face0 K) (cubeLift f ≫ g) a₂) := by
              rintro _ _ rfl; rfl
            exact (h1 _ _ ha_eq).trans (heq_of_eq (cA.fill_face0 (cubeLift f ≫ g) (Face.subst f φ) (u₁.pull f) p₀'.1 hagree₁')))
          ((cast_heq _ _).trans (cast_heq _ _))).trans ?_
        -- Now relate `B.restr σ _ p₀'.2` to `(u₂.pull f).at0 σ hσ` via `hagree (σ ≫ f)`:
        have h1 : ∀ (g₁ g₂ : K ⟶ I) (hg : g₁ = g₂) (x : (pshSigmaFam A B).fiber g₁),
            HEq (B.restr σ g₂ (cast (congrArg (pshSigmaFam A B).fiber hg) x).2)
              (B.restr σ g₁ x.2) := by rintro _ _ rfl _; rfl
        refine (h1 (f ≫ CubeCat.face0 J ≫ g) (CubeCat.face0 K ≫ cubeLift f ≫ g)
          (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc])
          ((pshSigmaFam A B).restr f (CubeCat.face0 J ≫ g) p₀)).trans ?_
        refine (B.restr_comp σ f (CubeCat.face0 J ≫ g) p₀.1 p₀.2).symm.trans ?_
        have ha := hagree (σ ≫ f) ((Face.holds_subst_iff φ f σ).mp hσ)
        have h2 : ∀ {α : Type u} {P : α → Type u} {x y : Sigma P}, x = y → HEq x.2 y.2 := by
          rintro _ _ _ _ rfl; rfl
        refine (h2 ha).trans ?_
        dsimp only [Tube.at0, DepTube.at0, DepTube.pull]
        refine (?_ : HEq _ _).trans (cast_heq _ _).symm
        refine (?_ : HEq _ _).trans (cast_heq _ _).symm
        have h3 : ∀ (τ₁ τ₂ : L ⟶ CubeCat.prod J CubeCat.one) (hτ : τ₁ = τ₂)
            (h₁ : (Face.subst (CubeCat.wk J) φ).holds τ₁) (h₂ : (Face.subst (CubeCat.wk J) φ).holds τ₂),
            HEq (u.val τ₁ h₁).2 (u.val τ₂ h₂).2 := by rintro _ _ rfl _ _; rfl
        exact h3 ((σ ≫ f) ≫ CubeCat.face0 J) ((σ ≫ CubeCat.face0 K) ≫ cubeLift f)
          (by rw [Category.assoc, ← face0_cubeLift, ← Category.assoc]) _ _
      · -- Congruence of `cB.comp` across `ha_eq`
        have hcomp_cong : ∀ (a₁ a₂ : A.fiber (cubeLift f ≫ g)) (ha : a₁ = a₂)
            (t₁ : DepTube B (cubeLift f ≫ g) a₁ (Face.subst f φ))
            (t₂ : DepTube B (cubeLift f ≫ g) a₂ (Face.subst f φ)) (ht : HEq t₁ t₂)
            (b₁ : B.fiber (CubeCat.face0 K ≫ cubeLift f ≫ g) (A.restr (CubeCat.face0 K) (cubeLift f ≫ g) a₁))
            (b₂ : B.fiber (CubeCat.face0 K ≫ cubeLift f ≫ g) (A.restr (CubeCat.face0 K) (cubeLift f ≫ g) a₂))
            (hb : HEq b₁ b₂) h₁ h₂,
            HEq (cB.comp (cubeLift f ≫ g) a₁ (Face.subst f φ) t₁ b₁ h₁)
              (cB.comp (cubeLift f ≫ g) a₂ (Face.subst f φ) t₂ b₂ h₂) := by
          rintro _ _ rfl _ _ ht _ _ hb _ _
          cases eq_of_heq ht; cases eq_of_heq hb; rfl
        refine hcomp_cong _ _ ha_eq _ _ ?_ _ _ (cast_heq _ _) _ _
        have htube : ∀ (a₁ a₂ : A.fiber (cubeLift f ≫ g)) (ha : a₁ = a₂)
            (t₁ : DepTube B (cubeLift f ≫ g) a₁ (Face.subst f φ))
            (t₂ : DepTube B (cubeLift f ≫ g) a₂ (Face.subst f φ)),
            (∀ {L} (σ : L ⟶ CubeCat.prod K CubeCat.one)
              (hσ : (Face.subst (CubeCat.wk K) (Face.subst f φ)).holds σ),
              HEq (t₁.val σ hσ) (t₂.val σ hσ)) → HEq t₁ t₂ := by
          rintro _ _ rfl t₁ t₂ hv
          exact heq_of_eq (DepPartialElem.ext fun σ hσ => eq_of_heq (hv σ hσ))
        exact htube _ _ ha_eq _ _ fun σ hσ =>
          (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)

/-- Fibrant dependent sum family `fibSigmaFam A B : FibFam I`. -/
def fibSigmaFam {I : CubeCat} (A : FibFam.{u} I) (B : DepFibFam.{u} A) : FibFam.{u} I where
  fam := pshSigmaFam A.fam B.fam
  comp := pshSigmaFam_comp A.comp B.comp

/-! ## 4. Closure of `FibFam` Under Dependent Products (`Π`) -/

/-- The presheaf `Π`-type `pshPiFam A B : HSFam I`. -/
def pshPiFam {I : CubeCat} (A : HSFam.{u} I) (B : DepHSFam.{u} A) : HSFam.{u} I where
  fiber {J} g :=
    { fn : ∀ {K : CubeCat} (σ : K ⟶ J) (a : A.fiber (σ ≫ g)), B.fiber (σ ≫ g) a //
      ∀ {L K : CubeCat} (h : L ⟶ K) (σ : K ⟶ J) (a : A.fiber (σ ≫ g)),
        HEq (B.restr h (σ ≫ g) (fn σ a)) (fn (h ≫ σ) (A.restr h (σ ≫ g) a)) }
  restr {K J} f g fn :=
    ⟨fun {L} σ a =>
      cast (by
        have h1 : ∀ (g₁ g₂ : L ⟶ I) (hg : g₁ = g₂) (a₁ : A.fiber g₁) (a₂ : A.fiber g₂),
            HEq a₁ a₂ → B.fiber g₁ a₁ = B.fiber g₂ a₂ := by
          rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
        exact h1 _ _ (Category.assoc σ f g) _ _ (cast_heq _ _))
        (fn.1 (σ ≫ f) (cast (congrArg A.fiber (Category.assoc σ f g).symm) a)),
      fun {M L} h σ a => by
        refine (?_ : HEq _ _).trans (cast_heq _ _).symm
        have hfib_eq : B.fiber ((σ ≫ f) ≫ g) (cast (congrArg A.fiber (Category.assoc σ f g).symm) a) =
            B.fiber (σ ≫ f ≫ g) a := by
          have h1 : ∀ (g₁ g₂ : L ⟶ I) (hg : g₁ = g₂) (a₁ : A.fiber g₁) (a₂ : A.fiber g₂),
              HEq a₁ a₂ → B.fiber g₁ a₁ = B.fiber g₂ a₂ := by
            rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
          exact h1 _ _ (Category.assoc σ f g) _ _ (cast_heq _ _)
        have h1 : HEq (B.restr h (σ ≫ f ≫ g)
            (cast hfib_eq (fn.1 (σ ≫ f) (cast (congrArg A.fiber (Category.assoc σ f g).symm) a))))
            (B.restr h ((σ ≫ f) ≫ g) (fn.1 (σ ≫ f) (cast (congrArg A.fiber (Category.assoc σ f g).symm) a))) :=
          B.restr_heq_of_heq h (Category.assoc σ f g).symm (cast_heq _ _).symm (cast_heq _ _)
        refine h1.trans ((fn.2 h (σ ≫ f) _).trans ?_)
        have h2 : ∀ (τ₁ τ₂ : M ⟶ J) (hτ : τ₁ = τ₂)
            (a₁ : A.fiber (τ₁ ≫ g)) (a₂ : A.fiber (τ₂ ≫ g)),
            HEq a₁ a₂ → HEq (fn.1 τ₁ a₁) (fn.1 τ₂ a₂) := by
          rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
        refine h2 (h ≫ σ ≫ f) ((h ≫ σ) ≫ f) (Category.assoc h σ f).symm _ _ ?_
        refine (?_ : HEq _ _).trans (cast_heq _ _).symm
        have h3 : ∀ (g₁ g₂ : L ⟶ I) (hg : g₁ = g₂) (a₁ : A.fiber g₁),
            HEq (A.restr h g₁ a₁) (A.restr h g₂ (cast (congrArg A.fiber hg) a₁)) := by rintro _ _ rfl _; rfl
        exact (h3 _ _ (Category.assoc σ f g).symm _).symm⟩
  restr_id {J} g fn := by
    apply Subtype.ext; funext K σ a
    dsimp only
    refine eq_of_heq ((cast_heq _ _).trans ?_)
    have h2 : ∀ (τ₁ τ₂ : K ⟶ J) (hτ : τ₁ = τ₂)
        (a₁ : A.fiber (τ₁ ≫ g)) (a₂ : A.fiber (τ₂ ≫ g)),
        HEq a₁ a₂ → HEq (fn.1 τ₁ a₁) (fn.1 τ₂ a₂) := by
      rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
    exact h2 (σ ≫ 𝟙 J) σ (Category.comp_id σ) _ _ (cast_heq _ _)
  restr_comp {L K J} h f g fn := by
    apply Subtype.ext; funext M σ a
    dsimp only
    refine eq_of_heq ((cast_heq _ _).trans ((?_ : HEq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)))
    have h2 : ∀ (τ₁ τ₂ : M ⟶ J) (hτ : τ₁ = τ₂)
        (a₁ : A.fiber (τ₁ ≫ g)) (a₂ : A.fiber (τ₂ ≫ g)),
        HEq a₁ a₂ → HEq (fn.1 τ₁ a₁) (fn.1 τ₂ a₂) := by
      rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
    exact h2 (σ ≫ h ≫ f) ((σ ≫ h) ≫ f) (Category.assoc σ h f).symm _ _
      ((cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))

/-- Kan composition structure on `pshPiFam A B` from `cA : CompStruct A` and
    `cB : DepCompStruct B` (using `cA.revFill` on the domain)! -/
def pshPiFam_comp {I : CubeCat} {A : HSFam.{u} I} {B : DepHSFam.{u} A}
    (cA : CompStruct A) (cB : DepCompStruct B) : CompStruct (pshPiFam A B) where
  comp {J} g φ u fn₀ hagree :=
    ⟨fun {K} σ a₁ =>
      let a₁' : A.fiber (CubeCat.face1 K ≫ cubeLift σ ≫ g) :=
        cast (congrArg A.fiber (by rw [← Category.assoc, ← face1_cubeLift, Category.assoc])) a₁
      let a_line : A.fiber (cubeLift σ ≫ g) := cA.revFill (cubeLift σ ≫ g) a₁'
      let u_B : DepTube B (cubeLift σ ≫ g) a_line (Face.subst σ φ) :=
        { val := fun {L} τ hτ =>
            let a_τ : A.fiber (𝟙 L ≫ (τ ≫ cubeLift σ) ≫ g) :=
              cast (congrArg A.fiber (by rw [Category.id_comp, Category.assoc])) (A.restr τ (cubeLift σ ≫ g) a_line)
            cast (by
              have h1 : ∀ (g₁ g₂ : L ⟶ I) (hg : g₁ = g₂) (x₁ : A.fiber g₁) (x₂ : A.fiber g₂),
                  HEq x₁ x₂ → B.fiber g₁ x₁ = B.fiber g₂ x₂ := by
                rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
              exact h1 _ _ (by rw [Category.id_comp, Category.assoc]) _ _ (cast_heq _ _))
              ((u.val (τ ≫ cubeLift σ) (by
                rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc]
                rw [Face.holds_subst_iff, Face.holds_subst_iff] at hτ; exact hτ)).1 (𝟙 L) a_τ)
          nat := fun {M L} h τ hτ => by
            refine (?_ : HEq _ _).trans (cast_heq _ _).symm
            have hτ_u : (Face.subst (CubeCat.wk J) φ).holds (τ ≫ cubeLift σ) := by
              rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc]
              rw [Face.holds_subst_iff, Face.holds_subst_iff] at hτ; exact hτ
            have hgf : 𝟙 L ≫ (τ ≫ cubeLift σ) ≫ g = τ ≫ cubeLift σ ≫ g := by rw [Category.id_comp, Category.assoc]
            have hfib_eq : B.fiber (𝟙 L ≫ (τ ≫ cubeLift σ) ≫ g)
                (cast (congrArg A.fiber hgf.symm) (A.restr τ (cubeLift σ ≫ g) a_line)) =
                B.fiber (τ ≫ cubeLift σ ≫ g) (A.restr τ (cubeLift σ ≫ g) a_line) := by
              have h1 : ∀ (g₁ g₂ : L ⟶ I) (hg : g₁ = g₂) (x₁ : A.fiber g₁) (x₂ : A.fiber g₂),
                  HEq x₁ x₂ → B.fiber g₁ x₁ = B.fiber g₂ x₂ := by
                rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
              exact h1 _ _ hgf _ _ (cast_heq _ _)
            have h1 : HEq (B.restr h (τ ≫ cubeLift σ ≫ g)
                (cast hfib_eq ((u.val (τ ≫ cubeLift σ) hτ_u).1 (𝟙 L)
                  (cast (congrArg A.fiber hgf.symm) (A.restr τ (cubeLift σ ≫ g) a_line)))))
                (B.restr h (𝟙 L ≫ (τ ≫ cubeLift σ) ≫ g)
                  ((u.val (τ ≫ cubeLift σ) hτ_u).1 (𝟙 L)
                    (cast (congrArg A.fiber hgf.symm) (A.restr τ (cubeLift σ ≫ g) a_line)))) :=
              B.restr_heq_of_heq h hgf.symm (cast_heq _ _).symm (cast_heq _ _)
            refine h1.trans (((u.val (τ ≫ cubeLift σ) hτ_u).2 h (𝟙 L) _).trans ?_)
            have hun := u.nat h (τ ≫ cubeLift σ) hτ_u
            have hfn_eq : ∀ (ρ₁ ρ₂ : M ⟶ CubeCat.prod J CubeCat.one) (hρ : ρ₁ = ρ₂)
                (h₁ : (Face.subst (CubeCat.wk J) φ).holds ρ₁) (h₂ : (Face.subst (CubeCat.wk J) φ).holds ρ₂)
                (x₁ : A.fiber (𝟙 M ≫ ρ₁ ≫ g)) (x₂ : A.fiber (𝟙 M ≫ ρ₂ ≫ g)),
                HEq x₁ x₂ → HEq ((u.val ρ₁ h₁).1 (𝟙 M) x₁) ((u.val ρ₂ h₂).1 (𝟙 M) x₂) := by
              rintro _ _ rfl _ _ _ _ hx; cases eq_of_heq hx; rfl
            -- Relate `(u.val (τ ≫ cubeLift σ)).1 (h ≫ 𝟙 L)` to `((pshPiFam A B).restr h _ (u.val _)).1 (𝟙 M)`:
            have hrestr_val : HEq ((u.val (τ ≫ cubeLift σ) hτ_u).1 (h ≫ 𝟙 L)
                (A.restr h (𝟙 L ≫ (τ ≫ cubeLift σ) ≫ g)
                  (cast (congrArg A.fiber hgf.symm) (A.restr τ (cubeLift σ ≫ g) a_line))))
                (((pshPiFam A B).restr h ((τ ≫ cubeLift σ) ≫ g) (u.val (τ ≫ cubeLift σ) hτ_u)).1 (𝟙 M)
                  (cast (congrArg A.fiber (by rw [Category.id_comp, Category.assoc, Category.assoc]))
                    (A.restr (h ≫ τ) (cubeLift σ ≫ g) a_line))) := by
              dsimp only [pshPiFam]
              refine (?_ : HEq _ _).trans (cast_heq _ _).symm
              have h2 : ∀ (t₁ t₂ : M ⟶ L) (ht : t₁ = t₂)
                  (x₁ : A.fiber (t₁ ≫ (τ ≫ cubeLift σ) ≫ g)) (x₂ : A.fiber (t₂ ≫ (τ ≫ cubeLift σ) ≫ g)),
                  HEq x₁ x₂ → HEq ((u.val (τ ≫ cubeLift σ) hτ_u).1 t₁ x₁) ((u.val (τ ≫ cubeLift σ) hτ_u).1 t₂ x₂) := by
                rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
              refine h2 (h ≫ 𝟙 L) (𝟙 M ≫ h) (by rw [Category.comp_id, Category.id_comp]) _ _ ?_
              refine (?_ : HEq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
              have h3 : ∀ (g₁ g₂ : L ⟶ I) (hg : g₁ = g₂) (x₁ : A.fiber g₁) (x₂ : A.fiber g₂),
                  HEq x₁ x₂ → HEq (A.restr h g₁ x₁) (A.restr h g₂ x₂) := by
                rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
              exact (h3 _ _ hgf _ _ (cast_heq _ _)).trans
                (heq_of_eq (A.restr_comp h τ (cubeLift σ ≫ g) a_line).symm)
            refine hrestr_val.trans ?_
            rw [hun]
            exact hfn_eq (h ≫ τ ≫ cubeLift σ) ((h ≫ τ) ≫ cubeLift σ) (Category.assoc ..).symm _ _ _ _
              ((cast_heq _ _).trans (cast_heq _ _).symm) }
      let a₀ : A.fiber (σ ≫ CubeCat.face0 J ≫ g) :=
        cast (congrArg A.fiber (by rw [← Category.assoc, face0_cubeLift, Category.assoc]))
          (A.restr (CubeCat.face0 K) (cubeLift σ ≫ g) a_line)
      let b₀ : B.fiber (CubeCat.face0 K ≫ cubeLift σ ≫ g) (A.restr (CubeCat.face0 K) (cubeLift σ ≫ g) a_line) :=
        cast (by
          have h1 : ∀ (g₁ g₂ : K ⟶ I) (hg : g₁ = g₂) (x₁ : A.fiber g₁) (x₂ : A.fiber g₂),
              HEq x₁ x₂ → B.fiber g₁ x₁ = B.fiber g₂ x₂ := by
            rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
          exact h1 _ _ (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc]) _ _ (cast_heq _ _))
          (fn₀.1 σ a₀)
      have hagree_B : ∀ {L : CubeCat} (τ : L ⟶ K) (hτ : (Face.subst σ φ).holds τ),
          HEq (B.restr τ (CubeCat.face0 K ≫ cubeLift σ ≫ g) b₀) (u_B.at0 τ hτ) := fun {L} τ hτ => by
        dsimp only [b₀, DepTube.at0, u_B]
        refine (B.restr_heq_of_heq τ (by rw [← Category.assoc, face0_cubeLift, Category.assoc])
          (cast_heq _ _).symm (cast_heq _ _)).trans ?_
        refine (fn₀.2 τ σ a₀).trans ?_
        refine (?_ : HEq _ _).trans (cast_heq _ _).symm
        -- Use `hagree (τ ≫ σ)`:
        have ha := hagree (τ ≫ σ) ((Face.holds_subst_iff φ σ τ).mp hτ)
        have hfn0_restr : HEq (fn₀.1 (τ ≫ σ) (A.restr τ (σ ≫ CubeCat.face0 J ≫ g) a₀))
            (((pshPiFam A B).restr (τ ≫ σ) (CubeCat.face0 J ≫ g) fn₀).1 (𝟙 L)
              (cast (congrArg A.fiber (by
                  rw [Category.id_comp, Category.assoc, ← Category.assoc (f := CubeCat.face0 K),
                    face0_cubeLift]; simp only [Category.assoc]))
                (A.restr (τ ≫ CubeCat.face0 K) (cubeLift σ ≫ g) a_line))) := by
          dsimp only [pshPiFam]
          refine (?_ : HEq _ _).trans (cast_heq _ _).symm
          have h2 : ∀ (t₁ t₂ : L ⟶ J) (ht : t₁ = t₂)
              (x₁ : A.fiber (t₁ ≫ CubeCat.face0 J ≫ g)) (x₂ : A.fiber (t₂ ≫ CubeCat.face0 J ≫ g)),
              HEq x₁ x₂ → HEq (fn₀.1 t₁ x₁) (fn₀.1 t₂ x₂) := by
            rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
          refine h2 (τ ≫ σ) (𝟙 L ≫ τ ≫ σ) (Category.id_comp _).symm _ _ ?_
          refine (?_ : HEq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
          have h3 : ∀ (g₁ g₂ : K ⟶ I) (hg : g₁ = g₂) (x₁ : A.fiber g₁) (x₂ : A.fiber g₂),
              HEq x₁ x₂ → HEq (A.restr τ g₁ x₁) (A.restr τ g₂ x₂) := by
            rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
          exact (h3 _ _ (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc]) _ _ (cast_heq _ _)).trans
            (heq_of_eq (A.restr_comp τ (CubeCat.face0 K) (cubeLift σ ≫ g) a_line).symm)
        refine hfn0_restr.trans ?_
        rw [ha]
        dsimp only [Tube.at0]
        have hfn_eq : ∀ (ρ₁ ρ₂ : L ⟶ CubeCat.prod J CubeCat.one) (hρ : ρ₁ = ρ₂)
            (h₁ : (Face.subst (CubeCat.wk J) φ).holds ρ₁) (h₂ : (Face.subst (CubeCat.wk J) φ).holds ρ₂)
            (x₁ : A.fiber (𝟙 L ≫ ρ₁ ≫ g)) (x₂ : A.fiber (𝟙 L ≫ ρ₂ ≫ g)),
            HEq x₁ x₂ → HEq ((u.val ρ₁ h₁).1 (𝟙 L) x₁) ((u.val ρ₂ h₂).1 (𝟙 L) x₂) := by
          rintro _ _ rfl _ _ _ _ hx; cases eq_of_heq hx; rfl
        exact hfn_eq ((τ ≫ σ) ≫ CubeCat.face0 J) ((τ ≫ CubeCat.face0 K) ≫ cubeLift σ)
          (by rw [Category.assoc, ← face0_cubeLift, ← Category.assoc]) _ _ _ _
          ((cast_heq _ _).trans (cast_heq _ _).symm)
      cast (by
        have h1 : ∀ (g₁ g₂ : K ⟶ I) (hg : g₁ = g₂) (x₁ : A.fiber g₁) (x₂ : A.fiber g₂),
            HEq x₁ x₂ → B.fiber g₁ x₁ = B.fiber g₂ x₂ := by
          rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
        exact h1 _ _ (by rw [← Category.assoc, face1_cubeLift, Category.assoc]) _ _
          ((heq_of_eq (cA.revFill_face1 (cubeLift σ ≫ g) a₁')).trans (cast_heq _ _)))
        (cB.comp (cubeLift σ ≫ g) a_line (Face.subst σ φ) u_B b₀ hagree_B),
      fun {L K} h σ a₁ => by
        -- Naturality in `h : L ⟶ K` follows from `cB.comp_natural h` + `cA.revFill_natural h`!
        refine (?_ : HEq _ _).trans (cast_heq _ _).symm
        refine (B.restr_heq_of_heq h (by rw [← Category.assoc, ← face1_cubeLift, Category.assoc])
          ((cast_heq _ _).symm.trans (heq_of_eq (cA.revFill_face1 _ _).symm)) (cast_heq _ _)).trans ?_
        have hrev_nat := cA.revFill_natural h (cubeLift σ ≫ g)
          (cast (congrArg A.fiber (by rw [← Category.assoc, ← face1_cubeLift, Category.assoc])) a₁)
        have hlift_comp : cubeLift h ≫ cubeLift σ ≫ g = cubeLift (h ≫ σ) ≫ g := by
          rw [← Category.assoc, cubeLift_comp]
        have ha_line_heq : HEq
            (A.restr (cubeLift h) (cubeLift σ ≫ g) (cA.revFill (cubeLift σ ≫ g)
              (cast (congrArg A.fiber (by rw [← Category.assoc, ← face1_cubeLift, Category.assoc])) a₁)))
            (cA.revFill (cubeLift (h ≫ σ) ≫ g)
              (cast (congrArg A.fiber (by rw [← Category.assoc (f := h), ← Category.assoc (f := h ≫ σ), ← face1_cubeLift, Category.assoc]))
                (A.restr h (σ ≫ CubeCat.face1 J ≫ g) a₁))) := by
          rw [hrev_nat]
          have hrev_cong : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ I) (hg : g₁ = g₂)
              (x₁ : A.fiber (CubeCat.face1 L ≫ g₁)) (x₂ : A.fiber (CubeCat.face1 L ≫ g₂)),
              HEq x₁ x₂ → HEq (cA.revFill g₁ x₁) (cA.revFill g₂ x₂) := by
            rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
          refine hrev_cong _ _ hlift_comp _ _ ?_
          refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
          have h2 : ∀ (g₁ g₂ : K ⟶ I) (hg : g₁ = g₂) (x₁ : A.fiber g₁) (x₂ : A.fiber g₂),
              HEq x₁ x₂ → HEq (A.restr h g₁ x₁) (A.restr h g₂ x₂) := by
            rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
          exact h2 _ _ (by rw [← Category.assoc, face1_cubeLift, Category.assoc]) _ _ (cast_heq _ _)
        -- Now apply `cB.comp_natural h` and align the target via `hlift_comp` + `ha_line_heq`!
        let b₀_target := cast (by
            have h2 : ∀ (g₁ g₂ : L ⟶ I) (hg : g₁ = g₂) (x₁ : A.fiber g₁) (x₂ : A.fiber g₂),
                HEq x₁ x₂ → B.fiber g₁ x₁ = B.fiber g₂ x₂ := by
              rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
            exact h2 _ _ (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc]) _ _ (cast_heq _ _))
          (fn₀.1 (h ≫ σ) (cast (congrArg A.fiber (by rw [← Category.assoc, face0_cubeLift, Category.assoc]))
            (A.restr (CubeCat.face0 L) (cubeLift (h ≫ σ) ≫ g)
              (cA.revFill (cubeLift (h ≫ σ) ≫ g)
                (cast (congrArg A.fiber (by rw [← Category.assoc (f := h), ← Category.assoc (f := h ≫ σ), ← face1_cubeLift, Category.assoc]))
                  (A.restr h (σ ≫ CubeCat.face1 J ≫ g) a₁))))))
        let b₀_mid : B.fiber (CubeCat.face0 L ≫ cubeLift h ≫ cubeLift σ ≫ g)
            (A.restr (CubeCat.face0 L) (cubeLift h ≫ cubeLift σ ≫ g)
              (A.restr (cubeLift h) (cubeLift σ ≫ g) (cA.revFill (cubeLift σ ≫ g) _))) :=
          cast (by
            have h2 : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ I) (hg : g₁ = g₂)
                (x₁ : A.fiber g₁) (x₂ : A.fiber g₂), HEq x₁ x₂ →
                B.fiber (CubeCat.face0 L ≫ g₁) (A.restr (CubeCat.face0 L) g₁ x₁) =
                  B.fiber (CubeCat.face0 L ≫ g₂) (A.restr (CubeCat.face0 L) g₂ x₂) := by
              rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
            exact (h2 _ _ hlift_comp _ _ ha_line_heq).symm) b₀_target
        have hφ_eq : Face.subst h (Face.subst σ φ) = Face.subst (h ≫ σ) φ := by
          rw [Face.subst_comp]; rfl
        have hcomp_cong : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ I) (hg : g₁ = g₂)
            (a₁' : A.fiber g₁) (a₂' : A.fiber g₂) (ha' : HEq a₁' a₂')
            (φ₁ φ₂ : Face L.dim) (hφ : φ₁ = φ₂)
            (t₁ : DepTube B g₁ a₁' φ₁) (t₂ : DepTube B g₂ a₂' φ₂) (ht : HEq t₁ t₂)
            (x₁ : B.fiber (CubeCat.face0 L ≫ g₁) (A.restr (CubeCat.face0 L) g₁ a₁'))
            (x₂ : B.fiber (CubeCat.face0 L ≫ g₂) (A.restr (CubeCat.face0 L) g₂ a₂')) (hx : HEq x₁ x₂)
            h₁ h₂, HEq (cB.comp g₁ a₁' φ₁ t₁ x₁ h₁) (cB.comp g₂ a₂' φ₂ t₂ x₂ h₂) := by
          rintro _ _ rfl _ _ ha' _ _ rfl _ _ ht _ _ hx _ _
          cases eq_of_heq ha'; cases eq_of_heq ht; cases eq_of_heq hx; rfl
        refine (cB.comp_natural h (cubeLift σ ≫ g) _ (Face.subst σ φ) _ _ _ b₀_mid ?_ ?_).trans ?_
        · refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
          refine (?_ : HEq _ _).trans
            (B.restr_heq_of_heq h (by rw [← Category.assoc, face0_cubeLift, Category.assoc])
              (cast_heq _ _).symm (cast_heq _ _)).symm
          refine (?_ : HEq _ _).trans (fn₀.2 h σ _).symm
          have hfn0_cong : ∀ (x₁ x₂ : A.fiber ((h ≫ σ) ≫ CubeCat.face0 J ≫ g)),
              HEq x₁ x₂ → HEq (fn₀.1 (h ≫ σ) x₁) (fn₀.1 (h ≫ σ) x₂) := by
            rintro _ _ hx; cases eq_of_heq hx; rfl
          refine hfn0_cong _ _ ((cast_heq _ _).trans ?_)
          have ha0 : HEq
              (A.restr (CubeCat.face0 L) (cubeLift (h ≫ σ) ≫ g)
                (cA.revFill (cubeLift (h ≫ σ) ≫ g)
                  (cast (congrArg A.fiber (by rw [← Category.assoc (f := h), ← Category.assoc (f := h ≫ σ), ← face1_cubeLift, Category.assoc]))
                    (A.restr h (σ ≫ CubeCat.face1 J ≫ g) a₁))))
              (A.restr (CubeCat.face0 L) (cubeLift h ≫ cubeLift σ ≫ g)
                (A.restr (cubeLift h) (cubeLift σ ≫ g)
                  (cA.revFill (cubeLift σ ≫ g)
                    (cast (congrArg A.fiber (by rw [← Category.assoc, ← face1_cubeLift, Category.assoc])) a₁)))) := by
            have h2 : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ I) (hg : g₁ = g₂)
                (x₁ : A.fiber g₁) (x₂ : A.fiber g₂), HEq x₁ x₂ →
                HEq (A.restr (CubeCat.face0 L) g₁ x₁) (A.restr (CubeCat.face0 L) g₂ x₂) := by
              rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
            exact (h2 _ _ hlift_comp _ _ ha_line_heq).symm
          refine ha0.trans ((heq_of_eq (A.restr_comp (CubeCat.face0 L) (cubeLift h) (cubeLift σ ≫ g) _).symm).trans ?_)
          refine (A.restr_heq_of_eq (face0_cubeLift h) (cubeLift σ ≫ g) _).trans ?_
          refine (heq_of_eq (A.restr_comp h (CubeCat.face0 K) (cubeLift σ ≫ g) _)).trans ?_
          have h3 : ∀ (g₁ g₂ : K ⟶ I) (hg : g₁ = g₂) (x₁ : A.fiber g₁) (x₂ : A.fiber g₂),
              HEq x₁ x₂ → HEq (A.restr h g₁ x₁) (A.restr h g₂ x₂) := by
            rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
          exact h3 _ _ (by rw [← Category.assoc, face0_cubeLift, Category.assoc]) _ _ (cast_heq _ _).symm
        · intro M τ hτ
          have hτ' : (Face.subst (h ≫ σ) φ).holds τ := by rw [← hφ_eq]; exact hτ
          have hb_step : HEq (B.restr τ (CubeCat.face0 L ≫ cubeLift h ≫ cubeLift σ ≫ g) b₀_mid)
              (B.restr τ (CubeCat.face0 L ≫ cubeLift (h ≫ σ) ≫ g) b₀_target) := by
            have h2 : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ I) (hg : g₁ = g₂)
                (x₁ : A.fiber g₁) (x₂ : A.fiber g₂) (hx : HEq x₁ x₂)
                (y₁ : B.fiber (CubeCat.face0 L ≫ g₁) (A.restr (CubeCat.face0 L) g₁ x₁))
                (y₂ : B.fiber (CubeCat.face0 L ≫ g₂) (A.restr (CubeCat.face0 L) g₂ x₂)),
                HEq y₁ y₂ → HEq (B.restr τ (CubeCat.face0 L ≫ g₁) y₁) (B.restr τ (CubeCat.face0 L ≫ g₂) y₂) := by
              rintro _ _ rfl _ _ hx _ _ hy; cases eq_of_heq hx; cases eq_of_heq hy; rfl
            exact h2 _ _ hlift_comp _ _ ha_line_heq _ _ (cast_heq _ _)
          refine hb_step.trans ?_
          -- Relate `B.restr τ _ b₀_target` to `u.val ((τ ≫ face0 L) ≫ cubeLift (h ≫ σ))` via `hagree (τ ≫ h ≫ σ)`
          refine (B.restr_heq_of_heq τ (by rw [← Category.assoc, face0_cubeLift, Category.assoc])
            (cast_heq _ _).symm (cast_heq _ _)).trans ?_
          refine (fn₀.2 τ (h ≫ σ) _).trans ?_
          have ha := hagree (τ ≫ h ≫ σ) ((Face.holds_subst_iff φ (h ≫ σ) τ).mp hτ')
          have hfn0_restr : HEq (fn₀.1 (τ ≫ h ≫ σ)
              (A.restr τ ((h ≫ σ) ≫ CubeCat.face0 J ≫ g)
                (cast (congrArg A.fiber (by rw [← Category.assoc, face0_cubeLift, Category.assoc]))
                  (A.restr (CubeCat.face0 L) (cubeLift (h ≫ σ) ≫ g)
                    (cA.revFill (cubeLift (h ≫ σ) ≫ g)
                      (cast (congrArg A.fiber (by rw [← Category.assoc (f := h), ← Category.assoc (f := h ≫ σ), ← face1_cubeLift, Category.assoc]))
                        (A.restr h (σ ≫ CubeCat.face1 J ≫ g) a₁)))))))
              (((pshPiFam A B).restr (τ ≫ h ≫ σ) (CubeCat.face0 J ≫ g) fn₀).1 (𝟙 M)
                (cast (congrArg A.fiber (by
                    rw [Category.id_comp, Category.assoc, ← Category.assoc (f := CubeCat.face0 L),
                      face0_cubeLift]; simp only [Category.assoc]))
                  (A.restr (τ ≫ CubeCat.face0 L) (cubeLift (h ≫ σ) ≫ g)
                    (cA.revFill (cubeLift (h ≫ σ) ≫ g)
                      (cast (congrArg A.fiber (by rw [← Category.assoc (f := h), ← Category.assoc (f := h ≫ σ), ← face1_cubeLift, Category.assoc]))
                        (A.restr h (σ ≫ CubeCat.face1 J ≫ g) a₁)))))) := by
            dsimp only [pshPiFam]
            refine (?_ : HEq _ _).trans (cast_heq _ _).symm
            have h2 : ∀ (t₁ t₂ : M ⟶ J) (ht : t₁ = t₂)
                (x₁ : A.fiber (t₁ ≫ CubeCat.face0 J ≫ g)) (x₂ : A.fiber (t₂ ≫ CubeCat.face0 J ≫ g)),
                HEq x₁ x₂ → HEq (fn₀.1 t₁ x₁) (fn₀.1 t₂ x₂) := by
              rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
            refine h2 (τ ≫ h ≫ σ) (𝟙 M ≫ τ ≫ h ≫ σ) (Category.id_comp _).symm _ _ ?_
            refine (?_ : HEq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
            have h3 : ∀ (g₁ g₂ : L ⟶ I) (hg : g₁ = g₂) (x₁ : A.fiber g₁) (x₂ : A.fiber g₂),
                HEq x₁ x₂ → HEq (A.restr τ g₁ x₁) (A.restr τ g₂ x₂) := by
              rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
            exact (h3 _ _ (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc]) _ _ (cast_heq _ _)).trans
              (heq_of_eq (A.restr_comp τ (CubeCat.face0 L) (cubeLift (h ≫ σ) ≫ g) _).symm)
          refine hfn0_restr.trans ?_
          rw [ha]
          dsimp only [Tube.at0, DepTube.at0, DepTube.pull]
          refine (?_ : HEq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
          have hfn_eq : ∀ (ρ₁ ρ₂ : M ⟶ CubeCat.prod J CubeCat.one) (hρ : ρ₁ = ρ₂)
              (h₁ : (Face.subst (CubeCat.wk J) φ).holds ρ₁) (h₂ : (Face.subst (CubeCat.wk J) φ).holds ρ₂)
              (x₁ : A.fiber (𝟙 M ≫ ρ₁ ≫ g)) (x₂ : A.fiber (𝟙 M ≫ ρ₂ ≫ g)),
              HEq x₁ x₂ → HEq ((u.val ρ₁ h₁).1 (𝟙 M) x₁) ((u.val ρ₂ h₂).1 (𝟙 M) x₂) := by
            rintro _ _ rfl _ _ _ _ hx; cases eq_of_heq hx; rfl
          refine hfn_eq ((τ ≫ h ≫ σ) ≫ CubeCat.face0 J) (((τ ≫ CubeCat.face0 L) ≫ cubeLift h) ≫ cubeLift σ) ?_ _ _ _ _ ?_
          · rw [Category.assoc (f := τ ≫ CubeCat.face0 L), CompStruct.cubeLift_comp,
              Category.assoc (f := τ), Category.assoc (f := τ), face0_cubeLift]
          · refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
            have h2 : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ I) (hg : g₁ = g₂)
                (x₁ : A.fiber g₁) (x₂ : A.fiber g₂), HEq x₁ x₂ →
                HEq (A.restr (τ ≫ CubeCat.face0 L) g₁ x₁) (A.restr (τ ≫ CubeCat.face0 L) g₂ x₂) := by
              rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
            exact (h2 _ _ hlift_comp _ _ ha_line_heq).symm.trans
              (heq_of_eq (A.restr_comp (τ ≫ CubeCat.face0 L) (cubeLift h) (cubeLift σ ≫ g) _).symm)
        · refine hcomp_cong _ _ hlift_comp _ _ ha_line_heq _ _ hφ_eq _ _ ?_ _ _ (cast_heq _ _) _ _
          have htube : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ I) (hg : g₁ = g₂)
              (a₁' : A.fiber g₁) (a₂' : A.fiber g₂) (ha' : HEq a₁' a₂')
              (φ₁ φ₂ : Face L.dim) (hφ : φ₁ = φ₂)
              (t₁ : DepTube B g₁ a₁' φ₁) (t₂ : DepTube B g₂ a₂' φ₂),
              (∀ {M} (τ : M ⟶ CubeCat.prod L CubeCat.one)
                (h₁ : (Face.subst (CubeCat.wk L) φ₁).holds τ) (h₂ : (Face.subst (CubeCat.wk L) φ₂).holds τ),
                HEq (t₁.val τ h₁) (t₂.val τ h₂)) → HEq t₁ t₂ := by
            rintro _ _ rfl _ _ ha' _ _ rfl t₁ t₂ hv
            cases eq_of_heq ha'
            exact heq_of_eq (DepPartialElem.ext fun τ hτ => eq_of_heq (hv τ hτ hτ))
          refine htube _ _ hlift_comp _ _ ha_line_heq _ _ hφ_eq _ _ fun {M} τ h₁ h₂ => ?_
          dsimp only [DepTube.pull]
          refine (cast_heq _ _).trans ((cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm))
          have hfn_eq : ∀ (ρ₁ ρ₂ : M ⟶ CubeCat.prod J CubeCat.one) (hρ : ρ₁ = ρ₂)
              (h₁' : (Face.subst (CubeCat.wk J) φ).holds ρ₁) (h₂' : (Face.subst (CubeCat.wk J) φ).holds ρ₂)
              (x₁ : A.fiber (𝟙 M ≫ ρ₁ ≫ g)) (x₂ : A.fiber (𝟙 M ≫ ρ₂ ≫ g)),
              HEq x₁ x₂ → HEq ((u.val ρ₁ h₁').1 (𝟙 M) x₁) ((u.val ρ₂ h₂').1 (𝟙 M) x₂) := by
            rintro _ _ rfl _ _ _ _ hx; cases eq_of_heq hx; rfl
          refine hfn_eq ((τ ≫ cubeLift h) ≫ cubeLift σ) (τ ≫ cubeLift (h ≫ σ))
            (by rw [Category.assoc, cubeLift_comp]) _ _ _ _ ?_
          · refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
            refine (heq_of_eq (A.restr_comp τ (cubeLift h) (cubeLift σ ≫ g) _)).trans ?_
            have h2 : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ I) (hg : g₁ = g₂)
                (x₁ : A.fiber g₁) (x₂ : A.fiber g₂), HEq x₁ x₂ →
                HEq (A.restr τ g₁ x₁) (A.restr τ g₂ x₂) := by
              rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
            exact h2 _ _ hlift_comp _ _ ha_line_heq⟩
  comp_face {J} g φ u fn₀ hagree {K} σ hσ := by
    apply Subtype.ext; funext L τ a₁
    dsimp only [pshPiFam]
    refine eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans ?_))
    -- Evaluate `cB.comp_face` at `𝟙 L`!
    have hτ_holds : (Face.subst (τ ≫ σ) φ).holds (𝟙 L) := by
      rw [Face.holds_subst_iff, Category.id_comp]; exact Face.holds_comp τ hσ
    refine (B.restr_id _ _ _).symm.trans ((cB.comp_face _ _ _ _ _ _ (𝟙 L) hτ_holds).trans ?_)
    dsimp only [DepTube.at1]
    refine (cast_heq _ _).trans ?_
    have hσ1 : (Face.subst (CubeCat.wk J) φ).holds (σ ≫ CubeCat.face1 J) := by
      rw [Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id]; exact hσ
    have hun := u.nat τ (σ ≫ CubeCat.face1 J) hσ1
    have hfn_eq : ∀ (ρ₁ ρ₂ : L ⟶ CubeCat.prod J CubeCat.one) (hρ : ρ₁ = ρ₂)
        (h₁ : (Face.subst (CubeCat.wk J) φ).holds ρ₁) (h₂ : (Face.subst (CubeCat.wk J) φ).holds ρ₂)
        (x₁ : A.fiber (𝟙 L ≫ ρ₁ ≫ g)) (x₂ : A.fiber (𝟙 L ≫ ρ₂ ≫ g)),
        HEq x₁ x₂ → HEq ((u.val ρ₁ h₁).1 (𝟙 L) x₁) ((u.val ρ₂ h₂).1 (𝟙 L) x₂) := by
      rintro _ _ rfl _ _ _ _ hx; cases eq_of_heq hx; rfl
    have hρ₂ : (Face.subst (CubeCat.wk J) φ).holds (τ ≫ σ ≫ CubeCat.face1 J) :=
      Face.holds_comp τ hσ1
    refine (hfn_eq ((𝟙 L ≫ CubeCat.face1 L) ≫ cubeLift (τ ≫ σ)) (τ ≫ σ ≫ CubeCat.face1 J)
      (by rw [Category.id_comp, face1_cubeLift, Category.assoc]) _ hρ₂ _
      (cast (congrArg A.fiber (by rw [Category.id_comp, Category.assoc, Category.assoc])) a₁) ?_).trans ?_
    · exact (cast_heq _ _).trans ((heq_of_eq (A.restr_comp (𝟙 L) (CubeCat.face1 L) _ _)).trans
        ((heq_of_eq (A.restr_id _ _)).trans ((heq_of_eq (cA.revFill_face1 _ _)).trans
          ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)))))
    rw [← hun]
    dsimp only [pshPiFam, Tube.at1]
    refine (cast_heq _ _).trans ?_
    have h2 : ∀ (t₁ t₂ : L ⟶ K) (ht : t₁ = t₂)
        (x₁ : A.fiber (t₁ ≫ (σ ≫ CubeCat.face1 J) ≫ g)) (x₂ : A.fiber (t₂ ≫ (σ ≫ CubeCat.face1 J) ≫ g)),
        HEq x₁ x₂ → HEq ((u.val (σ ≫ CubeCat.face1 J) hσ1).1 t₁ x₁) ((u.val (σ ≫ CubeCat.face1 J) hσ1).1 t₂ x₂) := by
      rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
    exact h2 (𝟙 L ≫ τ) τ (Category.id_comp τ) _ _ ((cast_heq _ _).trans (cast_heq _ _))
  comp_natural {K J} f g φ u fn₀ hagree := by
    have hsub : ∀ {α₁ α₂ : Type u} {P₁ : α₁ → Prop} {P₂ : α₂ → Prop}
        (hα : α₁ = α₂) (hP : HEq P₁ P₂) (x₁ : Subtype P₁) (x₂ : Subtype P₂),
        HEq x₁.1 x₂.1 → HEq x₁ x₂ := by
      rintro _ _ _ _ rfl hP ⟨a, _⟩ ⟨b, _⟩ hab
      cases eq_of_heq hP; cases eq_of_heq hab; rfl
    have hg_eq : f ≫ CubeCat.face1 J ≫ g = CubeCat.face1 K ≫ cubeLift f ≫ g := by
      rw [← Category.assoc, ← face1_cubeLift, Category.assoc]
    have htype_eq : ∀ (g₁ g₂ : K ⟶ I), g₁ = g₂ →
        (∀ {L : CubeCat} (σ : L ⟶ K) (a : A.fiber (σ ≫ g₁)), B.fiber (σ ≫ g₁) a) =
        (∀ {L : CubeCat} (σ : L ⟶ K) (a : A.fiber (σ ≫ g₂)), B.fiber (σ ≫ g₂) a) := by
      rintro _ _ rfl; rfl
    have hP_eq : ∀ (g₁ g₂ : K ⟶ I), g₁ = g₂ →
        HEq (fun fn : ∀ {L} (σ : L ⟶ K) (a : A.fiber (σ ≫ g₁)), B.fiber (σ ≫ g₁) a =>
              ∀ {M L} (h : M ⟶ L) (σ : L ⟶ K) (a : A.fiber (σ ≫ g₁)),
                HEq (B.restr h (σ ≫ g₁) (fn σ a)) (fn (h ≫ σ) (A.restr h (σ ≫ g₁) a)))
            (fun fn : ∀ {L} (σ : L ⟶ K) (a : A.fiber (σ ≫ g₂)), B.fiber (σ ≫ g₂) a =>
              ∀ {M L} (h : M ⟶ L) (σ : L ⟶ K) (a : A.fiber (σ ≫ g₂)),
                HEq (B.restr h (σ ≫ g₂) (fn σ a)) (fn (h ≫ σ) (A.restr h (σ ≫ g₂) a))) := by
      rintro _ _ rfl; rfl
    refine hsub (htype_eq _ _ hg_eq) (hP_eq _ _ hg_eq) _ _ ?_
    have hfun : ∀ (g₁ g₂ : K ⟶ I) (hg : g₁ = g₂)
        (fn₁ : ∀ {L} (σ : L ⟶ K) (a : A.fiber (σ ≫ g₁)), B.fiber (σ ≫ g₁) a)
        (fn₂ : ∀ {L} (σ : L ⟶ K) (a : A.fiber (σ ≫ g₂)), B.fiber (σ ≫ g₂) a),
        (∀ {L} (σ : L ⟶ K) (a₁ : A.fiber (σ ≫ g₁)) (a₂ : A.fiber (σ ≫ g₂)),
          HEq a₁ a₂ → HEq (fn₁ σ a₁) (fn₂ σ a₂)) → HEq (@fn₁) (@fn₂) := by
      rintro _ _ rfl fn₁ fn₂ hv
      exact heq_of_eq (funext fun L => funext fun σ => funext fun a => eq_of_heq (hv σ a a HEq.rfl))
    refine hfun _ _ hg_eq _ _ fun {L} σ a₁ a₂ ha => ?_
    dsimp only [pshPiFam]
    refine (cast_heq _ _).trans ((cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm))
    have hlift_eq : cubeLift (σ ≫ f) ≫ g = cubeLift σ ≫ cubeLift f ≫ g := by
      rw [← Category.assoc, cubeLift_comp]
    have ha_line_heq : HEq
        (cA.revFill (cubeLift (σ ≫ f) ≫ g)
          (cast (congrArg A.fiber (by rw [← Category.assoc, ← face1_cubeLift, Category.assoc]))
            (cast (congrArg A.fiber (Category.assoc σ f (CubeCat.face1 J ≫ g)).symm) a₁)))
        (cA.revFill (cubeLift σ ≫ cubeLift f ≫ g)
          (cast (congrArg A.fiber (by rw [← Category.assoc, ← face1_cubeLift, Category.assoc])) a₂)) := by
      have hrev_cong : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ I) (hg : g₁ = g₂)
          (x₁ : A.fiber (CubeCat.face1 L ≫ g₁)) (x₂ : A.fiber (CubeCat.face1 L ≫ g₂)),
          HEq x₁ x₂ → HEq (cA.revFill g₁ x₁) (cA.revFill g₂ x₂) := by
        rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      exact hrev_cong _ _ hlift_eq _ _ ((cast_heq _ _).trans ((cast_heq _ _).trans (ha.trans (cast_heq _ _).symm)))
    have hφ_eq : Face.subst (σ ≫ f) φ = Face.subst σ (Face.subst f φ) := by
      rw [Face.subst_comp]; rfl
    have hcomp_cong : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ I) (hg : g₁ = g₂)
        (a₁' : A.fiber g₁) (a₂' : A.fiber g₂) (ha' : HEq a₁' a₂')
        (φ₁ φ₂ : Face L.dim) (hφ : φ₁ = φ₂)
        (t₁ : DepTube B g₁ a₁' φ₁) (t₂ : DepTube B g₂ a₂' φ₂) (ht : HEq t₁ t₂)
        (x₁ : B.fiber (CubeCat.face0 L ≫ g₁) (A.restr (CubeCat.face0 L) g₁ a₁'))
        (x₂ : B.fiber (CubeCat.face0 L ≫ g₂) (A.restr (CubeCat.face0 L) g₂ a₂')) (hx : HEq x₁ x₂)
        h₁ h₂, HEq (cB.comp g₁ a₁' φ₁ t₁ x₁ h₁) (cB.comp g₂ a₂' φ₂ t₂ x₂ h₂) := by
      rintro _ _ rfl _ _ ha' _ _ rfl _ _ ht _ _ hx _ _
      cases eq_of_heq ha'; cases eq_of_heq ht; cases eq_of_heq hx; rfl
    refine hcomp_cong _ _ hlift_eq _ _ ha_line_heq _ _ hφ_eq _ _ ?_ _ _ ?_ _ _
    · have htube : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ I) (hg : g₁ = g₂)
          (a₁' : A.fiber g₁) (a₂' : A.fiber g₂) (ha' : HEq a₁' a₂')
          (φ₁ φ₂ : Face L.dim) (hφ : φ₁ = φ₂)
          (t₁ : DepTube B g₁ a₁' φ₁) (t₂ : DepTube B g₂ a₂' φ₂),
          (∀ {M} (τ : M ⟶ CubeCat.prod L CubeCat.one)
            (h₁ : (Face.subst (CubeCat.wk L) φ₁).holds τ) (h₂ : (Face.subst (CubeCat.wk L) φ₂).holds τ),
            HEq (t₁.val τ h₁) (t₂.val τ h₂)) → HEq t₁ t₂ := by
        rintro _ _ rfl _ _ ha' _ _ rfl t₁ t₂ hv
        cases eq_of_heq ha'
        exact heq_of_eq (DepPartialElem.ext fun τ hτ => eq_of_heq (hv τ hτ hτ))
      refine htube _ _ hlift_eq _ _ ha_line_heq _ _ hφ_eq _ _ fun {M} τ h₁ h₂ => ?_
      dsimp only [Tube.pull]
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have hfn_eq : ∀ (ρ₁ ρ₂ : M ⟶ CubeCat.prod J CubeCat.one) (hρ : ρ₁ = ρ₂)
          (h₁' : (Face.subst (CubeCat.wk J) φ).holds ρ₁) (h₂' : (Face.subst (CubeCat.wk J) φ).holds ρ₂)
          (x₁ : A.fiber (𝟙 M ≫ ρ₁ ≫ g)) (x₂ : A.fiber (𝟙 M ≫ ρ₂ ≫ g)),
          HEq x₁ x₂ → HEq ((u.val ρ₁ h₁').1 (𝟙 M) x₁) ((u.val ρ₂ h₂').1 (𝟙 M) x₂) := by
        rintro _ _ rfl _ _ _ _ hx; cases eq_of_heq hx; rfl
      refine hfn_eq (τ ≫ cubeLift (σ ≫ f)) ((τ ≫ cubeLift σ) ≫ cubeLift f)
        (by rw [Category.assoc, cubeLift_comp]) _ _ _ _ ?_
      · refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
        have h2 : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ I) (hg : g₁ = g₂)
            (x₁ : A.fiber g₁) (x₂ : A.fiber g₂), HEq x₁ x₂ →
            HEq (A.restr τ g₁ x₁) (A.restr τ g₂ x₂) := by
          rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
        exact h2 _ _ hlift_eq _ _ ha_line_heq
    · -- Base equality
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have hsub_val : ∀ (g₁ g₂ : K ⟶ I) (hg : g₁ = g₂) (x : (pshPiFam A B).fiber g₁)
          (y₁ : A.fiber (σ ≫ g₁)) (y₂ : A.fiber (σ ≫ g₂)),
          HEq y₁ y₂ → HEq (x.1 σ y₁) ((cast (congrArg (pshPiFam A B).fiber hg) x).1 σ y₂) := by
        rintro _ _ rfl x _ _ hy; cases eq_of_heq hy; rfl
      let y₁ : A.fiber (σ ≫ f ≫ CubeCat.face0 J ≫ g) :=
        cast (congrArg A.fiber (Category.assoc σ f (CubeCat.face0 J ≫ g)))
          (cast (congrArg A.fiber (by rw [← Category.assoc, face0_cubeLift, Category.assoc]))
            (A.restr (CubeCat.face0 L) (cubeLift (σ ≫ f) ≫ g)
              (cA.revFill (cubeLift (σ ≫ f) ≫ g)
                (cast (congrArg A.fiber (by rw [← Category.assoc, ← face1_cubeLift, Category.assoc]))
                  (cast (congrArg A.fiber (Category.assoc σ f (CubeCat.face1 J ≫ g)).symm) a₁)))))
      refine (?_ : HEq _ _).trans
        (hsub_val (f ≫ CubeCat.face0 J ≫ g) (CubeCat.face0 K ≫ cubeLift f ≫ g)
          (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc])
          ((pshPiFam A B).restr f (CubeCat.face0 J ≫ g) fn₀) y₁ _ ?_)
      · dsimp only [pshPiFam]
        refine (?_ : HEq _ _).trans (cast_heq _ _).symm
        have h2 : ∀ (x₁ x₂ : A.fiber ((σ ≫ f) ≫ CubeCat.face0 J ≫ g)),
            HEq x₁ x₂ → HEq (fn₀.1 (σ ≫ f) x₁) (fn₀.1 (σ ≫ f) x₂) := by
          rintro _ _ hx; cases eq_of_heq hx; rfl
        exact h2 _ _ ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
      · refine (cast_heq _ _).trans ((cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm))
        have h3 : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ I) (hg : g₁ = g₂)
            (x₁ : A.fiber g₁) (x₂ : A.fiber g₂), HEq x₁ x₂ →
            HEq (A.restr (CubeCat.face0 L) g₁ x₁) (A.restr (CubeCat.face0 L) g₂ x₂) := by
          rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
        exact h3 _ _ hlift_eq _ _ ha_line_heq

/-- Fibrant dependent product family `fibPiFam A B : FibFam I`. -/
def fibPiFam {I : CubeCat} (A : FibFam.{u} I) (B : DepFibFam.{u} A) : FibFam.{u} I where
  fam := pshPiFam A.fam B.fam
  comp := pshPiFam_comp A.comp B.comp

end Cubical

end
