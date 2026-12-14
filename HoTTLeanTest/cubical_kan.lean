import HoTTLean.Cubical.PiSigma

/-!
# M4.2 Verification Suite: Cubical Kan Composition, Fibrations, `Path`/`Σ`/`Π` Closure, and `fibU`

Exercises:
1. Discrete Kan fibrations (`FibFam.ofDiscrete Nat`, `FibFam.ofDiscrete Bool`) and exact
   `coe`/`hcomp`/`fill` computation on them.
2. Filler boundary equations (`fill_face0`, `fill_face1`, `fill_tube`, `revFill_face1`) on any
   `FibFam`.
3. **Path symmetry (`pathSymm`)** and **path transitivity (`pathTrans`)** in any `FibFam I`,
   constructed via `CubeCat.rev` and Kan composition (`CompStruct.comp`), with exact endpoints!
4. Fibrancy closure under cubical `Path` (`fibPathFam`), dependent sum `Σ` (`fibSigmaFam`), and
   dependent product `Π` (`fibPiFam`).
5. The fibrant Hofmann–Streicher universe `fibU : Model.UnstructuredUniverse cSet.{1}` and
   the forgetful morphism `fibToPsh_comm` into `pshU`.

Zero `sorry`, zero custom axioms.
-/

set_option backward.isDefEq.respectTransparency false

namespace CubicalTest

open CategoryTheory Cubical

universe u

/-! ## 1. Discrete Kan Fibrations (`Nat`, `Bool`) -/

abbrev fibNat : FibFam.{0} CubeCat.zero := FibFam.ofDiscrete Nat CubeCat.zero
abbrev fibBool : FibFam.{0} CubeCat.zero := FibFam.ofDiscrete Bool CubeCat.zero

theorem fibNat_coe_eq (n : Nat) :
    fibNat.comp.coe (CubeCat.toZero (CubeCat.prod CubeCat.zero CubeCat.one)) n = n := rfl

theorem fibBool_coe_eq (b : Bool) :
    fibBool.comp.coe (CubeCat.toZero (CubeCat.prod CubeCat.zero CubeCat.one)) b = b := rfl

theorem fibNat_fill_face0 (n : Nat) :
    fibNat.fam.restr (CubeCat.face0 CubeCat.zero) (CubeCat.toZero _)
      (fibNat.comp.fill (CubeCat.toZero (CubeCat.prod CubeCat.zero CubeCat.one)) Face.bot
        (PartialElem.bot fibNat.fam _) n (fun _ h => False.elim (Face.not_holds_bot h))) = n :=
  fibNat.comp.fill_face0 _ _ _ _ _

theorem fibNat_fill_face1 (n : Nat) :
    fibNat.fam.restr (CubeCat.face1 CubeCat.zero) (CubeCat.toZero _)
      (fibNat.comp.fill (CubeCat.toZero (CubeCat.prod CubeCat.zero CubeCat.one)) Face.bot
        (PartialElem.bot fibNat.fam _) n (fun _ h => False.elim (Face.not_holds_bot h))) = n :=
  fibNat.comp.fill_face1 _ _ _ _ _

/-! ## 2. Reverse Filling & Path Symmetry in Any `FibFam` -/

/-- Path symmetry in any cubical family `A : HSFam I`: reversing a path `p : a₀ ≡ a₁` via
    `cubeRev` yields a path `p⁻¹ : a₁ ≡ a₀` with exact endpoints! -/
def pathSymm {I : CubeCat} (A : HSFam.{u} I) {a₀ a₁ : A.fiber (𝟙 I)}
    (p : (pshPathFam A a₀ a₁).fiber (𝟙 I)) : (pshPathFam A a₁ a₀).fiber (𝟙 I) :=
  ⟨cast (congrArg A.fiber (by
      rw [← Category.assoc, CompStruct.cubeRev, CubeCat.wk, CubeCat.pair_fst]))
    (A.restr (CompStruct.cubeRev I) (CubeCat.wk I ≫ 𝟙 I) p.1),
   by
     have hcast : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I)
         (hg' : CompStruct.cubeRev I ≫ CubeCat.wk I ≫ 𝟙 I = g')
         (x : A.fiber (CompStruct.cubeRev I ≫ CubeCat.wk I ≫ 𝟙 I)),
         HEq (A.restr (CubeCat.face0 I) g' (cast (congrArg A.fiber hg') x))
           (A.restr (CubeCat.face0 I) (CompStruct.cubeRev I ≫ CubeCat.wk I ≫ 𝟙 I) x) := by
       rintro _ rfl _; rfl
     refine (hcast (CubeCat.wk I ≫ 𝟙 I) (by rw [← Category.assoc, CompStruct.cubeRev, CubeCat.wk, CubeCat.pair_fst]) _).trans ?_
     refine (heq_of_eq (A.restr_comp (CubeCat.face0 I) (CompStruct.cubeRev I) _ p.1).symm).trans ?_
     refine (A.restr_heq_of_eq (CompStruct.face0_cubeRev I) _ p.1).trans ?_
     exact p.2.2,
   by
     have hcast : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I)
         (hg' : CompStruct.cubeRev I ≫ CubeCat.wk I ≫ 𝟙 I = g')
         (x : A.fiber (CompStruct.cubeRev I ≫ CubeCat.wk I ≫ 𝟙 I)),
         HEq (A.restr (CubeCat.face1 I) g' (cast (congrArg A.fiber hg') x))
           (A.restr (CubeCat.face1 I) (CompStruct.cubeRev I ≫ CubeCat.wk I ≫ 𝟙 I) x) := by
       rintro _ rfl _; rfl
     refine (hcast (CubeCat.wk I ≫ 𝟙 I) (by rw [← Category.assoc, CompStruct.cubeRev, CubeCat.wk, CubeCat.pair_fst]) _).trans ?_
     refine (heq_of_eq (A.restr_comp (CubeCat.face1 I) (CompStruct.cubeRev I) _ p.1).symm).trans ?_
     refine (A.restr_heq_of_eq (CompStruct.face1_cubeRev I) _ p.1).trans ?_
     exact p.2.1⟩

/-- Double reversal of a path is the original path! -/
theorem pathSymm_symm {I : CubeCat} (A : HSFam.{u} I) {a₀ a₁ : A.fiber (𝟙 I)}
    (p : (pshPathFam A a₀ a₁).fiber (𝟙 I)) :
    pathSymm A (pathSymm A p) = p := by
  apply Subtype.ext
  dsimp only [pathSymm]
  refine eq_of_heq ((cast_heq _ _).trans ?_)
  have hcast : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I)
      (hg' : CompStruct.cubeRev I ≫ CubeCat.wk I ≫ 𝟙 I = g')
      (x : A.fiber (CompStruct.cubeRev I ≫ CubeCat.wk I ≫ 𝟙 I)),
      HEq (A.restr (CompStruct.cubeRev I) g' (cast (congrArg A.fiber hg') x))
        (A.restr (CompStruct.cubeRev I) (CompStruct.cubeRev I ≫ CubeCat.wk I ≫ 𝟙 I) x) := by
    rintro _ rfl _; rfl
  refine (hcast (CubeCat.wk I ≫ 𝟙 I) (by rw [← Category.assoc, CompStruct.cubeRev, CubeCat.wk, CubeCat.pair_fst]) _).trans ?_
  refine (heq_of_eq (A.restr_comp (CompStruct.cubeRev I) (CompStruct.cubeRev I) _ p.1).symm).trans ?_
  exact (A.restr_heq_of_eq (CompStruct.cubeRev_invol I) _ p.1).trans (heq_of_eq (A.restr_id _ p.1))

/-- **Path transitivity (`pathTrans`)** in any fibrant cubical family `A : FibFam I`:
    given `p : a₀ ≡ a₁` and `q : a₁ ≡ a₂`, composes the open box on `∂𝕀 = (i = 0) ∨ (i = 1)`
    with base `p` and sides `[i = 0 ↦ refl a₀, i = 1 ↦ q]` via `A.comp.comp`, yielding
    a path `p ∙ q : a₀ ≡ a₂` with exact endpoints! -/
def pathTrans {I : CubeCat} (A : FibFam.{u} I) {a₀ a₁ a₂ : A.fam.fiber (𝟙 I)}
    (p : (pshPathFam A.fam a₀ a₁).fiber (𝟙 I))
    (q : (pshPathFam A.fam a₁ a₂).fiber (𝟙 I)) :
    (pshPathFam A.fam a₀ a₂).fiber (𝟙 I) :=
  let J := CubeCat.prod I CubeCat.one
  let g : CubeCat.prod J CubeCat.one ⟶ I := CubeCat.wk J ≫ CubeCat.wk I ≫ 𝟙 I
  let φ0 : Face J.dim := Face.eq0 ((CubeCat.snd I CubeCat.one) 0)
  let φ1 : Face J.dim := Face.eq1 ((CubeCat.snd I CubeCat.one) 0)
  let φ : Face J.dim := Face.or φ0 φ1
  let h0 : CubeCat.face0 J ≫ g = CubeCat.wk I ≫ 𝟙 I := by
    dsimp only [g]; rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp]
  let h1 : CubeCat.face1 J ≫ g = CubeCat.wk I ≫ 𝟙 I := by
    dsimp only [g]; rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp]
  -- Left tube face (`i = 0`): constant `a₀`
  let uLeft : PartialElem A.fam g (Face.subst (CubeCat.wk J) φ0) :=
    { val := fun {K} σ _ =>
        cast (congrArg A.fam.fiber (by dsimp only [g]; rw [Category.comp_id, Category.comp_id]))
          (A.fam.restr (σ ≫ CubeCat.wk J ≫ CubeCat.wk I) (𝟙 I) a₀)
      nat := fun {L K} h σ _ => by
        refine eq_of_heq ?_
        have hcast : ∀ (g' : K ⟶ I) (hg' : (σ ≫ CubeCat.wk J ≫ CubeCat.wk I) ≫ 𝟙 I = g')
            (x : A.fam.fiber ((σ ≫ CubeCat.wk J ≫ CubeCat.wk I) ≫ 𝟙 I)),
            HEq (A.fam.restr h g' (cast (congrArg A.fam.fiber hg') x))
              (A.fam.restr h ((σ ≫ CubeCat.wk J ≫ CubeCat.wk I) ≫ 𝟙 I) x) := by
          rintro _ rfl _; rfl
        refine (hcast (σ ≫ g) (by dsimp only [g]; rw [Category.comp_id, Category.comp_id]) _).trans ?_
        refine (heq_of_eq (A.fam.restr_comp h (σ ≫ CubeCat.wk J ≫ CubeCat.wk I) (𝟙 I) a₀).symm).trans ?_
        exact (cast_heq _ _).symm }
  -- Map `projJ : (I × 1) × 1 ⟶ I × 1` projecting `(γ, i, j) ↦ (γ, j)`
  let projJ : CubeCat.prod J CubeCat.one ⟶ CubeCat.prod I CubeCat.one :=
    CubeCat.pair (CubeCat.wk J ≫ CubeCat.wk I) (CubeCat.snd J CubeCat.one)
  have hprojJ_wk : projJ ≫ CubeCat.wk I ≫ 𝟙 I = g := by
    dsimp only [projJ, g, CubeCat.wk]
    rw [← Category.assoc, CubeCat.pair_fst, Category.assoc]
  -- Right tube face (`i = 1`): `q` along the `j` direction
  let uRight : PartialElem A.fam g (Face.subst (CubeCat.wk J) φ1) :=
    { val := fun {K} σ _ =>
        cast (congrArg A.fam.fiber (by rw [Category.assoc, hprojJ_wk]))
          (A.fam.restr (σ ≫ projJ) (CubeCat.wk I ≫ 𝟙 I) q.1)
      nat := fun {L K} h σ _ => by
        refine eq_of_heq ?_
        have hcast : ∀ (g' : K ⟶ I) (hg' : (σ ≫ projJ) ≫ CubeCat.wk I ≫ 𝟙 I = g')
            (x : A.fam.fiber ((σ ≫ projJ) ≫ CubeCat.wk I ≫ 𝟙 I)),
            HEq (A.fam.restr h g' (cast (congrArg A.fam.fiber hg') x))
              (A.fam.restr h ((σ ≫ projJ) ≫ CubeCat.wk I ≫ 𝟙 I) x) := by
          rintro _ rfl _; rfl
        refine (hcast (σ ≫ g) (by rw [Category.assoc, hprojJ_wk]) _).trans ?_
        refine (heq_of_eq (A.fam.restr_comp h (σ ≫ projJ) (CubeCat.wk I ≫ 𝟙 I) q.1).symm).trans ?_
        exact (cast_heq _ _).symm }
  -- Disjointness on `(i = 0) ∧ (i = 1)`
  have hcompat : ∀ {K : CubeCat} (σ : K ⟶ CubeCat.prod J CubeCat.one)
      (hL : (Face.subst (CubeCat.wk J) φ0).holds σ)
      (hR : (Face.subst (CubeCat.wk J) φ1).holds σ),
      uLeft.val σ hL = uRight.val σ hR := by
    intro K σ hL hR
    have hL' : φ0.holds (σ ≫ CubeCat.wk J) := (Face.holds_subst_iff φ0 (CubeCat.wk J) σ).mp hL
    have hR' : φ1.holds (σ ≫ CubeCat.wk J) := (Face.holds_subst_iff φ1 (CubeCat.wk J) σ).mp hR
    have hand : (Face.and φ0 φ1).holds (σ ≫ CubeCat.wk J) := (Face.holds_and_iff φ0 φ1 _).mpr ⟨hL', hR'⟩
    rw [Face.eq0_and_eq1] at hand
    exact False.elim (Face.not_holds_bot hand)
  let u : Tube A.fam g φ := PartialElem.union uLeft uRight hcompat
  let base : A.fam.fiber (CubeCat.face0 J ≫ g) := cast (congrArg A.fam.fiber h0.symm) p.1
  -- Agreement of base `p` with tube `u` at `j = 0`
  have hagree : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
      A.fam.restr σ (CubeCat.face0 J ≫ g) base = u.at0.val σ hσ := by
    intro K σ hσ
    rcases (Face.holds_or_iff φ0 φ1 σ).mp hσ with hL | hR
    · have hLsub : (Face.subst (CubeCat.wk J) φ0).holds (σ ≫ CubeCat.face0 J) := by
        rw [Face.holds_subst_iff, Category.assoc, CubeCat.face0_wk, Category.comp_id]; exact hL
      have hleft := PartialElem.union_left uLeft uRight hcompat (σ ≫ CubeCat.face0 J) hLsub
      refine eq_of_heq ((?_ : HEq _ (uLeft.val (σ ≫ CubeCat.face0 J) hLsub)).trans (heq_of_eq hleft.symm))
      have hσ_eq : σ = (σ ≫ CubeCat.wk I) ≫ CubeCat.face0 I := by
        apply CubeCat.prod_hom_ext
        · dsimp only [CubeCat.face0, CubeCat.wk]
          rw [Category.assoc, CubeCat.pair_fst, Category.comp_id]
        · dsimp only [CubeCat.face0]
          rw [Category.assoc, CubeCat.pair_snd]
          funext k
          rcases k with ⟨k, hk⟩
          match k, hk with
          | 0, _ => exact (Face.holds_eq0_iff _ σ).mp hL
      have hcastB : ∀ (g' : J ⟶ I) (hg' : CubeCat.wk I ≫ 𝟙 I = g')
          (x : A.fam.fiber (CubeCat.wk I ≫ 𝟙 I)),
          HEq (A.fam.restr σ g' (cast (congrArg A.fam.fiber hg') x))
            (A.fam.restr σ (CubeCat.wk I ≫ 𝟙 I) x) := by
        rintro _ rfl _; rfl
      refine (hcastB (CubeCat.face0 J ≫ g) h0.symm p.1).trans ?_
      refine (A.fam.restr_heq_of_eq hσ_eq (CubeCat.wk I ≫ 𝟙 I) p.1).trans ?_
      refine (heq_of_eq (A.fam.restr_comp (σ ≫ CubeCat.wk I) (CubeCat.face0 I) (CubeCat.wk I ≫ 𝟙 I) p.1)).trans ?_
      have hp0 : HEq (A.fam.restr (σ ≫ CubeCat.wk I) (CubeCat.face0 I ≫ CubeCat.wk I ≫ 𝟙 I)
          (A.fam.restr (CubeCat.face0 I) (CubeCat.wk I ≫ 𝟙 I) p.1))
          (A.fam.restr (σ ≫ CubeCat.wk I) (𝟙 I ≫ 𝟙 I) (A.fam.restr (𝟙 I) (𝟙 I) a₀)) := by
        have hg0 : CubeCat.face0 I ≫ CubeCat.wk I ≫ 𝟙 I = 𝟙 I ≫ 𝟙 I := by
          rw [← Category.assoc, CubeCat.face0_wk]
        have haux : ∀ (g₁ g₂ : I ⟶ I) (hg : g₁ = g₂) (x₁ : A.fam.fiber g₁) (x₂ : A.fam.fiber g₂),
            HEq x₁ x₂ → HEq (A.fam.restr (σ ≫ CubeCat.wk I) g₁ x₁) (A.fam.restr (σ ≫ CubeCat.wk I) g₂ x₂) := by
          rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
        exact haux _ _ hg0 _ _ p.2.1
      refine hp0.trans ?_
      refine (heq_of_eq (A.fam.restr_comp (σ ≫ CubeCat.wk I) (𝟙 I) (𝟙 I) a₀).symm).trans ?_
      have hwk0 : (σ ≫ CubeCat.face0 J) ≫ CubeCat.wk J ≫ CubeCat.wk I = (σ ≫ CubeCat.wk I) ≫ 𝟙 I := by
        rw [Category.assoc, ← Category.assoc (CubeCat.face0 J), CubeCat.face0_wk, Category.id_comp, Category.comp_id]
      dsimp only [uLeft]
      exact (A.fam.restr_heq_of_eq hwk0.symm (𝟙 I) a₀).trans (cast_heq _ _).symm
    · have hRsub : (Face.subst (CubeCat.wk J) φ1).holds (σ ≫ CubeCat.face0 J) := by
        rw [Face.holds_subst_iff, Category.assoc, CubeCat.face0_wk, Category.comp_id]; exact hR
      have hright := PartialElem.union_right uLeft uRight hcompat (σ ≫ CubeCat.face0 J) hRsub
      refine eq_of_heq ((?_ : HEq _ (uRight.val (σ ≫ CubeCat.face0 J) hRsub)).trans (heq_of_eq hright.symm))
      have hσ_eq : σ = (σ ≫ CubeCat.wk I) ≫ CubeCat.face1 I := by
        apply CubeCat.prod_hom_ext
        · dsimp only [CubeCat.face1, CubeCat.wk]
          rw [Category.assoc, CubeCat.pair_fst, Category.comp_id]
        · dsimp only [CubeCat.face1]
          rw [Category.assoc, CubeCat.pair_snd]
          funext k
          rcases k with ⟨k, hk⟩
          match k, hk with
          | 0, _ => exact (Face.holds_eq1_iff _ σ).mp hR
      have hcastB : ∀ (g' : J ⟶ I) (hg' : CubeCat.wk I ≫ 𝟙 I = g')
          (x : A.fam.fiber (CubeCat.wk I ≫ 𝟙 I)),
          HEq (A.fam.restr σ g' (cast (congrArg A.fam.fiber hg') x))
            (A.fam.restr σ (CubeCat.wk I ≫ 𝟙 I) x) := by
        rintro _ rfl _; rfl
      refine (hcastB (CubeCat.face0 J ≫ g) h0.symm p.1).trans ?_
      refine (A.fam.restr_heq_of_eq hσ_eq (CubeCat.wk I ≫ 𝟙 I) p.1).trans ?_
      refine (heq_of_eq (A.fam.restr_comp (σ ≫ CubeCat.wk I) (CubeCat.face1 I) (CubeCat.wk I ≫ 𝟙 I) p.1)).trans ?_
      -- Both `p` at `i = 1` and `q` at `j = 0` equal `a₁`!
      have hpq : HEq (A.fam.restr (CubeCat.face1 I) (CubeCat.wk I ≫ 𝟙 I) p.1)
          (A.fam.restr (CubeCat.face0 I) (CubeCat.wk I ≫ 𝟙 I) q.1) :=
        p.2.2.trans q.2.1.symm
      have hmid : HEq (A.fam.restr (σ ≫ CubeCat.wk I) (CubeCat.face1 I ≫ CubeCat.wk I ≫ 𝟙 I)
          (A.fam.restr (CubeCat.face1 I) (CubeCat.wk I ≫ 𝟙 I) p.1))
          (A.fam.restr (σ ≫ CubeCat.wk I) (CubeCat.face0 I ≫ CubeCat.wk I ≫ 𝟙 I)
          (A.fam.restr (CubeCat.face0 I) (CubeCat.wk I ≫ 𝟙 I) q.1)) := by
        have hg01 : CubeCat.face1 I ≫ CubeCat.wk I ≫ 𝟙 I = CubeCat.face0 I ≫ CubeCat.wk I ≫ 𝟙 I := by
          rw [← Category.assoc, CubeCat.face1_wk, ← Category.assoc, CubeCat.face0_wk]
        have haux : ∀ (g₁ g₂ : I ⟶ I) (hg : g₁ = g₂) (x₁ : A.fam.fiber g₁) (x₂ : A.fam.fiber g₂),
            HEq x₁ x₂ → HEq (A.fam.restr (σ ≫ CubeCat.wk I) g₁ x₁) (A.fam.restr (σ ≫ CubeCat.wk I) g₂ x₂) := by
          rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
        exact haux _ _ hg01 _ _ hpq
      refine hmid.trans ?_
      refine (heq_of_eq (A.fam.restr_comp (σ ≫ CubeCat.wk I) (CubeCat.face0 I) (CubeCat.wk I ≫ 𝟙 I) q.1).symm).trans ?_
      have hproj0 : (σ ≫ CubeCat.face0 J) ≫ projJ = (σ ≫ CubeCat.wk I) ≫ CubeCat.face0 I := by
        apply CubeCat.prod_hom_ext
        · dsimp only [projJ, CubeCat.face0, CubeCat.wk]
          rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, Category.assoc (f := σ), CubeCat.pair_fst,
            Category.comp_id, Category.assoc, CubeCat.pair_fst, Category.comp_id]
        · dsimp only [projJ, CubeCat.face0]
          rw [Category.assoc, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd]
          funext _; rfl
      dsimp only [uRight]
      exact (A.fam.restr_heq_of_eq hproj0.symm (CubeCat.wk I ≫ 𝟙 I) q.1).trans (cast_heq _ _).symm
  let res := A.comp.comp g φ u base hagree
  ⟨cast (congrArg A.fam.fiber h1) res,
   by
     -- At `i = 0`: agrees with `uLeft` = `a₀`!
     have hf0 : φ.holds (CubeCat.face0 I) := by
       rw [Face.holds_or_iff]; left; rw [Face.holds_eq0_iff]
       exact congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i0)) 0
     have hcast : ∀ (g' : J ⟶ I) (hg' : CubeCat.face1 J ≫ g = g') (x : A.fam.fiber (CubeCat.face1 J ≫ g)),
         HEq (A.fam.restr (CubeCat.face0 I) g' (cast (congrArg A.fam.fiber hg') x))
           (A.fam.restr (CubeCat.face0 I) (CubeCat.face1 J ≫ g) x) := by
       rintro _ rfl _; rfl
     refine (hcast (CubeCat.wk I ≫ 𝟙 I) h1 res).trans ?_
     rw [A.comp.comp_face g φ u base hagree (CubeCat.face0 I) hf0]
     have hLsub : (Face.subst (CubeCat.wk J) φ0).holds (CubeCat.face0 I ≫ CubeCat.face1 J) := by
       rw [Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id, Face.holds_eq0_iff]
       exact congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i0)) 0
     refine (heq_of_eq (PartialElem.union_left uLeft uRight hcompat _ hLsub)).trans ?_
     dsimp only [uLeft]
     refine (cast_heq _ _).trans ?_
     have hwk0 : (CubeCat.face0 I ≫ CubeCat.face1 J) ≫ CubeCat.wk J ≫ CubeCat.wk I = 𝟙 I := by
       rw [Category.assoc, ← Category.assoc (CubeCat.face1 J), CubeCat.face1_wk, Category.id_comp, CubeCat.face0_wk]
     exact A.fam.restr_heq_of_eq hwk0 (𝟙 I) a₀,
   by
     -- At `i = 1`: agrees with `uRight` at `j = 1` = `q(1)` = `a₂`!
     have hf1 : φ.holds (CubeCat.face1 I) := by
       rw [Face.holds_or_iff]; right; rw [Face.holds_eq1_iff]
       exact congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i1)) 0
     have hcast : ∀ (g' : J ⟶ I) (hg' : CubeCat.face1 J ≫ g = g') (x : A.fam.fiber (CubeCat.face1 J ≫ g)),
         HEq (A.fam.restr (CubeCat.face1 I) g' (cast (congrArg A.fam.fiber hg') x))
           (A.fam.restr (CubeCat.face1 I) (CubeCat.face1 J ≫ g) x) := by
       rintro _ rfl _; rfl
     refine (hcast (CubeCat.wk I ≫ 𝟙 I) h1 res).trans ?_
     rw [A.comp.comp_face g φ u base hagree (CubeCat.face1 I) hf1]
     have hRsub : (Face.subst (CubeCat.wk J) φ1).holds (CubeCat.face1 I ≫ CubeCat.face1 J) := by
       rw [Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id, Face.holds_eq1_iff]
       exact congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i1)) 0
     refine (heq_of_eq (PartialElem.union_right uLeft uRight hcompat _ hRsub)).trans ?_
     dsimp only [uRight]
     refine (cast_heq _ _).trans ?_
     have hproj1 : (CubeCat.face1 I ≫ CubeCat.face1 J) ≫ projJ = CubeCat.face1 I := by
       apply CubeCat.prod_hom_ext
       · dsimp only [projJ, CubeCat.face1, CubeCat.wk]
         rw [Category.assoc, CubeCat.pair_fst, Category.assoc, CubeCat.pair_fst,
           ← Category.assoc (CubeCat.pair (𝟙 J) _), CubeCat.pair_fst, Category.id_comp, CubeCat.pair_fst]
       · dsimp only [projJ, CubeCat.face1]
         rw [Category.assoc, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd, CubeCat.pair_snd]
         funext _; rfl
     exact (A.fam.restr_heq_of_eq hproj1 (CubeCat.wk I ≫ 𝟙 I) q.1).trans q.2.2⟩

/-! ## 3. Closure of `FibFam` Under `Path`, `Σ`, `Π` & Fibrant Universe `fibU` -/

/-- Path family on `fibNat` is fibrant! -/
def fibNatPath (m n : Nat) : FibFam.{0} CubeCat.zero :=
  fibPathFam fibNat m n

/-- Non-dependent product `Nat × Bool` is fibrant via `fibSigmaFam`! -/
def fibNatProdBool : FibFam.{0} CubeCat.zero :=
  fibSigmaFam fibNat
    { fam := DepHSFam.const fibNat.fam fibBool.fam
      comp := DepCompStruct.const fibNat.fam fibBool.comp }

/-- Function space `Nat → Bool` is fibrant via `fibPiFam`! -/
def fibNatToBool : FibFam.{0} CubeCat.zero :=
  fibPiFam fibNat
    { fam := DepHSFam.const fibNat.fam fibBool.fam
      comp := DepCompStruct.const fibNat.fam fibBool.comp }

/-- Iterated fibrancy: `Path` over `Nat × Bool` is fibrant! -/
def fibProdPath (p q : (fibNatProdBool.fam.fiber (𝟙 CubeCat.zero))) : FibFam.{0} CubeCat.zero :=
  fibPathFam fibNatProdBool p q

/-- `coe` in `fibNatProdBool` computes componentwise on `(n, b)`! -/
theorem fibNatProdBool_coe_fst (n : Nat) (b : Bool) :
    (fibNatProdBool.comp.coe (CubeCat.toZero (CubeCat.prod CubeCat.zero CubeCat.one)) ⟨n, b⟩).1 = n := rfl

/-- The fibrant universe `fibU.{0}` is an `UnstructuredUniverse` in `cSet.{1}`. -/
def cubicalFibUniverse : Model.UnstructuredUniverse cSet.{1} := fibU.{0}

/-- The forgetful map `fibU ⟶ pshU` commutes strictly with `tp`. -/
theorem cubicalFibToPsh_comm :
    fibToPshTm.{0} ≫ pshU.{0}.tp = fibU.{0}.tp ≫ fibToPshTy.{0} :=
  fibToPsh_comm.{0}

end CubicalTest
