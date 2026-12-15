import HoTTLean.Cubical.CubicalSuspension
import HoTTLean.Cubical.StrictUnivalence

/-!
# Semantic Verification of Cubical Higher Inductive Types (`S¹`, `ΣA`, `S²`)

Directly exercises the M4.7 Kan-fibrant cubical HITs built via ω-compact CCHM
fibrant replacement (`FaceCompact`, `FibrantReplacement`, `CubicalCircle`,
`CubicalSuspension`):
1. **The Cubical Circle `cubicalS1 : FibFam.{0} CubeCat.zero`**:
   - `cubicalS1Base`, `cubicalS1Loop`, `cubicalS1LoopPath`, `cubicalS1LoopSwan`,
   - Universe-polymorphic `cubicalS1Rec` into `univFibFam.{0} CubeCat.zero` mapping
     `base ↦ Bool` and `loop ↦ strictUaPath boolNotEquiv` (the **double cover of `S¹`**!),
     with strict `cubicalS1Rec_base` and `cubicalS1Rec_loop` β-rules,
   - Dependent `cubicalS1Ind` with strict `cubicalS1Ind_base` and `cubicalS1Ind_loop` β-rules.
2. **The Cubical 2-Sphere `cubicalS2 := cubicalSusp cubicalS1.fam`**:
   - A genuine 2-dimensional HIT (invisible to 1-truncated groupoid/set models!),
   - Generating 2-cell `cubicalS2Surface` with all 4 exact boundary equations,
   - Non-dependent `cubicalSuspRec` out of `cubicalS2` with strict `north`/`south`/`merid` β-rules.
-/

noncomputable section

open CategoryTheory Opposite
open Cubical

namespace CubicalHITsTest

/-! ## 1. Double Cover of `S¹` via `cubicalS1Rec` + `strictUaPath` -/

/-- Discrete fibrant family of Booleans over `CubeCat.zero`. -/
def boolFibZero : FibFam.{0} CubeCat.zero :=
  FibFam.ofDiscrete Bool CubeCat.zero

/-- Boolean negation equivalence `Bool ≃ Bool`. -/
def boolNotEquivLean : Bool ≃ Bool where
  toFun := (!·)
  invFun := (!·)
  left_inv b := by cases b <;> rfl
  right_inv b := by cases b <;> rfl

/-- Boolean negation as a `CubicalEquiv boolFibZero boolFibZero`. -/
def boolNotEquiv : CubicalEquiv boolFibZero boolFibZero :=
  CubicalEquiv.ofDiscreteEquiv boolNotEquivLean CubeCat.zero

/-- The **double cover of `S¹`** (`S¹ → Type 0`, `base ↦ Bool`, `loop ↦ ua(boolNot)`)
    constructed directly in `cSet` via `cubicalS1Rec` into `univFibFam.{0} CubeCat.zero`! -/
def doubleCover {J : CubeCat} (f : J ⟶ CubeCat.zero)
    (x : (cubicalS1.pull (CubeCat.toZero CubeCat.zero)).fam.fiber f) :
    (univFibFam.{0} CubeCat.zero).fam.fiber f :=
  cubicalS1Rec (univFibFam.{0} CubeCat.zero)
    boolFibZero
    (strictUaPath boolNotEquiv)
    f x

/-- Strict β-rule: `doubleCover base = Bool` on the nose! -/
theorem doubleCover_base :
    doubleCover (𝟙 CubeCat.zero) cubicalS1Base = boolFibZero :=
  cubicalS1Rec_base (univFibFam.{0} CubeCat.zero) boolFibZero (strictUaPath boolNotEquiv)

/-- Strict β-rule: `doubleCover (loop i) = strictUaFam boolNotEquiv` on the nose! -/
theorem doubleCover_loop :
    HEq (doubleCover (CubeCat.wk CubeCat.zero) (cubicalS1Loop (CubeCat.snd CubeCat.zero CubeCat.one 0)))
      (strictUaPath boolNotEquiv).1 :=
  cubicalS1Rec_loop (univFibFam.{0} CubeCat.zero) boolFibZero (strictUaPath boolNotEquiv)

/-! ## 2. Dependent Elimination `cubicalS1Ind` Witness -/

/-- Constant dependent fibrant family `Bool` over `cubicalS1`. -/
def constBoolDep : DepFibFam.{0} (cubicalS1.pull (CubeCat.toZero CubeCat.zero)) where
  fam :=
    { fiber := fun _ _ => Bool
      restr := fun _ _ _ b => b
      restr_id := fun _ _ _ => HEq.rfl
      restr_comp := fun _ _ _ _ _ => HEq.rfl }
  comp :=
    { comp := fun _ _ _ _ b₀ _ => b₀
      comp_face := fun {J} g a φ u b₀ hagree {K} σ hσ => by
        have h0 : b₀ = u.at0 σ hσ := eq_of_heq (hagree σ hσ)
        have hcl : (Face.subst (CubeCat.wk J) φ).holds (cubeLift σ) := by
          rw [Face.holds_subst_iff, cubeLift_wk]
          exact Face.holds_comp (CubeCat.wk K) hσ
        have hn0 : u.val (cubeLift σ) hcl = u.at0 σ hσ := by
          have h1 : u.val (cubeLift σ) hcl = u.val (CubeCat.face0 K ≫ cubeLift σ) (by
            rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc, CubeCat.face0_wk, Category.id_comp]; exact hσ) :=
            eq_of_heq (u.nat (CubeCat.face0 K) (cubeLift σ) hcl)
          refine h1.trans (eq_of_heq ?_)
          have heq : ∀ (τ₁ τ₂ : K ⟶ CubeCat.prod J CubeCat.one) (_ : τ₁ = τ₂)
              (h₁ : (Face.subst (CubeCat.wk J) φ).holds τ₁) (h₂ : (Face.subst (CubeCat.wk J) φ).holds τ₂),
              HEq (u.val τ₁ h₁) (u.val τ₂ h₂) := by rintro _ _ rfl _ _; rfl
          exact heq _ _ (face0_cubeLift σ) _ _
        have hn1 : u.val (cubeLift σ) hcl = u.at1 σ hσ := by
          have h1 : u.val (cubeLift σ) hcl = u.val (CubeCat.face1 K ≫ cubeLift σ) (by
            rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc, CubeCat.face1_wk, Category.id_comp]; exact hσ) :=
            eq_of_heq (u.nat (CubeCat.face1 K) (cubeLift σ) hcl)
          refine h1.trans (eq_of_heq ?_)
          have heq : ∀ (τ₁ τ₂ : K ⟶ CubeCat.prod J CubeCat.one) (_ : τ₁ = τ₂)
              (h₁ : (Face.subst (CubeCat.wk J) φ).holds τ₁) (h₂ : (Face.subst (CubeCat.wk J) φ).holds τ₂),
              HEq (u.val τ₁ h₁) (u.val τ₂ h₂) := by rintro _ _ rfl _ _; rfl
          exact heq _ _ (face1_cubeLift σ) _ _
        exact heq_of_eq (h0.trans (hn0.symm.trans hn1))
      comp_natural := fun _ _ _ _ _ _ _ _ hb₀ _ => hb₀.symm }

/-- Dependent section of `constBoolDep` over `cubicalS1` sending `base ↦ true` and `loop ↦ refl`. -/
def constTrueSection {J : CubeCat} (f : J ⟶ CubeCat.zero)
    (x : (cubicalS1.pull (CubeCat.toZero CubeCat.zero)).fam.fiber f) :
    constBoolDep.fam.fiber f x :=
  cubicalS1Ind constBoolDep true true HEq.rfl HEq.rfl f x

theorem constTrueSection_base :
    constTrueSection (𝟙 CubeCat.zero) cubicalS1Base = true :=
  cubicalS1Ind_base constBoolDep true true HEq.rfl HEq.rfl

theorem constTrueSection_loop :
    constTrueSection (CubeCat.wk CubeCat.zero) (cubicalS1Loop (CubeCat.snd CubeCat.zero CubeCat.one 0)) =
      true :=
  cubicalS1Ind_loop constBoolDep true true HEq.rfl HEq.rfl

/-! ## 3. The Cubical 2-Sphere `cubicalS2 := cubicalSusp cubicalS1.fam` -/

/-- The generating 2-surface of `S²` over the 2-cube `I² = 2` has all 4 exact boundary faces! -/
def s2Square : cubicalS2.fam.fiber (CubeCat.toZero (CubeCat.mk 2)) :=
  cubicalS2Surface (FreeDM.var ⟨0, Nat.zero_lt_two⟩) (FreeDM.var ⟨1, Nat.one_lt_two⟩)

theorem s2_surface_boundaries {J : CubeCat} (r₁ r₂ : FreeDM J.dim) :
    cubicalS2Surface (f := CubeCat.toZero J) r₁ FreeDM.bot = cubicalS2North ∧
    cubicalS2Surface (f := CubeCat.toZero J) r₁ FreeDM.top = cubicalS2South ∧
    cubicalS2Surface (f := CubeCat.toZero J) FreeDM.bot r₂ = cubicalS2Merid cubicalS1Base r₂ ∧
    cubicalS2Surface (f := CubeCat.toZero J) FreeDM.top r₂ = cubicalS2Merid cubicalS1Base r₂ :=
  ⟨cubicalS2Surface_bot_r r₁, cubicalS2Surface_top_r r₁,
   cubicalS2Surface_bot_l r₂, cubicalS2Surface_top_l r₂⟩

/-- Constant suspension eliminator out of `cubicalS2` into `boolFibZero` sending both poles to `true`. -/
def s2ConstTrue {J : CubeCat} (f : J ⟶ CubeCat.zero)
    (x : (cubicalS2.pull (CubeCat.toZero CubeCat.zero)).fam.fiber f) :
    boolFibZero.fam.fiber f :=
  cubicalSuspRec (A := cubicalS1.fam) boolFibZero
    true true
    (fun _ _ => ⟨true, HEq.rfl, HEq.rfl⟩)
    (fun _ _ _ => rfl)
    f x

theorem s2ConstTrue_north :
    s2ConstTrue (𝟙 CubeCat.zero) cubicalS2North = true :=
  cubicalSuspRec_north (A := cubicalS1.fam) boolFibZero true true _ _

theorem s2ConstTrue_south :
    s2ConstTrue (𝟙 CubeCat.zero) cubicalS2South = true :=
  cubicalSuspRec_south (A := cubicalS1.fam) boolFibZero true true _ _

theorem s2ConstTrue_surface {J : CubeCat} (r₁ r₂ : FreeDM J.dim) :
    s2ConstTrue (CubeCat.toZero J) (cubicalS2Surface r₁ r₂) = true :=
  eq_of_heq (cubicalSuspRec_merid (A := cubicalS1.fam) boolFibZero true true _ _
    (CubeCat.toZero J) (cubicalS1Loop r₁) r₂)

end CubicalHITsTest

end
