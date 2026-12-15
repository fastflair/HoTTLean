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
  fam := DepHSFam.const (cubicalS1.pull (CubeCat.toZero CubeCat.zero)).fam boolFibZero.fam
  comp := DepCompStruct.const (cubicalS1.pull (CubeCat.toZero CubeCat.zero)).fam boolFibZero.comp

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
