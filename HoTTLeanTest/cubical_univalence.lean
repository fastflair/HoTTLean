import HoTTLean.Cubical.Univalence

/-!
# Verification Suite for M4.3: CCHM Glue Types & Cubical Univalence (`fibU`)

Exercises:
1. `Face.forallOne` De Morgan exactness: for `φ := (i ∧ ¬i = 0)` on `0 × 1`,
   `φ` holds at both `i = 0` and `i = 1`, yet `Face.forallOne φ = Face.bot`
   (since `mid ∧ ¬mid = mid ≠ bot` in Kleene 3-valued logic `K3`).
2. `ContrStruct.extend` & `ContrStruct.extend_face` on `FibFam.ofDiscrete PUnit`.
3. `CubicalEquiv.id` and `CubicalEquiv.ofDiscreteEquiv` (`boolNotEquivLean : Bool ≃ Bool`).
4. `fibGlueFam`, `uaFam`, `uaPath : II ⟶ fibU.Ty`, endpoint equivalences `uaAt0Equiv` / `uaAt1Equiv`.
5. **Computational univalence transport**:
   - `uaCoe boolNotEquiv true = false`
   - `uaCoe boolNotEquiv false = true`
   - `uaCoe boolNotEquiv (uaCoe boolNotEquiv b) = b`
   - General cubical β-path `uaCoe_path` with `uaCoe_path_face0` and `uaCoe_path_face1`.
-/

namespace CubicalTest

open CategoryTheory Opposite
open Cubical

universe u

/-! ## 1. De Morgan Exactness of `Face.forallOne` -/

/-- The face `(i ∧ ¬i = 0)` on `0 × 1`. -/
def nonTrivialDeMorganFace : Face (CubeCat.prod CubeCat.zero CubeCat.one).dim :=
  Face.eq0 (FreeDM.inf (CubeCat.snd CubeCat.zero CubeCat.one 0)
    (FreeDM.inv (CubeCat.snd CubeCat.zero CubeCat.one 0)))

theorem nonTrivialDeMorganFace_holds_face0 :
    nonTrivialDeMorganFace.holds (CubeCat.face0 CubeCat.zero) := by
  rw [nonTrivialDeMorganFace, Face.holds_eq0_iff]
  change FreeDM.inf FreeDM.bot (FreeDM.inv FreeDM.bot) = FreeDM.bot
  rw [FreeDM.bot_inf]

theorem nonTrivialDeMorganFace_holds_face1 :
    nonTrivialDeMorganFace.holds (CubeCat.face1 CubeCat.zero) := by
  rw [nonTrivialDeMorganFace, Face.holds_eq0_iff]
  change FreeDM.inf FreeDM.top (FreeDM.inv FreeDM.top) = FreeDM.bot
  rw [FreeDM.inv_top, FreeDM.inf_bot]

/-- Although `i ∧ ¬i = 0` holds at both `i = 0` and `i = 1`, `∀ i. (i ∧ ¬i = 0)` is `Face.bot`! -/
theorem nonTrivialDeMorganFace_forallOne_eq_bot :
    Face.forallOne nonTrivialDeMorganFace = Face.bot := by
  ext ρ
  rfl

/-! ## 2. Contractible Extension (`ContrStruct.extend`) -/

/-- `FibFam.ofDiscrete PUnit` is contractible. -/
def punitContr (I : CubeCat) : ContrStruct (FibFam.ofDiscrete PUnit.{1} I) where
  center := PUnit.unit
  contr _ _ := PUnit.unit
  contr_face0 _ _ := HEq.rfl
  contr_face1 _ _ := HEq.rfl
  contr_natural _ _ _ := HEq.rfl

theorem punitContr_extend_eq (I : CubeCat) (φ : Face I.dim)
    (u : PartialElem (FibFam.ofDiscrete PUnit.{1} I).fam (𝟙 I) φ) :
    (punitContr I).extend u = PUnit.unit := rfl

theorem punitContr_extend_face (I : CubeCat) (φ : Face I.dim)
    (u : PartialElem (FibFam.ofDiscrete PUnit.{1} I).fam (𝟙 I) φ)
    {K : CubeCat} (σ : K ⟶ I) (hσ : φ.holds σ) :
    (FibFam.ofDiscrete PUnit.{1} I).fam.restr σ (𝟙 I) ((punitContr I).extend u) =
      u.val σ hσ :=
  (punitContr I).extend_face u σ hσ

/-! ## 3. Cubical Univalence for `Bool.not` in `fibU` -/

/-- The `Bool` negation equivalence `not : Bool ≃ Bool`. -/
def boolNotEquivLean : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

/-- Lifted cubical equivalence `boolNot : Bool ≃ Bool` over `CubeCat.zero`. -/
noncomputable def boolNotEquiv :
    CubicalEquiv (FibFam.ofDiscrete Bool CubeCat.zero) (FibFam.ofDiscrete Bool CubeCat.zero) :=
  CubicalEquiv.ofDiscreteEquiv boolNotEquivLean CubeCat.zero

/-- The univalence fibrant family `ua(not) : FibFam.{0} CubeCat.one`. -/
noncomputable def uaBoolNot : FibFam.{0} (CubeCat.prod CubeCat.zero CubeCat.one) :=
  uaFam boolNotEquiv

/-- The univalence path `ua(not) : II ⟶ fibU.Ty` inside the fibrant universe `fibU`! -/
noncomputable def uaBoolNotPath : II.{1} ⟶ fibU.{0}.Ty :=
  uaPath boolNotEquiv

theorem uaBoolNotPath_at_0 :
    uaBoolNotPath.app (op CubeCat.zero) (ULift.up FreeDM.bot) =
      uaBoolNot.pull (CubeCat.face0 CubeCat.zero) :=
  uaPath_at_i0 boolNotEquiv

theorem uaBoolNotPath_at_1 :
    uaBoolNotPath.app (op CubeCat.zero) (ULift.up FreeDM.top) =
      uaBoolNot.pull (CubeCat.face1 CubeCat.zero) :=
  uaPath_at_i1 boolNotEquiv

theorem i0_comp_uaBoolNotPath :
    II.i0.{1} ≫ uaBoolNotPath = constFibTy (uaBoolNot.pull (CubeCat.face0 CubeCat.zero)) :=
  i0_comp_uaPath boolNotEquiv

theorem i1_comp_uaBoolNotPath :
    II.i1.{1} ≫ uaBoolNotPath = constFibTy (uaBoolNot.pull (CubeCat.face1 CubeCat.zero)) :=
  i1_comp_uaPath boolNotEquiv

/-- Endpoint `0` of `ua(not)` is equivalent to `Bool`. -/
noncomputable def uaBoolNot_at0 : uaBoolNot.fam.fiber (CubeCat.face0 CubeCat.zero) ≃ Bool :=
  uaAt0Equiv boolNotEquiv

/-- Endpoint `1` of `ua(not)` is equivalent to `Bool`. -/
noncomputable def uaBoolNot_at1 : uaBoolNot.fam.fiber (CubeCat.face1 CubeCat.zero) ≃ Bool :=
  uaAt1Equiv boolNotEquiv

/-- **Computational univalence transport**: `coe (ua not) true = false`! -/
theorem boolNot_coe_true : uaCoe boolNotEquiv true = false :=
  uaCoe_ofDiscrete boolNotEquivLean CubeCat.zero true

/-- **Computational univalence transport**: `coe (ua not) false = true`! -/
theorem boolNot_coe_false : uaCoe boolNotEquiv false = true :=
  uaCoe_ofDiscrete boolNotEquivLean CubeCat.zero false

/-- Double transport along `ua(not)` is the identity on `Bool`. -/
theorem boolNot_coe_involutive (b : Bool) :
    uaCoe boolNotEquiv (uaCoe boolNotEquiv b) = b := by
  dsimp only [boolNotEquiv]
  rw [uaCoe_ofDiscrete, uaCoe_ofDiscrete]
  exact Bool.not_not b

/-! ## 4. General Cubical Univalence β-Path on Arbitrary `FibFam` -/

/-- For any fibrant family `A : FibFam.{u} I` and `a : A(𝟙 I)`, `uaCoe_path (CubicalEquiv.id A) a`
    is a cubical path in `A` connecting `uaCoe (id A) a` (at `0`) to `A.comp.coe (wk I) a` (at `1`). -/
noncomputable def idUaCoe_path {I : CubeCat} (A : FibFam.{u} I) (a : A.fam.fiber (𝟙 I)) :
    A.fam.fiber (CubeCat.wk I ≫ CubeCat.face1 I ≫ CubeCat.wk I) :=
  uaCoe_path (CubicalEquiv.id A) a

theorem idUaCoe_path_face0 {I : CubeCat} (A : FibFam.{u} I) (a : A.fam.fiber (𝟙 I)) :
    HEq (A.fam.restr (CubeCat.face0 I) (CubeCat.wk I ≫ CubeCat.face1 I ≫ CubeCat.wk I)
      (idUaCoe_path A a)) (uaCoe (CubicalEquiv.id A) a) :=
  uaCoe_path_face0 (CubicalEquiv.id A) a

theorem idUaCoe_path_face1 {I : CubeCat} (A : FibFam.{u} I) (a : A.fam.fiber (𝟙 I)) :
    HEq (A.fam.restr (CubeCat.face1 I) (CubeCat.wk I ≫ CubeCat.face1 I ≫ CubeCat.wk I)
      (idUaCoe_path A a))
      (A.comp.coe (CubeCat.wk I) (uaIn0 (CubicalEquiv.id A) a).base) :=
  uaCoe_path_face1 (CubicalEquiv.id A) a

end CubicalTest
