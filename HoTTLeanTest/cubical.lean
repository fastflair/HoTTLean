import HoTTLean.Cubical.PresheafModel

/-!
# M4.1 Verification Suite: De Morgan Cubical Sets, Cofibrations, and Presheaf Path Types

Verifies non-vacuity and core invariants of the M4.1 cubical foundation:
1. `CubeCat`: De Morgan identities, product projections, and reversal involution.
2. `II` & `Cof`: interval disjunction (`i0 ≠ i1`), boundary non-degeneracy (`∂𝕀 ≠ ⊤`),
   and face-lattice laws (`(r = 0) ∧ (r = 1) = ⊥`, De Morgan connectives).
3. `pshU`: Hofmann–Streicher `UnstructuredUniverse cSet.{1}` with a concrete
   non-trivial path witness (`genericIntervalPath : Path II 0 1`) whose endpoint
   β-rules (`pshPathApp_i0`, `pshPathApp_i1`) compute exact endpoints `0` and `1`.
-/

noncomputable section

namespace CubicalTest

open CategoryTheory Opposite
open Cubical

/-! ## 1. Cube Category, Interval, and Face-Lattice Witnesses -/

example : CubeCat.i0 ≠ CubeCat.i1 := CubeCat.i0_ne_i1
example : CubeCat.rev ≫ CubeCat.rev = 𝟙 CubeCat.one := CubeCat.rev_rev
example : (II.i0 : ChosenTerminal.terminal ⟶ II.{1}) ≠ II.i1 := II.i0_ne_i1
example : Face.or (Face.eq0 (FreeDM.var (0 : Fin 1))) (Face.eq1 (FreeDM.var 0)) ≠ Face.top :=
  Face.boundary_ne_top
example : (Cof.bot : ChosenTerminal.terminal ⟶ Cof.{1}) ≠ Cof.top := Cof.bot_ne_top
example (n : Nat) (r : FreeDM n) : Face.and (Face.eq0 r) (Face.eq1 r) = Face.bot :=
  Face.eq0_and_eq1 r

/-! ## 2. Concrete Non-Trivial Path Witness in `pshU.{0}`: `Path 𝕀 0 1` -/

/-- Constant small presheaf family `𝕀` over any cube `I`. -/
def intervalFam (I : CubeCat) : HSFam.{0} I where
  fiber {J} _ := FreeDM J.dim
  restr f _ r := FreeDM.subst f r
  restr_id _ _ := rfl
  restr_comp _ _ _ _ := rfl

/-- Constant type `𝕀 : 1 ⟶ pshTy.{0}` in `cSet.{1}`. -/
def intervalTy : ChosenTerminal.terminal ⟶ pshTy.{0} where
  app I := TypeCat.ofHom fun _ => intervalFam I.unop
  naturality _ _ _ := type_hom_ext fun _ => rfl

/-- Endpoint `0 : 1 ⟶ pshTm.{0}` of type `intervalTy`. -/
def intervalPt0 : ChosenTerminal.terminal ⟶ pshTm.{0} where
  app I := TypeCat.ofHom fun _ => ⟨intervalFam I.unop, FreeDM.bot⟩
  naturality _ _ _ := type_hom_ext fun _ => rfl

/-- Endpoint `1 : 1 ⟶ pshTm.{0}` of type `intervalTy`. -/
def intervalPt1 : ChosenTerminal.terminal ⟶ pshTm.{0} where
  app I := TypeCat.ofHom fun _ => ⟨intervalFam I.unop, FreeDM.top⟩
  naturality _ _ _ := type_hom_ext fun _ => rfl

theorem intervalPt0_tp : intervalPt0 ≫ pshTp.{0} = intervalTy :=
  NatTrans.ext (funext fun _ => type_hom_ext fun _ => rfl)

theorem intervalPt1_tp : intervalPt1 ≫ pshTp.{0} = intervalTy :=
  NatTrans.ext (funext fun _ => type_hom_ext fun _ => rfl)

/-- Non-trivial path `fun i => i` connecting `0` and `1` in `intervalTy`! -/
def genericIntervalPath : ChosenTerminal.terminal ⟶ pshTm.{0} where
  app I := TypeCat.ofHom fun _ =>
    ⟨pshPathFam (intervalFam I.unop) FreeDM.bot FreeDM.top,
      (⟨(CubeCat.snd I.unop CubeCat.one) 0,
        heq_of_eq (congrFun (CubeCat.pair_snd (𝟙 I.unop) (CubeCat.toZero I.unop ≫ CubeCat.i0)) 0),
        heq_of_eq (congrFun (CubeCat.pair_snd (𝟙 I.unop) (CubeCat.toZero I.unop ≫ CubeCat.i1)) 0)⟩ :
        (pshPathFam (intervalFam I.unop) FreeDM.bot FreeDM.top).fiber (𝟙 I.unop))⟩
  naturality I J f := type_hom_ext fun _ => by
    refine Sigma.ext (pull_pshPathFam f.unop (intervalFam I.unop) FreeDM.bot FreeDM.top) ?_
    have hsub : ∀ {α : Type 0} {P₁ P₂ : α → Prop} (hP : P₁ = P₂)
        (u₁ : Subtype P₁) (u₂ : Subtype P₂), u₁.1 = u₂.1 → HEq u₁ u₂ := by
      rintro _ _ _ rfl ⟨a, _⟩ ⟨b, _⟩ rfl; rfl
    refine hsub rfl _ _ ?_
    change (CubeCat.snd J.unop CubeCat.one) 0 =
      FreeDM.subst (cubeLift f.unop) ((CubeCat.snd I.unop CubeCat.one) 0)
    exact (congrFun (CubeCat.pair_snd (CubeCat.wk J.unop ≫ f.unop) (CubeCat.snd J.unop CubeCat.one)) 0).symm

theorem genericIntervalPath_tp :
    genericIntervalPath ≫ pshTp.{0} = pshPath intervalTy intervalPt0 intervalPt1 intervalPt0_tp intervalPt1_tp :=
  NatTrans.ext (funext fun _ => type_hom_ext fun _ => rfl)

/-- Evaluating `genericIntervalPath` at `i0` yields `intervalPt0`. -/
theorem genericIntervalPath_at_i0 :
    pshPathApp intervalTy intervalPt0 intervalPt1 intervalPt0_tp intervalPt1_tp
      genericIntervalPath genericIntervalPath_tp
      (ChosenTerminal.isTerminal.from ChosenTerminal.terminal ≫ II.i0) = intervalPt0 :=
  pshPathApp_i0 ..

/-- Evaluating `genericIntervalPath` at `i1` yields `intervalPt1`. -/
theorem genericIntervalPath_at_i1 :
    pshPathApp intervalTy intervalPt0 intervalPt1 intervalPt0_tp intervalPt1_tp
      genericIntervalPath genericIntervalPath_tp
      (ChosenTerminal.isTerminal.from ChosenTerminal.terminal ≫ II.i1) = intervalPt1 :=
  pshPathApp_i1 ..

/-- Evaluating the constant path `pshRefl intervalTy intervalPt0` at any interval term yields `intervalPt0`. -/
theorem intervalPt0_refl_at (r : ChosenTerminal.terminal ⟶ II.{1}) :
    pshPathApp intervalTy intervalPt0 intervalPt0 intervalPt0_tp intervalPt0_tp
      (pshRefl intervalTy intervalPt0 intervalPt0_tp) (pshRefl_tp ..) r = intervalPt0 :=
  pshPathApp_refl ..

end CubicalTest

end
