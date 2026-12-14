module

public import HoTTLean.Cubical.PiSigma

/-!
# Cubical Equivalences, Contractible Fibers, and Face Quantifier `∀ i. φ`

This module provides the foundational equivalence machinery needed for CCHM `Glue` types
and cubical univalence:
1. `Face.forallOne` (`∀ i. φ : Face J.dim` for `φ : Face (J × 1).dim`), with exact
   characterization `Face.holds_forallOne_iff : (Face.forallOne φ).holds σ ↔ φ.holds (cubeLift σ)`
   and naturality `Face.forallOne_subst`.
2. `FamMap A B` — natural morphisms between Hofmann–Streicher families, with `id`, `comp`, `pull`.
3. `ContrStruct F` — cubical contractibility (`center` + natural contracting path `contr`),
   and the **CCHM Extension Theorem (`ContrStruct.extend`)** extending any partial element on `φ`
   to a total element via `F.comp.comp`, with `extend_face` and `extend_natural`.
4. `FiberElem`, `PartialFiber`, and `CubicalEquiv A B` — a `FamMap A.fam B.fam` equipped with
   natural CCHM fiber extension (`extend`, `extend_face`, `extend_natural`), together with
   `CubicalEquiv.pull` (strict by `rfl`), `CubicalEquiv.id`, and `CubicalEquiv.ofDiscreteEquiv`.

Zero `sorry`, zero custom axioms.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Cubical

open CategoryTheory

universe u

/-! ## 1. Universal Quantification Over One Interval Dimension (`∀ i. φ`) -/

namespace Face

private theorem isFace_eval_mid {J : CubeCat}
    (g : (Fin (CubeCat.prod J CubeCat.one).dim → DM4) → DM4) (hg : IsDeMorgan (CubeCat.prod J CubeCat.one).dim g) :
    IsFace J.dim (fun ρ : Fin J.dim → K3 => decide (K3.eval ⟨g, hg⟩ (Fin.addCases ρ (fun _ => K3.mid)) = .bot)) ∧
    IsFace J.dim (fun ρ : Fin J.dim → K3 => decide (K3.eval ⟨g, hg⟩ (Fin.addCases ρ (fun _ => K3.mid)) = .top)) := by
  induction hg with
  | var k =>
    refine Fin.addCases (m := J.dim) (n := 1) (fun j => ?_) (fun j => ?_) k
    · constructor
      · have h : (fun ρ : Fin J.dim → K3 => decide (K3.eval (FreeDM.var (Fin.castAdd 1 j)) (Fin.addCases ρ (fun _ => K3.mid)) = .bot)) =
            (fun ρ => decide (K3.eval (FreeDM.var j) ρ = .bot)) := by
          funext ρ; simp [K3.eval, FreeDM.var, Fin.addCases_left]
        change IsFace J.dim (fun ρ : Fin J.dim → K3 => decide (K3.eval (FreeDM.var (Fin.castAdd 1 j)) (Fin.addCases ρ (fun _ => K3.mid)) = .bot))
        rw [h]; exact .eq0 (FreeDM.var j)
      · have h : (fun ρ : Fin J.dim → K3 => decide (K3.eval (FreeDM.var (Fin.castAdd 1 j)) (Fin.addCases ρ (fun _ => K3.mid)) = .top)) =
            (fun ρ => decide (K3.eval (FreeDM.var j) ρ = .top)) := by
          funext ρ; simp [K3.eval, FreeDM.var, Fin.addCases_left]
        change IsFace J.dim (fun ρ : Fin J.dim → K3 => decide (K3.eval (FreeDM.var (Fin.castAdd 1 j)) (Fin.addCases ρ (fun _ => K3.mid)) = .top))
        rw [h]; exact .eq1 (FreeDM.var j)
    · constructor
      · have h : (fun ρ : Fin J.dim → K3 => decide (K3.eval (FreeDM.var (Fin.natAdd J.dim j)) (Fin.addCases ρ (fun _ => K3.mid)) = .bot)) =
            (fun _ => false) := by
          funext ρ; simp [K3.eval, FreeDM.var, Fin.addCases_right, K3.toDM4]
        change IsFace J.dim (fun ρ : Fin J.dim → K3 => decide (K3.eval (FreeDM.var (Fin.natAdd J.dim j)) (Fin.addCases ρ (fun _ => K3.mid)) = .bot))
        rw [h]; exact .bot
      · have h : (fun ρ : Fin J.dim → K3 => decide (K3.eval (FreeDM.var (Fin.natAdd J.dim j)) (Fin.addCases ρ (fun _ => K3.mid)) = .top)) =
            (fun _ => false) := by
          funext ρ; simp [K3.eval, FreeDM.var, Fin.addCases_right, K3.toDM4]
        change IsFace J.dim (fun ρ : Fin J.dim → K3 => decide (K3.eval (FreeDM.var (Fin.natAdd J.dim j)) (Fin.addCases ρ (fun _ => K3.mid)) = .top))
        rw [h]; exact .bot
  | bot => exact ⟨.top, .bot⟩
  | top => exact ⟨.bot, .top⟩
  | @inf f₁ f₂ hf₁ hf₂ ih₁ ih₂ =>
    have heval : ∀ ρ, K3.eval ⟨fun ρ => (f₁ ρ).inf (f₂ ρ), .inf hf₁ hf₂⟩ ρ =
        K3.inf (K3.eval ⟨f₁, hf₁⟩ ρ) (K3.eval ⟨f₂, hf₂⟩ ρ) := fun ρ => by
      rcases K3.eval_mem_K3 ⟨f₁, hf₁⟩ ρ with ⟨k₁, hk₁⟩
      rcases K3.eval_mem_K3 ⟨f₂, hf₂⟩ ρ with ⟨k₂, hk₂⟩
      dsimp only [K3.eval] at hk₁ hk₂ ⊢
      rw [hk₁, hk₂, ← K3.toDM4_inf]
      cases k₁ <;> cases k₂ <;> rfl
    constructor
    · have h : (fun ρ : Fin J.dim → K3 => decide (K3.eval ⟨_, .inf hf₁ hf₂⟩ (Fin.addCases ρ (fun _ => K3.mid)) = .bot)) =
          (fun ρ => decide (K3.eval ⟨f₁, hf₁⟩ (Fin.addCases ρ (fun _ => K3.mid)) = .bot) ||
            decide (K3.eval ⟨f₂, hf₂⟩ (Fin.addCases ρ (fun _ => K3.mid)) = .bot)) := by
        funext ρ; rw [heval]
        cases K3.eval ⟨f₁, hf₁⟩ (Fin.addCases ρ (fun _ => K3.mid)) <;>
        cases K3.eval ⟨f₂, hf₂⟩ (Fin.addCases ρ (fun _ => K3.mid)) <;> rfl
      rw [h]; exact .or ih₁.1 ih₂.1
    · have h : (fun ρ : Fin J.dim → K3 => decide (K3.eval ⟨_, .inf hf₁ hf₂⟩ (Fin.addCases ρ (fun _ => K3.mid)) = .top)) =
          (fun ρ => decide (K3.eval ⟨f₁, hf₁⟩ (Fin.addCases ρ (fun _ => K3.mid)) = .top) &&
            decide (K3.eval ⟨f₂, hf₂⟩ (Fin.addCases ρ (fun _ => K3.mid)) = .top)) := by
        funext ρ; rw [heval]
        cases K3.eval ⟨f₁, hf₁⟩ (Fin.addCases ρ (fun _ => K3.mid)) <;>
        cases K3.eval ⟨f₂, hf₂⟩ (Fin.addCases ρ (fun _ => K3.mid)) <;> rfl
      rw [h]; exact .and ih₁.2 ih₂.2
  | @sup f₁ f₂ hf₁ hf₂ ih₁ ih₂ =>
    have heval : ∀ ρ, K3.eval ⟨fun ρ => (f₁ ρ).sup (f₂ ρ), .sup hf₁ hf₂⟩ ρ =
        K3.sup (K3.eval ⟨f₁, hf₁⟩ ρ) (K3.eval ⟨f₂, hf₂⟩ ρ) := fun ρ => by
      rcases K3.eval_mem_K3 ⟨f₁, hf₁⟩ ρ with ⟨k₁, hk₁⟩
      rcases K3.eval_mem_K3 ⟨f₂, hf₂⟩ ρ with ⟨k₂, hk₂⟩
      dsimp only [K3.eval] at hk₁ hk₂ ⊢
      rw [hk₁, hk₂, ← K3.toDM4_sup]
      cases k₁ <;> cases k₂ <;> rfl
    constructor
    · have h : (fun ρ : Fin J.dim → K3 => decide (K3.eval ⟨_, .sup hf₁ hf₂⟩ (Fin.addCases ρ (fun _ => K3.mid)) = .bot)) =
          (fun ρ => decide (K3.eval ⟨f₁, hf₁⟩ (Fin.addCases ρ (fun _ => K3.mid)) = .bot) &&
            decide (K3.eval ⟨f₂, hf₂⟩ (Fin.addCases ρ (fun _ => K3.mid)) = .bot)) := by
        funext ρ; rw [heval]
        cases K3.eval ⟨f₁, hf₁⟩ (Fin.addCases ρ (fun _ => K3.mid)) <;>
        cases K3.eval ⟨f₂, hf₂⟩ (Fin.addCases ρ (fun _ => K3.mid)) <;> rfl
      rw [h]; exact .and ih₁.1 ih₂.1
    · have h : (fun ρ : Fin J.dim → K3 => decide (K3.eval ⟨_, .sup hf₁ hf₂⟩ (Fin.addCases ρ (fun _ => K3.mid)) = .top)) =
          (fun ρ => decide (K3.eval ⟨f₁, hf₁⟩ (Fin.addCases ρ (fun _ => K3.mid)) = .top) ||
            decide (K3.eval ⟨f₂, hf₂⟩ (Fin.addCases ρ (fun _ => K3.mid)) = .top)) := by
        funext ρ; rw [heval]
        cases K3.eval ⟨f₁, hf₁⟩ (Fin.addCases ρ (fun _ => K3.mid)) <;>
        cases K3.eval ⟨f₂, hf₂⟩ (Fin.addCases ρ (fun _ => K3.mid)) <;> rfl
      rw [h]; exact .or ih₁.2 ih₂.2
  | @inv f hf ih =>
    have heval : ∀ ρ, K3.eval ⟨fun ρ => (f ρ).inv, .inv hf⟩ ρ =
        K3.inv (K3.eval ⟨f, hf⟩ ρ) := fun ρ => by
      rcases K3.eval_mem_K3 ⟨f, hf⟩ ρ with ⟨k, hk⟩
      dsimp only [K3.eval] at hk ⊢
      rw [hk, ← K3.toDM4_inv]
      cases k <;> rfl
    constructor
    · have h : (fun ρ : Fin J.dim → K3 => decide (K3.eval ⟨_, .inv hf⟩ (Fin.addCases ρ (fun _ => K3.mid)) = .bot)) =
          (fun ρ => decide (K3.eval ⟨f, hf⟩ (Fin.addCases ρ (fun _ => K3.mid)) = .top)) := by
        funext ρ; rw [heval]
        cases K3.eval ⟨f, hf⟩ (Fin.addCases ρ (fun _ => K3.mid)) <;> rfl
      rw [h]; exact ih.2
    · have h : (fun ρ : Fin J.dim → K3 => decide (K3.eval ⟨_, .inv hf⟩ (Fin.addCases ρ (fun _ => K3.mid)) = .top)) =
          (fun ρ => decide (K3.eval ⟨f, hf⟩ (Fin.addCases ρ (fun _ => K3.mid)) = .bot)) := by
        funext ρ; rw [heval]
        cases K3.eval ⟨f, hf⟩ (Fin.addCases ρ (fun _ => K3.mid)) <;> rfl
      rw [h]; exact ih.1

/-- Quantifier elimination `∀ i. φ : Face J.dim` for a face `φ : Face (J × 1).dim`. -/
def forallOne {J : CubeCat} (φ : Face (CubeCat.prod J CubeCat.one).dim) : Face J.dim :=
  ⟨fun ρ => φ.1 (Fin.addCases ρ (fun _ => K3.mid)),
   by
     have h : ∀ (f : (Fin (CubeCat.prod J CubeCat.one).dim → K3) → Bool),
         IsFace (CubeCat.prod J CubeCat.one).dim f →
         IsFace J.dim (fun ρ : Fin J.dim → K3 => f (Fin.addCases ρ (fun _ => K3.mid))) := by
       intro f hf
       induction hf with
       | bot => exact .bot
       | top => exact .top
       | eq0 r => exact (isFace_eval_mid r.1 r.2).1
       | eq1 r => exact (isFace_eval_mid r.1 r.2).2
       | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
       | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
     exact h φ.1 φ.2⟩

/-- Exact characterization of `∀ i. φ`: `(Face.forallOne φ).holds σ ↔ φ.holds (cubeLift σ)`! -/
theorem holds_forallOne_iff {K J : CubeCat} (φ : Face (CubeCat.prod J CubeCat.one).dim) (σ : K ⟶ J) :
    (Face.forallOne φ).holds σ ↔ φ.holds (cubeLift σ) := by
  rw [Face.holds, Face.holds, Face.eq_top_iff_mid, Face.eq_top_iff_mid]
  have hcoord : (fun i => K3.eval (cubeLift σ i) (fun _ => K3.mid)) =
      Fin.addCases (fun j => K3.eval (σ j) (fun _ => K3.mid)) (fun _ => K3.mid) := by
    funext k
    refine Fin.addCases (m := J.dim) (n := 1) (fun j => ?_) (fun j => ?_) k
    · simp only [Fin.addCases_left]
      have hp : cubeLift σ (Fin.castAdd 1 j) = FreeDM.subst (CubeCat.wk K) (σ j) :=
        congrFun (CubeCat.pair_fst (CubeCat.wk K ≫ σ) (CubeCat.snd K CubeCat.one)) j
      rw [hp, K3.eval_subst]
      congr 1
    · rcases j with ⟨j, hj⟩
      match j, hj with
      | 0, hj =>
        simp only [Fin.addCases_right]
        have hp : cubeLift σ (Fin.natAdd J.dim ⟨0, hj⟩) = CubeCat.snd K CubeCat.one ⟨0, hj⟩ :=
          congrFun (CubeCat.pair_snd (CubeCat.wk K ≫ σ) (CubeCat.snd K CubeCat.one)) ⟨0, hj⟩
        rw [hp]; rfl
  change φ.1 (Fin.addCases (fun j => K3.eval (σ j) (fun _ => K3.mid)) (fun _ => K3.mid)) = true ↔
    φ.1 (fun i => K3.eval (cubeLift σ i) (fun _ => K3.mid)) = true
  rw [hcoord]

/-- Naturality of `Face.forallOne` under base change `f : K ⟶ J`. -/
theorem forallOne_subst {K J : CubeCat} (f : K ⟶ J) (φ : Face (CubeCat.prod J CubeCat.one).dim) :
    Face.subst f (Face.forallOne φ) = Face.forallOne (Face.subst (cubeLift f) φ) := by
  ext ρ
  change φ.1 (Fin.addCases (fun j => K3.eval (f j) ρ) (fun _ => K3.mid)) =
    φ.1 (fun i => K3.eval (cubeLift f i) (Fin.addCases ρ (fun _ => K3.mid)))
  refine congrArg φ.1 (funext fun k => ?_)
  refine Fin.addCases (m := J.dim) (n := 1) (fun j => ?_) (fun j => ?_) k
  · simp only [Fin.addCases_left]
    have hp : cubeLift f (Fin.castAdd 1 j) = FreeDM.subst (CubeCat.wk K) (f j) :=
      congrFun (CubeCat.pair_fst (CubeCat.wk K ≫ f) (CubeCat.snd K CubeCat.one)) j
    rw [hp, K3.eval_subst]
    congr 1
    funext m
    have hwk : CubeCat.wk K m = FreeDM.var (Fin.castAdd 1 m) := rfl
    rw [hwk]; simp [K3.eval, FreeDM.var, Fin.addCases_left]; cases ρ m <;> rfl
  · rcases j with ⟨j, hj⟩
    match j, hj with
    | 0, hj =>
      simp only [Fin.addCases_right]
      have hp : cubeLift f (Fin.natAdd J.dim ⟨0, hj⟩) = CubeCat.snd K CubeCat.one ⟨0, hj⟩ :=
        congrFun (CubeCat.pair_snd (CubeCat.wk K ≫ f) (CubeCat.snd K CubeCat.one)) ⟨0, hj⟩
      rw [hp]; simp [K3.eval, CubeCat.snd, FreeDM.var, Fin.addCases_right, K3.toDM4]

end Face

/-! ## 2. Natural Maps Between Hofmann–Streicher Families -/

/-- A natural transformation (morphism of families) `f : A ⟶ B` over `I`. -/
structure FamMap {I : CubeCat} (A B : HSFam.{u} I) : Type (u + 1) where
  map : ∀ {J : CubeCat} (g : J ⟶ I), A.fiber g → B.fiber g
  map_restr : ∀ {K J : CubeCat} (f : K ⟶ J) (g : J ⟶ I) (a : A.fiber g),
    B.restr f g (map g a) = map (f ≫ g) (A.restr f g a)

namespace FamMap

theorem ext {I : CubeCat} {A B : HSFam.{u} I} {f₁ f₂ : FamMap A B}
    (h : ∀ {J : CubeCat} (g : J ⟶ I) (a : A.fiber g), f₁.map g a = f₂.map g a) : f₁ = f₂ := by
  cases f₁; cases f₂; congr; funext J g a; exact h g a

/-- Identity family map. -/
def id {I : CubeCat} (A : HSFam.{u} I) : FamMap A A where
  map _ a := a
  map_restr _ _ _ := rfl

/-- Composition of family maps. -/
def comp {I : CubeCat} {A B C : HSFam.{u} I} (f : FamMap A B) (g : FamMap B C) : FamMap A C where
  map h a := g.map h (f.map h a)
  map_restr k h a := by rw [g.map_restr, f.map_restr]

/-- Pullback of a family map along `σ : K ⟶ I` (strictly functorial by `rfl`!). -/
def pull {K I : CubeCat} (σ : K ⟶ I) {A B : HSFam.{u} I} (f : FamMap A B) :
    FamMap (A.pull σ) (B.pull σ) where
  map g a := f.map (g ≫ σ) a
  map_restr h g a := f.map_restr h (g ≫ σ) a

theorem pull_id {I : CubeCat} {A B : HSFam.{u} I} (f : FamMap A B) :
    pull (𝟙 I) f = f := rfl

theorem pull_comp {L K I : CubeCat} (τ : L ⟶ K) (σ : K ⟶ I) {A B : HSFam.{u} I} (f : FamMap A B) :
    pull (τ ≫ σ) f = pull τ (pull σ f) := rfl

end FamMap

/-! ## 3. Cubical Contractibility & CCHM Extension Theorem -/

/-- A cubical contractibility structure on a fibrant family `F : FibFam.{u} I`:
    a center `center : F.fam.fiber (𝟙 I)` together with a natural contracting path
    `contr g x` from `F.fam.restr g (𝟙 I) center` (at `0`) to `x` (at `1`). -/
structure ContrStruct {I : CubeCat} (F : FibFam.{u} I) : Type (u + 1) where
  center : F.fam.fiber (𝟙 I)
  contr : ∀ {J : CubeCat} (g : J ⟶ I), F.fam.fiber g → F.fam.fiber (CubeCat.wk J ≫ g)
  contr_face0 : ∀ {J : CubeCat} (g : J ⟶ I) (x : F.fam.fiber g),
    HEq (F.fam.restr (CubeCat.face0 J) (CubeCat.wk J ≫ g) (contr g x)) (F.fam.restr g (𝟙 I) center)
  contr_face1 : ∀ {J : CubeCat} (g : J ⟶ I) (x : F.fam.fiber g),
    HEq (F.fam.restr (CubeCat.face1 J) (CubeCat.wk J ≫ g) (contr g x)) x
  contr_natural : ∀ {K J : CubeCat} (f : K ⟶ J) (g : J ⟶ I) (x : F.fam.fiber g),
    HEq (F.fam.restr (cubeLift f) (CubeCat.wk J ≫ g) (contr g x))
      (contr (f ≫ g) (F.fam.restr f g x))

namespace ContrStruct

/-- Pullback of a contractibility structure along `σ : K ⟶ I`. -/
def pull {K I : CubeCat} (σ : K ⟶ I) {F : FibFam.{u} I} (c : ContrStruct F) :
    ContrStruct (F.pull σ) where
  center := F.fam.restr σ (𝟙 I) c.center
  contr g x := c.contr (g ≫ σ) x
  contr_face0 g x := by
    refine (c.contr_face0 (g ≫ σ) x).trans ?_
    exact heq_of_eq (F.fam.restr_comp g σ (𝟙 I) c.center)
  contr_face1 g x := c.contr_face1 (g ≫ σ) x
  contr_natural f g x := c.contr_natural f (g ≫ σ) x

/-- **CCHM Extension Theorem**: in any contractible fibrant family `F : FibFam I`,
    every partial element `u : PartialElem F.fam (𝟙 I) φ` extends to a total element
    `extend u : F.fam.fiber (𝟙 I)` via `F.comp.comp`! -/
def extend {I : CubeCat} {F : FibFam.{u} I} (c : ContrStruct F)
    {φ : Face I.dim} (u : PartialElem F.fam (𝟙 I) φ) : F.fam.fiber (𝟙 I) :=
  let g_line : CubeCat.prod I CubeCat.one ⟶ I := CubeCat.wk I
  let u_tube : Tube F.fam g_line φ :=
    { val := fun {K} σ hσ =>
        have hσ' : φ.holds (σ ≫ CubeCat.wk I) := (Face.holds_subst_iff φ (CubeCat.wk I) σ).mp hσ
        let sec : K ⟶ CubeCat.prod K CubeCat.one := CubeCat.pair (𝟙 K) (σ ≫ CubeCat.snd I CubeCat.one)
        have hsec : sec ≫ CubeCat.wk K ≫ (σ ≫ CubeCat.wk I) ≫ 𝟙 I = σ ≫ g_line := by
          dsimp only [sec, g_line, CubeCat.wk]
          rw [← Category.assoc, CubeCat.pair_fst, Category.id_comp, Category.comp_id]
        cast (congrArg F.fam.fiber hsec)
          (F.fam.restr sec (CubeCat.wk K ≫ (σ ≫ CubeCat.wk I) ≫ 𝟙 I)
            (c.contr ((σ ≫ CubeCat.wk I) ≫ 𝟙 I) (u.val (σ ≫ CubeCat.wk I) hσ')))
      nat := fun {L K} h σ hσ => by
        refine eq_of_heq ((?_ : HEq _ _).trans (cast_heq _ _).symm)
        have hσ' : φ.holds (σ ≫ CubeCat.wk I) := (Face.holds_subst_iff φ (CubeCat.wk I) σ).mp hσ
        have hσL : φ.holds ((h ≫ σ) ≫ CubeCat.wk I) := by
          rw [Category.assoc]; exact Face.holds_comp h hσ'
        let secK : K ⟶ CubeCat.prod K CubeCat.one := CubeCat.pair (𝟙 K) (σ ≫ CubeCat.snd I CubeCat.one)
        let secL : L ⟶ CubeCat.prod L CubeCat.one := CubeCat.pair (𝟙 L) ((h ≫ σ) ≫ CubeCat.snd I CubeCat.one)
        have hsec_eq : secL ≫ cubeLift h = h ≫ secK := by
          dsimp only [secL, secK]; rw [Category.assoc (f := h)]; exact pair_comp_cubeLift h _
        have hsecK : secK ≫ CubeCat.wk K ≫ (σ ≫ CubeCat.wk I) ≫ 𝟙 I = σ ≫ g_line := by
          dsimp only [secK, g_line, CubeCat.wk]
          rw [← Category.assoc, CubeCat.pair_fst, Category.id_comp, Category.comp_id]
        have hcast : ∀ (g' : K ⟶ I) (hg' : secK ≫ CubeCat.wk K ≫ (σ ≫ CubeCat.wk I) ≫ 𝟙 I = g'),
            HEq (F.fam.restr h g' (cast (congrArg F.fam.fiber hg')
                (F.fam.restr secK _ (c.contr ((σ ≫ CubeCat.wk I) ≫ 𝟙 I) (u.val (σ ≫ CubeCat.wk I) hσ')))))
              (F.fam.restr (h ≫ secK) _ (c.contr ((σ ≫ CubeCat.wk I) ≫ 𝟙 I) (u.val (σ ≫ CubeCat.wk I) hσ'))) := by
          rintro _ rfl; exact heq_of_eq (F.fam.restr_comp h secK _ _).symm
        refine (hcast (σ ≫ g_line) hsecK).trans ?_
        refine (F.fam.restr_heq_of_eq hsec_eq.symm _ _).trans ?_
        refine (heq_of_eq (F.fam.restr_comp secL (cubeLift h) _ _)).trans ?_
        have hnat := c.contr_natural h ((σ ≫ CubeCat.wk I) ≫ 𝟙 I) (u.val (σ ≫ CubeCat.wk I) hσ')
        have hun := u.nat h (σ ≫ CubeCat.wk I) hσ'
        have hstep : HEq
            (F.fam.restr (cubeLift h) (CubeCat.wk K ≫ (σ ≫ CubeCat.wk I) ≫ 𝟙 I)
              (c.contr ((σ ≫ CubeCat.wk I) ≫ 𝟙 I) (u.val (σ ≫ CubeCat.wk I) hσ')))
            (c.contr (((h ≫ σ) ≫ CubeCat.wk I) ≫ 𝟙 I) (u.val ((h ≫ σ) ≫ CubeCat.wk I) hσL)) := by
          refine hnat.trans ?_
          rw [hun]
          have h2 : ∀ (τ₁ τ₂ : L ⟶ I) (hτ : τ₁ = τ₂)
              (h₁ : φ.holds τ₁) (h₂ : φ.holds τ₂),
              HEq (c.contr (τ₁ ≫ 𝟙 I) (u.val τ₁ h₁)) (c.contr (τ₂ ≫ 𝟙 I) (u.val τ₂ h₂)) := by
            rintro _ _ rfl _ _; rfl
          exact h2 (h ≫ σ ≫ CubeCat.wk I) ((h ≫ σ) ≫ CubeCat.wk I) (Category.assoc ..).symm _ hσL
        have hrestr_cong : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ I) (hg : g₁ = g₂)
            (x₁ : F.fam.fiber g₁) (x₂ : F.fam.fiber g₂),
            HEq x₁ x₂ → HEq (F.fam.restr secL g₁ x₁) (F.fam.restr secL g₂ x₂) := by
          rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
        exact hrestr_cong _ _ (by rw [← Category.assoc, cubeLift_wk]; simp only [Category.assoc]) _ _ hstep }
  let base : F.fam.fiber (CubeCat.face0 I ≫ g_line) :=
    cast (congrArg F.fam.fiber (by dsimp only [g_line]; rw [CubeCat.face0_wk])) c.center
  have hagree : ∀ {K : CubeCat} (σ : K ⟶ I) (hσ : φ.holds σ),
      F.fam.restr σ (CubeCat.face0 I ≫ g_line) base = u_tube.at0.val σ hσ := fun {K} σ hσ => by
    dsimp only [Tube.at0, u_tube, base]
    refine eq_of_heq ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have hcast : ∀ (g' : I ⟶ I) (hg' : 𝟙 I = g'),
        HEq (F.fam.restr σ g' (cast (congrArg F.fam.fiber hg') c.center)) (F.fam.restr σ (𝟙 I) c.center) := by
      rintro _ rfl; rfl
    refine (hcast _ (by dsimp only [g_line]; rw [CubeCat.face0_wk])).trans ?_
    have hsec0 : CubeCat.pair (𝟙 K) ((σ ≫ CubeCat.face0 I) ≫ CubeCat.snd I CubeCat.one) = CubeCat.face0 K := by
      apply CubeCat.prod_hom_ext
      · dsimp only [CubeCat.face0]; rw [CubeCat.pair_fst, CubeCat.pair_fst]
      · dsimp only [CubeCat.face0]; rw [CubeCat.pair_snd, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd]
        funext _; rfl
    refine (?_ : HEq _ _).trans (F.fam.restr_heq_of_eq hsec0.symm _ _)
    refine (?_ : HEq _ _).trans (c.contr_face0 _ _).symm
    exact F.fam.restr_heq_of_eq (Eq.symm (by
      rw [Category.comp_id, Category.assoc, CubeCat.face0_wk, Category.comp_id])) (𝟙 I) c.center
  cast (congrArg F.fam.fiber (by dsimp only [g_line]; rw [CubeCat.face1_wk]))
    (F.comp.comp g_line φ u_tube base hagree)

/-- On the face `φ`, `c.extend u` strictly agrees with `u`! -/
theorem extend_face {I : CubeCat} {F : FibFam.{u} I} (c : ContrStruct F)
    {φ : Face I.dim} (u : PartialElem F.fam (𝟙 I) φ)
    {K : CubeCat} (σ : K ⟶ I) (hσ : φ.holds σ) :
    F.fam.restr σ (𝟙 I) (c.extend u) = u.val σ hσ := by
  dsimp only [extend]
  have hcast : ∀ (g' : I ⟶ I) (hg' : CubeCat.face1 I ≫ CubeCat.wk I = g')
      (x : F.fam.fiber (CubeCat.face1 I ≫ CubeCat.wk I)),
      HEq (F.fam.restr σ g' (cast (congrArg F.fam.fiber hg') x))
        (F.fam.restr σ (CubeCat.face1 I ≫ CubeCat.wk I) x) := by
    rintro _ rfl _; rfl
  refine eq_of_heq ((hcast (𝟙 I) (CubeCat.face1_wk I) _).trans ?_)
  rw [F.comp.comp_face _ _ _ _ _ σ hσ]
  dsimp only [Tube.at1]
  refine (cast_heq _ _).trans ?_
  have hsec1 : CubeCat.pair (𝟙 K) ((σ ≫ CubeCat.face1 I) ≫ CubeCat.snd I CubeCat.one) = CubeCat.face1 K := by
    apply CubeCat.prod_hom_ext
    · dsimp only [CubeCat.face1]; rw [CubeCat.pair_fst, CubeCat.pair_fst]
    · dsimp only [CubeCat.face1]; rw [CubeCat.pair_snd, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd]
      funext _; rfl
  refine (F.fam.restr_heq_of_eq hsec1 _ _).trans ((c.contr_face1 _ _).trans ?_)
  have h2 : ∀ (τ₁ τ₂ : K ⟶ I) (hτ : τ₁ = τ₂) (h₁ : φ.holds τ₁) (h₂ : φ.holds τ₂),
      HEq (u.val τ₁ h₁) (u.val τ₂ h₂) := by rintro _ _ rfl _ _; rfl
  exact h2 ((σ ≫ CubeCat.face1 I) ≫ CubeCat.wk I) σ
    (by rw [Category.assoc, CubeCat.face1_wk, Category.comp_id]) _ hσ

/-- Naturality of `ContrStruct.extend` under pullback `f : K ⟶ I`! -/
theorem extend_natural {K I : CubeCat} {F : FibFam.{u} I} (c : ContrStruct F)
    (f : K ⟶ I) {φ : Face I.dim} (u : PartialElem F.fam (𝟙 I) φ) :
    F.fam.restr f (𝟙 I) (c.extend u) =
      (c.pull f).extend
        { val := fun σ hσ => u.val (σ ≫ f) ((Face.holds_subst_iff φ f σ).mp hσ)
          nat := fun {L _} h σ hσ => by
            have h1 := u.nat h (σ ≫ f) ((Face.holds_subst_iff φ f σ).mp hσ)
            refine eq_of_heq ((heq_of_eq h1).trans ?_)
            have h2 : ∀ (τ₁ τ₂ : L ⟶ I), τ₁ = τ₂ → ∀ (h₁ : φ.holds τ₁) (h₂ : φ.holds τ₂),
                HEq (u.val τ₁ h₁) (u.val τ₂ h₂) := by rintro _ _ rfl _ _; rfl
            exact h2 (h ≫ σ ≫ f) ((h ≫ σ) ≫ f) (Category.assoc ..).symm _ _ } := by
  dsimp only [extend, pull]
  have hcast : ∀ (g' : I ⟶ I) (hg' : CubeCat.face1 I ≫ CubeCat.wk I = g')
      (x : F.fam.fiber (CubeCat.face1 I ≫ CubeCat.wk I)),
      HEq (F.fam.restr f g' (cast (congrArg F.fam.fiber hg') x))
        (F.fam.restr f (CubeCat.face1 I ≫ CubeCat.wk I) x) := by
    rintro _ rfl _; rfl
  refine eq_of_heq ((hcast (𝟙 I) (CubeCat.face1_wk I) _).trans ?_)
  refine (F.comp.comp_natural f (CubeCat.wk I) φ _ _ _).trans ?_
  refine (?_ : HEq _ _).trans (cast_heq _ _).symm
  have hcomp_cong : ∀ (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ I) (hg : g₁ = g₂)
      (u₁ : Tube F.fam g₁ (Face.subst f φ)) (u₂ : Tube F.fam g₂ (Face.subst f φ)) (hu : HEq u₁ u₂)
      (b₁ : F.fam.fiber (CubeCat.face0 K ≫ g₁)) (b₂ : F.fam.fiber (CubeCat.face0 K ≫ g₂)) (hb : HEq b₁ b₂)
      h₁ h₂, HEq (F.comp.comp g₁ (Face.subst f φ) u₁ b₁ h₁) (F.comp.comp g₂ (Face.subst f φ) u₂ b₂ h₂) := by
    rintro _ _ rfl _ _ hu _ _ hb _ _
    cases eq_of_heq hu; cases eq_of_heq hb; rfl
  refine hcomp_cong (cubeLift f ≫ CubeCat.wk I) (CubeCat.wk K ≫ f) (cubeLift_wk f) _ _ ?_ _ _ ?_ _ _
  · have htube : ∀ (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ I) (hg : g₁ = g₂)
        (t₁ : Tube F.fam g₁ (Face.subst f φ)) (t₂ : Tube F.fam g₂ (Face.subst f φ)),
        (∀ {L} (σ : L ⟶ CubeCat.prod K CubeCat.one)
          (hσ : (Face.subst (CubeCat.wk K) (Face.subst f φ)).holds σ),
          HEq (t₁.val σ hσ) (t₂.val σ hσ)) → HEq t₁ t₂ := by
      rintro _ _ rfl t₁ t₂ hv
      exact heq_of_eq (PartialElem.ext fun σ hσ => eq_of_heq (hv σ hσ))
    refine htube (cubeLift f ≫ CubeCat.wk I) (CubeCat.wk K ≫ f) (cubeLift_wk f) _ _ fun {L} σ hσ => ?_
    dsimp only [Tube.pull]
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have hsnd : (σ ≫ cubeLift f) ≫ CubeCat.snd I CubeCat.one = σ ≫ CubeCat.snd K CubeCat.one := by
      rw [Category.assoc]; exact congrArg (σ ≫ ·) (CubeCat.pair_snd ..)
    have hwk : (σ ≫ cubeLift f) ≫ CubeCat.wk I = (σ ≫ CubeCat.wk K) ≫ f := by
      rw [Category.assoc, cubeLift_wk, ← Category.assoc]
    have h2 : ∀ (τ₁ τ₂ : L ⟶ I) (hτ : τ₁ = τ₂)
        (s₁ s₂ : L ⟶ CubeCat.one) (hs : s₁ = s₂)
        (h₁ : φ.holds τ₁) (h₂ : φ.holds τ₂),
        HEq (F.fam.restr (CubeCat.pair (𝟙 L) s₁) (CubeCat.wk L ≫ τ₁ ≫ 𝟙 I) (c.contr (τ₁ ≫ 𝟙 I) (u.val τ₁ h₁)))
          (F.fam.restr (CubeCat.pair (𝟙 L) s₂) (CubeCat.wk L ≫ τ₂ ≫ 𝟙 I) (c.contr (τ₂ ≫ 𝟙 I) (u.val τ₂ h₂))) := by
      rintro _ _ rfl _ _ rfl _ _; rfl
    have hσf : φ.holds ((σ ≫ CubeCat.wk K) ≫ f) := by
      rw [Face.holds_subst_iff, Face.holds_subst_iff] at hσ; exact hσ
    have h3 : HEq (F.fam.restr (CubeCat.pair (𝟙 L) (σ ≫ CubeCat.snd K CubeCat.one))
          (CubeCat.wk L ≫ ((σ ≫ CubeCat.wk K) ≫ f) ≫ 𝟙 I)
          (c.contr (((σ ≫ CubeCat.wk K) ≫ f) ≫ 𝟙 I) (u.val ((σ ≫ CubeCat.wk K) ≫ f) hσf)))
        (F.fam.restr (CubeCat.pair (𝟙 L) (σ ≫ CubeCat.snd K CubeCat.one))
          (CubeCat.wk L ≫ ((σ ≫ CubeCat.wk K) ≫ 𝟙 K) ≫ f)
          (c.contr (((σ ≫ CubeCat.wk K) ≫ 𝟙 K) ≫ f) (u.val ((σ ≫ CubeCat.wk K) ≫ f) hσf))) := by
      have haux : ∀ (τ₁ τ₂ : L ⟶ I) (hτ : τ₁ = τ₂)
          (x₁ : F.fam.fiber τ₁) (x₂ : F.fam.fiber τ₂), HEq x₁ x₂ →
          HEq (F.fam.restr (CubeCat.pair (𝟙 L) (σ ≫ CubeCat.snd K CubeCat.one)) (CubeCat.wk L ≫ τ₁) (c.contr τ₁ x₁))
            (F.fam.restr (CubeCat.pair (𝟙 L) (σ ≫ CubeCat.snd K CubeCat.one)) (CubeCat.wk L ≫ τ₂) (c.contr τ₂ x₂)) := by
        rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      exact haux _ _ (by rw [Category.comp_id, Category.comp_id]) _ _ HEq.rfl
    exact (h2 _ _ hwk _ _ hsnd _ hσf).trans h3
  · -- Base equality
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have hcast0 : ∀ (g' : I ⟶ I) (hg' : 𝟙 I = g'),
        HEq (F.fam.restr f g' (cast (congrArg F.fam.fiber hg') c.center))
          (F.fam.restr f (𝟙 I) c.center) := by rintro _ rfl; rfl
    exact hcast0 _ (CubeCat.face0_wk I).symm

end ContrStruct

/-! ## 4. Homotopy Fibers & Cubical Equivalences `CubicalEquiv` -/

/-- An element of the homotopy fiber of `f : FamMap A B` over `b : B.fiber g`:
    a pair `(val : A.fiber g, path : Path_B (f val) b)` with `path(0) = f(val)` and `path(1) = b`. -/
structure FiberElem {I : CubeCat} (A B : HSFam.{u} I) (f : FamMap A B)
    {J : CubeCat} (g : J ⟶ I) (b : B.fiber g) : Type u where
  val : A.fiber g
  path : B.fiber (CubeCat.wk J ≫ g)
  path0 : HEq (B.restr (CubeCat.face0 J) (CubeCat.wk J ≫ g) path) (f.map g val)
  path1 : HEq (B.restr (CubeCat.face1 J) (CubeCat.wk J ≫ g) path) b

namespace FiberElem

theorem ext {I J : CubeCat} {A B : HSFam.{u} I} {f : FamMap A B} {g : J ⟶ I} {b : B.fiber g}
    {x y : FiberElem A B f g b} (hv : x.val = y.val) (hp : x.path = y.path) : x = y := by
  cases x; cases y; cases hv; cases hp; rfl

/-- Restriction of a `FiberElem` along `h : K ⟶ J`. -/
def restr {I K J : CubeCat} {A B : HSFam.{u} I} {f : FamMap A B} {g : J ⟶ I} {b : B.fiber g}
    (h : K ⟶ J) (x : FiberElem A B f g b) : FiberElem A B f (h ≫ g) (B.restr h g b) where
  val := A.restr h g x.val
  path := cast (congrArg B.fiber (by rw [← Category.assoc, cubeLift_wk, Category.assoc]))
    (B.restr (cubeLift h) (CubeCat.wk J ≫ g) x.path)
  path0 := by
    have hcast : ∀ (g' : CubeCat.prod K CubeCat.one ⟶ I) (hg' : cubeLift h ≫ CubeCat.wk J ≫ g = g')
        (q : B.fiber (cubeLift h ≫ CubeCat.wk J ≫ g)),
        HEq (B.restr (CubeCat.face0 K) g' (cast (congrArg B.fiber hg') q))
          (B.restr (CubeCat.face0 K) (cubeLift h ≫ CubeCat.wk J ≫ g) q) := by
      rintro _ rfl _; rfl
    refine (hcast _ (by rw [← Category.assoc, cubeLift_wk, Category.assoc]) _).trans ?_
    refine (heq_of_eq (B.restr_comp (CubeCat.face0 K) (cubeLift h) (CubeCat.wk J ≫ g) x.path).symm).trans ?_
    refine (B.restr_heq_of_eq (face0_cubeLift h) (CubeCat.wk J ≫ g) x.path).trans ?_
    refine (heq_of_eq (B.restr_comp h (CubeCat.face0 J) (CubeCat.wk J ≫ g) x.path)).trans ?_
    have hstep : HEq (B.restr h (CubeCat.face0 J ≫ CubeCat.wk J ≫ g)
          (B.restr (CubeCat.face0 J) (CubeCat.wk J ≫ g) x.path))
        (B.restr h g (f.map g x.val)) := by
      have h2 : ∀ (g₁ g₂ : J ⟶ I) (hg : g₁ = g₂) (q₁ : B.fiber g₁) (q₂ : B.fiber g₂),
          HEq q₁ q₂ → HEq (B.restr h g₁ q₁) (B.restr h g₂ q₂) := by
        rintro _ _ rfl _ _ hq; cases eq_of_heq hq; rfl
      exact h2 _ _ (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp]) _ _ x.path0
    exact hstep.trans (heq_of_eq (f.map_restr h g x.val))
  path1 := by
    have hcast : ∀ (g' : CubeCat.prod K CubeCat.one ⟶ I) (hg' : cubeLift h ≫ CubeCat.wk J ≫ g = g')
        (q : B.fiber (cubeLift h ≫ CubeCat.wk J ≫ g)),
        HEq (B.restr (CubeCat.face1 K) g' (cast (congrArg B.fiber hg') q))
          (B.restr (CubeCat.face1 K) (cubeLift h ≫ CubeCat.wk J ≫ g) q) := by
      rintro _ rfl _; rfl
    refine (hcast _ (by rw [← Category.assoc, cubeLift_wk, Category.assoc]) _).trans ?_
    refine (heq_of_eq (B.restr_comp (CubeCat.face1 K) (cubeLift h) (CubeCat.wk J ≫ g) x.path).symm).trans ?_
    refine (B.restr_heq_of_eq (face1_cubeLift h) (CubeCat.wk J ≫ g) x.path).trans ?_
    refine (heq_of_eq (B.restr_comp h (CubeCat.face1 J) (CubeCat.wk J ≫ g) x.path)).trans ?_
    have h2 : ∀ (g₁ g₂ : J ⟶ I) (hg : g₁ = g₂) (q₁ : B.fiber g₁) (q₂ : B.fiber g₂),
        HEq q₁ q₂ → HEq (B.restr h g₁ q₁) (B.restr h g₂ q₂) := by
      rintro _ _ rfl _ _ hq; cases eq_of_heq hq; rfl
    exact h2 _ _ (by rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp]) _ _ x.path1

/-- Reflexivity fiber element `⟨b, refl b⟩` for the identity map `FamMap.id A`. -/
def reflId {I J : CubeCat} (A : HSFam.{u} I) (g : J ⟶ I) (b : A.fiber g) :
    FiberElem A A (FamMap.id A) g b where
  val := b
  path := A.restr (CubeCat.wk J) g b
  path0 := (heq_of_eq (A.restr_comp (CubeCat.face0 J) (CubeCat.wk J) g b).symm).trans
    ((A.restr_heq_of_eq (CubeCat.face0_wk J) g b).trans (heq_of_eq (A.restr_id g b)))
  path1 := (heq_of_eq (A.restr_comp (CubeCat.face1 J) (CubeCat.wk J) g b).symm).trans
    ((A.restr_heq_of_eq (CubeCat.face1_wk J) g b).trans (heq_of_eq (A.restr_id g b)))

end FiberElem

/-- A partial element of the homotopy fiber of `f : FamMap A B` over `b : B.fiber g` on `φ`. -/
structure PartialFiber {I J : CubeCat} (A B : HSFam.{u} I) (f : FamMap A B)
    (g : J ⟶ I) (b : B.fiber g) (φ : Face J.dim) : Type u where
  val : ∀ {K : CubeCat} (σ : K ⟶ J), φ.holds σ → FiberElem A B f (σ ≫ g) (B.restr σ g b)
  nat : ∀ {L K : CubeCat} (h : L ⟶ K) (σ : K ⟶ J) (hσ : φ.holds σ),
    HEq ((val σ hσ).restr h) (val (h ≫ σ) (Face.holds_comp h hσ))

namespace PartialFiber

/-- Pullback of a `PartialFiber` along `k : K ⟶ J`. -/
def pull {I K J : CubeCat} {A B : HSFam.{u} I} {f : FamMap A B} {g : J ⟶ I} {b : B.fiber g}
    {φ : Face J.dim} (k : K ⟶ J) (u : PartialFiber A B f g b φ) :
    PartialFiber A B f (k ≫ g) (B.restr k g b) (Face.subst k φ) where
  val {L} σ hσ :=
    let x := u.val (σ ≫ k) ((Face.holds_subst_iff φ k σ).mp hσ)
    { val := cast (congrArg A.fiber (Category.assoc σ k g)) x.val
      path := cast (congrArg B.fiber (by rw [Category.assoc σ k g])) x.path
      path0 := by
        have hcast : ∀ (g₁ g₂ : L ⟶ I) (hg : g₁ = g₂) (q : B.fiber (CubeCat.wk L ≫ g₁)),
            HEq (B.restr (CubeCat.face0 L) (CubeCat.wk L ≫ g₂) (cast (congrArg (fun h => B.fiber (CubeCat.wk L ≫ h)) hg) q))
              (B.restr (CubeCat.face0 L) (CubeCat.wk L ≫ g₁) q) := by rintro _ _ rfl _; rfl
        refine (hcast _ _ (Category.assoc σ k g) x.path).trans (x.path0.trans ?_)
        have hmap : ∀ (g₁ g₂ : L ⟶ I) (hg : g₁ = g₂) (a : A.fiber g₁),
            HEq (f.map g₁ a) (f.map g₂ (cast (congrArg A.fiber hg) a)) := by rintro _ _ rfl _; rfl
        exact hmap _ _ (Category.assoc σ k g) x.val
      path1 := by
        have hcast : ∀ (g₁ g₂ : L ⟶ I) (hg : g₁ = g₂) (q : B.fiber (CubeCat.wk L ≫ g₁)),
            HEq (B.restr (CubeCat.face1 L) (CubeCat.wk L ≫ g₂) (cast (congrArg (fun h => B.fiber (CubeCat.wk L ≫ h)) hg) q))
              (B.restr (CubeCat.face1 L) (CubeCat.wk L ≫ g₁) q) := by rintro _ _ rfl _; rfl
        exact (hcast _ _ (Category.assoc σ k g) x.path).trans (x.path1.trans (heq_of_eq (B.restr_comp σ k g b))) }
  nat {M L} h σ hσ := by
    have hfib : ∀ (g₁ g₂ : M ⟶ I) (hg : g₁ = g₂) (b₁ : B.fiber g₁) (b₂ : B.fiber g₂) (hb : HEq b₁ b₂)
        (x₁ : FiberElem A B f g₁ b₁) (x₂ : FiberElem A B f g₂ b₂),
        HEq x₁.val x₂.val → HEq x₁.path x₂.path → HEq x₁ x₂ := by
      rintro _ _ rfl _ _ hb ⟨v₁, p₁, _, _⟩ ⟨v₂, p₂, _, _⟩ hv hp
      cases eq_of_heq hb; cases eq_of_heq hv; cases eq_of_heq hp; rfl
    have hun := u.nat h (σ ≫ k) ((Face.holds_subst_iff φ k σ).mp hσ)
    have hval_eq : ∀ (g₁ g₂ : M ⟶ I) (hg : g₁ = g₂) (b₁ : B.fiber g₁) (b₂ : B.fiber g₂) (hb : HEq b₁ b₂)
        (x₁ : FiberElem A B f g₁ b₁) (x₂ : FiberElem A B f g₂ b₂),
        HEq x₁ x₂ → HEq x₁.val x₂.val := by rintro _ _ rfl _ _ hb _ _ hx; cases eq_of_heq hb; cases eq_of_heq hx; rfl
    have hpath_eq : ∀ (g₁ g₂ : M ⟶ I) (hg : g₁ = g₂) (b₁ : B.fiber g₁) (b₂ : B.fiber g₂) (hb : HEq b₁ b₂)
        (x₁ : FiberElem A B f g₁ b₁) (x₂ : FiberElem A B f g₂ b₂),
        HEq x₁ x₂ → HEq x₁.path x₂.path := by rintro _ _ rfl _ _ hb _ _ hx; cases eq_of_heq hb; cases eq_of_heq hx; rfl
    refine hfib _ _ (Category.assoc h σ (k ≫ g)).symm _ _
      (heq_of_eq (B.restr_comp h σ (k ≫ g) (B.restr k g b)).symm) _ _ ?_ ?_
    · dsimp only [FiberElem.restr]
      have h1 : ∀ (g₁ g₂ : L ⟶ I) (hg : g₁ = g₂) (a : A.fiber g₁),
          HEq (A.restr h g₂ (cast (congrArg A.fiber hg) a)) (A.restr h g₁ a) := by rintro _ _ rfl _; rfl
      refine (h1 _ _ (Category.assoc σ k g) _).trans ?_
      refine (hval_eq _ _ (Category.assoc h (σ ≫ k) g).symm _ _
        (heq_of_eq (B.restr_comp h (σ ≫ k) g b).symm) _ _ hun).trans ?_
      have h2 : ∀ (τ₁ τ₂ : M ⟶ J) (hτ : τ₁ = τ₂) (h₁ : φ.holds τ₁) (h₂ : φ.holds τ₂),
          HEq (u.val τ₁ h₁).val (u.val τ₂ h₂).val := by rintro _ _ rfl _ _; rfl
      exact (h2 (h ≫ σ ≫ k) ((h ≫ σ) ≫ k) (Category.assoc h σ k).symm _ _).trans (cast_heq _ _).symm
    · dsimp only [FiberElem.restr]
      refine (cast_heq _ _).trans ?_
      have h1 : ∀ (g₁ g₂ : L ⟶ I) (hg : g₁ = g₂) (q : B.fiber (CubeCat.wk L ≫ g₁)),
          HEq (B.restr (cubeLift h) (CubeCat.wk L ≫ g₂) (cast (congrArg (fun t => B.fiber (CubeCat.wk L ≫ t)) hg) q))
            (B.restr (cubeLift h) (CubeCat.wk L ≫ g₁) q) := by rintro _ _ rfl _; rfl
      refine (h1 _ _ (Category.assoc σ k g) _).trans ?_
      refine (cast_heq (congrArg B.fiber (by rw [← Category.assoc, cubeLift_wk, Category.assoc])) _).symm.trans ?_
      refine (hpath_eq _ _ (Category.assoc h (σ ≫ k) g).symm _ _
        (heq_of_eq (B.restr_comp h (σ ≫ k) g b).symm) _ _ hun).trans ?_
      have h2 : ∀ (τ₁ τ₂ : M ⟶ J) (hτ : τ₁ = τ₂) (h₁ : φ.holds τ₁) (h₂ : φ.holds τ₂),
          HEq (u.val τ₁ h₁).path (u.val τ₂ h₂).path := by rintro _ _ rfl _ _; rfl
      exact (h2 (h ≫ σ ≫ k) ((h ≫ σ) ≫ k) (Category.assoc h σ k).symm _ _).trans (cast_heq _ _).symm

end PartialFiber

/-- A cubical equivalence `e : CubicalEquiv A B` between fibrant families `A B : FibFam.{u} I`:
    a family map `toMap : FamMap A.fam B.fam` equipped with natural CCHM fiber extension
    (equivalently, contractible homotopy fibers). -/
structure CubicalEquiv {I : CubeCat} (A B : FibFam.{u} I) : Type (u + 1) where
  toMap : FamMap A.fam B.fam
  extend : ∀ {J : CubeCat} (g : J ⟶ I) (b : B.fam.fiber g) (φ : Face J.dim),
    PartialFiber A.fam B.fam toMap g b φ → FiberElem A.fam B.fam toMap g b
  extend_face : ∀ {J : CubeCat} (g : J ⟶ I) (b : B.fam.fiber g) (φ : Face J.dim)
    (u : PartialFiber A.fam B.fam toMap g b φ) {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
    (extend g b φ u).restr σ = u.val σ hσ
  extend_natural : ∀ {K J : CubeCat} (h : K ⟶ J) (g : J ⟶ I) (b : B.fam.fiber g)
    (φ : Face J.dim) (u : PartialFiber A.fam B.fam toMap g b φ),
    (extend g b φ u).restr h = extend (h ≫ g) (B.fam.restr h g b) (Face.subst h φ) (u.pull h)

namespace CubicalEquiv

/-- Convert a `FiberElem` in pulled-back families `(A.pull σ, B.pull σ)` to `FiberElem A B`. -/
def FiberElem.unpull {K I : CubeCat} (σ : K ⟶ I) {A B : HSFam.{u} I} {f : FamMap A B}
    {J : CubeCat} {g : J ⟶ K} {b : B.fiber (g ≫ σ)}
    (x : FiberElem (A.pull σ) (B.pull σ) (f.pull σ) g b) :
    FiberElem A B f (g ≫ σ) b where
  val := x.val
  path := cast (congrArg B.fiber (Category.assoc (CubeCat.wk J) g σ)) x.path
  path0 := by
    have hcast : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I) (hg' : (CubeCat.wk J ≫ g) ≫ σ = g'),
        HEq (B.restr (CubeCat.face0 J) g' (cast (congrArg B.fiber hg') x.path))
          (B.restr (CubeCat.face0 J) ((CubeCat.wk J ≫ g) ≫ σ) x.path) := by rintro _ rfl; rfl
    exact (hcast _ (Category.assoc ..)).trans x.path0
  path1 := by
    have hcast : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I) (hg' : (CubeCat.wk J ≫ g) ≫ σ = g'),
        HEq (B.restr (CubeCat.face1 J) g' (cast (congrArg B.fiber hg') x.path))
          (B.restr (CubeCat.face1 J) ((CubeCat.wk J ≫ g) ≫ σ) x.path) := by rintro _ rfl; rfl
    exact (hcast _ (Category.assoc ..)).trans x.path1

/-- Convert a `FiberElem A B` at `g ≫ σ` to `FiberElem (A.pull σ) (B.pull σ)` at `g`. -/
def FiberElem.repull {K I : CubeCat} (σ : K ⟶ I) {A B : HSFam.{u} I} {f : FamMap A B}
    {J : CubeCat} {g : J ⟶ K} {b : B.fiber (g ≫ σ)}
    (x : FiberElem A B f (g ≫ σ) b) :
    FiberElem (A.pull σ) (B.pull σ) (f.pull σ) g b where
  val := x.val
  path := cast (congrArg B.fiber (Category.assoc (CubeCat.wk J) g σ).symm) x.path
  path0 := by
    have hcast : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I) (hg' : CubeCat.wk J ≫ g ≫ σ = g'),
        HEq (B.restr (CubeCat.face0 J) g' (cast (congrArg B.fiber hg') x.path))
          (B.restr (CubeCat.face0 J) (CubeCat.wk J ≫ g ≫ σ) x.path) := by rintro _ rfl; rfl
    exact (hcast _ (Category.assoc ..).symm).trans x.path0
  path1 := by
    have hcast : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I) (hg' : CubeCat.wk J ≫ g ≫ σ = g'),
        HEq (B.restr (CubeCat.face1 J) g' (cast (congrArg B.fiber hg') x.path))
          (B.restr (CubeCat.face1 J) (CubeCat.wk J ≫ g ≫ σ) x.path) := by rintro _ rfl; rfl
    exact (hcast _ (Category.assoc ..).symm).trans x.path1

/-- Extensionality for `PartialFiber`. -/
theorem PartialFiber.ext {I : CubeCat} {A B : HSFam.{u} I} {f : FamMap A B}
    {J : CubeCat} {g : J ⟶ I} {b : B.fiber g} {φ : Face J.dim}
    {u₁ u₂ : PartialFiber A B f g b φ}
    (h : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ), u₁.val σ hσ = u₂.val σ hσ) :
    u₁ = u₂ := by
  cases u₁; cases u₂; congr; funext K σ hσ; exact h σ hσ

/-- Convert a `PartialFiber` in pulled-back families `(A.pull σ, B.pull σ)` to `PartialFiber A B`. -/
def PartialFiber.unpull {K I : CubeCat} (σ : K ⟶ I) {A B : HSFam.{u} I} {f : FamMap A B}
    {J : CubeCat} {g : J ⟶ K} {b : B.fiber (g ≫ σ)} {φ : Face J.dim}
    (u : PartialFiber (A.pull σ) (B.pull σ) (f.pull σ) g b φ) :
    PartialFiber A B f (g ≫ σ) b φ where
  val τ hτ := FiberElem.unpull σ (u.val τ hτ)
  nat {L M} h τ hτ := by
    have hun := u.nat h τ hτ
    have h1 : ∀ (g₁ g₂ : L ⟶ K), g₁ = g₂ → ∀ (b₁ : B.fiber (g₁ ≫ σ)) (b₂ : B.fiber (g₂ ≫ σ)),
        HEq b₁ b₂ →
        ∀ (x₁ : FiberElem (A.pull σ) (B.pull σ) (f.pull σ) g₁ b₁)
          (x₂ : FiberElem (A.pull σ) (B.pull σ) (f.pull σ) g₂ b₂),
        HEq x₁ x₂ → HEq (FiberElem.unpull σ x₁) (FiberElem.unpull σ x₂) := by
      rintro _ _ rfl _ _ hb _ _ hx; cases eq_of_heq hb; cases eq_of_heq hx; rfl
    refine (?_ : HEq _ _).trans (h1 _ _ (Category.assoc h τ g).symm _ _
      (heq_of_eq (B.restr_comp h τ (g ≫ σ) b).symm) _ _ hun)
    have h2 : ∀ (g₁ g₂ : L ⟶ I), g₁ = g₂ →
        ∀ (b₁ : B.fiber g₁) (b₂ : B.fiber g₂), HEq b₁ b₂ →
        ∀ (y₁ : FiberElem A B f g₁ b₁) (y₂ : FiberElem A B f g₂ b₂),
        HEq y₁.val y₂.val → HEq y₁.path y₂.path → HEq y₁ y₂ := by
      rintro _ _ rfl _ _ hb _ _ hv hp; cases eq_of_heq hb
      exact heq_of_eq (FiberElem.ext (eq_of_heq hv) (eq_of_heq hp))
    have hb_eq : HEq (B.restr h (τ ≫ g ≫ σ) (B.restr τ (g ≫ σ) b))
        (B.restr h ((τ ≫ g) ≫ σ) (B.restr τ (g ≫ σ) b)) := by
      have hbr : ∀ (g₁ g₂ : M ⟶ I), g₁ = g₂ → ∀ (x₁ : B.fiber g₁) (x₂ : B.fiber g₂),
          HEq x₁ x₂ → HEq (B.restr h g₁ x₁) (B.restr h g₂ x₂) := by
        rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      exact hbr _ _ (Category.assoc τ g σ).symm _ _ HEq.rfl
    refine h2 _ _ (Category.assoc h (τ ≫ g) σ).symm _ _ hb_eq _ _ ?_ ?_
    · dsimp only [FiberElem.restr, FiberElem.unpull]
      have ha : ∀ (g₁ g₂ : M ⟶ I), g₁ = g₂ → ∀ (a₁ : A.fiber g₁) (a₂ : A.fiber g₂),
          HEq a₁ a₂ → HEq (A.restr h g₁ a₁) (A.restr h g₂ a₂) := by
        rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
      exact ha _ _ (Category.assoc τ g σ).symm _ _ HEq.rfl
    · dsimp only [FiberElem.restr, FiberElem.unpull]
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      refine (?_ : HEq _ _).trans (cast_heq _ _).symm
      have hcast : ∀ (g' : CubeCat.prod M CubeCat.one ⟶ I) (hg' : (CubeCat.wk M ≫ τ ≫ g) ≫ σ = g'),
          HEq (B.restr (cubeLift h) g' (cast (congrArg B.fiber hg') (u.val τ hτ).path))
            (B.restr (cubeLift h) ((CubeCat.wk M ≫ τ ≫ g) ≫ σ) (u.val τ hτ).path) := by rintro _ rfl; rfl
      exact hcast _ (Category.assoc ..)

/-- Pullback of a `CubicalEquiv` along `σ : K ⟶ I`. -/
def pull {K I : CubeCat} (σ : K ⟶ I) {A B : FibFam.{u} I} (e : CubicalEquiv A B) :
    CubicalEquiv (A.pull σ) (B.pull σ) where
  toMap := e.toMap.pull σ
  extend {_} g b φ u := FiberElem.repull σ (e.extend (g ≫ σ) b φ (PartialFiber.unpull σ u))
  extend_face {J} g b φ u {K'} τ hτ := by
    have hf := e.extend_face (g ≫ σ) b φ (PartialFiber.unpull σ u) τ hτ
    apply FiberElem.ext
    · exact congrArg (FiberElem.val (A := A.fam)) hf
    · have hfp := congrArg FiberElem.path hf
      dsimp only [FiberElem.restr, FiberElem.repull, PartialFiber.unpull, FiberElem.unpull] at hfp ⊢
      refine eq_of_heq ((cast_heq _ _).trans ?_)
      have hcast : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I) (hg' : CubeCat.wk J ≫ g ≫ σ = g')
          (x : B.fam.fiber (CubeCat.wk J ≫ g ≫ σ)),
          HEq (B.fam.restr (cubeLift τ) g' (cast (congrArg B.fam.fiber hg') x))
            (B.fam.restr (cubeLift τ) (CubeCat.wk J ≫ g ≫ σ) x) := by rintro _ rfl _; rfl
      refine (hcast _ (Category.assoc ..).symm _).trans ?_
      exact (cast_heq _ _).symm.trans ((heq_of_eq hfp).trans (cast_heq _ _))
  extend_natural {K' J} h g b φ u := by
    have hnat := e.extend_natural h (g ≫ σ) b φ (PartialFiber.unpull σ u)
    have hext_eq : HEq (e.extend (h ≫ g ≫ σ) (B.fam.restr h (g ≫ σ) b) (Face.subst h φ)
          ((PartialFiber.unpull σ u).pull h))
        (e.extend ((h ≫ g) ≫ σ) (B.fam.restr h (g ≫ σ) b) (Face.subst h φ)
          (PartialFiber.unpull σ (u.pull h))) := by
      have hcong : ∀ (g₁ g₂ : K' ⟶ I), g₁ = g₂ → ∀ (b₁ : B.fam.fiber g₁) (b₂ : B.fam.fiber g₂),
          HEq b₁ b₂ →
          ∀ (p₁ : PartialFiber A.fam B.fam e.toMap g₁ b₁ (Face.subst h φ))
            (p₂ : PartialFiber A.fam B.fam e.toMap g₂ b₂ (Face.subst h φ)),
          (∀ {L} (τ : L ⟶ K') (hτ : (Face.subst h φ).holds τ), HEq (p₁.val τ hτ) (p₂.val τ hτ)) →
          HEq (e.extend g₁ b₁ (Face.subst h φ) p₁) (e.extend g₂ b₂ (Face.subst h φ) p₂) := by
        rintro _ _ rfl _ _ hb p₁ p₂ hp
        cases eq_of_heq hb
        have : p₁ = p₂ := PartialFiber.ext fun τ hτ => eq_of_heq (hp τ hτ)
        subst this; rfl
      refine hcong _ _ (Category.assoc h g σ).symm _ _ HEq.rfl _ _ fun {L} τ hτ => ?_
      have h2 : ∀ (g₁ g₂ : L ⟶ I), g₁ = g₂ →
          ∀ (b₁ : B.fam.fiber g₁) (b₂ : B.fam.fiber g₂), HEq b₁ b₂ →
          ∀ (y₁ : FiberElem A.fam B.fam e.toMap g₁ b₁) (y₂ : FiberElem A.fam B.fam e.toMap g₂ b₂),
          HEq y₁.val y₂.val → HEq y₁.path y₂.path → HEq y₁ y₂ := by
        rintro _ _ rfl _ _ hb _ _ hv hp; cases eq_of_heq hb
        exact heq_of_eq (FiberElem.ext (eq_of_heq hv) (eq_of_heq hp))
      have hb_eq : HEq (B.fam.restr τ (h ≫ g ≫ σ) (B.fam.restr h (g ≫ σ) b))
          (B.fam.restr τ ((h ≫ g) ≫ σ) (B.fam.restr h (g ≫ σ) b)) := by
        have hbr : ∀ (g₁ g₂ : K' ⟶ I), g₁ = g₂ → ∀ (x₁ : B.fam.fiber g₁) (x₂ : B.fam.fiber g₂),
            HEq x₁ x₂ → HEq (B.fam.restr τ g₁ x₁) (B.fam.restr τ g₂ x₂) := by
          rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
        exact hbr _ _ (Category.assoc h g σ).symm _ _ HEq.rfl
      refine h2 _ _ (Category.assoc τ (h ≫ g) σ).symm _ _ hb_eq _ _ ?_ ?_
      · dsimp only [PartialFiber.pull, PartialFiber.unpull, FiberElem.unpull]
        exact cast_heq _ _
      · dsimp only [PartialFiber.pull, PartialFiber.unpull, FiberElem.unpull]
        exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
    apply FiberElem.ext
    · have hval_cong : ∀ (g₁ g₂ : K' ⟶ I), g₁ = g₂ → ∀ (b₁ : B.fam.fiber g₁) (b₂ : B.fam.fiber g₂),
          HEq b₁ b₂ →
          ∀ (x₁ : FiberElem A.fam B.fam e.toMap g₁ b₁) (x₂ : FiberElem A.fam B.fam e.toMap g₂ b₂),
          HEq x₁ x₂ → HEq x₁.val x₂.val := by rintro _ _ rfl _ _ hb _ _ hx; cases eq_of_heq hb; cases eq_of_heq hx; rfl
      exact eq_of_heq ((heq_of_eq (congrArg FiberElem.val hnat)).trans
        (hval_cong _ _ (Category.assoc h g σ).symm _ _ HEq.rfl _ _ hext_eq))
    · have hpath_cong : ∀ (g₁ g₂ : K' ⟶ I), g₁ = g₂ → ∀ (b₁ : B.fam.fiber g₁) (b₂ : B.fam.fiber g₂),
          HEq b₁ b₂ →
          ∀ (x₁ : FiberElem A.fam B.fam e.toMap g₁ b₁) (x₂ : FiberElem A.fam B.fam e.toMap g₂ b₂),
          HEq x₁ x₂ → HEq x₁.path x₂.path := by rintro _ _ rfl _ _ hb _ _ hx; cases eq_of_heq hb; cases eq_of_heq hx; rfl
      have hfp := congrArg FiberElem.path hnat
      dsimp only [FiberElem.restr, FiberElem.repull] at hfp ⊢
      refine eq_of_heq ((cast_heq _ _).trans ?_)
      have hcast : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I) (hg' : CubeCat.wk J ≫ g ≫ σ = g')
          (x : B.fam.fiber (CubeCat.wk J ≫ g ≫ σ)),
          HEq (B.fam.restr (cubeLift h) g' (cast (congrArg B.fam.fiber hg') x))
            (B.fam.restr (cubeLift h) (CubeCat.wk J ≫ g ≫ σ) x) := by rintro _ rfl _; rfl
      refine (hcast _ (Category.assoc ..).symm _).trans ?_
      refine (cast_heq _ _).symm.trans ((heq_of_eq hfp).trans ?_)
      exact (hpath_cong _ _ (Category.assoc h g σ).symm _ _ HEq.rfl _ _ hext_eq).trans (cast_heq _ _).symm

/-- The identity equivalence `CubicalEquiv.id A : CubicalEquiv A A`!
    Constructs fiber extension via `A.comp.fill` on the base and a De Morgan join connection
    `i ⊔ ¬j` on the fiber path. -/
def id {I : CubeCat} (A : FibFam.{u} I) : CubicalEquiv A A where
  toMap := FamMap.id A.fam
  extend {J} g b φ u :=
    -- Given a partial fiber `(u.val σ hσ)` over `b` on `φ`:
    -- We compose a box in `A` along `wk J ≫ g` with base `b` (at `j = 0`) and tube `u.path(1 - j)` on `φ`!
    -- Wait: at `j = 0`, `u.path(1) = b`; at `j = 1`, `u.path(0) = u.val`!
    -- Even better: `A.comp.fill` of that box gives the FULL path `q : A.fiber (wk J ≫ g)` from `b` (at `0`)
    -- to `a` (at `1`), and reversing `q` via `cubeRev J` gives `path` from `a` (at `0`) to `b` (at `1`)!
    let u_tube : Tube A.fam (CubeCat.wk J ≫ g) φ :=
      { val := fun {K} σ hσ =>
          have hσ' : φ.holds (σ ≫ CubeCat.wk J) := (Face.holds_subst_iff φ (CubeCat.wk J) σ).mp hσ
          let sec : K ⟶ CubeCat.prod K CubeCat.one :=
            CubeCat.pair (𝟙 K) (σ ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev)
          have hsec : sec ≫ CubeCat.wk K ≫ (σ ≫ CubeCat.wk J) ≫ g = σ ≫ CubeCat.wk J ≫ g := by
            dsimp only [sec, CubeCat.wk]
            rw [← Category.assoc, CubeCat.pair_fst, Category.id_comp, Category.assoc]
          cast (congrArg A.fam.fiber hsec)
            (A.fam.restr sec (CubeCat.wk K ≫ (σ ≫ CubeCat.wk J) ≫ g) (u.val (σ ≫ CubeCat.wk J) hσ').path)
        nat := fun {L K} h σ hσ => by
          refine eq_of_heq ((?_ : HEq _ _).trans (cast_heq _ _).symm)
          have hσ' : φ.holds (σ ≫ CubeCat.wk J) := (Face.holds_subst_iff φ (CubeCat.wk J) σ).mp hσ
          have hσL : φ.holds ((h ≫ σ) ≫ CubeCat.wk J) := by
            rw [Category.assoc]; exact Face.holds_comp h hσ'
          let secK : K ⟶ CubeCat.prod K CubeCat.one :=
            CubeCat.pair (𝟙 K) (σ ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev)
          let secL : L ⟶ CubeCat.prod L CubeCat.one :=
            CubeCat.pair (𝟙 L) ((h ≫ σ) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev)
          have hsec_eq : secL ≫ cubeLift h = h ≫ secK := by
            dsimp only [secL, secK]; rw [Category.assoc (f := h)]; exact pair_comp_cubeLift h _
          have hsecK : secK ≫ CubeCat.wk K ≫ (σ ≫ CubeCat.wk J) ≫ g = σ ≫ CubeCat.wk J ≫ g := by
            dsimp only [secK, CubeCat.wk]
            rw [← Category.assoc, CubeCat.pair_fst, Category.id_comp, Category.assoc]
          have hcast : ∀ (g' : K ⟶ I) (hg' : secK ≫ CubeCat.wk K ≫ (σ ≫ CubeCat.wk J) ≫ g = g'),
              HEq (A.fam.restr h g' (cast (congrArg A.fam.fiber hg')
                  (A.fam.restr secK _ (u.val (σ ≫ CubeCat.wk J) hσ').path)))
                (A.fam.restr (h ≫ secK) _ (u.val (σ ≫ CubeCat.wk J) hσ').path) := by
            rintro _ rfl; exact heq_of_eq (A.fam.restr_comp h secK _ _).symm
          refine (hcast (σ ≫ CubeCat.wk J ≫ g) hsecK).trans ?_
          refine (A.fam.restr_heq_of_eq hsec_eq.symm _ _).trans ?_
          refine (heq_of_eq (A.fam.restr_comp secL (cubeLift h) _ _)).trans ?_
          have hun := u.nat h (σ ≫ CubeCat.wk J) hσ'
          have hpath_eq : ∀ (g₁ g₂ : L ⟶ I) (hg : g₁ = g₂) (b₁ : A.fam.fiber g₁) (b₂ : A.fam.fiber g₂)
              (hb : HEq b₁ b₂) (x₁ : FiberElem A.fam A.fam (FamMap.id A.fam) g₁ b₁)
              (x₂ : FiberElem A.fam A.fam (FamMap.id A.fam) g₂ b₂),
              HEq x₁ x₂ → HEq x₁.path x₂.path := by
            rintro _ _ rfl _ _ hb _ _ hx; cases eq_of_heq hb; cases eq_of_heq hx; rfl
          have hstep : HEq (A.fam.restr (cubeLift h) (CubeCat.wk K ≫ (σ ≫ CubeCat.wk J) ≫ g)
                (u.val (σ ≫ CubeCat.wk J) hσ').path)
              (u.val ((h ≫ σ) ≫ CubeCat.wk J) hσL).path := by
            refine (cast_heq (congrArg A.fam.fiber (by rw [← Category.assoc, cubeLift_wk, Category.assoc])) _).symm.trans ?_
            refine (hpath_eq _ _ (Category.assoc h (σ ≫ CubeCat.wk J) g).symm _ _
              (heq_of_eq (A.fam.restr_comp h (σ ≫ CubeCat.wk J) g b).symm) _ _ hun).trans ?_
            have h2 : ∀ (τ₁ τ₂ : L ⟶ J) (hτ : τ₁ = τ₂) (h₁ : φ.holds τ₁) (h₂ : φ.holds τ₂),
                HEq (u.val τ₁ h₁).path (u.val τ₂ h₂).path := by rintro _ _ rfl _ _; rfl
            exact h2 (h ≫ σ ≫ CubeCat.wk J) ((h ≫ σ) ≫ CubeCat.wk J) (Category.assoc ..).symm _ hσL
          have hrestr_cong : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ I) (hg : g₁ = g₂)
              (x₁ : A.fam.fiber g₁) (x₂ : A.fam.fiber g₂),
              HEq x₁ x₂ → HEq (A.fam.restr secL g₁ x₁) (A.fam.restr secL g₂ x₂) := by
            rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
          exact hrestr_cong _ _ (by rw [← Category.assoc, cubeLift_wk]; simp only [Category.assoc]) _ _ hstep }
    let base : A.fam.fiber (CubeCat.face0 J ≫ CubeCat.wk J ≫ g) :=
      cast (congrArg A.fam.fiber (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp])) b
    have hagree : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
        A.fam.restr σ (CubeCat.face0 J ≫ CubeCat.wk J ≫ g) base = u_tube.at0.val σ hσ := fun {K} σ hσ => by
      dsimp only [Tube.at0, u_tube, base]
      refine eq_of_heq ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have hcast : ∀ (g' : J ⟶ I) (hg' : g = g'),
          HEq (A.fam.restr σ g' (cast (congrArg A.fam.fiber hg') b)) (A.fam.restr σ g b) := by
        rintro _ rfl; rfl
      refine (hcast _ (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp])).trans ?_
      have hsec1 : CubeCat.pair (𝟙 K) ((σ ≫ CubeCat.face0 J) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev) =
          CubeCat.face1 K := by
        apply CubeCat.prod_hom_ext
        · dsimp only [CubeCat.face1]; rw [CubeCat.pair_fst, CubeCat.pair_fst]
        · dsimp only [CubeCat.face1, CubeCat.face0]
          rw [CubeCat.pair_snd, CubeCat.pair_snd, Category.assoc, ← Category.assoc (f := CubeCat.pair _ _),
            CubeCat.pair_snd, Category.assoc, CubeCat.i0_rev]
          funext _; rfl
      refine (?_ : HEq _ _).trans (A.fam.restr_heq_of_eq hsec1.symm _ _)
      refine (?_ : HEq _ _).trans (u.val ((σ ≫ CubeCat.face0 J) ≫ CubeCat.wk J) _).path1.symm
      exact A.fam.restr_heq_of_eq (Eq.symm (by rw [Category.assoc, CubeCat.face0_wk, Category.comp_id])) g b
    let filled : A.fam.fiber (CubeCat.wk J ≫ g) := A.comp.fill (CubeCat.wk J ≫ g) φ u_tube base hagree
    let a : A.fam.fiber g :=
      cast (congrArg A.fam.fiber (by rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp]))
        (A.fam.restr (CubeCat.face1 J) (CubeCat.wk J ≫ g) filled)
    let path : A.fam.fiber (CubeCat.wk J ≫ g) :=
      cast (congrArg A.fam.fiber (by
        rw [← Category.assoc, CompStruct.cubeRev, CubeCat.wk, CubeCat.pair_fst]))
        (A.fam.restr (CompStruct.cubeRev J) (CubeCat.wk J ≫ g) filled)
    { val := a
      path := path
      path0 := by
        dsimp only [path, a, FamMap.id]
        have hcast : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I)
            (hg' : CompStruct.cubeRev J ≫ CubeCat.wk J ≫ g = g')
            (x : A.fam.fiber (CompStruct.cubeRev J ≫ CubeCat.wk J ≫ g)),
            HEq (A.fam.restr (CubeCat.face0 J) g' (cast (congrArg A.fam.fiber hg') x))
              (A.fam.restr (CubeCat.face0 J) (CompStruct.cubeRev J ≫ CubeCat.wk J ≫ g) x) := by
          rintro _ rfl _; rfl
        refine (hcast _ (by rw [← Category.assoc, CompStruct.cubeRev, CubeCat.wk, CubeCat.pair_fst]) _).trans ?_
        refine (heq_of_eq (A.fam.restr_comp (CubeCat.face0 J) (CompStruct.cubeRev J) (CubeCat.wk J ≫ g) filled).symm).trans ?_
        exact (A.fam.restr_heq_of_eq (CompStruct.face0_cubeRev J) (CubeCat.wk J ≫ g) filled).trans (cast_heq _ _).symm
      path1 := by
        dsimp only [path]
        have hcast : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I)
            (hg' : CompStruct.cubeRev J ≫ CubeCat.wk J ≫ g = g')
            (x : A.fam.fiber (CompStruct.cubeRev J ≫ CubeCat.wk J ≫ g)),
            HEq (A.fam.restr (CubeCat.face1 J) g' (cast (congrArg A.fam.fiber hg') x))
              (A.fam.restr (CubeCat.face1 J) (CompStruct.cubeRev J ≫ CubeCat.wk J ≫ g) x) := by
          rintro _ rfl _; rfl
        refine (hcast _ (by rw [← Category.assoc, CompStruct.cubeRev, CubeCat.wk, CubeCat.pair_fst]) _).trans ?_
        refine (heq_of_eq (A.fam.restr_comp (CubeCat.face1 J) (CompStruct.cubeRev J) (CubeCat.wk J ≫ g) filled).symm).trans ?_
        refine (A.fam.restr_heq_of_eq (CompStruct.face1_cubeRev J) (CubeCat.wk J ≫ g) filled).trans ?_
        rw [A.comp.fill_face0]
        exact cast_heq _ _ }
  extend_face {J} g b φ u {K} σ hσ := by
    apply FiberElem.ext
    · -- `val` component: `fill_face1` + `comp_face`
      dsimp only [FiberElem.restr]
      refine eq_of_heq ?_
      have hcast : ∀ (g' : J ⟶ I) (hg' : CubeCat.face1 J ≫ CubeCat.wk J ≫ g = g')
          (x : A.fam.fiber (CubeCat.face1 J ≫ CubeCat.wk J ≫ g)),
          HEq (A.fam.restr σ g' (cast (congrArg A.fam.fiber hg') x))
            (A.fam.restr σ (CubeCat.face1 J ≫ CubeCat.wk J ≫ g) x) := by
        rintro _ rfl _; rfl
      refine (hcast g (by rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp]) _).trans ?_
      rw [A.comp.fill_face1, A.comp.comp_face _ _ _ _ _ σ hσ]
      dsimp only [Tube.at1]
      refine (cast_heq _ _).trans ?_
      have hsec0 : CubeCat.pair (𝟙 K) ((σ ≫ CubeCat.face1 J) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev) =
          CubeCat.face0 K := by
        apply CubeCat.prod_hom_ext
        · dsimp only [CubeCat.face0]; rw [CubeCat.pair_fst, CubeCat.pair_fst]
        · dsimp only [CubeCat.face0, CubeCat.face1]
          rw [CubeCat.pair_snd, CubeCat.pair_snd, Category.assoc, ← Category.assoc (f := CubeCat.pair _ _),
            CubeCat.pair_snd, Category.assoc, CubeCat.i1_rev]
          funext _; rfl
      refine (A.fam.restr_heq_of_eq hsec0 _ _).trans ?_
      refine (u.val ((σ ≫ CubeCat.face1 J) ≫ CubeCat.wk J) _).path0.trans ?_
      dsimp only [FamMap.id]
      have h2 : ∀ (τ₁ τ₂ : K ⟶ J) (hτ : τ₁ = τ₂) (h₁ : φ.holds τ₁) (h₂ : φ.holds τ₂),
          HEq (u.val τ₁ h₁).val (u.val τ₂ h₂).val := by rintro _ _ rfl _ _; rfl
      exact h2 ((σ ≫ CubeCat.face1 J) ≫ CubeCat.wk J) σ
        (by rw [Category.assoc, CubeCat.face1_wk, Category.comp_id]) _ hσ
    · -- `path` component: `fill_tube` at `cubeLift σ ≫ cubeRev J`!
      dsimp only [FiberElem.restr]
      refine eq_of_heq ((cast_heq _ _).trans ?_)
      have hcast : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I)
          (hg' : CompStruct.cubeRev J ≫ CubeCat.wk J ≫ g = g')
          (x : A.fam.fiber (CompStruct.cubeRev J ≫ CubeCat.wk J ≫ g)),
          HEq (A.fam.restr (cubeLift σ) g' (cast (congrArg A.fam.fiber hg') x))
            (A.fam.restr (cubeLift σ) (CompStruct.cubeRev J ≫ CubeCat.wk J ≫ g) x) := by
        rintro _ rfl _; rfl
      refine (hcast (CubeCat.wk J ≫ g) (by rw [← Category.assoc, CompStruct.cubeRev, CubeCat.wk, CubeCat.pair_fst]) _).trans ?_
      refine (heq_of_eq (A.fam.restr_comp (cubeLift σ) (CompStruct.cubeRev J) (CubeCat.wk J ≫ g) _).symm).trans ?_
      have hσ_wk : (Face.subst (CubeCat.wk J) φ).holds (cubeLift σ ≫ CompStruct.cubeRev J) := by
        rw [Face.holds_subst_iff, Category.assoc]
        have hrev_wk : CompStruct.cubeRev J ≫ CubeCat.wk J = CubeCat.wk J := CubeCat.pair_fst ..
        rw [hrev_wk, cubeLift_wk]
        exact Face.holds_comp (CubeCat.wk K) hσ
      rw [A.comp.fill_tube _ _ _ _ _ (cubeLift σ ≫ CompStruct.cubeRev J) hσ_wk]
      refine (cast_heq _ _).trans ?_
      have hwk : (cubeLift σ ≫ CompStruct.cubeRev J) ≫ CubeCat.wk J = CubeCat.wk K ≫ σ := by
        have hrev_wk : CompStruct.cubeRev J ≫ CubeCat.wk J = CubeCat.wk J := CubeCat.pair_fst ..
        rw [Category.assoc, hrev_wk, cubeLift_wk]
      have hsec_eq : CubeCat.pair (𝟙 (CubeCat.prod K CubeCat.one))
            ((cubeLift σ ≫ CompStruct.cubeRev J) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev) ≫
          cubeLift (CubeCat.wk K) = 𝟙 (CubeCat.prod K CubeCat.one) := by
        apply CubeCat.prod_hom_ext
        · dsimp only [cubeLift, CubeCat.wk]
          rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.pair_fst, Category.id_comp]
        · have hL : cubeLift (CubeCat.wk K) ≫ CubeCat.snd K CubeCat.one =
              CubeCat.snd (CubeCat.prod K CubeCat.one) CubeCat.one := CubeCat.pair_snd ..
          rw [Category.assoc, hL, CubeCat.pair_snd, Category.id_comp,
            Category.assoc (f := cubeLift σ), ← Category.assoc (f := CompStruct.cubeRev J)]
          dsimp only [CompStruct.cubeRev]
          rw [CubeCat.pair_snd, Category.assoc, CubeCat.rev_rev, Category.comp_id]
          exact CubeCat.pair_snd ..
      have hun := u.nat (CubeCat.wk K) σ hσ
      have hpath_eq : ∀ (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ I) (hg : g₁ = g₂)
          (b₁ : A.fam.fiber g₁) (b₂ : A.fam.fiber g₂) (hb : HEq b₁ b₂)
          (x₁ : FiberElem A.fam A.fam (FamMap.id A.fam) g₁ b₁)
          (x₂ : FiberElem A.fam A.fam (FamMap.id A.fam) g₂ b₂),
          HEq x₁ x₂ → HEq x₁.path x₂.path := by
        rintro _ _ rfl _ _ hb _ _ hx; cases eq_of_heq hb; cases eq_of_heq hx; rfl
      have hσ_rev : φ.holds ((cubeLift σ ≫ CompStruct.cubeRev J) ≫ CubeCat.wk J) := by
        rw [hwk]; exact Face.holds_comp (CubeCat.wk K) hσ
      have hp1 : HEq (u.val ((cubeLift σ ≫ CompStruct.cubeRev J) ≫ CubeCat.wk J) hσ_rev).path
          (u.val (CubeCat.wk K ≫ σ) (Face.holds_comp (CubeCat.wk K) hσ)).path := by
        have h2 : ∀ (τ₁ τ₂ : CubeCat.prod K CubeCat.one ⟶ J) (hτ : τ₁ = τ₂)
            (h₁ : φ.holds τ₁) (h₂ : φ.holds τ₂),
            HEq (u.val τ₁ h₁).path (u.val τ₂ h₂).path := by rintro _ _ rfl _ _; rfl
        exact h2 _ _ hwk hσ_rev _
      have hstep : HEq
          (A.fam.restr (CubeCat.pair (𝟙 (CubeCat.prod K CubeCat.one))
              ((cubeLift σ ≫ CompStruct.cubeRev J) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev))
            _ (u.val ((cubeLift σ ≫ CompStruct.cubeRev J) ≫ CubeCat.wk J) hσ_rev).path)
          (A.fam.restr (CubeCat.pair (𝟙 (CubeCat.prod K CubeCat.one))
              ((cubeLift σ ≫ CompStruct.cubeRev J) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev))
            _ (u.val (CubeCat.wk K ≫ σ) (Face.holds_comp (CubeCat.wk K) hσ)).path) := by
        have h2 : ∀ (τ₁ τ₂ : CubeCat.prod K CubeCat.one ⟶ J) (hτ : τ₁ = τ₂)
            (q₁ : A.fam.fiber (CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ τ₁ ≫ g))
            (q₂ : A.fam.fiber (CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ τ₂ ≫ g)),
            HEq q₁ q₂ →
            HEq (A.fam.restr (CubeCat.pair (𝟙 (CubeCat.prod K CubeCat.one))
                  ((cubeLift σ ≫ CompStruct.cubeRev J) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev))
                (CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ τ₁ ≫ g) q₁)
              (A.fam.restr (CubeCat.pair (𝟙 (CubeCat.prod K CubeCat.one))
                  ((cubeLift σ ≫ CompStruct.cubeRev J) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev))
                (CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ τ₂ ≫ g) q₂) := by
          rintro _ _ rfl _ _ hq; cases eq_of_heq hq; rfl
        exact h2 _ _ hwk _ _ hp1
      refine hstep.trans ?_
      have hp2 : HEq (u.val (CubeCat.wk K ≫ σ) (Face.holds_comp (CubeCat.wk K) hσ)).path
          (A.fam.restr (cubeLift (CubeCat.wk K)) (CubeCat.wk K ≫ σ ≫ g) (u.val σ hσ).path) := by
        refine (hpath_eq _ _ (Category.assoc (CubeCat.wk K) σ g).symm _ _
          (heq_of_eq (A.fam.restr_comp (CubeCat.wk K) σ g b).symm) _ _ hun).symm.trans ?_
        exact cast_heq _ _
      have h3 : ∀ (g₁ g₂ : CubeCat.prod (CubeCat.prod K CubeCat.one) CubeCat.one ⟶ I) (hg : g₁ = g₂)
          (q₁ : A.fam.fiber g₁) (q₂ : A.fam.fiber g₂), HEq q₁ q₂ →
          HEq (A.fam.restr (CubeCat.pair (𝟙 (CubeCat.prod K CubeCat.one))
                ((cubeLift σ ≫ CompStruct.cubeRev J) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev)) g₁ q₁)
            (A.fam.restr (CubeCat.pair (𝟙 (CubeCat.prod K CubeCat.one))
                ((cubeLift σ ≫ CompStruct.cubeRev J) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev)) g₂ q₂) := by
        rintro _ _ rfl _ _ hq; cases eq_of_heq hq; rfl
      refine (h3 _ _ (by rw [← Category.assoc (f := cubeLift (CubeCat.wk K)), cubeLift_wk]; simp only [Category.assoc]) _ _ hp2).trans ?_
      exact (heq_of_eq (A.fam.restr_comp _ (cubeLift (CubeCat.wk K)) _ _).symm).trans
        ((A.fam.restr_heq_of_eq hsec_eq _ _).trans (heq_of_eq (A.fam.restr_id _ _)))
  extend_natural {K J} h g b φ u := by
    -- Both `val` and `path` follow directly from `A.comp.fill_natural h`!
    have hfill_eq : ∀ (u₁ : Tube A.fam (CubeCat.wk J ≫ g) φ)
        (b₁ : A.fam.fiber (CubeCat.face0 J ≫ CubeCat.wk J ≫ g)) (h₁)
        (u₂ : Tube A.fam (CubeCat.wk K ≫ h ≫ g) (Face.subst h φ))
        (b₂ : A.fam.fiber (CubeCat.face0 K ≫ CubeCat.wk K ≫ h ≫ g)) (h₂),
        (∀ {L} (σ : L ⟶ CubeCat.prod K CubeCat.one)
          (hσ : (Face.subst (CubeCat.wk K) (Face.subst h φ)).holds σ),
          HEq ((u₁.pull h).val σ hσ) (u₂.val σ hσ)) →
        HEq (A.fam.restr h (CubeCat.face0 J ≫ CubeCat.wk J ≫ g) b₁) b₂ →
        HEq (A.fam.restr (cubeLift h) (CubeCat.wk J ≫ g) (A.comp.fill (CubeCat.wk J ≫ g) φ u₁ b₁ h₁))
            (A.comp.fill (CubeCat.wk K ≫ h ≫ g) (Face.subst h φ) u₂ b₂ h₂) := by
      intro u₁ b₁ h₁ u₂ b₂ h₂ hu_eq hb_eq
      rw [A.comp.fill_natural h (CubeCat.wk J ≫ g) φ u₁ b₁ h₁]
      have hg_eq : cubeLift h ≫ CubeCat.wk J ≫ g = CubeCat.wk K ≫ h ≫ g := by
        rw [← Category.assoc, cubeLift_wk, Category.assoc]
      have hfill_cong : ∀ (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ I) (hg : g₁ = g₂)
          (t₁ : Tube A.fam g₁ (Face.subst h φ)) (t₂ : Tube A.fam g₂ (Face.subst h φ)) (hu : HEq t₁ t₂)
          (c₁ : A.fam.fiber (CubeCat.face0 K ≫ g₁)) (c₂ : A.fam.fiber (CubeCat.face0 K ≫ g₂)) (hb : HEq c₁ c₂)
          hc₁ hc₂, HEq (A.comp.fill g₁ (Face.subst h φ) t₁ c₁ hc₁) (A.comp.fill g₂ (Face.subst h φ) t₂ c₂ hc₂) := by
        rintro _ _ rfl _ _ hu _ _ hb _ _
        cases eq_of_heq hu; cases eq_of_heq hb; rfl
      refine hfill_cong _ _ hg_eq _ _ ?_ _ _ ?_ _ _
      · have htube : ∀ (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ I) (hg : g₁ = g₂)
            (t₁ : Tube A.fam g₁ (Face.subst h φ)) (t₂ : Tube A.fam g₂ (Face.subst h φ)),
            (∀ {L} (σ : L ⟶ CubeCat.prod K CubeCat.one)
              (hσ : (Face.subst (CubeCat.wk K) (Face.subst h φ)).holds σ),
              HEq (t₁.val σ hσ) (t₂.val σ hσ)) → HEq t₁ t₂ := by
          rintro _ _ rfl t₁ t₂ hv
          exact heq_of_eq (PartialElem.ext fun σ hσ => eq_of_heq (hv σ hσ))
        exact htube _ _ hg_eq _ _ fun {L} σ hσ => hu_eq σ hσ
      · exact (cast_heq _ _).trans hb_eq
    have htube_match : ∀ {L} (σ : L ⟶ CubeCat.prod K CubeCat.one)
        (hσ : (Face.subst (CubeCat.wk K) (Face.subst h φ)).holds σ),
        HEq
          (cast (congrArg A.fam.fiber (by
              dsimp only [CubeCat.wk]; rw [← Category.assoc, CubeCat.pair_fst, Category.id_comp, Category.assoc] :
              CubeCat.pair (𝟙 L) ((σ ≫ cubeLift h) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev) ≫
                CubeCat.wk L ≫ ((σ ≫ cubeLift h) ≫ CubeCat.wk J) ≫ g =
              (σ ≫ cubeLift h) ≫ CubeCat.wk J ≫ g))
            (A.fam.restr (CubeCat.pair (𝟙 L) ((σ ≫ cubeLift h) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev))
              (CubeCat.wk L ≫ ((σ ≫ cubeLift h) ≫ CubeCat.wk J) ≫ g)
              (u.val ((σ ≫ cubeLift h) ≫ CubeCat.wk J) (by
                have heq : Face.subst (cubeLift h) (Face.subst (CubeCat.wk J) φ) =
                    Face.subst (CubeCat.wk K) (Face.subst h φ) := by
                  rw [Face.subst_comp, Face.subst_comp]
                  exact congrArg (fun t => Face.subst t φ) (cubeLift_wk h)
                have h1 : (Face.subst (cubeLift h) (Face.subst (CubeCat.wk J) φ)).holds σ := by
                  rw [heq]; exact hσ
                exact (Face.holds_subst_iff φ (CubeCat.wk J) (σ ≫ cubeLift h)).mp
                  ((Face.holds_subst_iff (Face.subst (CubeCat.wk J) φ) (cubeLift h) σ).mp h1))).path))
          (cast (congrArg A.fam.fiber (by
              dsimp only [CubeCat.wk]; rw [← Category.assoc, CubeCat.pair_fst, Category.id_comp, Category.assoc] :
              CubeCat.pair (𝟙 L) (σ ≫ CubeCat.snd K CubeCat.one ≫ CubeCat.rev) ≫
                CubeCat.wk L ≫ (σ ≫ CubeCat.wk K) ≫ h ≫ g =
              σ ≫ CubeCat.wk K ≫ h ≫ g))
            (A.fam.restr (CubeCat.pair (𝟙 L) (σ ≫ CubeCat.snd K CubeCat.one ≫ CubeCat.rev))
              (CubeCat.wk L ≫ (σ ≫ CubeCat.wk K) ≫ h ≫ g)
              ((u.pull h).val (σ ≫ CubeCat.wk K)
                ((Face.holds_subst_iff (Face.subst h φ) (CubeCat.wk K) σ).mp hσ)).path)) := fun {L} σ hσ => by
      dsimp only [PartialFiber.pull]
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have hwk : (σ ≫ cubeLift h) ≫ CubeCat.wk J = (σ ≫ CubeCat.wk K) ≫ h := by
        rw [Category.assoc, cubeLift_wk, ← Category.assoc]
      have hsnd : (σ ≫ cubeLift h) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev =
          σ ≫ CubeCat.snd K CubeCat.one ≫ CubeCat.rev := by
        rw [Category.assoc, ← Category.assoc (f := cubeLift h)]
        have hL : cubeLift h ≫ CubeCat.snd J CubeCat.one = CubeCat.snd K CubeCat.one := CubeCat.pair_snd ..
        rw [hL]
      have h2 : ∀ (τ₁ τ₂ : L ⟶ J) (hτ : τ₁ = τ₂)
          (s₁ s₂ : L ⟶ CubeCat.one) (hs : s₁ = s₂)
          (h₁ : φ.holds τ₁) (h₂ : φ.holds τ₂),
          HEq (A.fam.restr (CubeCat.pair (𝟙 L) s₁) (CubeCat.wk L ≫ τ₁ ≫ g) (u.val τ₁ h₁).path)
            (A.fam.restr (CubeCat.pair (𝟙 L) s₂) (CubeCat.wk L ≫ τ₂ ≫ g) (u.val τ₂ h₂).path) := by
        rintro _ _ rfl _ _ rfl _ _; rfl
      have hσ_rhs : φ.holds ((σ ≫ CubeCat.wk K) ≫ h) :=
        (Face.holds_subst_iff φ h (σ ≫ CubeCat.wk K)).mp
          ((Face.holds_subst_iff (Face.subst h φ) (CubeCat.wk K) σ).mp hσ)
      refine (h2 _ _ hwk _ _ hsnd _ hσ_rhs).trans ?_
      have h3 : ∀ (g₁ g₂ : L ⟶ I) (hg : g₁ = g₂) (q : A.fam.fiber (CubeCat.wk L ≫ g₁)),
          HEq (A.fam.restr (CubeCat.pair (𝟙 L) (σ ≫ CubeCat.snd K CubeCat.one ≫ CubeCat.rev)) (CubeCat.wk L ≫ g₁) q)
            (A.fam.restr (CubeCat.pair (𝟙 L) (σ ≫ CubeCat.snd K CubeCat.one ≫ CubeCat.rev)) (CubeCat.wk L ≫ g₂)
              (cast (congrArg (fun t => A.fam.fiber (CubeCat.wk L ≫ t)) hg) q)) := by
        rintro _ _ rfl _; rfl
      exact h3 _ _ (Category.assoc (σ ≫ CubeCat.wk K) h g) _
    have hbase_match : HEq
        (A.fam.restr h (CubeCat.face0 J ≫ CubeCat.wk J ≫ g)
          (cast (congrArg A.fam.fiber (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp] : g = CubeCat.face0 J ≫ CubeCat.wk J ≫ g)) b))
        (cast (congrArg A.fam.fiber (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp] : h ≫ g = CubeCat.face0 K ≫ CubeCat.wk K ≫ h ≫ g))
          (A.fam.restr h g b)) := by
      refine (?_ : HEq _ _).trans (cast_heq _ _).symm
      have hcast0 : ∀ (g' : J ⟶ I) (hg' : g = g'),
          HEq (A.fam.restr h g' (cast (congrArg A.fam.fiber hg') b)) (A.fam.restr h g b) := by
        rintro _ rfl; rfl
      exact hcast0 _ (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp])
    apply FiberElem.ext
    · dsimp only [FiberElem.restr]
      refine eq_of_heq ?_
      have hcast : ∀ (g' : J ⟶ I) (hg' : CubeCat.face1 J ≫ CubeCat.wk J ≫ g = g')
          (x : A.fam.fiber (CubeCat.face1 J ≫ CubeCat.wk J ≫ g)),
          HEq (A.fam.restr h g' (cast (congrArg A.fam.fiber hg') x))
            (A.fam.restr h (CubeCat.face1 J ≫ CubeCat.wk J ≫ g) x) := by rintro _ rfl _; rfl
      refine (hcast g (by rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp]) _).trans ?_
      refine (heq_of_eq (A.fam.restr_comp h (CubeCat.face1 J) (CubeCat.wk J ≫ g) _).symm).trans ?_
      refine (A.fam.restr_heq_of_eq (face1_cubeLift h).symm (CubeCat.wk J ≫ g) _).trans ?_
      refine (heq_of_eq (A.fam.restr_comp (CubeCat.face1 K) (cubeLift h) (CubeCat.wk J ≫ g) _)).trans ?_
      refine (?_ : HEq _ _).trans (cast_heq _ _).symm
      have h2 : ∀ (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ I) (hg : g₁ = g₂)
          (x₁ : A.fam.fiber g₁) (x₂ : A.fam.fiber g₂), HEq x₁ x₂ →
          HEq (A.fam.restr (CubeCat.face1 K) g₁ x₁) (A.fam.restr (CubeCat.face1 K) g₂ x₂) := by
        rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      exact h2 _ _ (by rw [← Category.assoc, cubeLift_wk, Category.assoc]) _ _
        (hfill_eq _ _ _ _ _ _ htube_match hbase_match)
    · dsimp only [FiberElem.restr]
      refine eq_of_heq ((cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm))
      have hcast : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I)
          (hg' : CompStruct.cubeRev J ≫ CubeCat.wk J ≫ g = g')
          (x : A.fam.fiber (CompStruct.cubeRev J ≫ CubeCat.wk J ≫ g)),
          HEq (A.fam.restr (cubeLift h) g' (cast (congrArg A.fam.fiber hg') x))
            (A.fam.restr (cubeLift h) (CompStruct.cubeRev J ≫ CubeCat.wk J ≫ g) x) := by rintro _ rfl _; rfl
      refine (hcast (CubeCat.wk J ≫ g) (by rw [← Category.assoc, CompStruct.cubeRev, CubeCat.wk, CubeCat.pair_fst]) _).trans ?_
      refine (heq_of_eq (A.fam.restr_comp (cubeLift h) (CompStruct.cubeRev J) (CubeCat.wk J ≫ g) _).symm).trans ?_
      refine (A.fam.restr_heq_of_eq (CompStruct.cubeRev_natural h) (CubeCat.wk J ≫ g) _).trans ?_
      refine (heq_of_eq (A.fam.restr_comp (CompStruct.cubeRev K) (cubeLift h) (CubeCat.wk J ≫ g) _)).trans ?_
      have h2 : ∀ (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ I) (hg : g₁ = g₂)
          (x₁ : A.fam.fiber g₁) (x₂ : A.fam.fiber g₂), HEq x₁ x₂ →
          HEq (A.fam.restr (CompStruct.cubeRev K) g₁ x₁) (A.fam.restr (CompStruct.cubeRev K) g₂ x₂) := by
        rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      exact h2 _ _ (by rw [← Category.assoc, cubeLift_wk, Category.assoc]) _ _
        (hfill_eq _ _ _ _ _ _ htube_match hbase_match)

/-- Any Lean equivalence `e : X ≃ Y` lifts to a `CubicalEquiv` between discrete fibrations! -/
def ofDiscreteEquiv {X Y : Type u} (e : X ≃ Y) (I : CubeCat) :
    CubicalEquiv (FibFam.ofDiscrete X I) (FibFam.ofDiscrete Y I) where
  toMap := { map := fun _ x => e x, map_restr := fun _ _ _ => rfl }
  extend _ y _ _ :=
    { val := e.symm y
      path := y
      path0 := heq_of_eq (e.apply_symm_apply y).symm
      path1 := HEq.rfl }
  extend_face {_} _ y _ u {_} σ hσ := by
    apply FiberElem.ext
    · have h0 : (u.val σ hσ).path = e (u.val σ hσ).val := eq_of_heq (u.val σ hσ).path0
      have h1 : (u.val σ hσ).path = y := eq_of_heq (u.val σ hσ).path1
      exact e.symm_apply_eq.mpr (h1.symm.trans h0)
    · exact (eq_of_heq (u.val σ hσ).path1).symm
  extend_natural {_ _} _ _ _ _ _ := rfl

end CubicalEquiv

end Cubical

end
