module

public import HoTTLean.Cubical.Glue
public import HoTTLean.Cubical.PiSigma

/-!
# Kan Coercion is a Cubical Equivalence (`HoTTLean.Cubical.CoeEquiv`)

Implements CCHM §6.2: for any fibrant family `E : FibFam.{u} (CubeCat.prod K CubeCat.one)` over a
line `K × 1`, Kan coercion `coeMap E : FamMap (E.pull (face0 K)).fam (E.pull (face1 K)).fam` is a
`CubicalEquiv` (`coeEquiv E`), and by reversal (`cubeRev K`) backwards coercion is a
`CubicalEquiv` (`coeBackEquiv E : CubicalEquiv (E.pull (face1 K)) (E.pull (face0 K))`).

This is the exact equivalence required to form CCHM `Glue` types for the fibrancy (`CompStruct`)
of the cubical universe `U`.
-/

noncomputable section

open CategoryTheory Opposite

namespace Cubical

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe u

/-! ## 1. `CubeCat` Geometry Helpers for `cubeSwap` and `cubeRev` -/

@[simp] private theorem pair_fst_assoc {A B C D : CubeCat} (f : A ⟶ B) (g : A ⟶ C) (h : B ⟶ D) :
    CubeCat.pair f g ≫ CubeCat.fst B C ≫ h = f ≫ h := by
  rw [← Category.assoc, CubeCat.pair_fst]

@[simp] private theorem pair_snd_assoc {A B C D : CubeCat} (f : A ⟶ B) (g : A ⟶ C) (h : C ⟶ D) :
    CubeCat.pair f g ≫ CubeCat.snd B C ≫ h = g ≫ h := by
  rw [← Category.assoc, CubeCat.pair_snd]

open CompStruct in
private theorem restr_cast {I K J : CubeCat} (A : HSFam.{u} I) (f : K ⟶ J)
    {h₁ h₂ : J ⟶ I} (hh : h₁ = h₂) (z : A.fiber h₁) :
    HEq (A.restr f h₂ (cast (congrArg A.fiber hh) z)) (A.restr f h₁ z) := by
  subst hh; rfl

theorem face0_cubeLift_eq {K J : CubeCat} (f : K ⟶ J) :
    CubeCat.face0 K ≫ cubeLift f = f ≫ CubeCat.face0 J := by
  apply CubeCat.prod_hom_ext
  · change (CubeCat.face0 K ≫ cubeLift f) ≫ CubeCat.wk J = (f ≫ CubeCat.face0 J) ≫ CubeCat.wk J
    rw [Category.assoc, cubeLift_wk, ← Category.assoc, CubeCat.face0_wk, Category.id_comp,
      Category.assoc, CubeCat.face0_wk, Category.comp_id]
  · dsimp only [CubeCat.face0, cubeLift]
    rw [Category.assoc, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd, CubeCat.pair_snd]
    rfl

theorem face1_cubeLift_eq {K J : CubeCat} (f : K ⟶ J) :
    CubeCat.face1 K ≫ cubeLift f = f ≫ CubeCat.face1 J := by
  apply CubeCat.prod_hom_ext
  · change (CubeCat.face1 K ≫ cubeLift f) ≫ CubeCat.wk J = (f ≫ CubeCat.face1 J) ≫ CubeCat.wk J
    rw [Category.assoc, cubeLift_wk, ← Category.assoc, CubeCat.face1_wk, Category.id_comp,
      Category.assoc, CubeCat.face1_wk, Category.comp_id]
  · dsimp only [CubeCat.face1, cubeLift]
    rw [Category.assoc, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd, CubeCat.pair_snd]
    rfl

/-- Projection `(x, j, i) ↦ (x, i)` from `(J × 1_j) × 1_i` to `J × 1_i`. -/
private def dropMid (J : CubeCat) :
    CubeCat.prod (CubeCat.prod J CubeCat.one) CubeCat.one ⟶ CubeCat.prod J CubeCat.one :=
  cubeSwap J ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)

private theorem face0_dropMid (J : CubeCat) :
    CubeCat.face0 (CubeCat.prod J CubeCat.one) ≫ dropMid J = CubeCat.wk J ≫ CubeCat.face0 J := by
  apply CubeCat.prod_hom_ext
  · simp only [dropMid, cubeSwap, CubeCat.face0, CubeCat.wk, Category.assoc,
      CubeCat.pair_fst, Category.comp_id]
    rw [← Category.assoc, CubeCat.pair_fst, Category.id_comp]
  · simp only [dropMid, cubeSwap, CubeCat.face0, CubeCat.wk, Category.assoc,
      CubeCat.pair_fst, CubeCat.pair_snd]
    rfl

private theorem face1_dropMid (J : CubeCat) :
    CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ dropMid J = CubeCat.wk J ≫ CubeCat.face1 J := by
  apply CubeCat.prod_hom_ext
  · simp only [dropMid, cubeSwap, CubeCat.face1, CubeCat.wk, Category.assoc,
      CubeCat.pair_fst, Category.comp_id]
    rw [← Category.assoc, CubeCat.pair_fst, Category.id_comp]
  · simp only [dropMid, cubeSwap, CubeCat.face1, CubeCat.wk, Category.assoc,
      CubeCat.pair_fst, CubeCat.pair_snd]
    rfl

private theorem cubeLift_face0_dropMid (J : CubeCat) :
    cubeLift (CubeCat.face0 J) ≫ dropMid J = 𝟙 (CubeCat.prod J CubeCat.one) := by
  apply CubeCat.prod_hom_ext
  · simp only [dropMid, cubeSwap, cubeLift, CubeCat.face0, CubeCat.wk, Category.assoc,
      CubeCat.pair_fst, Category.id_comp]
    rw [← Category.assoc, CubeCat.pair_fst, Category.assoc, CubeCat.pair_fst, Category.comp_id]
  · simp only [dropMid, cubeSwap, cubeLift, CubeCat.face0, CubeCat.wk, Category.assoc,
      CubeCat.pair_fst, CubeCat.pair_snd, Category.id_comp]

private theorem cubeLift_face1_dropMid (J : CubeCat) :
    cubeLift (CubeCat.face1 J) ≫ dropMid J = 𝟙 (CubeCat.prod J CubeCat.one) := by
  apply CubeCat.prod_hom_ext
  · simp only [dropMid, cubeSwap, cubeLift, CubeCat.face1, CubeCat.wk, Category.assoc,
      CubeCat.pair_fst, Category.id_comp]
    rw [← Category.assoc, CubeCat.pair_fst, Category.assoc, CubeCat.pair_fst, Category.comp_id]
  · simp only [dropMid, cubeSwap, cubeLift, CubeCat.face1, CubeCat.wk, Category.assoc,
      CubeCat.pair_fst, CubeCat.pair_snd, Category.id_comp]

private theorem dropMid_natural {K J : CubeCat} (f : K ⟶ J) :
    cubeLift (cubeLift f) ≫ dropMid J = dropMid K ≫ cubeLift f := by
  dsimp only [dropMid]
  rw [← Category.assoc, cubeSwap_natural, Category.assoc, cubeLift_wk, ← Category.assoc]

private theorem holds_face0_eq0_coe (K : CubeCat) :
    (Face.eq0 (CubeCat.snd K CubeCat.one 0)).holds (CubeCat.face0 K) := by
  rw [Face.holds, Face.eq_top_iff_mid]
  change decide (K3.eval (CubeCat.snd K CubeCat.one 0)
    (fun i => K3.eval (CubeCat.face0 K i) (fun _ => .mid)) = .bot) = true
  rw [← K3.eval_subst (σ := CubeCat.face0 K)]
  have hp : FreeDM.subst (CubeCat.face0 K) (CubeCat.snd K CubeCat.one 0) = FreeDM.bot :=
    congrFun (CubeCat.pair_snd (𝟙 K) (fun _ => FreeDM.bot)) 0
  rw [hp]; rfl

private theorem holds_face1_eq1_coe (K : CubeCat) :
    (Face.eq1 (CubeCat.snd K CubeCat.one 0)).holds (CubeCat.face1 K) := by
  rw [Face.holds, Face.eq_top_iff_mid]
  change decide (K3.eval (CubeCat.snd K CubeCat.one 0)
    (fun i => K3.eval (CubeCat.face1 K i) (fun _ => .mid)) = .top) = true
  rw [← K3.eval_subst (σ := CubeCat.face1 K)]
  have hp : FreeDM.subst (CubeCat.face1 K) (CubeCat.snd K CubeCat.one 0) = FreeDM.top :=
    congrFun (CubeCat.pair_snd (𝟙 K) (fun _ => FreeDM.top)) 0
  rw [hp]; rfl

private theorem union_val_left {I J : CubeCat} {A : HSFam.{u} I} {g : J ⟶ I} {φ ψ : Face J.dim}
    (u : PartialElem A g φ) (v : PartialElem A g ψ) (hcompat)
    {K : CubeCat} (σ : K ⟶ J) (hφ : φ.holds σ) (h : (Face.or φ ψ).holds σ) :
    (PartialElem.union u v hcompat).val σ h = u.val σ hφ :=
  PartialElem.union_left u v hcompat σ hφ

private theorem union_val_right {I J : CubeCat} {A : HSFam.{u} I} {g : J ⟶ I} {φ ψ : Face J.dim}
    (u : PartialElem A g φ) (v : PartialElem A g ψ) (hcompat)
    {K : CubeCat} (σ : K ⟶ J) (hψ : ψ.holds σ) (h : (Face.or φ ψ).holds σ) :
    (PartialElem.union u v hcompat).val σ h = v.val σ hψ :=
  PartialElem.union_right u v hcompat σ hψ

private theorem not_eq0_and_eq1 {M L : CubeCat} (σ : L ⟶ CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one)
    (h0 : (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) (Face.eq0 (CubeCat.snd M CubeCat.one 0))).holds σ)
    (h1 : (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) (Face.eq1 (CubeCat.snd M CubeCat.one 0))).holds σ) :
    False := by
  have h0' := (Face.holds_eq0_iff _ _).mp ((Face.holds_subst_iff (Face.eq0 (CubeCat.snd M CubeCat.one 0)) _ σ).mp h0)
  have h1' := (Face.holds_eq1_iff _ _).mp ((Face.holds_subst_iff (Face.eq1 (CubeCat.snd M CubeCat.one 0)) _ σ).mp h1)
  rw [h0'] at h1'
  have hne := congrArg (fun r => K3.eval r (fun _ => .mid)) h1'
  simp [K3.eval_bot, K3.eval_top] at hne

/-! ## 2. Kan Coercion Family Map `coeMap` -/

/-- Kan coercion `E(0) ⟶ E(1)` as a natural family map `FamMap (E.pull (face0 K)).fam (E.pull (face1 K)).fam`. -/
def coeMap {K : CubeCat} (E : FibFam.{u} (CubeCat.prod K CubeCat.one)) :
    FamMap (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam where
  map {J} g a :=
    let a0 : E.fam.fiber (CubeCat.face0 J ≫ cubeLift g) :=
      cast (congrArg E.fam.fiber (face0_cubeLift_eq g).symm) a
    cast (congrArg E.fam.fiber (face1_cubeLift_eq g)) (E.comp.coe (cubeLift g) a0)
  map_restr {L J} f g a := by
    dsimp only [FibFam.pull, HSFam.pull]
    have hcast1 : ∀ (h₁ h₂ : J ⟶ CubeCat.prod K CubeCat.one) (hh : h₁ = h₂) (x : E.fam.fiber h₁),
        HEq (E.fam.restr f h₂ (cast (congrArg E.fam.fiber hh) x)) (E.fam.restr f h₁ x) := by
      rintro _ _ rfl _; rfl
    refine eq_of_heq ((hcast1 _ _ (face1_cubeLift_eq g) _).trans ?_)
    have hnat := E.comp.comp_natural f (cubeLift g) Face.bot
      (PartialElem.bot E.fam (cubeLift g))
      (cast (congrArg E.fam.fiber (face0_cubeLift_eq g).symm) a)
      (fun _ h => False.elim (Face.not_holds_bot h))
    refine hnat.trans ?_
    refine (?_ : HEq _ _).trans (cast_heq _ _).symm
    have hbot : Face.subst f Face.bot = Face.bot := by ext _; rfl
    have hcomp_cong : ∀ (l₁ l₂ : CubeCat.prod L CubeCat.one ⟶ CubeCat.prod K CubeCat.one) (hl : l₁ = l₂)
        (φ₁ φ₂ : Face L.dim) (hφ : φ₁ = φ₂)
        (u₁ : Tube E.fam l₁ φ₁) (u₂ : Tube E.fam l₂ φ₂)
        (b₁ : E.fam.fiber (CubeCat.face0 L ≫ l₁)) (b₂ : E.fam.fiber (CubeCat.face0 L ≫ l₂))
        (ha₁ ha₂),
        HEq u₁ u₂ → HEq b₁ b₂ →
        HEq (E.comp.comp l₁ φ₁ u₁ b₁ ha₁) (E.comp.comp l₂ φ₂ u₂ b₂ ha₂) := by
      rintro _ _ rfl _ _ rfl u₁ u₂ b₁ b₂ ha₁ ha₂ hu hb
      cases eq_of_heq hb
      have : u₁ = u₂ := eq_of_heq hu
      subst this; rfl
    refine hcomp_cong _ _ (cubeLift_comp f g).symm _ _ hbot _ _ _ _ _ _ ?_ ?_
    · have hbot_eq : ∀ (l₁ l₂ : CubeCat.prod L CubeCat.one ⟶ CubeCat.prod K CubeCat.one) (hl : l₁ = l₂)
          (φ₁ φ₂ : Face L.dim) (hφ : φ₁ = φ₂) (u₁ : Tube E.fam l₁ φ₁) (u₂ : Tube E.fam l₂ φ₂),
          (∀ {M} (τ : M ⟶ CubeCat.prod L CubeCat.one), ¬ (Face.subst (CubeCat.wk L) φ₁).holds τ) →
          HEq u₁ u₂ := by
        rintro _ _ rfl _ _ rfl u₁ u₂ hno
        exact heq_of_eq (PartialElem.ext fun τ hτ => False.elim (hno τ hτ))
      exact hbot_eq _ _ (cubeLift_comp f g).symm _ _ hbot _ _ (fun τ hτ => by
        rw [hbot] at hτ
        have h : Face.subst (CubeCat.wk L) Face.bot = Face.bot := by ext _; rfl
        rw [h] at hτ; exact Face.not_holds_bot hτ)
    · refine (cast_heq _ _).trans ?_
      have hcast0 : ∀ (h₁ h₂ : J ⟶ CubeCat.prod K CubeCat.one) (hh : h₁ = h₂) (x : E.fam.fiber h₁),
          HEq (E.fam.restr f h₂ (cast (congrArg E.fam.fiber hh) x)) (E.fam.restr f h₁ x) := by
        rintro _ _ rfl _; rfl
      exact (hcast0 _ _ (face0_cubeLift_eq g).symm a).trans (cast_heq _ _).symm

/-! ## 3. CCHM §6.2 2-Step Fiber Extension for `coeMap E` -/

section CoeExtend

open CompStruct

variable {K : CubeCat} (E : FibFam.{u} (CubeCat.prod K CubeCat.one))

/-- Helper: Kan fill of `a` along `cubeLift g` with empty tube `φ = ⊥`. -/
private def coeFill {J : CubeCat} (g : J ⟶ K) (a : E.fam.fiber (g ≫ CubeCat.face0 K)) :
    E.fam.fiber (cubeLift g) :=
  E.comp.fill (cubeLift g) Face.bot (PartialElem.bot E.fam (cubeLift g))
    (cast (congrArg E.fam.fiber (face0_cubeLift_eq g).symm) a)
    (fun _ h => False.elim (Face.not_holds_bot h))

private theorem coeFill_face0 {J : CubeCat} (g : J ⟶ K) (a : E.fam.fiber (g ≫ CubeCat.face0 K)) :
    HEq (E.fam.restr (CubeCat.face0 J) (cubeLift g) (coeFill E g a)) a :=
  (heq_of_eq (E.comp.fill_face0 (cubeLift g) Face.bot (PartialElem.bot E.fam (cubeLift g))
    (cast (congrArg E.fam.fiber (face0_cubeLift_eq g).symm) a)
    (fun _ h => False.elim (Face.not_holds_bot h)))).trans (cast_heq _ _)

private theorem coeFill_face1 {J : CubeCat} (g : J ⟶ K) (a : E.fam.fiber (g ≫ CubeCat.face0 K)) :
    HEq (E.fam.restr (CubeCat.face1 J) (cubeLift g) (coeFill E g a)) ((coeMap E).map g a) :=
  (heq_of_eq (E.comp.fill_face1 (cubeLift g) Face.bot (PartialElem.bot E.fam (cubeLift g))
    (cast (congrArg E.fam.fiber (face0_cubeLift_eq g).symm) a)
    (fun _ h => False.elim (Face.not_holds_bot h)))).trans (cast_heq _ _).symm

private theorem coeFill_natural {L J : CubeCat} (f : L ⟶ J) (g : J ⟶ K)
    (a : E.fam.fiber (g ≫ CubeCat.face0 K)) :
    HEq (E.fam.restr (cubeLift f) (cubeLift g) (coeFill E g a))
      (coeFill E (f ≫ g) (E.fam.restr f (g ≫ CubeCat.face0 K) a)) := by
  have hnat := E.comp.fill_natural f (cubeLift g) Face.bot (PartialElem.bot E.fam (cubeLift g))
    (cast (congrArg E.fam.fiber (face0_cubeLift_eq g).symm) a)
    (fun _ h => False.elim (Face.not_holds_bot h))
  refine (heq_of_eq hnat).trans ?_
  have hbot : Face.subst f Face.bot = Face.bot := by ext _; rfl
  have hfill_cong : ∀ (l₁ l₂ : CubeCat.prod L CubeCat.one ⟶ CubeCat.prod K CubeCat.one) (hl : l₁ = l₂)
      (φ₁ φ₂ : Face L.dim) (hφ : φ₁ = φ₂)
      (u₁ : Tube E.fam l₁ φ₁) (u₂ : Tube E.fam l₂ φ₂)
      (b₁ : E.fam.fiber (CubeCat.face0 L ≫ l₁)) (b₂ : E.fam.fiber (CubeCat.face0 L ≫ l₂))
      (ha₁ ha₂),
      HEq u₁ u₂ → HEq b₁ b₂ →
      HEq (E.comp.fill l₁ φ₁ u₁ b₁ ha₁) (E.comp.fill l₂ φ₂ u₂ b₂ ha₂) := by
    rintro _ _ rfl _ _ rfl u₁ u₂ b₁ b₂ ha₁ ha₂ hu hb
    cases eq_of_heq hb; cases eq_of_heq hu; rfl
  refine hfill_cong _ _ (cubeLift_comp f g).symm _ _ hbot _ _ _ _ _ _ ?_ ?_
  · have hbot_eq : ∀ (l₁ l₂ : CubeCat.prod L CubeCat.one ⟶ CubeCat.prod K CubeCat.one) (hl : l₁ = l₂)
        (φ₁ φ₂ : Face L.dim) (hφ : φ₁ = φ₂) (u₁ : Tube E.fam l₁ φ₁) (u₂ : Tube E.fam l₂ φ₂),
        (∀ {M} (τ : M ⟶ CubeCat.prod L CubeCat.one), ¬ (Face.subst (CubeCat.wk L) φ₁).holds τ) →
        HEq u₁ u₂ := by
      rintro _ _ rfl _ _ rfl u₁ u₂ hno
      exact heq_of_eq (PartialElem.ext fun τ hτ => False.elim (hno τ hτ))
    exact hbot_eq _ _ (cubeLift_comp f g).symm _ _ hbot _ _ (fun τ hτ => by
      rw [hbot] at hτ
      have h : Face.subst (CubeCat.wk L) Face.bot = Face.bot := by ext _; rfl
      rw [h] at hτ; exact Face.not_holds_bot hτ)
  · refine (cast_heq _ _).trans ?_
    have hcast0 : ∀ (h₁ h₂ : J ⟶ CubeCat.prod K CubeCat.one) (hh : h₁ = h₂) (x : E.fam.fiber h₁),
        HEq (E.fam.restr f h₂ (cast (congrArg E.fam.fiber hh) x)) (E.fam.restr f h₁ x) := by
      rintro _ _ rfl _; rfl
    exact (hcast0 _ _ (face0_cubeLift_eq g).symm a).trans (cast_heq _ _).symm

/-- **Step 0** (on a single `FiberElem`): given `(a, p)` over `g : M ⟶ K` with `p : Path (coe a) b`,
    fills the square `H(i, j)` in `E(g, i)` (constant in `j`) with:
    - `j = 0`: `coeFill E g a`
    - `i = 0`: constant `a`
    - `i = 1`: `p`
    - `j = 1`: a line `q(i)` in `E(g, i)` from `a` (at `i = 0`) to `b` (at `i = 1`)! -/
private def step0Tube {M : CubeCat} (g : M ⟶ K) (b : E.fam.fiber (g ≫ CubeCat.face1 K))
    (x : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g b) :
    Tube E.fam (CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ cubeLift g)
      (Face.or (Face.eq0 (CubeCat.snd M CubeCat.one 0)) (Face.eq1 (CubeCat.snd M CubeCat.one 0))) :=
  let g_sq := CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ cubeLift g
  let φ0 := Face.eq0 (CubeCat.snd M CubeCat.one 0)
  let φ1 := Face.eq1 (CubeCat.snd M CubeCat.one 0)
  let side0 : PartialElem E.fam g_sq (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) φ0) :=
    have h0_eq : ∀ {L : CubeCat} (τ : L ⟶ CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one),
        (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) φ0).holds τ →
        τ ≫ g_sq = (τ ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ CubeCat.wk M) ≫ g ≫ CubeCat.face0 K := by
      intro L τ hτ
      have hτ' := (Face.holds_subst_iff φ0 (CubeCat.wk (CubeCat.prod M CubeCat.one)) τ).mp hτ
      have hbot : FreeDM.subst (τ ≫ CubeCat.wk (CubeCat.prod M CubeCat.one)) (CubeCat.snd M CubeCat.one 0) = FreeDM.bot :=
        (Face.holds_eq0_iff _ _).mp hτ'
      have hsec : τ ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) =
          (τ ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ CubeCat.wk M) ≫ CubeCat.face0 M := by
        apply CubeCat.prod_hom_ext
        · dsimp only [CubeCat.face0, CubeCat.wk]
          rw [Category.assoc, Category.assoc, CubeCat.pair_fst, Category.comp_id]
        · simp only [CubeCat.face0, Category.assoc, CubeCat.pair_snd]
          funext k; rcases k with ⟨k, hk⟩; match k, hk with | 0, _ => exact hbot
      dsimp only [g_sq]
      rw [← Category.assoc, hsec, Category.assoc, face0_cubeLift_eq, ← Category.assoc]
    { val := fun {L} τ hτ =>
        cast (congrArg E.fam.fiber (h0_eq τ hτ).symm)
          (E.fam.restr (τ ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ CubeCat.wk M) (g ≫ CubeCat.face0 K) x.val)
      nat := fun {N L} h τ hτ => by
        refine eq_of_heq ((restr_cast E.fam h (h0_eq τ hτ).symm _).trans ?_)
        refine (heq_of_eq (E.fam.restr_comp h _ (g ≫ CubeCat.face0 K) x.val).symm).trans ?_
        exact (E.fam.restr_heq_of_eq (by simp only [Category.assoc]) _ x.val).trans (cast_heq _ _).symm }
  let side1 : PartialElem E.fam g_sq (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) φ1) :=
    have h1_eq : ∀ {L : CubeCat} (τ : L ⟶ CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one),
        (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) φ1).holds τ →
        τ ≫ g_sq = CubeCat.pair (τ ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ CubeCat.wk M)
          (τ ≫ CubeCat.snd (CubeCat.prod M CubeCat.one) CubeCat.one) ≫ CubeCat.wk M ≫ g ≫ CubeCat.face1 K := by
      intro L τ hτ
      have hτ' := (Face.holds_subst_iff φ1 (CubeCat.wk (CubeCat.prod M CubeCat.one)) τ).mp hτ
      have htop : FreeDM.subst (τ ≫ CubeCat.wk (CubeCat.prod M CubeCat.one)) (CubeCat.snd M CubeCat.one 0) = FreeDM.top :=
        (Face.holds_eq1_iff _ _).mp hτ'
      have hsec : τ ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) =
          (τ ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ CubeCat.wk M) ≫ CubeCat.face1 M := by
        apply CubeCat.prod_hom_ext
        · dsimp only [CubeCat.face1, CubeCat.wk]
          rw [Category.assoc, Category.assoc, CubeCat.pair_fst, Category.comp_id]
        · simp only [CubeCat.face1, Category.assoc, CubeCat.pair_snd]
          funext k; rcases k with ⟨k, hk⟩; match k, hk with | 0, _ => exact htop
      have hp_wk : CubeCat.pair (τ ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ CubeCat.wk M)
            (τ ≫ CubeCat.snd (CubeCat.prod M CubeCat.one) CubeCat.one) ≫ CubeCat.wk M =
          τ ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ CubeCat.wk M := CubeCat.pair_fst ..
      dsimp only [g_sq]
      calc τ ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ cubeLift g
          = (τ ≫ CubeCat.wk (CubeCat.prod M CubeCat.one)) ≫ cubeLift g := (Category.assoc ..).symm
        _ = ((τ ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ CubeCat.wk M) ≫ CubeCat.face1 M) ≫ cubeLift g := by rw [hsec]
        _ = (τ ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ CubeCat.wk M) ≫ g ≫ CubeCat.face1 K := by
            rw [Category.assoc, face1_cubeLift_eq]
        _ = CubeCat.pair (τ ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ CubeCat.wk M)
              (τ ≫ CubeCat.snd (CubeCat.prod M CubeCat.one) CubeCat.one) ≫ CubeCat.wk M ≫ g ≫ CubeCat.face1 K := by
            simp only [CubeCat.wk, pair_fst_assoc]
    { val := fun {L} τ hτ =>
        cast (congrArg E.fam.fiber (h1_eq τ hτ).symm)
          (E.fam.restr (CubeCat.pair (τ ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ CubeCat.wk M)
            (τ ≫ CubeCat.snd (CubeCat.prod M CubeCat.one) CubeCat.one)) (CubeCat.wk M ≫ g ≫ CubeCat.face1 K) x.path)
      nat := fun {N L} h τ hτ => by
        refine eq_of_heq ((restr_cast E.fam h (h1_eq τ hτ).symm _).trans ?_)
        refine (heq_of_eq (E.fam.restr_comp h _ (CubeCat.wk M ≫ g ≫ CubeCat.face1 K) x.path).symm).trans ?_
        have hproj : h ≫ CubeCat.pair (τ ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ CubeCat.wk M)
              (τ ≫ CubeCat.snd (CubeCat.prod M CubeCat.one) CubeCat.one) =
            CubeCat.pair ((h ≫ τ) ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ CubeCat.wk M)
              ((h ≫ τ) ≫ CubeCat.snd (CubeCat.prod M CubeCat.one) CubeCat.one) := by
          apply CubeCat.prod_hom_ext
          · simp only [CubeCat.wk, Category.assoc, CubeCat.pair_fst]
          · simp only [Category.assoc, CubeCat.pair_snd]
        exact (E.fam.restr_heq_of_eq hproj _ x.path).trans (cast_heq _ _).symm }
  have hsubst_or : Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) (Face.or φ0 φ1) =
      Face.or (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) φ0)
        (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) φ1) := by
    ext _; rfl
  cast (congrArg (PartialElem E.fam g_sq) hsubst_or.symm)
    (PartialElem.union side0 side1 fun {L} τ h0 h1 => by
      exfalso
      have h0' := (Face.holds_eq0_iff _ _).mp ((Face.holds_subst_iff φ0 _ τ).mp h0)
      have h1' := (Face.holds_eq1_iff _ _).mp ((Face.holds_subst_iff φ1 _ τ).mp h1)
      rw [h0'] at h1'
      have hne := congrArg (fun r => K3.eval r (fun _ => .mid)) h1'
      simp [K3.eval_bot, K3.eval_top] at hne)

private theorem step0Agree {M : CubeCat} (g : M ⟶ K) (b : E.fam.fiber (g ≫ CubeCat.face1 K))
    (x : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g b)
    {L : CubeCat} (τ : L ⟶ CubeCat.prod M CubeCat.one)
    (hτ : (Face.or (Face.eq0 (CubeCat.snd M CubeCat.one 0)) (Face.eq1 (CubeCat.snd M CubeCat.one 0))).holds τ) :
    E.fam.restr τ (CubeCat.face0 (CubeCat.prod M CubeCat.one) ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ cubeLift g)
      (cast (congrArg E.fam.fiber (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp])) (coeFill E g x.val)) =
    (step0Tube E g b x).at0.val τ hτ := by
  have hsubst_or : Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one))
        (Face.or (Face.eq0 (CubeCat.snd M CubeCat.one 0)) (Face.eq1 (CubeCat.snd M CubeCat.one 0))) =
      Face.or (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) (Face.eq0 (CubeCat.snd M CubeCat.one 0)))
        (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) (Face.eq1 (CubeCat.snd M CubeCat.one 0))) := by
    ext _; rfl
  have hcast_lhs : HEq
      (E.fam.restr τ (CubeCat.face0 (CubeCat.prod M CubeCat.one) ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ cubeLift g)
        (cast (congrArg E.fam.fiber (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp])) (coeFill E g x.val)))
      (E.fam.restr τ (cubeLift g) (coeFill E g x.val)) :=
    restr_cast E.fam τ (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp]) _
  refine eq_of_heq (hcast_lhs.trans ?_)
  dsimp only [Tube.at0, step0Tube]
  have hpe_cast : ∀ {φ₁ φ₂ : Face (CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one).dim}
      (hφ : φ₁ = φ₂) (u : PartialElem E.fam (CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ cubeLift g) φ₁)
      (ρ : L ⟶ CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one) (h₁ : φ₁.holds ρ) (h₂ : φ₂.holds ρ),
      (cast (congrArg (PartialElem E.fam (CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ cubeLift g)) hφ) u).val ρ h₂ =
        u.val ρ h₁ := by
    rintro _ _ rfl _ _ _ _; rfl
  rcases (Face.holds_or_iff _ _ τ).mp hτ with h0 | h1
  · have h0' : (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) (Face.eq0 (CubeCat.snd M CubeCat.one 0))).holds
        (τ ≫ CubeCat.face0 (CubeCat.prod M CubeCat.one)) := by
      rw [Face.holds_subst_iff, Category.assoc, CubeCat.face0_wk, Category.comp_id]; exact h0
    rw [hpe_cast hsubst_or.symm _ (τ ≫ CubeCat.face0 (CubeCat.prod M CubeCat.one))
      ((Face.holds_or_iff _ _ _).mpr (Or.inl h0')) _,
      PartialElem.union_left _ _ (fun σ h0 h1 => False.elim (not_eq0_and_eq1 σ h0 h1)) _ h0']
    refine (?_ : HEq _ _).trans (cast_heq _ _).symm
    have hbot : FreeDM.subst τ (CubeCat.snd M CubeCat.one 0) = FreeDM.bot := (Face.holds_eq0_iff _ _).mp h0
    have hsec : τ = (τ ≫ CubeCat.wk M) ≫ CubeCat.face0 M := by
      apply CubeCat.prod_hom_ext
      · dsimp only [CubeCat.face0, CubeCat.wk]; rw [Category.assoc, CubeCat.pair_fst, Category.comp_id]
      · dsimp only [CubeCat.face0]; rw [Category.assoc, CubeCat.pair_snd]
        funext k; rcases k with ⟨k, hk⟩; match k, hk with | 0, _ => exact hbot
    refine (E.fam.restr_heq_of_eq hsec (cubeLift g) (coeFill E g x.val)).trans ?_
    refine (heq_of_eq (E.fam.restr_comp (τ ≫ CubeCat.wk M) (CubeCat.face0 M) (cubeLift g) (coeFill E g x.val))).trans ?_
    have hf0 := coeFill_face0 E g x.val
    have haux : ∀ (h₁ h₂ : M ⟶ CubeCat.prod K CubeCat.one) (hh : h₁ = h₂)
        (z₁ : E.fam.fiber h₁) (z₂ : E.fam.fiber h₂), HEq z₁ z₂ →
        HEq (E.fam.restr (τ ≫ CubeCat.wk M) h₁ z₁) (E.fam.restr (τ ≫ CubeCat.wk M) h₂ z₂) := by
      rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
    refine (haux _ _ (face0_cubeLift_eq g) _ _ hf0).trans ?_
    exact E.fam.restr_heq_of_eq (by rw [Category.assoc, ← Category.assoc (f := CubeCat.face0 _), CubeCat.face0_wk, Category.id_comp]) _ x.val
  · have h1' : (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) (Face.eq1 (CubeCat.snd M CubeCat.one 0))).holds
        (τ ≫ CubeCat.face0 (CubeCat.prod M CubeCat.one)) := by
      rw [Face.holds_subst_iff, Category.assoc, CubeCat.face0_wk, Category.comp_id]; exact h1
    rw [hpe_cast hsubst_or.symm _ (τ ≫ CubeCat.face0 (CubeCat.prod M CubeCat.one))
      ((Face.holds_or_iff _ _ _).mpr (Or.inr h1')) _,
      PartialElem.union_right _ _ (fun σ h0 h1 => False.elim (not_eq0_and_eq1 σ h0 h1)) _ h1']
    refine (?_ : HEq _ _).trans (cast_heq _ _).symm
    have htop : FreeDM.subst τ (CubeCat.snd M CubeCat.one 0) = FreeDM.top := (Face.holds_eq1_iff _ _).mp h1
    have hsec : τ = (τ ≫ CubeCat.wk M) ≫ CubeCat.face1 M := by
      apply CubeCat.prod_hom_ext
      · dsimp only [CubeCat.face1, CubeCat.wk]; rw [Category.assoc, CubeCat.pair_fst, Category.comp_id]
      · dsimp only [CubeCat.face1]; rw [Category.assoc, CubeCat.pair_snd]
        funext k; rcases k with ⟨k, hk⟩; match k, hk with | 0, _ => exact htop
    refine (E.fam.restr_heq_of_eq hsec (cubeLift g) (coeFill E g x.val)).trans ?_
    refine (heq_of_eq (E.fam.restr_comp (τ ≫ CubeCat.wk M) (CubeCat.face1 M) (cubeLift g) (coeFill E g x.val))).trans ?_
    have hf1 := coeFill_face1 E g x.val
    have haux : ∀ (h₁ h₂ : M ⟶ CubeCat.prod K CubeCat.one) (hh : h₁ = h₂)
        (z₁ : E.fam.fiber h₁) (z₂ : E.fam.fiber h₂), HEq z₁ z₂ →
        HEq (E.fam.restr (τ ≫ CubeCat.wk M) h₁ z₁) (E.fam.restr (τ ≫ CubeCat.wk M) h₂ z₂) := by
      rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
    refine (haux _ _ (face1_cubeLift_eq g) _ _ hf1).trans ?_
    have hp0 := x.path0
    have haux2 : ∀ (h₁ h₂ : M ⟶ CubeCat.prod K CubeCat.one) (hh : h₁ = h₂)
        (z₁ : E.fam.fiber h₁) (z₂ : E.fam.fiber h₂), HEq z₁ z₂ →
        HEq (E.fam.restr (τ ≫ CubeCat.wk M) h₁ z₁) (E.fam.restr (τ ≫ CubeCat.wk M) h₂ z₂) := by
      rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
    refine (haux2 _ _ (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp]) _ _ hp0.symm).trans ?_
    refine (heq_of_eq (E.fam.restr_comp (τ ≫ CubeCat.wk M) (CubeCat.face0 M) _ x.path).symm).trans ?_
    have hproj : (τ ≫ CubeCat.wk M) ≫ CubeCat.face0 M =
        CubeCat.pair ((τ ≫ CubeCat.face0 (CubeCat.prod M CubeCat.one)) ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ CubeCat.wk M)
          ((τ ≫ CubeCat.face0 (CubeCat.prod M CubeCat.one)) ≫ CubeCat.snd (CubeCat.prod M CubeCat.one) CubeCat.one) := by
      apply CubeCat.prod_hom_ext
      · simp only [CubeCat.face0, CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc, Category.comp_id, Category.id_comp]
      · simp only [CubeCat.face0, Category.assoc, CubeCat.pair_snd]
        rfl
    exact E.fam.restr_heq_of_eq hproj _ x.path

/-- Step 0 filler `H(i, j)` in `E.fam.fiber (wk (M × 1) ≫ cubeLift g)`. -/
private def step0Fill {M : CubeCat} (g : M ⟶ K) (b : E.fam.fiber (g ≫ CubeCat.face1 K))
    (x : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g b) :
    E.fam.fiber (CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ cubeLift g) :=
  E.comp.fill (CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ cubeLift g)
    (Face.or (Face.eq0 (CubeCat.snd M CubeCat.one 0)) (Face.eq1 (CubeCat.snd M CubeCat.one 0)))
    (step0Tube E g b x)
    (cast (congrArg E.fam.fiber (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp])) (coeFill E g x.val))
    (step0Agree E g b x)

/-- Step 0 `j = 1` lid `q(i)` in `E.fam.fiber (cubeLift g)` from `x.val` (at `i = 0`) to `b` (at `i = 1`). -/
private def step0Lid {M : CubeCat} (g : M ⟶ K) (b : E.fam.fiber (g ≫ CubeCat.face1 K))
    (x : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g b) :
    E.fam.fiber (cubeLift g) :=
  cast (congrArg E.fam.fiber (by rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp]))
    (E.fam.restr (CubeCat.face1 (CubeCat.prod M CubeCat.one))
      (CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ cubeLift g) (step0Fill E g b x))

private theorem step0Lid_face0 {M : CubeCat} (g : M ⟶ K) (b : E.fam.fiber (g ≫ CubeCat.face1 K))
    (x : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g b) :
    HEq (E.fam.restr (CubeCat.face0 M) (cubeLift g) (step0Lid E g b x)) x.val := by
  dsimp only [step0Lid]
  refine (restr_cast E.fam (CubeCat.face0 M) (by rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp]) _).trans ?_
  refine (heq_of_eq (E.fam.restr_comp (CubeCat.face0 M) (CubeCat.face1 (CubeCat.prod M CubeCat.one)) _ _).symm).trans ?_
  have h0 : (Face.or (Face.eq0 (CubeCat.snd M CubeCat.one 0)) (Face.eq1 (CubeCat.snd M CubeCat.one 0))).holds (CubeCat.face0 M) :=
    (Face.holds_or_iff _ _ _).mpr (Or.inl (holds_face0_eq0_coe M))
  have h0_lift : (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one))
      (Face.or (Face.eq0 (CubeCat.snd M CubeCat.one 0)) (Face.eq1 (CubeCat.snd M CubeCat.one 0)))).holds
      (CubeCat.face0 M ≫ CubeCat.face1 (CubeCat.prod M CubeCat.one)) := by
    rw [Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id]; exact h0
  refine (heq_of_eq (E.comp.fill_tube (CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ cubeLift g)
    (Face.or (Face.eq0 (CubeCat.snd M CubeCat.one 0)) (Face.eq1 (CubeCat.snd M CubeCat.one 0)))
    (step0Tube E g b x) _ (step0Agree E g b x) (CubeCat.face0 M ≫ CubeCat.face1 (CubeCat.prod M CubeCat.one)) h0_lift)).trans ?_
  dsimp only [step0Tube]
  have hsubst_or : Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one))
        (Face.or (Face.eq0 (CubeCat.snd M CubeCat.one 0)) (Face.eq1 (CubeCat.snd M CubeCat.one 0))) =
      Face.or (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) (Face.eq0 (CubeCat.snd M CubeCat.one 0)))
        (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) (Face.eq1 (CubeCat.snd M CubeCat.one 0))) := by
    ext _; rfl
  have hpe_cast : ∀ {φ₁ φ₂ : Face (CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one).dim}
      (hφ : φ₁ = φ₂) (u : PartialElem E.fam (CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ cubeLift g) φ₁)
      (ρ : M ⟶ CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one) (h₁ : φ₁.holds ρ) (h₂ : φ₂.holds ρ),
      (cast (congrArg (PartialElem E.fam (CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ cubeLift g)) hφ) u).val ρ h₂ =
        u.val ρ h₁ := by rintro _ _ rfl _ _ _ _; rfl
  have h0' : (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) (Face.eq0 (CubeCat.snd M CubeCat.one 0))).holds
      (CubeCat.face0 M ≫ CubeCat.face1 (CubeCat.prod M CubeCat.one)) := by
    rw [Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id]; exact holds_face0_eq0_coe M
  rw [hpe_cast hsubst_or.symm _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inl h0')) h0_lift,
    PartialElem.union_left _ _ (fun σ h0 h1 => False.elim (not_eq0_and_eq1 σ h0 h1)) _ h0']
  refine (cast_heq _ _).trans ?_
  have hid : (CubeCat.face0 M ≫ CubeCat.face1 (CubeCat.prod M CubeCat.one)) ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ CubeCat.wk M = 𝟙 M := by
    rw [Category.assoc, ← Category.assoc (f := CubeCat.face1 _), CubeCat.face1_wk, Category.id_comp, CubeCat.face0_wk]
  exact (E.fam.restr_heq_of_eq hid _ x.val).trans (heq_of_eq (E.fam.restr_id _ x.val))

private theorem step0Lid_face1 {M : CubeCat} (g : M ⟶ K) (b : E.fam.fiber (g ≫ CubeCat.face1 K))
    (x : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g b) :
    HEq (E.fam.restr (CubeCat.face1 M) (cubeLift g) (step0Lid E g b x)) b := by
  dsimp only [step0Lid]
  refine (restr_cast E.fam (CubeCat.face1 M) (by rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp]) _).trans ?_
  refine (heq_of_eq (E.fam.restr_comp (CubeCat.face1 M) (CubeCat.face1 (CubeCat.prod M CubeCat.one)) _ _).symm).trans ?_
  have h1 : (Face.or (Face.eq0 (CubeCat.snd M CubeCat.one 0)) (Face.eq1 (CubeCat.snd M CubeCat.one 0))).holds (CubeCat.face1 M) :=
    (Face.holds_or_iff _ _ _).mpr (Or.inr (holds_face1_eq1_coe M))
  have h1_lift : (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one))
      (Face.or (Face.eq0 (CubeCat.snd M CubeCat.one 0)) (Face.eq1 (CubeCat.snd M CubeCat.one 0)))).holds
      (CubeCat.face1 M ≫ CubeCat.face1 (CubeCat.prod M CubeCat.one)) := by
    rw [Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id]; exact h1
  refine (heq_of_eq (E.comp.fill_tube (CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ cubeLift g)
    (Face.or (Face.eq0 (CubeCat.snd M CubeCat.one 0)) (Face.eq1 (CubeCat.snd M CubeCat.one 0)))
    (step0Tube E g b x) _ (step0Agree E g b x) (CubeCat.face1 M ≫ CubeCat.face1 (CubeCat.prod M CubeCat.one)) h1_lift)).trans ?_
  dsimp only [step0Tube]
  have hsubst_or : Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one))
        (Face.or (Face.eq0 (CubeCat.snd M CubeCat.one 0)) (Face.eq1 (CubeCat.snd M CubeCat.one 0))) =
      Face.or (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) (Face.eq0 (CubeCat.snd M CubeCat.one 0)))
        (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) (Face.eq1 (CubeCat.snd M CubeCat.one 0))) := by
    ext _; rfl
  have hpe_cast : ∀ {φ₁ φ₂ : Face (CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one).dim}
      (hφ : φ₁ = φ₂) (u : PartialElem E.fam (CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ cubeLift g) φ₁)
      (ρ : M ⟶ CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one) (h₁ : φ₁.holds ρ) (h₂ : φ₂.holds ρ),
      (cast (congrArg (PartialElem E.fam (CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ cubeLift g)) hφ) u).val ρ h₂ =
        u.val ρ h₁ := by rintro _ _ rfl _ _ _ _; rfl
  have h1' : (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) (Face.eq1 (CubeCat.snd M CubeCat.one 0))).holds
      (CubeCat.face1 M ≫ CubeCat.face1 (CubeCat.prod M CubeCat.one)) := by
    rw [Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id]; exact holds_face1_eq1_coe M
  rw [hpe_cast hsubst_or.symm _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inr h1')) h1_lift,
    PartialElem.union_right _ _ (fun σ h0 h1 => False.elim (not_eq0_and_eq1 σ h0 h1)) _ h1']
  refine (cast_heq _ _).trans ?_
  have hproj : CubeCat.pair ((CubeCat.face1 M ≫ CubeCat.face1 (CubeCat.prod M CubeCat.one)) ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ CubeCat.wk M)
      ((CubeCat.face1 M ≫ CubeCat.face1 (CubeCat.prod M CubeCat.one)) ≫ CubeCat.snd (CubeCat.prod M CubeCat.one) CubeCat.one) =
      CubeCat.face1 M := by
    apply CubeCat.prod_hom_ext
    · simp only [CubeCat.face1, CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc, Category.id_comp]
    · simp only [CubeCat.face1, Category.assoc, CubeCat.pair_snd]
      rfl
  exact (E.fam.restr_heq_of_eq hproj _ x.path).trans x.path1

private theorem step0Fill_natural {N M : CubeCat} (h : N ⟶ M) (g : M ⟶ K)
    (b : E.fam.fiber (g ≫ CubeCat.face1 K))
    (x : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g b) :
    HEq (E.fam.restr (cubeLift (cubeLift h)) (CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ cubeLift g) (step0Fill E g b x))
      (step0Fill E (h ≫ g) (E.fam.restr h (g ≫ CubeCat.face1 K) b) (x.restr h)) := by
  dsimp only [step0Fill]
  have hnat := E.comp.fill_natural (cubeLift h)
    (CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ cubeLift g)
    (Face.or (Face.eq0 (CubeCat.snd M CubeCat.one 0)) (Face.eq1 (CubeCat.snd M CubeCat.one 0)))
    (step0Tube E g b x) _ (step0Agree E g b x)
  refine (heq_of_eq hnat).trans ?_
  have hline : cubeLift (cubeLift h) ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ cubeLift g =
      CubeCat.wk (CubeCat.prod N CubeCat.one) ≫ cubeLift (h ≫ g) := by
    rw [← Category.assoc, cubeLift_wk, Category.assoc, ← cubeLift_comp]
  have hface : Face.subst (cubeLift h)
        (Face.or (Face.eq0 (CubeCat.snd M CubeCat.one 0)) (Face.eq1 (CubeCat.snd M CubeCat.one 0))) =
      Face.or (Face.eq0 (CubeCat.snd N CubeCat.one 0)) (Face.eq1 (CubeCat.snd N CubeCat.one 0)) := by
    ext ρ
    dsimp only [Face.subst, Face.or, Face.eq0, Face.eq1]
    have hsnd : FreeDM.subst (cubeLift h) (CubeCat.snd M CubeCat.one 0) = CubeCat.snd N CubeCat.one 0 :=
      congrFun (CubeCat.pair_snd (CubeCat.wk N ≫ h) (CubeCat.snd N CubeCat.one)) 0
    have hev : K3.eval (CubeCat.snd M CubeCat.one 0) (fun i => K3.eval (cubeLift h i) ρ) =
        K3.eval (CubeCat.snd N CubeCat.one 0) ρ := by
      rw [← K3.eval_subst, hsnd]
    rw [hev]
  have hfill_cong : ∀ (l₁ l₂ : CubeCat.prod (CubeCat.prod N CubeCat.one) CubeCat.one ⟶ CubeCat.prod K CubeCat.one) (hl : l₁ = l₂)
      (φ₁ φ₂ : Face (CubeCat.prod N CubeCat.one).dim) (hφ : φ₁ = φ₂)
      (u₁ : Tube E.fam l₁ φ₁) (u₂ : Tube E.fam l₂ φ₂)
      (b₁ : E.fam.fiber (CubeCat.face0 (CubeCat.prod N CubeCat.one) ≫ l₁))
      (b₂ : E.fam.fiber (CubeCat.face0 (CubeCat.prod N CubeCat.one) ≫ l₂))
      (ha₁ ha₂),
      (∀ {L} (τ : L ⟶ CubeCat.prod (CubeCat.prod N CubeCat.one) CubeCat.one)
        (hτ₁ : (Face.subst (CubeCat.wk (CubeCat.prod N CubeCat.one)) φ₁).holds τ)
        (hτ₂ : (Face.subst (CubeCat.wk (CubeCat.prod N CubeCat.one)) φ₂).holds τ),
        HEq (u₁.val τ hτ₁) (u₂.val τ hτ₂)) →
      HEq b₁ b₂ →
      HEq (E.comp.fill l₁ φ₁ u₁ b₁ ha₁) (E.comp.fill l₂ φ₂ u₂ b₂ ha₂) := by
    rintro _ _ rfl _ _ rfl u₁ u₂ b₁ b₂ ha₁ ha₂ hu hb
    cases eq_of_heq hb
    have : u₁ = u₂ := PartialElem.ext fun τ hτ => eq_of_heq (hu τ hτ hτ)
    subst this; rfl
  refine hfill_cong _ _ hline _ _ hface _ _ _ _ _ _ ?_ ?_
  · intro L τ hτ₁ hτ₂
    dsimp only [Tube.pull, step0Tube]
    have hsubst_orM : Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one))
          (Face.or (Face.eq0 (CubeCat.snd M CubeCat.one 0)) (Face.eq1 (CubeCat.snd M CubeCat.one 0))) =
        Face.or (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) (Face.eq0 (CubeCat.snd M CubeCat.one 0)))
          (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) (Face.eq1 (CubeCat.snd M CubeCat.one 0))) := by ext _; rfl
    have hsubst_orN : Face.subst (CubeCat.wk (CubeCat.prod N CubeCat.one))
          (Face.or (Face.eq0 (CubeCat.snd N CubeCat.one 0)) (Face.eq1 (CubeCat.snd N CubeCat.one 0))) =
        Face.or (Face.subst (CubeCat.wk (CubeCat.prod N CubeCat.one)) (Face.eq0 (CubeCat.snd N CubeCat.one 0)))
          (Face.subst (CubeCat.wk (CubeCat.prod N CubeCat.one)) (Face.eq1 (CubeCat.snd N CubeCat.one 0))) := by ext _; rfl
    have hpe_cast : ∀ {P : CubeCat} {gP : P ⟶ CubeCat.prod K CubeCat.one} {φ₁ φ₂ : Face P.dim}
        (hφ : φ₁ = φ₂) (u : PartialElem E.fam gP φ₁) (ρ : L ⟶ P) (h₁ : φ₁.holds ρ) (h₂ : φ₂.holds ρ),
        (cast (congrArg (PartialElem E.fam gP) hφ) u).val ρ h₂ = u.val ρ h₁ := by
      rintro _ _ _ _ rfl _ _ _ _; rfl
    have hτN := (Face.holds_subst_iff _ (CubeCat.wk (CubeCat.prod N CubeCat.one)) τ).mp hτ₂
    rcases (Face.holds_or_iff _ _ _).mp hτN with h0N | h1N
    · have h0N' : (Face.subst (CubeCat.wk (CubeCat.prod N CubeCat.one)) (Face.eq0 (CubeCat.snd N CubeCat.one 0))).holds τ :=
        (Face.holds_subst_iff _ _ τ).mpr h0N
      have h0M' : (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) (Face.eq0 (CubeCat.snd M CubeCat.one 0))).holds
          (τ ≫ cubeLift (cubeLift h)) := by
        rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc, Face.holds_eq0_iff]
        have hsnd : FreeDM.subst (cubeLift h) (CubeCat.snd M CubeCat.one 0) = CubeCat.snd N CubeCat.one 0 :=
          congrFun (CubeCat.pair_snd (CubeCat.wk N ≫ h) (CubeCat.snd N CubeCat.one)) 0
        change FreeDM.subst (τ ≫ CubeCat.wk (CubeCat.prod N CubeCat.one)) (FreeDM.subst (cubeLift h) (CubeCat.snd M CubeCat.one 0)) = FreeDM.bot
        rw [hsnd]; exact (Face.holds_eq0_iff _ _).mp h0N
      rw [hpe_cast hsubst_orM.symm _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inl h0M')) _,
          hpe_cast hsubst_orN.symm _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inl h0N')) _,
          PartialElem.union_left _ _ (fun σ h0 h1 => False.elim (not_eq0_and_eq1 σ h0 h1)) _ h0M',
          PartialElem.union_left _ _ (fun σ h0 h1 => False.elim (not_eq0_and_eq1 σ h0 h1)) _ h0N']
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      dsimp only [FiberElem.restr, FibFam.pull, HSFam.pull]
      refine (?_ : HEq _ _).trans (heq_of_eq (E.fam.restr_comp _ h (g ≫ CubeCat.face0 K) x.val))
      have hwk : (τ ≫ cubeLift (cubeLift h)) ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ CubeCat.wk M =
          (τ ≫ CubeCat.wk (CubeCat.prod N CubeCat.one) ≫ CubeCat.wk N) ≫ h := by
        simp only [cubeLift, CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc]
      exact E.fam.restr_heq_of_eq hwk _ x.val
    · have h1N' : (Face.subst (CubeCat.wk (CubeCat.prod N CubeCat.one)) (Face.eq1 (CubeCat.snd N CubeCat.one 0))).holds τ :=
        (Face.holds_subst_iff _ _ τ).mpr h1N
      have h1M' : (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) (Face.eq1 (CubeCat.snd M CubeCat.one 0))).holds
          (τ ≫ cubeLift (cubeLift h)) := by
        rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc, Face.holds_eq1_iff]
        have hsnd : FreeDM.subst (cubeLift h) (CubeCat.snd M CubeCat.one 0) = CubeCat.snd N CubeCat.one 0 :=
          congrFun (CubeCat.pair_snd (CubeCat.wk N ≫ h) (CubeCat.snd N CubeCat.one)) 0
        change FreeDM.subst (τ ≫ CubeCat.wk (CubeCat.prod N CubeCat.one)) (FreeDM.subst (cubeLift h) (CubeCat.snd M CubeCat.one 0)) = FreeDM.top
        rw [hsnd]; exact (Face.holds_eq1_iff _ _).mp h1N
      rw [hpe_cast hsubst_orM.symm _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inr h1M')) _,
          hpe_cast hsubst_orN.symm _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inr h1N')) _,
          PartialElem.union_right _ _ (fun σ h0 h1 => False.elim (not_eq0_and_eq1 σ h0 h1)) _ h1M',
          PartialElem.union_right _ _ (fun σ h0 h1 => False.elim (not_eq0_and_eq1 σ h0 h1)) _ h1N']
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      dsimp only [FiberElem.restr, FibFam.pull, HSFam.pull]
      have hcast_p : ∀ (h₁ h₂ : CubeCat.prod N CubeCat.one ⟶ CubeCat.prod K CubeCat.one) (hh : h₁ = h₂) (z : E.fam.fiber h₁),
          HEq (E.fam.restr (CubeCat.pair (τ ≫ CubeCat.wk (CubeCat.prod N CubeCat.one) ≫ CubeCat.wk N)
            (τ ≫ CubeCat.snd (CubeCat.prod N CubeCat.one) CubeCat.one)) h₂ (cast (congrArg E.fam.fiber hh) z))
            (E.fam.restr (CubeCat.pair (τ ≫ CubeCat.wk (CubeCat.prod N CubeCat.one) ≫ CubeCat.wk N)
            (τ ≫ CubeCat.snd (CubeCat.prod N CubeCat.one) CubeCat.one)) h₁ z) := by rintro _ _ rfl _; rfl
      refine (?_ : HEq _ _).trans (hcast_p _ _ (by simp only [cubeLift, CubeCat.wk, Category.assoc, pair_fst_assoc]) _).symm
      refine (?_ : HEq _ _).trans (heq_of_eq (E.fam.restr_comp _ (cubeLift h) _ x.path))
      have hproj : CubeCat.pair ((τ ≫ cubeLift (cubeLift h)) ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ CubeCat.wk M)
            ((τ ≫ cubeLift (cubeLift h)) ≫ CubeCat.snd (CubeCat.prod M CubeCat.one) CubeCat.one) =
          CubeCat.pair (τ ≫ CubeCat.wk (CubeCat.prod N CubeCat.one) ≫ CubeCat.wk N)
            (τ ≫ CubeCat.snd (CubeCat.prod N CubeCat.one) CubeCat.one) ≫ cubeLift h := by
        apply CubeCat.prod_hom_ext
        · simp only [cubeLift, CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc]
        · simp only [cubeLift, Category.assoc, CubeCat.pair_snd]
      exact E.fam.restr_heq_of_eq hproj _ x.path
  · refine (cast_heq _ _).trans ?_
    exact (restr_cast E.fam (cubeLift h) (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp]) _).trans
      ((coeFill_natural E h g x.val).trans (cast_heq _ _).symm)

private theorem step0Lid_natural {N M : CubeCat} (h : N ⟶ M) (g : M ⟶ K)
    (b : E.fam.fiber (g ≫ CubeCat.face1 K))
    (x : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g b) :
    HEq (E.fam.restr (cubeLift h) (cubeLift g) (step0Lid E g b x))
      (step0Lid E (h ≫ g) (E.fam.restr h (g ≫ CubeCat.face1 K) b) (x.restr h)) := by
  dsimp only [step0Lid]
  refine (restr_cast E.fam (cubeLift h) (by rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp]) _).trans ?_
  refine (heq_of_eq (E.fam.restr_comp (cubeLift h) (CubeCat.face1 (CubeCat.prod M CubeCat.one)) _ _).symm).trans ?_
  refine (E.fam.restr_heq_of_eq (face1_cubeLift_eq (cubeLift h)).symm _ _).trans ?_
  refine (heq_of_eq (E.fam.restr_comp (CubeCat.face1 (CubeCat.prod N CubeCat.one)) (cubeLift (cubeLift h)) _ _)).trans ?_
  have hfn := step0Fill_natural E h g b x
  have haux : ∀ (h₁ h₂ : CubeCat.prod (CubeCat.prod N CubeCat.one) CubeCat.one ⟶ CubeCat.prod K CubeCat.one) (hh : h₁ = h₂)
      (z₁ : E.fam.fiber h₁) (z₂ : E.fam.fiber h₂), HEq z₁ z₂ →
      HEq (E.fam.restr (CubeCat.face1 (CubeCat.prod N CubeCat.one)) h₁ z₁)
        (E.fam.restr (CubeCat.face1 (CubeCat.prod N CubeCat.one)) h₂ z₂) := by
    rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
  exact (haux _ _ (by rw [← Category.assoc, cubeLift_wk, Category.assoc, ← cubeLift_comp]) _ _ hfn).trans (cast_heq _ _).symm

/-- **Step 1**: reverse-fill in `E` along `cubeRev J ≫ cubeLift g` with base `b` (at `i' = 0`, i.e. `i = 1`)
    and tube `step0Lid ∘ cubeRev` on `ψ`, producing a full line `r : E.fam.fiber (cubeLift g)`
    from `a_out` (at `i = 0`) to `b` (at `i = 1`) agreeing with `step0Lid` on `ψ`! -/
private def step1Tube {J : CubeCat} (g : J ⟶ K) (b : E.fam.fiber (g ≫ CubeCat.face1 K))
    (ψ : Face J.dim)
    (u : PartialFiber (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g b ψ) :
    Tube E.fam (cubeRev J ≫ cubeLift g) ψ :=
  have hsec_eq : ∀ {L : CubeCat} (τ : L ⟶ CubeCat.prod J CubeCat.one),
      CubeCat.pair (𝟙 L) (τ ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev) ≫ cubeLift ((τ ≫ CubeCat.wk J) ≫ g) =
        τ ≫ cubeRev J ≫ cubeLift g := by
    intro L τ
    apply CubeCat.prod_hom_ext
    · simp only [cubeLift, cubeRev, CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc, Category.id_comp]
    · simp only [cubeLift, cubeRev, Category.assoc, CubeCat.pair_snd]
  { val := fun {L} τ hτ =>
      let σ : L ⟶ J := τ ≫ CubeCat.wk J
      have hσ : ψ.holds σ := (Face.holds_subst_iff ψ (CubeCat.wk J) τ).mp hτ
      cast (congrArg E.fam.fiber (hsec_eq τ))
        (E.fam.restr (CubeCat.pair (𝟙 L) (τ ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev)) (cubeLift (σ ≫ g))
          (step0Lid E (σ ≫ g) (E.fam.restr σ (g ≫ CubeCat.face1 K) b) (u.val σ hσ)))
    nat := fun {M L} h τ hτ => by
      refine eq_of_heq ((restr_cast E.fam h (hsec_eq τ) _).trans ?_)
      refine (heq_of_eq (E.fam.restr_comp h _ _ _).symm).trans ?_
      have hsec_nat : h ≫ CubeCat.pair (𝟙 L) (τ ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev) =
          CubeCat.pair (𝟙 M) ((h ≫ τ) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev) ≫ cubeLift h := by
        apply CubeCat.prod_hom_ext
        · simp only [cubeLift, CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc, Category.comp_id, Category.id_comp]
        · simp only [cubeLift, Category.assoc, CubeCat.pair_snd]
      refine (E.fam.restr_heq_of_eq hsec_nat _ _).trans ?_
      refine (heq_of_eq (E.fam.restr_comp _ (cubeLift h) _ _)).trans ?_
      have hln := step0Lid_natural E h ((τ ≫ CubeCat.wk J) ≫ g) (E.fam.restr (τ ≫ CubeCat.wk J) (g ≫ CubeCat.face1 K) b)
        (u.val (τ ≫ CubeCat.wk J) ((Face.holds_subst_iff ψ (CubeCat.wk J) τ).mp hτ))
      have hun := u.nat h (τ ≫ CubeCat.wk J) ((Face.holds_subst_iff ψ (CubeCat.wk J) τ).mp hτ)
      have haux : ∀ (g₁ g₂ : M ⟶ K) (hg : g₁ = g₂)
          (b₁ : E.fam.fiber (g₁ ≫ CubeCat.face1 K)) (b₂ : E.fam.fiber (g₂ ≫ CubeCat.face1 K)) (hb : HEq b₁ b₂)
          (x₁ : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g₁ b₁)
          (x₂ : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g₂ b₂),
          HEq x₁ x₂ →
          HEq (E.fam.restr (CubeCat.pair (𝟙 M) ((h ≫ τ) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev)) (cubeLift g₁)
              (step0Lid E g₁ b₁ x₁))
            (E.fam.restr (CubeCat.pair (𝟙 M) ((h ≫ τ) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev)) (cubeLift g₂)
              (step0Lid E g₂ b₂ x₂)) := by
        rintro _ _ rfl _ _ hb _ _ hx; cases eq_of_heq hb; cases eq_of_heq hx; rfl
      have hstep1 : HEq (E.fam.restr (CubeCat.pair (𝟙 M) ((h ≫ τ) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev))
            (cubeLift h ≫ cubeLift ((τ ≫ CubeCat.wk J) ≫ g))
            (E.fam.restr (cubeLift h) (cubeLift ((τ ≫ CubeCat.wk J) ≫ g))
              (step0Lid E ((τ ≫ CubeCat.wk J) ≫ g) (E.fam.restr (τ ≫ CubeCat.wk J) (g ≫ CubeCat.face1 K) b)
                (u.val (τ ≫ CubeCat.wk J) ((Face.holds_subst_iff ψ (CubeCat.wk J) τ).mp hτ)))))
          (E.fam.restr (CubeCat.pair (𝟙 M) ((h ≫ τ) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev))
            (cubeLift (h ≫ (τ ≫ CubeCat.wk J) ≫ g))
            (step0Lid E (h ≫ (τ ≫ CubeCat.wk J) ≫ g)
              (E.fam.restr h (((τ ≫ CubeCat.wk J) ≫ g) ≫ CubeCat.face1 K) (E.fam.restr (τ ≫ CubeCat.wk J) (g ≫ CubeCat.face1 K) b))
              ((u.val (τ ≫ CubeCat.wk J) ((Face.holds_subst_iff ψ (CubeCat.wk J) τ).mp hτ)).restr h))) := by
        have haux2 : ∀ (l₁ l₂ : CubeCat.prod M CubeCat.one ⟶ CubeCat.prod K CubeCat.one) (hl : l₁ = l₂)
            (z₁ : E.fam.fiber l₁) (z₂ : E.fam.fiber l₂), HEq z₁ z₂ →
            HEq (E.fam.restr (CubeCat.pair (𝟙 M) ((h ≫ τ) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev)) l₁ z₁)
              (E.fam.restr (CubeCat.pair (𝟙 M) ((h ≫ τ) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev)) l₂ z₂) := by
          rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
        exact haux2 _ _ (cubeLift_comp h _).symm _ _ hln
      refine hstep1.trans ?_
      refine (haux _ _ (Category.assoc h (τ ≫ CubeCat.wk J) g).symm _ _
        (heq_of_eq (E.fam.restr_comp h (τ ≫ CubeCat.wk J) (g ≫ CubeCat.face1 K) b).symm) _ _ hun).trans (cast_heq _ _).symm }

private theorem step1Agree {J : CubeCat} (g : J ⟶ K) (b : E.fam.fiber (g ≫ CubeCat.face1 K))
    (ψ : Face J.dim)
    (u : PartialFiber (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g b ψ)
    {L : CubeCat} (σ : L ⟶ J) (hσ : ψ.holds σ) :
    E.fam.restr σ (CubeCat.face0 J ≫ cubeRev J ≫ cubeLift g)
      (cast (congrArg E.fam.fiber (Eq.symm (by rw [← Category.assoc, face0_cubeRev, face1_cubeLift_eq]))) b) =
    (step1Tube E g b ψ u).at0.val σ hσ := by
  refine eq_of_heq ((restr_cast E.fam σ (Eq.symm (by rw [← Category.assoc, face0_cubeRev, face1_cubeLift_eq])) _).trans ?_)
  dsimp only [Tube.at0, step1Tube]
  refine (?_ : HEq _ _).trans (cast_heq _ _).symm
  have hσ_wk : (σ ≫ CubeCat.face0 J) ≫ CubeCat.wk J = σ := by
    rw [Category.assoc, CubeCat.face0_wk, Category.comp_id]
  have hsec1 : CubeCat.pair (𝟙 L) ((σ ≫ CubeCat.face0 J) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev) =
      CubeCat.face1 L := by
    apply CubeCat.prod_hom_ext
    · dsimp only [CubeCat.face1]; rw [CubeCat.pair_fst, CubeCat.pair_fst]
    · dsimp only [CubeCat.face1, CubeCat.face0]
      rw [CubeCat.pair_snd, CubeCat.pair_snd, Category.assoc, ← Category.assoc (f := CubeCat.pair _ _),
        CubeCat.pair_snd, Category.assoc, CubeCat.i0_rev]
      rfl
  have haux : ∀ (ρ₁ ρ₂ : L ⟶ J) (hρ : ρ₁ = ρ₂) (h₁ : ψ.holds ρ₁) (h₂ : ψ.holds ρ₂)
      (s₁ s₂ : L ⟶ CubeCat.prod L CubeCat.one) (hs : s₁ = s₂),
      HEq (E.fam.restr s₁ (cubeLift (ρ₁ ≫ g)) (step0Lid E (ρ₁ ≫ g) (E.fam.restr ρ₁ (g ≫ CubeCat.face1 K) b) (u.val ρ₁ h₁)))
        (E.fam.restr s₂ (cubeLift (ρ₂ ≫ g)) (step0Lid E (ρ₂ ≫ g) (E.fam.restr ρ₂ (g ≫ CubeCat.face1 K) b) (u.val ρ₂ h₂))) := by
    rintro _ _ rfl _ _ _ _ rfl; rfl
  exact (step0Lid_face1 E (σ ≫ g) (E.fam.restr σ (g ≫ CubeCat.face1 K) b) (u.val σ hσ)).symm.trans
    (haux σ ((σ ≫ CubeCat.face0 J) ≫ CubeCat.wk J) hσ_wk.symm hσ _ (CubeCat.face1 L) _ hsec1.symm)

/-- Step 1 full line `r : E.fam.fiber (cubeLift g)` from `a_out` (at `i = 0`) to `b` (at `i = 1`),
    agreeing with `step0Lid` on `ψ`. -/
private def step1Line {J : CubeCat} (g : J ⟶ K) (b : E.fam.fiber (g ≫ CubeCat.face1 K))
    (ψ : Face J.dim)
    (u : PartialFiber (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g b ψ) :
    E.fam.fiber (cubeLift g) :=
  let r_rev := E.comp.fill (cubeRev J ≫ cubeLift g) ψ (step1Tube E g b ψ u)
    (cast (congrArg E.fam.fiber (Eq.symm (by rw [← Category.assoc, face0_cubeRev, face1_cubeLift_eq]))) b)
    (step1Agree E g b ψ u)
  cast (congrArg E.fam.fiber (by rw [← Category.assoc, cubeRev_invol, Category.id_comp]))
    (E.fam.restr (cubeRev J) (cubeRev J ≫ cubeLift g) r_rev)

/-- Step 1 output `a_out : E.fam.fiber (g ≫ face0 K)`! -/
private def step1Val {J : CubeCat} (g : J ⟶ K) (b : E.fam.fiber (g ≫ CubeCat.face1 K))
    (ψ : Face J.dim)
    (u : PartialFiber (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g b ψ) :
    E.fam.fiber (g ≫ CubeCat.face0 K) :=
  cast (congrArg E.fam.fiber (face0_cubeLift_eq g))
    (E.fam.restr (CubeCat.face0 J) (cubeLift g) (step1Line E g b ψ u))

private theorem step1Line_face1 {J : CubeCat} (g : J ⟶ K) (b : E.fam.fiber (g ≫ CubeCat.face1 K))
    (ψ : Face J.dim)
    (u : PartialFiber (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g b ψ) :
    HEq (E.fam.restr (CubeCat.face1 J) (cubeLift g) (step1Line E g b ψ u)) b := by
  dsimp only [step1Line]
  refine (restr_cast E.fam (CubeCat.face1 J) (by rw [← Category.assoc, cubeRev_invol, Category.id_comp]) _).trans ?_
  refine (heq_of_eq (E.fam.restr_comp (CubeCat.face1 J) (cubeRev J) _ _).symm).trans ?_
  refine (E.fam.restr_heq_of_eq (face1_cubeRev J) _ _).trans ?_
  exact (heq_of_eq (E.comp.fill_face0 _ _ _ _ _)).trans (cast_heq _ _)

private theorem step1Line_psi {J : CubeCat} (g : J ⟶ K) (b : E.fam.fiber (g ≫ CubeCat.face1 K))
    (ψ : Face J.dim)
    (u : PartialFiber (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g b ψ)
    {M : CubeCat} (σ : M ⟶ J) (hσ : ψ.holds σ) :
    HEq (E.fam.restr (cubeLift σ) (cubeLift g) (step1Line E g b ψ u))
      (step0Lid E (σ ≫ g) (E.fam.restr σ (g ≫ CubeCat.face1 K) b) (u.val σ hσ)) := by
  dsimp only [step1Line]
  refine (restr_cast E.fam (cubeLift σ) (by rw [← Category.assoc, cubeRev_invol, Category.id_comp]) _).trans ?_
  refine (heq_of_eq (E.fam.restr_comp (cubeLift σ) (cubeRev J) _ _).symm).trans ?_
  have hτ : (Face.subst (CubeCat.wk J) ψ).holds (cubeLift σ ≫ cubeRev J) := by
    rw [Face.holds_subst_iff, Category.assoc]
    have hwk : cubeRev J ≫ CubeCat.wk J = CubeCat.wk J := CubeCat.pair_fst ..
    rw [hwk, cubeLift_wk]; exact Face.holds_comp (CubeCat.wk M) hσ
  refine (heq_of_eq (E.comp.fill_tube _ _ _ _ _ (cubeLift σ ≫ cubeRev J) hτ)).trans ?_
  dsimp only [step1Tube]
  refine (cast_heq _ _).trans ?_
  have hwk_eq : (cubeLift σ ≫ cubeRev J) ≫ CubeCat.wk J = CubeCat.wk M ≫ σ := by
    rw [Category.assoc]; have hwk : cubeRev J ≫ CubeCat.wk J = CubeCat.wk J := CubeCat.pair_fst ..
    rw [hwk, cubeLift_wk]
  have hsec_eq : CubeCat.pair (𝟙 (CubeCat.prod M CubeCat.one))
      ((cubeLift σ ≫ cubeRev J) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev) =
      CubeCat.pair (𝟙 (CubeCat.prod M CubeCat.one)) (CubeCat.snd M CubeCat.one) := by
    apply CubeCat.prod_hom_ext
    · rw [CubeCat.pair_fst, CubeCat.pair_fst]
    · simp only [cubeRev, cubeLift, Category.assoc, CubeCat.pair_snd, pair_snd_assoc, CubeCat.rev_rev, Category.comp_id]
  have hln := step0Lid_natural E (CubeCat.wk M) (σ ≫ g) (E.fam.restr σ (g ≫ CubeCat.face1 K) b) (u.val σ hσ)
  have hun := u.nat (CubeCat.wk M) σ hσ
  have haux : ∀ (ρ₁ ρ₂ : CubeCat.prod M CubeCat.one ⟶ J) (hρ : ρ₁ = ρ₂) (h₁ : ψ.holds ρ₁) (h₂ : ψ.holds ρ₂)
      (s₁ s₂ : CubeCat.prod M CubeCat.one ⟶ CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one) (hs : s₁ = s₂),
      HEq (E.fam.restr s₁ (cubeLift (ρ₁ ≫ g)) (step0Lid E (ρ₁ ≫ g) (E.fam.restr ρ₁ (g ≫ CubeCat.face1 K) b) (u.val ρ₁ h₁)))
        (E.fam.restr s₂ (cubeLift (ρ₂ ≫ g)) (step0Lid E (ρ₂ ≫ g) (E.fam.restr ρ₂ (g ≫ CubeCat.face1 K) b) (u.val ρ₂ h₂))) := by
    rintro _ _ rfl _ _ _ _ rfl; rfl
  refine (haux _ (CubeCat.wk M ≫ σ) hwk_eq _ (Face.holds_comp (CubeCat.wk M) hσ) _ _ hsec_eq).trans ?_
  have haux2 : ∀ (g₁ g₂ : CubeCat.prod M CubeCat.one ⟶ K) (hg : g₁ = g₂)
      (b₁ : E.fam.fiber (g₁ ≫ CubeCat.face1 K)) (b₂ : E.fam.fiber (g₂ ≫ CubeCat.face1 K)) (hb : HEq b₁ b₂)
      (x₁ : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g₁ b₁)
      (x₂ : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g₂ b₂),
      HEq x₁ x₂ →
      HEq (E.fam.restr (CubeCat.pair (𝟙 (CubeCat.prod M CubeCat.one)) (CubeCat.snd M CubeCat.one)) (cubeLift g₁)
          (step0Lid E g₁ b₁ x₁))
        (E.fam.restr (CubeCat.pair (𝟙 (CubeCat.prod M CubeCat.one)) (CubeCat.snd M CubeCat.one)) (cubeLift g₂)
          (step0Lid E g₂ b₂ x₂)) := by
    rintro _ _ rfl _ _ hb _ _ hx; cases eq_of_heq hb; cases eq_of_heq hx; rfl
  refine (haux2 _ _ (Category.assoc (CubeCat.wk M) σ g) _ _
    (heq_of_eq (E.fam.restr_comp (CubeCat.wk M) σ (g ≫ CubeCat.face1 K) b)) _ _ hun.symm).trans ?_
  have haux3 : ∀ (l₁ l₂ : CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one ⟶ CubeCat.prod K CubeCat.one) (hl : l₁ = l₂)
      (z₁ : E.fam.fiber l₁) (z₂ : E.fam.fiber l₂), HEq z₁ z₂ →
      HEq (E.fam.restr (CubeCat.pair (𝟙 (CubeCat.prod M CubeCat.one)) (CubeCat.snd M CubeCat.one)) l₁ z₁)
        (E.fam.restr (CubeCat.pair (𝟙 (CubeCat.prod M CubeCat.one)) (CubeCat.snd M CubeCat.one)) l₂ z₂) := by
    rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
  refine (haux3 _ _ (cubeLift_comp (CubeCat.wk M) (σ ≫ g)) _ _ hln.symm).trans ?_
  refine (heq_of_eq (E.fam.restr_comp _ (cubeLift (CubeCat.wk M)) _ _).symm).trans ?_
  have hid : CubeCat.pair (𝟙 (CubeCat.prod M CubeCat.one)) (CubeCat.snd M CubeCat.one) ≫ cubeLift (CubeCat.wk M) =
      𝟙 (CubeCat.prod M CubeCat.one) := by
    apply CubeCat.prod_hom_ext
    · simp only [cubeLift, CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc, Category.id_comp]
    · simp only [cubeLift, Category.assoc, CubeCat.pair_snd, Category.id_comp]
  exact (E.fam.restr_heq_of_eq hid _ _).trans (heq_of_eq (E.fam.restr_id _ _))

private theorem step1Val_psi {J : CubeCat} (g : J ⟶ K) (b : E.fam.fiber (g ≫ CubeCat.face1 K))
    (ψ : Face J.dim)
    (u : PartialFiber (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g b ψ)
    {M : CubeCat} (σ : M ⟶ J) (hσ : ψ.holds σ) :
    E.fam.restr σ (g ≫ CubeCat.face0 K) (step1Val E g b ψ u) = (u.val σ hσ).val := by
  dsimp only [step1Val]
  refine eq_of_heq ((restr_cast E.fam σ (face0_cubeLift_eq g) _).trans ?_)
  refine (heq_of_eq (E.fam.restr_comp σ (CubeCat.face0 J) (cubeLift g) _).symm).trans ?_
  refine (E.fam.restr_heq_of_eq (face0_cubeLift_eq σ).symm _ _).trans ?_
  refine (heq_of_eq (E.fam.restr_comp (CubeCat.face0 M) (cubeLift σ) (cubeLift g) _)).trans ?_
  have hpsi := step1Line_psi E g b ψ u σ hσ
  have haux : ∀ (l₁ l₂ : CubeCat.prod M CubeCat.one ⟶ CubeCat.prod K CubeCat.one) (hl : l₁ = l₂)
      (z₁ : E.fam.fiber l₁) (z₂ : E.fam.fiber l₂), HEq z₁ z₂ →
      HEq (E.fam.restr (CubeCat.face0 M) l₁ z₁) (E.fam.restr (CubeCat.face0 M) l₂ z₂) := by
    rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
  exact (haux _ _ (cubeLift_comp σ g).symm _ _ hpsi).trans
    (step0Lid_face0 E (σ ≫ g) (E.fam.restr σ (g ≫ CubeCat.face1 K) b) (u.val σ hσ))

private theorem step1Line_natural {L J : CubeCat} (h : L ⟶ J) (g : J ⟶ K)
    (b : E.fam.fiber (g ≫ CubeCat.face1 K)) (ψ : Face J.dim)
    (u : PartialFiber (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g b ψ) :
    HEq (E.fam.restr (cubeLift h) (cubeLift g) (step1Line E g b ψ u))
      (step1Line E (h ≫ g) (E.fam.restr h (g ≫ CubeCat.face1 K) b) (Face.subst h ψ) (u.pull h)) := by
  dsimp only [step1Line]
  refine (restr_cast E.fam (cubeLift h) (by rw [← Category.assoc, cubeRev_invol, Category.id_comp]) _).trans ?_
  refine (heq_of_eq (E.fam.restr_comp (cubeLift h) (cubeRev J) _ _).symm).trans ?_
  refine (E.fam.restr_heq_of_eq (cubeRev_natural h) _ _).trans ?_
  refine (heq_of_eq (E.fam.restr_comp (cubeRev L) (cubeLift h) _ _)).trans ?_
  have hfn := E.comp.fill_natural h (cubeRev J ≫ cubeLift g) ψ (step1Tube E g b ψ u) _ (step1Agree E g b ψ u)
  have hline : cubeLift h ≫ cubeRev J ≫ cubeLift g = cubeRev L ≫ cubeLift (h ≫ g) := by
    rw [← Category.assoc, cubeRev_natural, Category.assoc, ← cubeLift_comp]
  have hfill_cong : ∀ (l₁ l₂ : CubeCat.prod L CubeCat.one ⟶ CubeCat.prod K CubeCat.one) (hl : l₁ = l₂)
      (u₁ : Tube E.fam l₁ (Face.subst h ψ)) (u₂ : Tube E.fam l₂ (Face.subst h ψ))
      (b₁ : E.fam.fiber (CubeCat.face0 L ≫ l₁)) (b₂ : E.fam.fiber (CubeCat.face0 L ≫ l₂))
      (ha₁ ha₂),
      (∀ {M} (τ : M ⟶ CubeCat.prod L CubeCat.one) (hτ : (Face.subst (CubeCat.wk L) (Face.subst h ψ)).holds τ),
        HEq (u₁.val τ hτ) (u₂.val τ hτ)) →
      HEq b₁ b₂ →
      HEq (E.comp.fill l₁ (Face.subst h ψ) u₁ b₁ ha₁) (E.comp.fill l₂ (Face.subst h ψ) u₂ b₂ ha₂) := by
    rintro _ _ rfl u₁ u₂ b₁ b₂ ha₁ ha₂ hu hb
    cases eq_of_heq hb
    have : u₁ = u₂ := PartialElem.ext fun τ hτ => eq_of_heq (hu τ hτ)
    subst this; rfl
  have hrev_eq : HEq (E.fam.restr (cubeLift h) (cubeRev J ≫ cubeLift g)
        (E.comp.fill (cubeRev J ≫ cubeLift g) ψ (step1Tube E g b ψ u) _ (step1Agree E g b ψ u)))
      (E.comp.fill (cubeRev L ≫ cubeLift (h ≫ g)) (Face.subst h ψ)
        (step1Tube E (h ≫ g) (E.fam.restr h (g ≫ CubeCat.face1 K) b) (Face.subst h ψ) (u.pull h))
        _ (step1Agree E (h ≫ g) (E.fam.restr h (g ≫ CubeCat.face1 K) b) (Face.subst h ψ) (u.pull h))) := by
    refine (heq_of_eq hfn).trans (hfill_cong _ _ hline _ _ _ _ _ _ ?_ ?_)
    · intro M τ hτ
      dsimp only [Tube.pull, step1Tube, PartialFiber.pull]
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have hwk : (τ ≫ cubeLift h) ≫ CubeCat.wk J = (τ ≫ CubeCat.wk L) ≫ h := by
        rw [Category.assoc, cubeLift_wk, ← Category.assoc]
      have hsnd : (τ ≫ cubeLift h) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev =
          τ ≫ CubeCat.snd L CubeCat.one ≫ CubeCat.rev := by
        rw [Category.assoc, ← Category.assoc (f := cubeLift h)]
        have hL : cubeLift h ≫ CubeCat.snd J CubeCat.one = CubeCat.snd L CubeCat.one := CubeCat.pair_snd ..
        rw [hL]
      have haux : ∀ (g₁ g₂ : M ⟶ K) (hg : g₁ = g₂)
          (b₁ : E.fam.fiber (g₁ ≫ CubeCat.face1 K)) (b₂ : E.fam.fiber (g₂ ≫ CubeCat.face1 K)) (hb : HEq b₁ b₂)
          (x₁ : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g₁ b₁)
          (x₂ : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g₂ b₂)
          (hx : HEq x₁ x₂)
          (s₁ s₂ : M ⟶ CubeCat.prod M CubeCat.one) (hs : s₁ = s₂),
          HEq (E.fam.restr s₁ (cubeLift g₁) (step0Lid E g₁ b₁ x₁))
            (E.fam.restr s₂ (cubeLift g₂) (step0Lid E g₂ b₂ x₂)) := by
        rintro _ _ rfl _ _ hb _ _ hx _ _ rfl
        cases eq_of_heq hb; cases eq_of_heq hx; rfl
      refine haux _ _ (by rw [hwk, Category.assoc]) _ _
        (by
          refine (E.fam.restr_heq_of_eq hwk (g ≫ CubeCat.face1 K) b).trans ?_
          exact heq_of_eq (E.fam.restr_comp (τ ≫ CubeCat.wk L) h (g ≫ CubeCat.face1 K) b))
        _ _ ?_ _ _ (by rw [hsnd])
      -- `u.val ((τ ≫ cubeLift h) ≫ wk J) _` is `HEq` to `(u.pull h).val (τ ≫ wk L) _`
      have hpull_heq : ∀ (ρ₁ : M ⟶ J) (hρ : ρ₁ = (τ ≫ CubeCat.wk L) ≫ h)
          (h₁ : ψ.holds ρ₁) (h₂ : ψ.holds ((τ ≫ CubeCat.wk L) ≫ h)),
          HEq (u.val ρ₁ h₁)
            ({ val := (u.val ((τ ≫ CubeCat.wk L) ≫ h) h₂).val
               path := (u.val ((τ ≫ CubeCat.wk L) ≫ h) h₂).path
               path0 := (u.val ((τ ≫ CubeCat.wk L) ≫ h) h₂).path0
               path1 := (u.val ((τ ≫ CubeCat.wk L) ≫ h) h₂).path1.trans
                 (heq_of_eq (E.fam.restr_comp (τ ≫ CubeCat.wk L) h (g ≫ CubeCat.face1 K) b)) } :
              FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E)
                ((τ ≫ CubeCat.wk L) ≫ h ≫ g)
                ((E.pull (CubeCat.face1 K)).fam.restr (τ ≫ CubeCat.wk L) (h ≫ g)
                  ((E.pull (CubeCat.face1 K)).fam.restr h g b))) := by
        rintro _ rfl _ _
        have hfe : ∀ (g₁ g₂ : M ⟶ K) (hg : g₁ = g₂)
            (b₁ : E.fam.fiber (g₁ ≫ CubeCat.face1 K)) (b₂ : E.fam.fiber (g₂ ≫ CubeCat.face1 K)) (hb : HEq b₁ b₂)
            (x₁ : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g₁ b₁)
            (x₂ : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g₂ b₂),
            HEq x₁.val x₂.val → HEq x₁.path x₂.path → HEq x₁ x₂ := by
          rintro _ _ rfl _ _ hb ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ hv hp
          cases eq_of_heq hb; cases eq_of_heq hv; cases eq_of_heq hp; rfl
        exact hfe _ _ (Category.assoc (τ ≫ CubeCat.wk L) h g) _ _
          (heq_of_eq (E.fam.restr_comp (τ ≫ CubeCat.wk L) h (g ≫ CubeCat.face1 K) b)) _ _ HEq.rfl HEq.rfl
      exact hpull_heq _ hwk _ _
    · refine (cast_heq _ _).trans ?_
      exact (restr_cast E.fam h (Eq.symm (by rw [← Category.assoc, face0_cubeRev, face1_cubeLift_eq])) b).trans (cast_heq _ _).symm
  have haux : ∀ (l₁ l₂ : CubeCat.prod L CubeCat.one ⟶ CubeCat.prod K CubeCat.one) (hl : l₁ = l₂)
      (z₁ : E.fam.fiber l₁) (z₂ : E.fam.fiber l₂), HEq z₁ z₂ →
      HEq (E.fam.restr (cubeRev L) l₁ z₁) (E.fam.restr (cubeRev L) l₂ z₂) := by
    rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
  exact (haux _ _ hline _ _ hrev_eq).trans (cast_heq _ _).symm

private theorem step1Val_natural {L J : CubeCat} (h : L ⟶ J) (g : J ⟶ K)
    (b : E.fam.fiber (g ≫ CubeCat.face1 K)) (ψ : Face J.dim)
    (u : PartialFiber (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g b ψ) :
    E.fam.restr h (g ≫ CubeCat.face0 K) (step1Val E g b ψ u) =
      step1Val E (h ≫ g) (E.fam.restr h (g ≫ CubeCat.face1 K) b) (Face.subst h ψ) (u.pull h) := by
  dsimp only [step1Val]
  refine eq_of_heq ((restr_cast E.fam h (face0_cubeLift_eq g) _).trans ?_)
  refine (heq_of_eq (E.fam.restr_comp h (CubeCat.face0 J) (cubeLift g) _).symm).trans ?_
  refine (E.fam.restr_heq_of_eq (face0_cubeLift_eq h).symm _ _).trans ?_
  refine (heq_of_eq (E.fam.restr_comp (CubeCat.face0 L) (cubeLift h) (cubeLift g) _)).trans ?_
  have hln := step1Line_natural E h g b ψ u
  have haux : ∀ (l₁ l₂ : CubeCat.prod L CubeCat.one ⟶ CubeCat.prod K CubeCat.one) (hl : l₁ = l₂)
      (z₁ : E.fam.fiber l₁) (z₂ : E.fam.fiber l₂), HEq z₁ z₂ →
      HEq (E.fam.restr (CubeCat.face0 L) l₁ z₁) (E.fam.restr (CubeCat.face0 L) l₂ z₂) := by
    rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
  exact (haux _ _ (cubeLift_comp h g).symm _ _ hln).trans (cast_heq _ _).symm

/-- **Step 2**: forward Kan composition in `E` along `dropMid J ≫ cubeLift g` on `(J × 1_j) × 1_i`
    with face `(j = 0) ∨ (j = 1) ∨ wk_J*(ψ)`, producing the path `p_out` in `E(1)` from
    `coe (step1Val)` (at `j = 0`) to `b` (at `j = 1`) agreeing with `u.path` on `ψ`! -/
private def step2Tube {J : CubeCat} (g : J ⟶ K) (b : E.fam.fiber (g ≫ CubeCat.face1 K))
    (ψ : Face J.dim)
    (u : PartialFiber (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g b ψ) :
    Tube E.fam (dropMid J ≫ cubeLift g)
      (Face.or (Face.or (Face.eq0 (CubeCat.snd J CubeCat.one 0)) (Face.eq1 (CubeCat.snd J CubeCat.one 0)))
        (Face.subst (CubeCat.wk J) ψ)) :=
  let g₂ := dropMid J ≫ cubeLift g
  let φ0 := Face.eq0 (CubeCat.snd J CubeCat.one 0)
  let φ1 := Face.eq1 (CubeCat.snd J CubeCat.one 0)
  let φψ := Face.subst (CubeCat.wk J) ψ
  let hp_eq : ∀ {L : CubeCat} (τ : L ⟶ CubeCat.prod (CubeCat.prod J CubeCat.one) CubeCat.one),
      CubeCat.pair (τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J)
        (τ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one) ≫ cubeLift g = τ ≫ g₂ := by
    intro L τ
    apply CubeCat.prod_hom_ext
    · simp only [g₂, dropMid, cubeSwap, cubeLift, CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc]
    · simp only [g₂, dropMid, cubeSwap, cubeLift, CubeCat.wk, Category.assoc, CubeCat.pair_fst, CubeCat.pair_snd]
  let side0 : PartialElem E.fam g₂ (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) φ0) :=
    { val := fun {L} τ _ =>
        cast (congrArg E.fam.fiber (hp_eq τ))
          (E.fam.restr (CubeCat.pair (τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J)
            (τ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one)) (cubeLift g) (coeFill E g (step1Val E g b ψ u)))
      nat := fun {M L} h τ _ => by
        refine eq_of_heq ((restr_cast E.fam h (hp_eq τ) _).trans ((heq_of_eq (E.fam.restr_comp h _ _ _).symm).trans ?_))
        have hproj : h ≫ CubeCat.pair (τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J)
              (τ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one) =
            CubeCat.pair ((h ≫ τ) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J)
              ((h ≫ τ) ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one) := by
          apply CubeCat.prod_hom_ext
          · simp only [CubeCat.wk, Category.assoc, CubeCat.pair_fst]
          · simp only [Category.assoc, CubeCat.pair_snd]
        exact (E.fam.restr_heq_of_eq hproj _ _).trans (cast_heq _ _).symm }
  let side1 : PartialElem E.fam g₂ (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) φ1) :=
    { val := fun {L} τ _ =>
        cast (congrArg E.fam.fiber (hp_eq τ))
          (E.fam.restr (CubeCat.pair (τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J)
            (τ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one)) (cubeLift g) (step1Line E g b ψ u))
      nat := fun {M L} h τ _ => by
        refine eq_of_heq ((restr_cast E.fam h (hp_eq τ) _).trans ((heq_of_eq (E.fam.restr_comp h _ _ _).symm).trans ?_))
        have hproj : h ≫ CubeCat.pair (τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J)
              (τ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one) =
            CubeCat.pair ((h ≫ τ) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J)
              ((h ≫ τ) ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one) := by
          apply CubeCat.prod_hom_ext
          · simp only [CubeCat.wk, Category.assoc, CubeCat.pair_fst]
          · simp only [Category.assoc, CubeCat.pair_snd]
        exact (E.fam.restr_heq_of_eq hproj _ _).trans (cast_heq _ _).symm }
  let side01 := PartialElem.union side0 side1 fun {L} τ h0 h1 => by
    exfalso
    have h0' := (Face.holds_eq0_iff _ _).mp ((Face.holds_subst_iff φ0 _ τ).mp h0)
    have h1' := (Face.holds_eq1_iff _ _).mp ((Face.holds_subst_iff φ1 _ τ).mp h1)
    rw [h0'] at h1'
    have hne := congrArg (fun r => K3.eval r (fun _ => .mid)) h1'
    simp [K3.eval_bot, K3.eval_top] at hne
  let hsec_eq : ∀ {L : CubeCat} (τ : L ⟶ CubeCat.prod (CubeCat.prod J CubeCat.one) CubeCat.one),
      CubeCat.pair (CubeCat.pair (𝟙 L) (τ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
        (τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one) ≫
        CubeCat.wk (CubeCat.prod L CubeCat.one) ≫ cubeLift ((τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J) ≫ g) =
      τ ≫ g₂ := by
    intro L τ
    apply CubeCat.prod_hom_ext
    · simp only [g₂, dropMid, cubeSwap, cubeLift, CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc, Category.id_comp]
    · simp only [g₂, dropMid, cubeSwap, cubeLift, CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc, CubeCat.pair_snd]
  let sidePsi : PartialElem E.fam g₂ (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) φψ) :=
    { val := fun {L} τ hτ =>
        let σ : L ⟶ J := τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J
        have hσ : ψ.holds σ := by
          have h1 := (Face.holds_subst_iff φψ (CubeCat.wk (CubeCat.prod J CubeCat.one)) τ).mp hτ
          exact (Face.holds_subst_iff ψ (CubeCat.wk J) _).mp h1
        cast (congrArg E.fam.fiber (hsec_eq τ))
          (E.fam.restr (CubeCat.pair (CubeCat.pair (𝟙 L) (τ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
            (τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one))
            (CubeCat.wk (CubeCat.prod L CubeCat.one) ≫ cubeLift (σ ≫ g))
            (step0Fill E (σ ≫ g) (E.fam.restr σ (g ≫ CubeCat.face1 K) b) (u.val σ hσ)))
      nat := fun {M L} h τ hτ => by
        refine eq_of_heq ((restr_cast E.fam h (hsec_eq τ) _).trans ((heq_of_eq (E.fam.restr_comp h _ _ _).symm).trans ?_))
        have hsec_nat : h ≫ CubeCat.pair (CubeCat.pair (𝟙 L) (τ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
              (τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one) =
            CubeCat.pair (CubeCat.pair (𝟙 M) ((h ≫ τ) ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
              ((h ≫ τ) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one) ≫ cubeLift (cubeLift h) := by
          apply CubeCat.prod_hom_ext
          · apply CubeCat.prod_hom_ext
            · simp only [cubeLift, CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc, Category.id_comp, Category.comp_id]
            · simp only [cubeLift, CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc, CubeCat.pair_snd]
          · simp only [cubeLift, Category.assoc, CubeCat.pair_snd]
        refine (E.fam.restr_heq_of_eq hsec_nat _ _).trans ((heq_of_eq (E.fam.restr_comp _ (cubeLift (cubeLift h)) _ _)).trans ?_)
        have hσL : ψ.holds (τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J) :=
          (Face.holds_subst_iff ψ (CubeCat.wk J) _).mp ((Face.holds_subst_iff φψ (CubeCat.wk (CubeCat.prod J CubeCat.one)) τ).mp hτ)
        have hfn := step0Fill_natural E h ((τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J) ≫ g)
          (E.fam.restr (τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J) (g ≫ CubeCat.face1 K) b)
          (u.val (τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J) hσL)
        have hun := u.nat h (τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J) hσL
        have haux1 : ∀ (l₁ l₂ : CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one ⟶ CubeCat.prod K CubeCat.one)
            (hl : l₁ = l₂) (z₁ : E.fam.fiber l₁) (z₂ : E.fam.fiber l₂), HEq z₁ z₂ →
            HEq (E.fam.restr (CubeCat.pair (CubeCat.pair (𝟙 M) ((h ≫ τ) ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
                ((h ≫ τ) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one)) l₁ z₁)
              (E.fam.restr (CubeCat.pair (CubeCat.pair (𝟙 M) ((h ≫ τ) ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
                ((h ≫ τ) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one)) l₂ z₂) := by
          rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
        refine (haux1 _ _ (by rw [← Category.assoc, cubeLift_wk, Category.assoc, ← cubeLift_comp]) _ _ hfn).trans ?_
        have haux2 : ∀ (g₁ g₂ : M ⟶ K) (hg : g₁ = g₂)
            (b₁ : E.fam.fiber (g₁ ≫ CubeCat.face1 K)) (b₂ : E.fam.fiber (g₂ ≫ CubeCat.face1 K)) (hb : HEq b₁ b₂)
            (x₁ : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g₁ b₁)
            (x₂ : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g₂ b₂),
            HEq x₁ x₂ →
            HEq (E.fam.restr (CubeCat.pair (CubeCat.pair (𝟙 M) ((h ≫ τ) ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
                ((h ≫ τ) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one))
                (CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ cubeLift g₁) (step0Fill E g₁ b₁ x₁))
              (E.fam.restr (CubeCat.pair (CubeCat.pair (𝟙 M) ((h ≫ τ) ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
                ((h ≫ τ) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one))
                (CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ cubeLift g₂) (step0Fill E g₂ b₂ x₂)) := by
          rintro _ _ rfl _ _ hb _ _ hx; cases eq_of_heq hb; cases eq_of_heq hx; rfl
        exact (haux2 _ _ (Category.assoc h _ g).symm _ _
          (heq_of_eq (E.fam.restr_comp h _ (g ≫ CubeCat.face1 K) b).symm) _ _ hun).trans (cast_heq _ _).symm }
  have hsubst_or : Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.or (Face.or φ0 φ1) φψ) =
      Face.or (Face.or (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) φ0)
        (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) φ1))
        (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) φψ) := by ext _; rfl
  cast (congrArg (PartialElem E.fam g₂) hsubst_or.symm)
    (PartialElem.union side01 sidePsi fun {L} τ h01 hψ => by
      let σ : L ⟶ J := τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J
      have hσ : ψ.holds σ := (Face.holds_subst_iff ψ (CubeCat.wk J) _).mp
        ((Face.holds_subst_iff φψ (CubeCat.wk (CubeCat.prod J CubeCat.one)) τ).mp hψ)
      rcases (Face.holds_or_iff _ _ τ).mp h01 with h0 | h1
      · rw [PartialElem.union_left _ _ _ _ h0]
        refine eq_of_heq ((cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm))
        have hbot : FreeDM.subst (τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) (CubeCat.snd J CubeCat.one 0) = FreeDM.bot :=
          (Face.holds_eq0_iff _ _).mp ((Face.holds_subst_iff φ0 _ τ).mp h0)
        have hsec0 : CubeCat.pair (CubeCat.pair (𝟙 L) (τ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
            (τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one) =
            CubeCat.pair (𝟙 L) (τ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one) ≫ CubeCat.face0 (CubeCat.prod L CubeCat.one) := by
          apply CubeCat.prod_hom_ext
          · dsimp only [CubeCat.face0]; rw [CubeCat.pair_fst, Category.assoc, CubeCat.pair_fst, Category.comp_id]
          · dsimp only [CubeCat.face0]; rw [CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd]
            funext k; rcases k with ⟨k, hk⟩; match k, hk with | 0, _ => exact hbot
        refine (?_ : HEq _ _).trans (E.fam.restr_heq_of_eq hsec0.symm _ _)
        refine (?_ : HEq _ _).trans (heq_of_eq (E.fam.restr_comp
          (CubeCat.pair (𝟙 L) (τ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
          (CubeCat.face0 (CubeCat.prod L CubeCat.one))
          (CubeCat.wk (CubeCat.prod L CubeCat.one) ≫ cubeLift (σ ≫ g))
          (step0Fill E (σ ≫ g) (E.fam.restr σ (g ≫ CubeCat.face1 K) b) (u.val σ hσ))).symm)
        have hff0 : HEq (E.fam.restr (CubeCat.face0 (CubeCat.prod L CubeCat.one)) _
            (step0Fill E (σ ≫ g) (E.fam.restr σ (g ≫ CubeCat.face1 K) b) (u.val σ hσ)))
            (coeFill E (σ ≫ g) (u.val σ hσ).val) :=
          (heq_of_eq (E.comp.fill_face0 _ _ _ _ _)).trans (cast_heq _ _)
        have haux : ∀ (l₁ l₂ : CubeCat.prod L CubeCat.one ⟶ CubeCat.prod K CubeCat.one) (hl : l₁ = l₂)
            (z₁ : E.fam.fiber l₁) (z₂ : E.fam.fiber l₂), HEq z₁ z₂ →
            HEq (E.fam.restr (CubeCat.pair (𝟙 L) (τ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one)) l₁ z₁)
              (E.fam.restr (CubeCat.pair (𝟙 L) (τ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one)) l₂ z₂) := by
          rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
        refine (?_ : HEq _ _).trans (haux _ _ (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp]) _ _ hff0).symm
        rw [← step1Val_psi E g b ψ u σ hσ]
        refine (?_ : HEq _ _).trans (haux _ _ (cubeLift_comp σ g).symm _ _ (coeFill_natural E σ g (step1Val E g b ψ u)))
        refine (?_ : HEq _ _).trans (heq_of_eq (E.fam.restr_comp _ (cubeLift σ) (cubeLift g) _))
        have hp_eq : CubeCat.pair (τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J)
              (τ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one) =
            CubeCat.pair (𝟙 L) (τ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one) ≫ cubeLift σ := by
          apply CubeCat.prod_hom_ext
          · simp only [cubeLift, σ, CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc, Category.id_comp]
          · simp only [cubeLift, Category.assoc, CubeCat.pair_snd]
        exact E.fam.restr_heq_of_eq hp_eq _ _
      · rw [PartialElem.union_right _ _ _ _ h1]
        refine eq_of_heq ((cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm))
        have htop : FreeDM.subst (τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one)) (CubeCat.snd J CubeCat.one 0) = FreeDM.top :=
          (Face.holds_eq1_iff _ _).mp ((Face.holds_subst_iff φ1 _ τ).mp h1)
        have hsec1 : CubeCat.pair (CubeCat.pair (𝟙 L) (τ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
            (τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one) =
            CubeCat.pair (𝟙 L) (τ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one) ≫ CubeCat.face1 (CubeCat.prod L CubeCat.one) := by
          apply CubeCat.prod_hom_ext
          · dsimp only [CubeCat.face1]; rw [CubeCat.pair_fst, Category.assoc, CubeCat.pair_fst, Category.comp_id]
          · dsimp only [CubeCat.face1]; rw [CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd]
            funext k; rcases k with ⟨k, hk⟩; match k, hk with | 0, _ => exact htop
        refine (?_ : HEq _ _).trans (E.fam.restr_heq_of_eq hsec1.symm _ _)
        refine (?_ : HEq _ _).trans (heq_of_eq (E.fam.restr_comp
          (CubeCat.pair (𝟙 L) (τ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
          (CubeCat.face1 (CubeCat.prod L CubeCat.one))
          (CubeCat.wk (CubeCat.prod L CubeCat.one) ≫ cubeLift (σ ≫ g))
          (step0Fill E (σ ≫ g) (E.fam.restr σ (g ≫ CubeCat.face1 K) b) (u.val σ hσ))).symm)
        have haux : ∀ (l₁ l₂ : CubeCat.prod L CubeCat.one ⟶ CubeCat.prod K CubeCat.one) (hl : l₁ = l₂)
            (z₁ : E.fam.fiber l₁) (z₂ : E.fam.fiber l₂), HEq z₁ z₂ →
            HEq (E.fam.restr (CubeCat.pair (𝟙 L) (τ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one)) l₁ z₁)
              (E.fam.restr (CubeCat.pair (𝟙 L) (τ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one)) l₂ z₂) := by
          rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
        have hlid : HEq (E.fam.restr (CubeCat.face1 (CubeCat.prod L CubeCat.one)) _
            (step0Fill E (σ ≫ g) (E.fam.restr σ (g ≫ CubeCat.face1 K) b) (u.val σ hσ)))
            (step0Lid E (σ ≫ g) (E.fam.restr σ (g ≫ CubeCat.face1 K) b) (u.val σ hσ)) :=
          (cast_heq _ _).symm
        refine (?_ : HEq _ _).trans (haux _ _ (by rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp]) _ _ hlid).symm
        refine (?_ : HEq _ _).trans (haux _ _ (cubeLift_comp σ g).symm _ _ (step1Line_psi E g b ψ u σ hσ))
        refine (?_ : HEq _ _).trans (heq_of_eq (E.fam.restr_comp _ (cubeLift σ) (cubeLift g) _))
        have hp_eq : CubeCat.pair (τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J)
              (τ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one) =
            CubeCat.pair (𝟙 L) (τ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one) ≫ cubeLift σ := by
          apply CubeCat.prod_hom_ext
          · simp only [cubeLift, σ, CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc, Category.id_comp]
          · simp only [cubeLift, Category.assoc, CubeCat.pair_snd]
        exact E.fam.restr_heq_of_eq hp_eq _ _)

private theorem step2Agree {J : CubeCat} (g : J ⟶ K) (b : E.fam.fiber (g ≫ CubeCat.face1 K))
    (ψ : Face J.dim)
    (u : PartialFiber (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g b ψ)
    {L : CubeCat} (τ : L ⟶ CubeCat.prod J CubeCat.one)
    (hτ : (Face.or (Face.or (Face.eq0 (CubeCat.snd J CubeCat.one 0)) (Face.eq1 (CubeCat.snd J CubeCat.one 0)))
      (Face.subst (CubeCat.wk J) ψ)).holds τ) :
    E.fam.restr τ (CubeCat.face0 (CubeCat.prod J CubeCat.one) ≫ dropMid J ≫ cubeLift g)
      (cast (congrArg E.fam.fiber (Eq.symm (by rw [← Category.assoc, face0_dropMid, Category.assoc, face0_cubeLift_eq])))
        (E.fam.restr (CubeCat.wk J) (g ≫ CubeCat.face0 K) (step1Val E g b ψ u))) =
    (step2Tube E g b ψ u).at0.val τ hτ := by
  refine eq_of_heq ((restr_cast E.fam τ (Eq.symm (by rw [← Category.assoc, face0_dropMid, Category.assoc, face0_cubeLift_eq])) _).trans ?_)
  refine (heq_of_eq (E.fam.restr_comp τ (CubeCat.wk J) (g ≫ CubeCat.face0 K) (step1Val E g b ψ u)).symm).trans ?_
  dsimp only [Tube.at0, step2Tube]
  have hsubst_or : Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one))
        (Face.or (Face.or (Face.eq0 (CubeCat.snd J CubeCat.one 0)) (Face.eq1 (CubeCat.snd J CubeCat.one 0)))
          (Face.subst (CubeCat.wk J) ψ)) =
      Face.or (Face.or (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq0 (CubeCat.snd J CubeCat.one 0)))
        (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq1 (CubeCat.snd J CubeCat.one 0))))
        (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.subst (CubeCat.wk J) ψ)) := by ext _; rfl
  have hpe_cast : ∀ {φ₁ φ₂ : Face (CubeCat.prod (CubeCat.prod J CubeCat.one) CubeCat.one).dim}
      (hφ : φ₁ = φ₂) (v : PartialElem E.fam (dropMid J ≫ cubeLift g) φ₁)
      (ρ : L ⟶ CubeCat.prod (CubeCat.prod J CubeCat.one) CubeCat.one) (h₁ : φ₁.holds ρ) (h₂ : φ₂.holds ρ),
      (cast (congrArg (PartialElem E.fam (dropMid J ≫ cubeLift g)) hφ) v).val ρ h₂ = v.val ρ h₁ := by
    rintro _ _ rfl _ _ _ _; rfl
  have h0_proj : CubeCat.pair ((τ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J)
      ((τ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one) =
      (τ ≫ CubeCat.wk J) ≫ CubeCat.face0 J := by
    apply CubeCat.prod_hom_ext
    · simp only [CubeCat.face0, CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc, Category.id_comp, Category.comp_id]
    · simp only [CubeCat.face0, Category.assoc, CubeCat.pair_snd]
      rfl
  rcases (Face.holds_or_iff _ _ τ).mp hτ with h01 | hψ
  · have h01' : (Face.or (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq0 (CubeCat.snd J CubeCat.one 0)))
        (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq1 (CubeCat.snd J CubeCat.one 0)))).holds
        (τ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) := by
      rcases (Face.holds_or_iff _ _ τ).mp h01 with h0 | h1
      · exact (Face.holds_or_iff _ _ _).mpr (Or.inl (by rw [Face.holds_subst_iff, Category.assoc, CubeCat.face0_wk, Category.comp_id]; exact h0))
      · exact (Face.holds_or_iff _ _ _).mpr (Or.inr (by rw [Face.holds_subst_iff, Category.assoc, CubeCat.face0_wk, Category.comp_id]; exact h1))
    rw [hpe_cast hsubst_or.symm _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inl h01')) _,
      union_val_left _ _ _ _ h01']
    rcases (Face.holds_or_iff _ _ τ).mp h01 with h0 | h1
    · have h0' : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq0 (CubeCat.snd J CubeCat.one 0))).holds
          (τ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) := by
        rw [Face.holds_subst_iff, Category.assoc, CubeCat.face0_wk, Category.comp_id]; exact h0
      rw [PartialElem.union_left _ _ (fun σ h0 h1 => False.elim (not_eq0_and_eq1 σ h0 h1)) _ h0']
      refine (?_ : HEq _ _).trans (cast_heq _ _).symm
      refine (?_ : HEq _ _).trans (E.fam.restr_heq_of_eq h0_proj.symm (cubeLift g) (coeFill E g (step1Val E g b ψ u)))
      refine (?_ : HEq _ _).trans (heq_of_eq (E.fam.restr_comp (τ ≫ CubeCat.wk J) (CubeCat.face0 J) (cubeLift g) _).symm)
      have haux : ∀ (h₁ h₂ : J ⟶ CubeCat.prod K CubeCat.one) (hh : h₁ = h₂)
          (z₁ : E.fam.fiber h₁) (z₂ : E.fam.fiber h₂), HEq z₁ z₂ →
          HEq (E.fam.restr (τ ≫ CubeCat.wk J) h₁ z₁) (E.fam.restr (τ ≫ CubeCat.wk J) h₂ z₂) := by
        rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
      exact (haux _ _ (face0_cubeLift_eq g) _ _ (coeFill_face0 E g (step1Val E g b ψ u))).symm
    · have h1' : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq1 (CubeCat.snd J CubeCat.one 0))).holds
          (τ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) := by
        rw [Face.holds_subst_iff, Category.assoc, CubeCat.face0_wk, Category.comp_id]; exact h1
      rw [PartialElem.union_right _ _ (fun σ h0 h1 => False.elim (not_eq0_and_eq1 σ h0 h1)) _ h1']
      refine (?_ : HEq _ _).trans (cast_heq _ _).symm
      refine (?_ : HEq _ _).trans (E.fam.restr_heq_of_eq h0_proj.symm (cubeLift g) (step1Line E g b ψ u))
      refine (?_ : HEq _ _).trans (heq_of_eq (E.fam.restr_comp (τ ≫ CubeCat.wk J) (CubeCat.face0 J) (cubeLift g) _).symm)
      have haux : ∀ (h₁ h₂ : J ⟶ CubeCat.prod K CubeCat.one) (hh : h₁ = h₂)
          (z₁ : E.fam.fiber h₁) (z₂ : E.fam.fiber h₂), HEq z₁ z₂ →
          HEq (E.fam.restr (τ ≫ CubeCat.wk J) h₁ z₁) (E.fam.restr (τ ≫ CubeCat.wk J) h₂ z₂) := by
        rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
      exact (haux _ _ (face0_cubeLift_eq g) _ _ (cast_heq _ _).symm).symm
  · have hψ' : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.subst (CubeCat.wk J) ψ)).holds
        (τ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) := by
      rw [Face.holds_subst_iff, Category.assoc, CubeCat.face0_wk, Category.comp_id]; exact hψ
    rw [hpe_cast hsubst_or.symm _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inr hψ')) _,
      union_val_right _ _ _ _ hψ']
    refine (?_ : HEq _ _).trans (cast_heq _ _).symm
    let σ : L ⟶ J := (τ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J
    have hσ_eq : σ = τ ≫ CubeCat.wk J := by
      dsimp only [σ]; rw [Category.assoc, ← Category.assoc (f := CubeCat.face0 _), CubeCat.face0_wk, Category.id_comp]
    have hσ : ψ.holds σ := by rw [hσ_eq]; exact (Face.holds_subst_iff ψ (CubeCat.wk J) τ).mp hψ
    have hsec_i0 : (CubeCat.pair (CubeCat.pair (𝟙 L) ((τ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
        ((τ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one)) ≫
        CubeCat.wk (CubeCat.prod L CubeCat.one) =
        CubeCat.face0 L := by
      apply CubeCat.prod_hom_ext
      · simp only [CubeCat.face0, CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc, Category.id_comp]
      · simp only [CubeCat.face0, CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc, CubeCat.pair_snd]
        rfl
    have h0L : (Face.subst (CubeCat.wk (CubeCat.prod L CubeCat.one))
        (Face.or (Face.eq0 (CubeCat.snd L CubeCat.one 0)) (Face.eq1 (CubeCat.snd L CubeCat.one 0)))).holds
        (CubeCat.pair (CubeCat.pair (𝟙 L) ((τ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
          ((τ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one)) := by
      rw [Face.holds_subst_iff, hsec_i0]
      exact (Face.holds_or_iff _ _ _).mpr (Or.inl (holds_face0_eq0_coe L))
    have hft := E.comp.fill_tube (CubeCat.wk (CubeCat.prod L CubeCat.one) ≫ cubeLift (σ ≫ g))
      (Face.or (Face.eq0 (CubeCat.snd L CubeCat.one 0)) (Face.eq1 (CubeCat.snd L CubeCat.one 0)))
      (step0Tube E (σ ≫ g) (E.fam.restr σ (g ≫ CubeCat.face1 K) b) (u.val σ hσ))
      _ (step0Agree E (σ ≫ g) (E.fam.restr σ (g ≫ CubeCat.face1 K) b) (u.val σ hσ))
      (CubeCat.pair (CubeCat.pair (𝟙 L) ((τ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
        ((τ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one)) h0L
    refine (?_ : HEq _ _).trans (heq_of_eq hft).symm
    dsimp only [step0Tube]
    have hsubst_orL : Face.subst (CubeCat.wk (CubeCat.prod L CubeCat.one))
          (Face.or (Face.eq0 (CubeCat.snd L CubeCat.one 0)) (Face.eq1 (CubeCat.snd L CubeCat.one 0))) =
        Face.or (Face.subst (CubeCat.wk (CubeCat.prod L CubeCat.one)) (Face.eq0 (CubeCat.snd L CubeCat.one 0)))
          (Face.subst (CubeCat.wk (CubeCat.prod L CubeCat.one)) (Face.eq1 (CubeCat.snd L CubeCat.one 0))) := by ext _; rfl
    have hpe_castL : ∀ {φ₁ φ₂ : Face (CubeCat.prod (CubeCat.prod L CubeCat.one) CubeCat.one).dim}
        (hφ : φ₁ = φ₂) (v : PartialElem E.fam (CubeCat.wk (CubeCat.prod L CubeCat.one) ≫ cubeLift (σ ≫ g)) φ₁)
        (ρ : L ⟶ CubeCat.prod (CubeCat.prod L CubeCat.one) CubeCat.one) (h₁ : φ₁.holds ρ) (h₂ : φ₂.holds ρ),
        (cast (congrArg (PartialElem E.fam (CubeCat.wk (CubeCat.prod L CubeCat.one) ≫ cubeLift (σ ≫ g))) hφ) v).val ρ h₂ = v.val ρ h₁ := by
      rintro _ _ rfl _ _ _ _; rfl
    have h0L' : (Face.subst (CubeCat.wk (CubeCat.prod L CubeCat.one)) (Face.eq0 (CubeCat.snd L CubeCat.one 0))).holds
        (CubeCat.pair (CubeCat.pair (𝟙 L) ((τ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
          ((τ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one)) := by
      rw [Face.holds_subst_iff, hsec_i0]; exact holds_face0_eq0_coe L
    rw [hpe_castL hsubst_orL.symm _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inl h0L')) h0L,
      PartialElem.union_left _ _ (fun σ' h0 h1 => False.elim (not_eq0_and_eq1 σ' h0 h1)) _ h0L']
    refine (?_ : HEq _ _).trans (cast_heq _ _).symm
    have hidL : CubeCat.pair (CubeCat.pair (𝟙 L) ((τ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
        ((τ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one) ≫
        CubeCat.wk (CubeCat.prod L CubeCat.one) ≫ CubeCat.wk L = 𝟙 L := by
      simp only [CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc]
    refine (?_ : HEq _ _).trans (E.fam.restr_heq_of_eq hidL.symm _ _)
    refine (?_ : HEq _ _).trans (heq_of_eq (E.fam.restr_id _ _)).symm
    have hval_eq : HEq (E.fam.restr (τ ≫ CubeCat.wk J) (g ≫ CubeCat.face0 K) (step1Val E g b ψ u))
        (u.val σ hσ).val := by
      refine (E.fam.restr_heq_of_eq hσ_eq.symm (g ≫ CubeCat.face0 K) (step1Val E g b ψ u)).trans ?_
      exact heq_of_eq (step1Val_psi E g b ψ u σ hσ)
    exact hval_eq

/-- Step 2 output path `p_out : E.fam.fiber (wk J ≫ g ≫ face1 K)` from `coe (step1Val)` to `b`! -/
private def step2Path {J : CubeCat} (g : J ⟶ K) (b : E.fam.fiber (g ≫ CubeCat.face1 K))
    (ψ : Face J.dim)
    (u : PartialFiber (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g b ψ) :
    E.fam.fiber (CubeCat.wk J ≫ g ≫ CubeCat.face1 K) :=
  cast (congrArg E.fam.fiber (by rw [← Category.assoc, face1_dropMid, Category.assoc, face1_cubeLift_eq]))
    (E.comp.comp (dropMid J ≫ cubeLift g)
      (Face.or (Face.or (Face.eq0 (CubeCat.snd J CubeCat.one 0)) (Face.eq1 (CubeCat.snd J CubeCat.one 0)))
        (Face.subst (CubeCat.wk J) ψ))
      (step2Tube E g b ψ u)
      (cast (congrArg E.fam.fiber (Eq.symm (by rw [← Category.assoc, face0_dropMid, Category.assoc, face0_cubeLift_eq])))
        (E.fam.restr (CubeCat.wk J) (g ≫ CubeCat.face0 K) (step1Val E g b ψ u)))
      (step2Agree E g b ψ u))

private theorem step2Path_face0 {J : CubeCat} (g : J ⟶ K) (b : E.fam.fiber (g ≫ CubeCat.face1 K))
    (ψ : Face J.dim)
    (u : PartialFiber (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g b ψ) :
    HEq (E.fam.restr (CubeCat.face0 J) (CubeCat.wk J ≫ g ≫ CubeCat.face1 K) (step2Path E g b ψ u))
      ((coeMap E).map g (step1Val E g b ψ u)) := by
  dsimp only [step2Path]
  refine (restr_cast E.fam (CubeCat.face0 J) (by rw [← Category.assoc, face1_dropMid, Category.assoc, face1_cubeLift_eq]) _).trans ?_
  have h0 : (Face.or (Face.or (Face.eq0 (CubeCat.snd J CubeCat.one 0)) (Face.eq1 (CubeCat.snd J CubeCat.one 0)))
      (Face.subst (CubeCat.wk J) ψ)).holds (CubeCat.face0 J) :=
    (Face.holds_or_iff _ _ _).mpr (Or.inl ((Face.holds_or_iff _ _ _).mpr (Or.inl (holds_face0_eq0_coe J))))
  refine (heq_of_eq (E.comp.comp_face _ _ (step2Tube E g b ψ u) _ (step2Agree E g b ψ u) (CubeCat.face0 J) h0)).trans ?_
  dsimp only [Tube.at1, step2Tube]
  have hsubst_or : Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one))
        (Face.or (Face.or (Face.eq0 (CubeCat.snd J CubeCat.one 0)) (Face.eq1 (CubeCat.snd J CubeCat.one 0)))
          (Face.subst (CubeCat.wk J) ψ)) =
      Face.or (Face.or (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq0 (CubeCat.snd J CubeCat.one 0)))
        (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq1 (CubeCat.snd J CubeCat.one 0))))
        (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.subst (CubeCat.wk J) ψ)) := by ext _; rfl
  have hpe_cast : ∀ {φ₁ φ₂ : Face (CubeCat.prod (CubeCat.prod J CubeCat.one) CubeCat.one).dim}
      (hφ : φ₁ = φ₂) (v : PartialElem E.fam (dropMid J ≫ cubeLift g) φ₁)
      (ρ : J ⟶ CubeCat.prod (CubeCat.prod J CubeCat.one) CubeCat.one) (h₁ : φ₁.holds ρ) (h₂ : φ₂.holds ρ),
      (cast (congrArg (PartialElem E.fam (dropMid J ≫ cubeLift g)) hφ) v).val ρ h₂ = v.val ρ h₁ := by
    rintro _ _ rfl _ _ _ _; rfl
  have h0' : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq0 (CubeCat.snd J CubeCat.one 0))).holds
      (CubeCat.face0 J ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) := by
    rw [Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id]; exact holds_face0_eq0_coe J
  rw [hpe_cast hsubst_or.symm _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inl ((Face.holds_or_iff _ _ _).mpr (Or.inl h0')))) _,
    union_val_left _ _ _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inl h0')),
    PartialElem.union_left _ _ (fun σ h0 h1 => False.elim (not_eq0_and_eq1 σ h0 h1)) _ h0']
  refine (cast_heq _ _).trans ?_
  have hproj : CubeCat.pair ((CubeCat.face0 J ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J)
      ((CubeCat.face0 J ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one) =
      CubeCat.face1 J := by
    apply CubeCat.prod_hom_ext
    · simp only [CubeCat.face0, CubeCat.face1, CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc, Category.id_comp]
    · simp only [CubeCat.face1, Category.assoc, CubeCat.pair_snd]
      rfl
  exact (E.fam.restr_heq_of_eq hproj _ _).trans (coeFill_face1 E g (step1Val E g b ψ u))

private theorem step2Path_face1 {J : CubeCat} (g : J ⟶ K) (b : E.fam.fiber (g ≫ CubeCat.face1 K))
    (ψ : Face J.dim)
    (u : PartialFiber (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g b ψ) :
    HEq (E.fam.restr (CubeCat.face1 J) (CubeCat.wk J ≫ g ≫ CubeCat.face1 K) (step2Path E g b ψ u)) b := by
  dsimp only [step2Path]
  refine (restr_cast E.fam (CubeCat.face1 J) (by rw [← Category.assoc, face1_dropMid, Category.assoc, face1_cubeLift_eq]) _).trans ?_
  have h1 : (Face.or (Face.or (Face.eq0 (CubeCat.snd J CubeCat.one 0)) (Face.eq1 (CubeCat.snd J CubeCat.one 0)))
      (Face.subst (CubeCat.wk J) ψ)).holds (CubeCat.face1 J) :=
    (Face.holds_or_iff _ _ _).mpr (Or.inl ((Face.holds_or_iff _ _ _).mpr (Or.inr (holds_face1_eq1_coe J))))
  refine (heq_of_eq (E.comp.comp_face _ _ (step2Tube E g b ψ u) _ (step2Agree E g b ψ u) (CubeCat.face1 J) h1)).trans ?_
  dsimp only [Tube.at1, step2Tube]
  have hsubst_or : Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one))
        (Face.or (Face.or (Face.eq0 (CubeCat.snd J CubeCat.one 0)) (Face.eq1 (CubeCat.snd J CubeCat.one 0)))
          (Face.subst (CubeCat.wk J) ψ)) =
      Face.or (Face.or (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq0 (CubeCat.snd J CubeCat.one 0)))
        (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq1 (CubeCat.snd J CubeCat.one 0))))
        (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.subst (CubeCat.wk J) ψ)) := by ext _; rfl
  have hpe_cast : ∀ {φ₁ φ₂ : Face (CubeCat.prod (CubeCat.prod J CubeCat.one) CubeCat.one).dim}
      (hφ : φ₁ = φ₂) (v : PartialElem E.fam (dropMid J ≫ cubeLift g) φ₁)
      (ρ : J ⟶ CubeCat.prod (CubeCat.prod J CubeCat.one) CubeCat.one) (h₁ : φ₁.holds ρ) (h₂ : φ₂.holds ρ),
      (cast (congrArg (PartialElem E.fam (dropMid J ≫ cubeLift g)) hφ) v).val ρ h₂ = v.val ρ h₁ := by
    rintro _ _ rfl _ _ _ _; rfl
  have h1' : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq1 (CubeCat.snd J CubeCat.one 0))).holds
      (CubeCat.face1 J ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) := by
    rw [Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id]; exact holds_face1_eq1_coe J
  rw [hpe_cast hsubst_or.symm _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inl ((Face.holds_or_iff _ _ _).mpr (Or.inr h1')))) _,
    union_val_left _ _ _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inr h1')),
    PartialElem.union_right _ _ (fun σ h0 h1 => False.elim (not_eq0_and_eq1 σ h0 h1)) _ h1']
  refine (cast_heq _ _).trans ?_
  have hproj : CubeCat.pair ((CubeCat.face1 J ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J)
      ((CubeCat.face1 J ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one) =
      CubeCat.face1 J := by
    apply CubeCat.prod_hom_ext
    · simp only [CubeCat.face1, CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc, Category.id_comp]
    · simp only [CubeCat.face1, Category.assoc, CubeCat.pair_snd]
      rfl
  exact (E.fam.restr_heq_of_eq hproj _ _).trans (step1Line_face1 E g b ψ u)

private theorem step2Path_psi {J : CubeCat} (g : J ⟶ K) (b : E.fam.fiber (g ≫ CubeCat.face1 K))
    (ψ : Face J.dim)
    (u : PartialFiber (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g b ψ)
    {M : CubeCat} (σ : M ⟶ J) (hσ : ψ.holds σ) :
    HEq (E.fam.restr (cubeLift σ) (CubeCat.wk J ≫ g ≫ CubeCat.face1 K) (step2Path E g b ψ u))
      (u.val σ hσ).path := by
  dsimp only [step2Path]
  refine (restr_cast E.fam (cubeLift σ) (by rw [← Category.assoc, face1_dropMid, Category.assoc, face1_cubeLift_eq]) _).trans ?_
  have hψ : (Face.or (Face.or (Face.eq0 (CubeCat.snd J CubeCat.one 0)) (Face.eq1 (CubeCat.snd J CubeCat.one 0)))
      (Face.subst (CubeCat.wk J) ψ)).holds (cubeLift σ) :=
    (Face.holds_or_iff _ _ _).mpr (Or.inr (by rw [Face.holds_subst_iff, cubeLift_wk]; exact Face.holds_comp (CubeCat.wk M) hσ))
  refine (heq_of_eq (E.comp.comp_face _ _ (step2Tube E g b ψ u) _ (step2Agree E g b ψ u) (cubeLift σ) hψ)).trans ?_
  dsimp only [Tube.at1, step2Tube]
  have hsubst_or : Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one))
        (Face.or (Face.or (Face.eq0 (CubeCat.snd J CubeCat.one 0)) (Face.eq1 (CubeCat.snd J CubeCat.one 0)))
          (Face.subst (CubeCat.wk J) ψ)) =
      Face.or (Face.or (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq0 (CubeCat.snd J CubeCat.one 0)))
        (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq1 (CubeCat.snd J CubeCat.one 0))))
        (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.subst (CubeCat.wk J) ψ)) := by ext _; rfl
  have hpe_cast : ∀ {φ₁ φ₂ : Face (CubeCat.prod (CubeCat.prod J CubeCat.one) CubeCat.one).dim}
      (hφ : φ₁ = φ₂) (v : PartialElem E.fam (dropMid J ≫ cubeLift g) φ₁)
      (ρ : CubeCat.prod M CubeCat.one ⟶ CubeCat.prod (CubeCat.prod J CubeCat.one) CubeCat.one) (h₁ : φ₁.holds ρ) (h₂ : φ₂.holds ρ),
      (cast (congrArg (PartialElem E.fam (dropMid J ≫ cubeLift g)) hφ) v).val ρ h₂ = v.val ρ h₁ := by
    rintro _ _ rfl _ _ _ _; rfl
  have hψ' : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.subst (CubeCat.wk J) ψ)).holds
      (cubeLift σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) := by
    rw [Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id, Face.holds_subst_iff, cubeLift_wk]
    exact Face.holds_comp (CubeCat.wk M) hσ
  rw [hpe_cast hsubst_or.symm _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inr hψ')) _,
    union_val_right _ _ _ _ hψ']
  refine (cast_heq _ _).trans ?_
  let ρ : CubeCat.prod M CubeCat.one ⟶ J :=
    (cubeLift σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J
  have hρ_eq : ρ = CubeCat.wk M ≫ σ := by
    dsimp only [ρ]
    simp only [cubeLift, CubeCat.face1, CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc, Category.id_comp]
  have hρ : ψ.holds ρ := by rw [hρ_eq]; exact Face.holds_comp (CubeCat.wk M) hσ
  have hsec_i1 : CubeCat.pair (CubeCat.pair (𝟙 (CubeCat.prod M CubeCat.one))
        ((cubeLift σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
      ((cubeLift σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one) ≫
      CubeCat.wk (CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one) =
      CubeCat.face1 (CubeCat.prod M CubeCat.one) := by
    apply CubeCat.prod_hom_ext
    · simp only [CubeCat.face1, CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc, Category.id_comp]
    · simp only [CubeCat.face1, CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc, CubeCat.pair_snd]
      rfl
  have h1L : (Face.subst (CubeCat.wk (CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one))
      (Face.or (Face.eq0 (CubeCat.snd (CubeCat.prod M CubeCat.one) CubeCat.one 0))
        (Face.eq1 (CubeCat.snd (CubeCat.prod M CubeCat.one) CubeCat.one 0)))).holds
      (CubeCat.pair (CubeCat.pair (𝟙 (CubeCat.prod M CubeCat.one))
        ((cubeLift σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
        ((cubeLift σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one)) := by
    rw [Face.holds_subst_iff, hsec_i1]
    exact (Face.holds_or_iff _ _ _).mpr (Or.inr (holds_face1_eq1_coe (CubeCat.prod M CubeCat.one)))
  have hft := E.comp.fill_tube (CubeCat.wk (CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one) ≫ cubeLift (ρ ≫ g))
    (Face.or (Face.eq0 (CubeCat.snd (CubeCat.prod M CubeCat.one) CubeCat.one 0))
      (Face.eq1 (CubeCat.snd (CubeCat.prod M CubeCat.one) CubeCat.one 0)))
    (step0Tube E (ρ ≫ g) (E.fam.restr ρ (g ≫ CubeCat.face1 K) b) (u.val ρ hρ))
    _ (step0Agree E (ρ ≫ g) (E.fam.restr ρ (g ≫ CubeCat.face1 K) b) (u.val ρ hρ))
    (CubeCat.pair (CubeCat.pair (𝟙 (CubeCat.prod M CubeCat.one))
      ((cubeLift σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
      ((cubeLift σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one)) h1L
  refine (heq_of_eq hft).trans ?_
  dsimp only [step0Tube]
  have hsubst_orL : Face.subst (CubeCat.wk (CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one))
        (Face.or (Face.eq0 (CubeCat.snd (CubeCat.prod M CubeCat.one) CubeCat.one 0))
          (Face.eq1 (CubeCat.snd (CubeCat.prod M CubeCat.one) CubeCat.one 0))) =
      Face.or (Face.subst (CubeCat.wk (CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one))
          (Face.eq0 (CubeCat.snd (CubeCat.prod M CubeCat.one) CubeCat.one 0)))
        (Face.subst (CubeCat.wk (CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one))
          (Face.eq1 (CubeCat.snd (CubeCat.prod M CubeCat.one) CubeCat.one 0))) := by ext _; rfl
  have hpe_castL : ∀ {φ₁ φ₂ : Face (CubeCat.prod (CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one) CubeCat.one).dim}
      (hφ : φ₁ = φ₂) (v : PartialElem E.fam (CubeCat.wk (CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one) ≫ cubeLift (ρ ≫ g)) φ₁)
      (q : CubeCat.prod M CubeCat.one ⟶ CubeCat.prod (CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one) CubeCat.one)
      (h₁ : φ₁.holds q) (h₂ : φ₂.holds q),
      (cast (congrArg (PartialElem E.fam (CubeCat.wk (CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one) ≫ cubeLift (ρ ≫ g))) hφ) v).val q h₂ =
        v.val q h₁ := by rintro _ _ rfl _ _ _ _; rfl
  have h1L' : (Face.subst (CubeCat.wk (CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one))
      (Face.eq1 (CubeCat.snd (CubeCat.prod M CubeCat.one) CubeCat.one 0))).holds
      (CubeCat.pair (CubeCat.pair (𝟙 (CubeCat.prod M CubeCat.one))
        ((cubeLift σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
        ((cubeLift σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one)) := by
    rw [Face.holds_subst_iff, hsec_i1]; exact holds_face1_eq1_coe (CubeCat.prod M CubeCat.one)
  rw [hpe_castL hsubst_orL.symm _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inr h1L')) h1L,
    PartialElem.union_right _ _ (fun σ' h0 h1 => False.elim (not_eq0_and_eq1 σ' h0 h1)) _ h1L']
  refine (cast_heq _ _).trans ?_
  have hproj_eq : CubeCat.pair (CubeCat.pair (CubeCat.pair (𝟙 (CubeCat.prod M CubeCat.one))
        ((cubeLift σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
        ((cubeLift σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one) ≫
        CubeCat.wk (CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one) ≫ CubeCat.wk (CubeCat.prod M CubeCat.one))
      (CubeCat.pair (CubeCat.pair (𝟙 (CubeCat.prod M CubeCat.one))
        ((cubeLift σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
        ((cubeLift σ ≫ CubeCat.face1 (CubeCat.prod J CubeCat.one)) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one) ≫
        CubeCat.snd (CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one) CubeCat.one) =
      CubeCat.pair (𝟙 (CubeCat.prod M CubeCat.one)) (CubeCat.snd M CubeCat.one) := by
    apply CubeCat.prod_hom_ext
    · simp only [CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc]
    · simp only [cubeLift, CubeCat.face1, CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc, CubeCat.pair_snd, Category.id_comp]
  refine (E.fam.restr_heq_of_eq hproj_eq _ _).trans ?_
  have hun := u.nat (CubeCat.wk M) σ hσ
  have haux : ∀ (ρ₁ ρ₂ : CubeCat.prod M CubeCat.one ⟶ J) (hρ' : ρ₁ = ρ₂) (h₁ : ψ.holds ρ₁) (h₂ : ψ.holds ρ₂),
      HEq (E.fam.restr (CubeCat.pair (𝟙 (CubeCat.prod M CubeCat.one)) (CubeCat.snd M CubeCat.one))
          (CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ (ρ₁ ≫ g) ≫ CubeCat.face1 K) (u.val ρ₁ h₁).path)
        (E.fam.restr (CubeCat.pair (𝟙 (CubeCat.prod M CubeCat.one)) (CubeCat.snd M CubeCat.one))
          (CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ (ρ₂ ≫ g) ≫ CubeCat.face1 K) (u.val ρ₂ h₂).path) := by
    rintro _ _ rfl _ _; rfl
  refine (haux ρ (CubeCat.wk M ≫ σ) hρ_eq hρ (Face.holds_comp (CubeCat.wk M) hσ)).trans ?_
  have hfe_path : ∀ (g₁ g₂ : CubeCat.prod M CubeCat.one ⟶ K) (hg : g₁ = g₂)
      (b₁ : E.fam.fiber (g₁ ≫ CubeCat.face1 K)) (b₂ : E.fam.fiber (g₂ ≫ CubeCat.face1 K)) (hb : HEq b₁ b₂)
      (x₁ : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g₁ b₁)
      (x₂ : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g₂ b₂),
      HEq x₁ x₂ →
      HEq (E.fam.restr (CubeCat.pair (𝟙 (CubeCat.prod M CubeCat.one)) (CubeCat.snd M CubeCat.one))
          (CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ g₁ ≫ CubeCat.face1 K) x₁.path)
        (E.fam.restr (CubeCat.pair (𝟙 (CubeCat.prod M CubeCat.one)) (CubeCat.snd M CubeCat.one))
          (CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ g₂ ≫ CubeCat.face1 K) x₂.path) := by
    rintro _ _ rfl _ _ hb _ _ hx; cases eq_of_heq hb; cases eq_of_heq hx; rfl
  refine (hfe_path _ _ (Category.assoc (CubeCat.wk M) σ g) _ _
    (heq_of_eq (E.fam.restr_comp (CubeCat.wk M) σ (g ≫ CubeCat.face1 K) b)) _ _ hun.symm).trans ?_
  dsimp only [FiberElem.restr, FibFam.pull, HSFam.pull]
  refine (restr_cast E.fam (CubeCat.pair (𝟙 (CubeCat.prod M CubeCat.one)) (CubeCat.snd M CubeCat.one))
    (by simp only [cubeLift, CubeCat.wk, Category.assoc, pair_fst_assoc]) _).trans ?_
  refine (heq_of_eq (E.fam.restr_comp _ (cubeLift (CubeCat.wk M)) _ _).symm).trans ?_
  have hid : CubeCat.pair (𝟙 (CubeCat.prod M CubeCat.one)) (CubeCat.snd M CubeCat.one) ≫ cubeLift (CubeCat.wk M) =
      𝟙 (CubeCat.prod M CubeCat.one) := by
    apply CubeCat.prod_hom_ext
    · simp only [cubeLift, CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc, Category.id_comp]
    · simp only [cubeLift, Category.assoc, CubeCat.pair_snd, Category.id_comp]
  exact (E.fam.restr_heq_of_eq hid _ _).trans (heq_of_eq (E.fam.restr_id _ _))

private theorem step2Path_natural {L J : CubeCat} (h : L ⟶ J) (g : J ⟶ K)
    (b : E.fam.fiber (g ≫ CubeCat.face1 K)) (ψ : Face J.dim)
    (u : PartialFiber (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g b ψ) :
    HEq (E.fam.restr (cubeLift h) (CubeCat.wk J ≫ g ≫ CubeCat.face1 K) (step2Path E g b ψ u))
      (step2Path E (h ≫ g) (E.fam.restr h (g ≫ CubeCat.face1 K) b) (Face.subst h ψ) (u.pull h)) := by
  dsimp only [step2Path]
  refine (restr_cast E.fam (cubeLift h) (by rw [← Category.assoc, face1_dropMid, Category.assoc, face1_cubeLift_eq]) _).trans ?_
  have hcn := E.comp.comp_natural (cubeLift h) (dropMid J ≫ cubeLift g)
    (Face.or (Face.or (Face.eq0 (CubeCat.snd J CubeCat.one 0)) (Face.eq1 (CubeCat.snd J CubeCat.one 0)))
      (Face.subst (CubeCat.wk J) ψ))
    (step2Tube E g b ψ u) _ (step2Agree E g b ψ u)
  refine hcn.trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
  have hline : cubeLift (cubeLift h) ≫ dropMid J ≫ cubeLift g = dropMid L ≫ cubeLift (h ≫ g) := by
    rw [← Category.assoc, dropMid_natural, Category.assoc, ← cubeLift_comp]
  have hface : Face.subst (cubeLift h)
        (Face.or (Face.or (Face.eq0 (CubeCat.snd J CubeCat.one 0)) (Face.eq1 (CubeCat.snd J CubeCat.one 0)))
          (Face.subst (CubeCat.wk J) ψ)) =
      Face.or (Face.or (Face.eq0 (CubeCat.snd L CubeCat.one 0)) (Face.eq1 (CubeCat.snd L CubeCat.one 0)))
        (Face.subst (CubeCat.wk L) (Face.subst h ψ)) := by
    ext ρ
    dsimp only [Face.subst, Face.or, Face.eq0, Face.eq1]
    have hsnd : FreeDM.subst (cubeLift h) (CubeCat.snd J CubeCat.one 0) = CubeCat.snd L CubeCat.one 0 :=
      congrFun (CubeCat.pair_snd (CubeCat.wk L ≫ h) (CubeCat.snd L CubeCat.one)) 0
    have hev : K3.eval (CubeCat.snd J CubeCat.one 0) (fun i => K3.eval (cubeLift h i) ρ) =
        K3.eval (CubeCat.snd L CubeCat.one 0) ρ := by rw [← K3.eval_subst, hsnd]
    have hwk_f : Face.subst (cubeLift h) (Face.subst (CubeCat.wk J) ψ) = Face.subst (CubeCat.wk L) (Face.subst h ψ) := by
      rw [Face.subst_comp, Face.subst_comp]
      exact congrArg (fun (t : _ ⟶ J) => Face.subst t ψ) (cubeLift_wk h)
    have hwk_v := congrFun (congrArg Subtype.val hwk_f) ρ
    dsimp only [Face.subst] at hwk_v
    rw [hev, hwk_v]
  have hcomp_cong : ∀ (l₁ l₂ : CubeCat.prod (CubeCat.prod L CubeCat.one) CubeCat.one ⟶ CubeCat.prod K CubeCat.one) (hl : l₁ = l₂)
      (φ₁ φ₂ : Face (CubeCat.prod L CubeCat.one).dim) (hφ : φ₁ = φ₂)
      (u₁ : Tube E.fam l₁ φ₁) (u₂ : Tube E.fam l₂ φ₂)
      (b₁ : E.fam.fiber (CubeCat.face0 (CubeCat.prod L CubeCat.one) ≫ l₁))
      (b₂ : E.fam.fiber (CubeCat.face0 (CubeCat.prod L CubeCat.one) ≫ l₂))
      (ha₁ ha₂),
      (∀ {M} (τ : M ⟶ CubeCat.prod (CubeCat.prod L CubeCat.one) CubeCat.one)
        (hτ₁ : (Face.subst (CubeCat.wk (CubeCat.prod L CubeCat.one)) φ₁).holds τ)
        (hτ₂ : (Face.subst (CubeCat.wk (CubeCat.prod L CubeCat.one)) φ₂).holds τ),
        HEq (u₁.val τ hτ₁) (u₂.val τ hτ₂)) →
      HEq b₁ b₂ →
      HEq (E.comp.comp l₁ φ₁ u₁ b₁ ha₁) (E.comp.comp l₂ φ₂ u₂ b₂ ha₂) := by
    rintro _ _ rfl _ _ rfl u₁ u₂ b₁ b₂ ha₁ ha₂ hu hb
    cases eq_of_heq hb
    have : u₁ = u₂ := PartialElem.ext fun τ hτ => eq_of_heq (hu τ hτ hτ)
    subst this; rfl
  refine hcomp_cong _ _ hline _ _ hface _ _ _ _ _ _ ?_ ?_
  · intro M τ hτ₁ hτ₂
    dsimp only [Tube.pull, step2Tube]
    have hsubst_orJ : Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one))
          (Face.or (Face.or (Face.eq0 (CubeCat.snd J CubeCat.one 0)) (Face.eq1 (CubeCat.snd J CubeCat.one 0)))
            (Face.subst (CubeCat.wk J) ψ)) =
        Face.or (Face.or (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq0 (CubeCat.snd J CubeCat.one 0)))
          (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq1 (CubeCat.snd J CubeCat.one 0))))
          (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.subst (CubeCat.wk J) ψ)) := by ext _; rfl
    have hsubst_orL : Face.subst (CubeCat.wk (CubeCat.prod L CubeCat.one))
          (Face.or (Face.or (Face.eq0 (CubeCat.snd L CubeCat.one 0)) (Face.eq1 (CubeCat.snd L CubeCat.one 0)))
            (Face.subst (CubeCat.wk L) (Face.subst h ψ))) =
        Face.or (Face.or (Face.subst (CubeCat.wk (CubeCat.prod L CubeCat.one)) (Face.eq0 (CubeCat.snd L CubeCat.one 0)))
          (Face.subst (CubeCat.wk (CubeCat.prod L CubeCat.one)) (Face.eq1 (CubeCat.snd L CubeCat.one 0))))
          (Face.subst (CubeCat.wk (CubeCat.prod L CubeCat.one)) (Face.subst (CubeCat.wk L) (Face.subst h ψ))) := by ext _; rfl
    have hpe_cast : ∀ {P : CubeCat} {gP : P ⟶ CubeCat.prod K CubeCat.one} {φ₁ φ₂ : Face P.dim}
        (hφ : φ₁ = φ₂) (v : PartialElem E.fam gP φ₁) (ρ : M ⟶ P) (h₁ : φ₁.holds ρ) (h₂ : φ₂.holds ρ),
        (cast (congrArg (PartialElem E.fam gP) hφ) v).val ρ h₂ = v.val ρ h₁ := by
      rintro _ _ _ _ rfl _ _ _ _; rfl
    have hτL := (Face.holds_subst_iff _ (CubeCat.wk (CubeCat.prod L CubeCat.one)) τ).mp hτ₂
    have hproj_nat : CubeCat.pair ((τ ≫ cubeLift (cubeLift h)) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J)
          ((τ ≫ cubeLift (cubeLift h)) ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one) =
        CubeCat.pair (τ ≫ CubeCat.wk (CubeCat.prod L CubeCat.one) ≫ CubeCat.wk L)
          (τ ≫ CubeCat.snd (CubeCat.prod L CubeCat.one) CubeCat.one) ≫ cubeLift h := by
      apply CubeCat.prod_hom_ext
      · simp only [cubeLift, CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc]
      · simp only [cubeLift, Category.assoc, CubeCat.pair_snd]
    rcases (Face.holds_or_iff _ _ _).mp hτL with h01L | hψL
    · rcases (Face.holds_or_iff _ _ _).mp h01L with h0L | h1L
      · have h0L' : (Face.subst (CubeCat.wk (CubeCat.prod L CubeCat.one)) (Face.eq0 (CubeCat.snd L CubeCat.one 0))).holds τ :=
          (Face.holds_subst_iff _ _ τ).mpr h0L
        have h0J' : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq0 (CubeCat.snd J CubeCat.one 0))).holds
            (τ ≫ cubeLift (cubeLift h)) := by
          rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc, Face.holds_eq0_iff]
          have hsnd : FreeDM.subst (cubeLift h) (CubeCat.snd J CubeCat.one 0) = CubeCat.snd L CubeCat.one 0 :=
            congrFun (CubeCat.pair_snd (CubeCat.wk L ≫ h) (CubeCat.snd L CubeCat.one)) 0
          change FreeDM.subst (τ ≫ CubeCat.wk (CubeCat.prod L CubeCat.one)) (FreeDM.subst (cubeLift h) (CubeCat.snd J CubeCat.one 0)) = FreeDM.bot
          rw [hsnd]; exact (Face.holds_eq0_iff _ _).mp h0L
        rw [hpe_cast hsubst_orJ.symm _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inl ((Face.holds_or_iff _ _ _).mpr (Or.inl h0J')))) _,
            hpe_cast hsubst_orL.symm _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inl ((Face.holds_or_iff _ _ _).mpr (Or.inl h0L')))) _]
        have hul : ∀ {P : CubeCat} {gP : P ⟶ CubeCat.prod K CubeCat.one} {φ₁ φ₂ : Face P.dim}
            {v₁ : PartialElem E.fam gP φ₁} {v₂ : PartialElem E.fam gP φ₂} (hc : _)
            (ρ : M ⟶ P) (h : φ₁.holds ρ),
            (PartialElem.union v₁ v₂ hc).val ρ ((Face.holds_or_iff _ _ _).mpr (Or.inl h)) = v₁.val ρ h :=
          fun hc ρ h => PartialElem.union_left _ _ hc ρ h
        rw [hul _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inl h0J')), hul _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inl h0L')),
          PartialElem.union_left _ _ (fun σ h0 h1 => False.elim (not_eq0_and_eq1 σ h0 h1)) _ h0J',
          PartialElem.union_left _ _ (fun σ h0 h1 => False.elim (not_eq0_and_eq1 σ h0 h1)) _ h0L']
        refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
        refine (E.fam.restr_heq_of_eq hproj_nat _ _).trans ((heq_of_eq (E.fam.restr_comp _ (cubeLift h) (cubeLift g) _)).trans ?_)
        have haux : ∀ (l₁ l₂ : CubeCat.prod L CubeCat.one ⟶ CubeCat.prod K CubeCat.one) (hl : l₁ = l₂)
            (z₁ : E.fam.fiber l₁) (z₂ : E.fam.fiber l₂), HEq z₁ z₂ →
            HEq (E.fam.restr (CubeCat.pair (τ ≫ CubeCat.wk (CubeCat.prod L CubeCat.one) ≫ CubeCat.wk L)
                (τ ≫ CubeCat.snd (CubeCat.prod L CubeCat.one) CubeCat.one)) l₁ z₁)
              (E.fam.restr (CubeCat.pair (τ ≫ CubeCat.wk (CubeCat.prod L CubeCat.one) ≫ CubeCat.wk L)
                (τ ≫ CubeCat.snd (CubeCat.prod L CubeCat.one) CubeCat.one)) l₂ z₂) := by
          rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
        have hcf := coeFill_natural E h g (step1Val E g b ψ u)
        rw [step1Val_natural E h g b ψ u] at hcf
        exact haux _ _ (cubeLift_comp h g).symm _ _ hcf
      · have h1L' : (Face.subst (CubeCat.wk (CubeCat.prod L CubeCat.one)) (Face.eq1 (CubeCat.snd L CubeCat.one 0))).holds τ :=
          (Face.holds_subst_iff _ _ τ).mpr h1L
        have h1J' : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq1 (CubeCat.snd J CubeCat.one 0))).holds
            (τ ≫ cubeLift (cubeLift h)) := by
          rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc, Face.holds_eq1_iff]
          have hsnd : FreeDM.subst (cubeLift h) (CubeCat.snd J CubeCat.one 0) = CubeCat.snd L CubeCat.one 0 :=
            congrFun (CubeCat.pair_snd (CubeCat.wk L ≫ h) (CubeCat.snd L CubeCat.one)) 0
          change FreeDM.subst (τ ≫ CubeCat.wk (CubeCat.prod L CubeCat.one)) (FreeDM.subst (cubeLift h) (CubeCat.snd J CubeCat.one 0)) = FreeDM.top
          rw [hsnd]; exact (Face.holds_eq1_iff _ _).mp h1L
        rw [hpe_cast hsubst_orJ.symm _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inl ((Face.holds_or_iff _ _ _).mpr (Or.inr h1J')))) _,
            hpe_cast hsubst_orL.symm _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inl ((Face.holds_or_iff _ _ _).mpr (Or.inr h1L')))) _]
        have hul : ∀ {P : CubeCat} {gP : P ⟶ CubeCat.prod K CubeCat.one} {φ₁ φ₂ : Face P.dim}
            {v₁ : PartialElem E.fam gP φ₁} {v₂ : PartialElem E.fam gP φ₂} (hc : _)
            (ρ : M ⟶ P) (h : φ₁.holds ρ),
            (PartialElem.union v₁ v₂ hc).val ρ ((Face.holds_or_iff _ _ _).mpr (Or.inl h)) = v₁.val ρ h :=
          fun hc ρ h => PartialElem.union_left _ _ hc ρ h
        rw [hul _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inr h1J')), hul _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inr h1L')),
          PartialElem.union_right _ _ (fun σ h0 h1 => False.elim (not_eq0_and_eq1 σ h0 h1)) _ h1J',
          PartialElem.union_right _ _ (fun σ h0 h1 => False.elim (not_eq0_and_eq1 σ h0 h1)) _ h1L']
        refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
        refine (E.fam.restr_heq_of_eq hproj_nat _ _).trans ((heq_of_eq (E.fam.restr_comp _ (cubeLift h) (cubeLift g) _)).trans ?_)
        have haux : ∀ (l₁ l₂ : CubeCat.prod L CubeCat.one ⟶ CubeCat.prod K CubeCat.one) (hl : l₁ = l₂)
            (z₁ : E.fam.fiber l₁) (z₂ : E.fam.fiber l₂), HEq z₁ z₂ →
            HEq (E.fam.restr (CubeCat.pair (τ ≫ CubeCat.wk (CubeCat.prod L CubeCat.one) ≫ CubeCat.wk L)
                (τ ≫ CubeCat.snd (CubeCat.prod L CubeCat.one) CubeCat.one)) l₁ z₁)
              (E.fam.restr (CubeCat.pair (τ ≫ CubeCat.wk (CubeCat.prod L CubeCat.one) ≫ CubeCat.wk L)
                (τ ≫ CubeCat.snd (CubeCat.prod L CubeCat.one) CubeCat.one)) l₂ z₂) := by
          rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
        exact haux _ _ (cubeLift_comp h g).symm _ _ (step1Line_natural E h g b ψ u)
    · have hψL' : (Face.subst (CubeCat.wk (CubeCat.prod L CubeCat.one)) (Face.subst (CubeCat.wk L) (Face.subst h ψ))).holds τ :=
        (Face.holds_subst_iff _ _ τ).mpr hψL
      have hψJ' : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.subst (CubeCat.wk J) ψ)).holds
          (τ ≫ cubeLift (cubeLift h)) := by
        rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc, Face.holds_subst_iff, Category.assoc, cubeLift_wk]
        exact (Face.holds_subst_iff ψ h _).mp ((Face.holds_subst_iff (Face.subst h ψ) (CubeCat.wk L) _).mp hψL)
      rw [hpe_cast hsubst_orJ.symm _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inr hψJ')) _,
          hpe_cast hsubst_orL.symm _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inr hψL')) _]
      have hur : ∀ {P : CubeCat} {gP : P ⟶ CubeCat.prod K CubeCat.one} {φ₁ φ₂ : Face P.dim}
          {v₁ : PartialElem E.fam gP φ₁} {v₂ : PartialElem E.fam gP φ₂} (hc : _)
          (ρ : M ⟶ P) (h : φ₂.holds ρ),
          (PartialElem.union v₁ v₂ hc).val ρ ((Face.holds_or_iff _ _ _).mpr (Or.inr h)) = v₂.val ρ h :=
        fun hc ρ h => PartialElem.union_right _ _ hc ρ h
      rw [hur _ _ hψJ', hur _ _ hψL']
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have hwk : (τ ≫ cubeLift (cubeLift h)) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J =
          (τ ≫ CubeCat.wk (CubeCat.prod L CubeCat.one) ≫ CubeCat.wk L) ≫ h := by
        simp only [cubeLift, CubeCat.wk, Category.assoc, CubeCat.pair_fst, pair_fst_assoc]
      have hsec_eq : CubeCat.pair (CubeCat.pair (𝟙 M) ((τ ≫ cubeLift (cubeLift h)) ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
            ((τ ≫ cubeLift (cubeLift h)) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one) =
          CubeCat.pair (CubeCat.pair (𝟙 M) (τ ≫ CubeCat.snd (CubeCat.prod L CubeCat.one) CubeCat.one))
            (τ ≫ CubeCat.wk (CubeCat.prod L CubeCat.one) ≫ CubeCat.snd L CubeCat.one) := by
        apply CubeCat.prod_hom_ext
        · apply CubeCat.prod_hom_ext
          · simp only [CubeCat.pair_fst]
          · simp only [cubeLift, Category.assoc, CubeCat.pair_fst, CubeCat.pair_snd]
        · simp only [cubeLift, CubeCat.wk, Category.assoc, pair_fst_assoc, CubeCat.pair_snd]
      have haux : ∀ (g₁ g₂ : M ⟶ K) (hg : g₁ = g₂)
          (b₁ : E.fam.fiber (g₁ ≫ CubeCat.face1 K)) (b₂ : E.fam.fiber (g₂ ≫ CubeCat.face1 K)) (hb : HEq b₁ b₂)
          (x₁ : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g₁ b₁)
          (x₂ : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g₂ b₂)
          (hx : HEq x₁ x₂)
          (s₁ s₂ : M ⟶ CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one) (hs : s₁ = s₂),
          HEq (E.fam.restr s₁ (CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ cubeLift g₁) (step0Fill E g₁ b₁ x₁))
            (E.fam.restr s₂ (CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ cubeLift g₂) (step0Fill E g₂ b₂ x₂)) := by
        rintro _ _ rfl _ _ hb _ _ hx _ _ rfl
        cases eq_of_heq hb; cases eq_of_heq hx; rfl
      refine haux _ _ (by rw [hwk, Category.assoc]) _ _
        (by
          refine (E.fam.restr_heq_of_eq hwk (g ≫ CubeCat.face1 K) b).trans ?_
          exact heq_of_eq (E.fam.restr_comp (τ ≫ CubeCat.wk (CubeCat.prod L CubeCat.one) ≫ CubeCat.wk L) h (g ≫ CubeCat.face1 K) b))
        _ _ ?_ _ _ hsec_eq
      dsimp only [PartialFiber.pull]
      have hpull_heq : ∀ (ρ₁ : M ⟶ J) (hρ : ρ₁ = (τ ≫ CubeCat.wk (CubeCat.prod L CubeCat.one) ≫ CubeCat.wk L) ≫ h)
          (h₁ : ψ.holds ρ₁) (h₂ : ψ.holds ((τ ≫ CubeCat.wk (CubeCat.prod L CubeCat.one) ≫ CubeCat.wk L) ≫ h)),
          HEq (u.val ρ₁ h₁)
            ({ val := (u.val ((τ ≫ CubeCat.wk (CubeCat.prod L CubeCat.one) ≫ CubeCat.wk L) ≫ h) h₂).val
               path := (u.val ((τ ≫ CubeCat.wk (CubeCat.prod L CubeCat.one) ≫ CubeCat.wk L) ≫ h) h₂).path
               path0 := (u.val ((τ ≫ CubeCat.wk (CubeCat.prod L CubeCat.one) ≫ CubeCat.wk L) ≫ h) h₂).path0
               path1 := (u.val ((τ ≫ CubeCat.wk (CubeCat.prod L CubeCat.one) ≫ CubeCat.wk L) ≫ h) h₂).path1.trans
                 (heq_of_eq (E.fam.restr_comp (τ ≫ CubeCat.wk (CubeCat.prod L CubeCat.one) ≫ CubeCat.wk L) h (g ≫ CubeCat.face1 K) b)) } :
              FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E)
                ((τ ≫ CubeCat.wk (CubeCat.prod L CubeCat.one) ≫ CubeCat.wk L) ≫ h ≫ g)
                ((E.pull (CubeCat.face1 K)).fam.restr (τ ≫ CubeCat.wk (CubeCat.prod L CubeCat.one) ≫ CubeCat.wk L) (h ≫ g)
                  ((E.pull (CubeCat.face1 K)).fam.restr h g b))) := by
        rintro _ rfl _ _
        have hfe : ∀ (g₁ g₂ : M ⟶ K) (hg : g₁ = g₂)
            (b₁ : E.fam.fiber (g₁ ≫ CubeCat.face1 K)) (b₂ : E.fam.fiber (g₂ ≫ CubeCat.face1 K)) (hb : HEq b₁ b₂)
            (x₁ : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g₁ b₁)
            (x₂ : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g₂ b₂),
            HEq x₁.val x₂.val → HEq x₁.path x₂.path → HEq x₁ x₂ := by
          rintro _ _ rfl _ _ hb ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ hv hp
          cases eq_of_heq hb; cases eq_of_heq hv; cases eq_of_heq hp; rfl
        exact hfe _ _ (Category.assoc _ h g) _ _
          (heq_of_eq (E.fam.restr_comp _ h (g ≫ CubeCat.face1 K) b)) _ _ HEq.rfl HEq.rfl
      exact hpull_heq _ hwk _ _
  · refine (cast_heq _ _).trans ?_
    refine (restr_cast E.fam (cubeLift h) (Eq.symm (by rw [← Category.assoc, face0_dropMid, Category.assoc, face0_cubeLift_eq])) _).trans ?_
    refine (heq_of_eq (E.fam.restr_comp (cubeLift h) (CubeCat.wk J) _ _).symm).trans ?_
    refine (E.fam.restr_heq_of_eq (cubeLift_wk h) _ _).trans ?_
    refine (heq_of_eq (E.fam.restr_comp (CubeCat.wk L) h _ _)).trans ?_
    rw [step1Val_natural E h g b ψ u]
    exact (cast_heq _ _).symm

end CoeExtend

end

/-- **CCHM §6.2 Theorem**: Kan coercion along any fibrant line `E : FibFam.{u} (K × 1)` is a
    cubical equivalence `coeEquiv E : CubicalEquiv (E.pull (face0 K)) (E.pull (face1 K))`! -/
public def coeEquiv.{u} {K : CubeCat} (E : FibFam.{u} (CubeCat.prod K CubeCat.one)) :
    CubicalEquiv (E.pull (CubeCat.face0 K)) (E.pull (CubeCat.face1 K)) where
  toMap := coeMap E
  extend {J} g b ψ u :=
    { val := step1Val E g b ψ u
      path := step2Path E g b ψ u
      path0 := step2Path_face0 E g b ψ u
      path1 := step2Path_face1 E g b ψ u }
  extend_face {J} g b ψ u {M} σ hσ := by
    apply FiberElem.ext
    · exact step1Val_psi E g b ψ u σ hσ
    · refine eq_of_heq ((cast_heq _ _).trans ?_)
      exact step2Path_psi E g b ψ u σ hσ
  extend_natural {L J} h g b ψ u := by
    apply FiberElem.ext
    · exact step1Val_natural E h g b ψ u
    · refine eq_of_heq ((cast_heq _ _).trans ?_)
      exact step2Path_natural E h g b ψ u

/-- Backwards Kan coercion `E(1) ≃ E(0)` along a fibrant line `E : FibFam.{u} (K × 1)`,
    obtained by applying `coeEquiv` to the reversed line `E.pull (cubeRev K)`. -/
public def coeBackEquiv.{u} {K : CubeCat} (E : FibFam.{u} (CubeCat.prod K CubeCat.one)) :
    CubicalEquiv (E.pull (CubeCat.face1 K)) (E.pull (CubeCat.face0 K)) :=
  have h0 : (E.pull (CompStruct.cubeRev K)).pull (CubeCat.face0 K) = E.pull (CubeCat.face1 K) := by
    rw [← FibFam.pull_comp, CompStruct.face0_cubeRev]
  have h1 : (E.pull (CompStruct.cubeRev K)).pull (CubeCat.face1 K) = E.pull (CubeCat.face0 K) := by
    rw [← FibFam.pull_comp, CompStruct.face1_cubeRev]
  h0 ▸ h1 ▸ coeEquiv (E.pull (CompStruct.cubeRev K))

/-! ## 4. Base-Change Naturality of `coeEquiv` & `coeBackEquiv` -/

section CoePull

open CompStruct

private theorem comp_pull_heq.{u} {I' I : CubeCat} (ρ : I' ⟶ I) (E : FibFam.{u} I)
    {J : CubeCat} (l₁ : CubeCat.prod J CubeCat.one ⟶ I') (l₂ : CubeCat.prod J CubeCat.one ⟶ I)
    (hl : l₁ ≫ ρ = l₂) (φ : Face J.dim)
    (u₁ : Tube (E.pull ρ).fam l₁ φ) (u₂ : Tube E.fam l₂ φ)
    (b₁ : (E.pull ρ).fam.fiber (CubeCat.face0 J ≫ l₁)) (b₂ : E.fam.fiber (CubeCat.face0 J ≫ l₂))
    (ha₁ ha₂)
    (hu : ∀ {M} (τ : M ⟶ CubeCat.prod J CubeCat.one) (hτ : (Face.subst (CubeCat.wk J) φ).holds τ),
      HEq (u₁.val τ hτ) (u₂.val τ hτ))
    (hb : HEq b₁ b₂) :
    HEq ((E.pull ρ).comp.comp l₁ φ u₁ b₁ ha₁) (E.comp.comp l₂ φ u₂ b₂ ha₂) := by
  subst hl
  dsimp only [FibFam.pull, CompStruct.pull]
  cases eq_of_heq hb
  have hu_eq : (⟨u₁.val, u₁.nat⟩ : Tube E.fam (l₁ ≫ ρ) φ) = u₂ :=
    PartialElem.ext fun τ hτ => eq_of_heq (hu τ hτ)
  have hcongr : ∀ (t₁ t₂ : Tube E.fam (l₁ ≫ ρ) φ), t₁ = t₂ → ∀ ha₁ ha₂,
      E.comp.comp (l₁ ≫ ρ) φ t₁ b₁ ha₁ = E.comp.comp (l₁ ≫ ρ) φ t₂ b₁ ha₂ := by
    rintro _ _ rfl _ _; rfl
  exact heq_of_eq (hcongr _ _ hu_eq _ _)

private theorem fill_pull_heq.{u} {I' I : CubeCat} (ρ : I' ⟶ I) (E : FibFam.{u} I)
    {J : CubeCat} (l₁ : CubeCat.prod J CubeCat.one ⟶ I') (l₂ : CubeCat.prod J CubeCat.one ⟶ I)
    (hl : l₁ ≫ ρ = l₂) (φ : Face J.dim)
    (u₁ : Tube (E.pull ρ).fam l₁ φ) (u₂ : Tube E.fam l₂ φ)
    (b₁ : (E.pull ρ).fam.fiber (CubeCat.face0 J ≫ l₁)) (b₂ : E.fam.fiber (CubeCat.face0 J ≫ l₂))
    (ha₁ ha₂)
    (hu : ∀ {M} (τ : M ⟶ CubeCat.prod J CubeCat.one) (hτ : (Face.subst (CubeCat.wk J) φ).holds τ),
      HEq (u₁.val τ hτ) (u₂.val τ hτ))
    (hb : HEq b₁ b₂) :
    HEq ((E.pull ρ).comp.fill l₁ φ u₁ b₁ ha₁) (E.comp.fill l₂ φ u₂ b₂ ha₂) := by
  subst hl
  dsimp only [CompStruct.fill]
  refine (cast_heq _ _).trans ((comp_pull_heq ρ E (CompStruct.connMeet J ≫ l₁) (CompStruct.connMeet J ≫ l₁ ≫ ρ)
    (Category.assoc _ l₁ ρ) _ _ _ _ _ _ _ ?_ ?_).trans (cast_heq _ _).symm)
  · intro M τ hτ
    dsimp only [PartialElem.union]
    split_ifs with hφ
    · exact hu _ _
    · dsimp only [CompStruct.fillTubeRight]
      have hcast : ∀ (z₁ z₂ : E.fam.fiber ((CubeCat.face0 J ≫ l₁) ≫ ρ)), HEq z₁ z₂ →
          HEq (E.fam.restr (τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J) _ z₁)
            (E.fam.restr (τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J) _ z₂) := by
        intro _ _ hz; cases eq_of_heq hz; rfl
      exact (cast_heq _ _).trans ((hcast _ _ hb).trans (cast_heq _ _).symm)
  · refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have hcast : ∀ (z₁ z₂ : E.fam.fiber ((CubeCat.face0 J ≫ l₁) ≫ ρ)), HEq z₁ z₂ →
        HEq (E.fam.restr (CubeCat.wk J) _ z₁) (E.fam.restr (CubeCat.wk J) _ z₂) := by
      intro _ _ hz; cases eq_of_heq hz; rfl
    exact hcast _ _ hb

private theorem coeFill_pull_heq.{u} {L K J : CubeCat} (τ : L ⟶ K)
    (E : FibFam.{u} (CubeCat.prod K CubeCat.one)) (g : J ⟶ L)
    (a₁ : (E.pull (cubeLift τ)).fam.fiber (g ≫ CubeCat.face0 L))
    (a₂ : E.fam.fiber ((g ≫ τ) ≫ CubeCat.face0 K)) (ha : HEq a₁ a₂) :
    HEq (coeFill (E.pull (cubeLift τ)) g a₁) (coeFill E (g ≫ τ) a₂) := by
  dsimp only [coeFill]
  exact fill_pull_heq (cubeLift τ) E (cubeLift g) (cubeLift (g ≫ τ)) (cubeLift_comp g τ).symm
    Face.bot _ _ _ _ _ _ (fun _ h => False.elim (by
      have hbot : Face.subst (CubeCat.wk J) Face.bot = Face.bot := by ext _; rfl
      rw [hbot] at h; exact Face.not_holds_bot h))
    ((cast_heq _ _).trans (ha.trans (cast_heq _ _).symm))

private theorem coeMap_pull_heq.{u} {L K J : CubeCat} (τ : L ⟶ K)
    (E : FibFam.{u} (CubeCat.prod K CubeCat.one)) (g : J ⟶ L)
    (a₁ : (E.pull (cubeLift τ)).fam.fiber (g ≫ CubeCat.face0 L))
    (a₂ : E.fam.fiber ((g ≫ τ) ≫ CubeCat.face0 K)) (ha : HEq a₁ a₂) :
    HEq ((coeMap (E.pull (cubeLift τ))).map g a₁) ((coeMap E).map (g ≫ τ) a₂) := by
  dsimp only [coeMap, CompStruct.coe]
  refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
  exact comp_pull_heq (cubeLift τ) E (cubeLift g) (cubeLift (g ≫ τ)) (cubeLift_comp g τ).symm
    Face.bot _ _ _ _ _ _ (fun _ h => False.elim (by
      have hbot : Face.subst (CubeCat.wk J) Face.bot = Face.bot := by ext _; rfl
      rw [hbot] at h; exact Face.not_holds_bot h))
    ((cast_heq _ _).trans (ha.trans (cast_heq _ _).symm))

private theorem step0Fill_pull_heq.{u} {L K M : CubeCat} (τ : L ⟶ K)
    (E : FibFam.{u} (CubeCat.prod K CubeCat.one)) (g : M ⟶ L)
    (b₁ : (E.pull (cubeLift τ)).fam.fiber (g ≫ CubeCat.face1 L))
    (b₂ : E.fam.fiber ((g ≫ τ) ≫ CubeCat.face1 K)) (_hb : HEq b₁ b₂)
    (x₁ : FiberElem ((E.pull (cubeLift τ)).pull (CubeCat.face0 L)).fam
      ((E.pull (cubeLift τ)).pull (CubeCat.face1 L)).fam (coeMap (E.pull (cubeLift τ))) g b₁)
    (x₂ : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) (g ≫ τ) b₂)
    (hv : HEq x₁.val x₂.val) (hp : HEq x₁.path x₂.path) :
    HEq (step0Fill (E.pull (cubeLift τ)) g b₁ x₁) (step0Fill E (g ≫ τ) b₂ x₂) := by
  dsimp only [step0Fill]
  refine fill_pull_heq (cubeLift τ) E _ _ (by rw [Category.assoc, ← cubeLift_comp]) _ _ _ _ _ _ _ ?_ ?_
  · intro N ρ hρ
    dsimp only [step0Tube]
    have hsubst_or : Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one))
          (Face.or (Face.eq0 (CubeCat.snd M CubeCat.one 0)) (Face.eq1 (CubeCat.snd M CubeCat.one 0))) =
        Face.or (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) (Face.eq0 (CubeCat.snd M CubeCat.one 0)))
          (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) (Face.eq1 (CubeCat.snd M CubeCat.one 0))) := by ext _; rfl
    have hpe_cast : ∀ {I' : CubeCat} {F : HSFam.{u} I'} {gF : CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one ⟶ I'}
        {φ₁ φ₂ : Face (CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one).dim} (hφ : φ₁ = φ₂)
        (v : PartialElem F gF φ₁) (h₁ : φ₁.holds ρ) (h₂ : φ₂.holds ρ),
        (cast (congrArg (PartialElem F gF) hφ) v).val ρ h₂ = v.val ρ h₁ := by rintro _ _ _ _ _ rfl _ _ _; rfl
    rcases (Face.holds_or_iff _ _ _).mp ((Face.holds_subst_iff _ _ ρ).mp hρ) with h0 | h1
    · have h0' : (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) (Face.eq0 (CubeCat.snd M CubeCat.one 0))).holds ρ :=
        (Face.holds_subst_iff _ _ ρ).mpr h0
      rw [hpe_cast hsubst_or.symm _ ((Face.holds_or_iff _ _ _).mpr (Or.inl h0')) hρ,
          hpe_cast hsubst_or.symm _ ((Face.holds_or_iff _ _ _).mpr (Or.inl h0')) hρ,
          PartialElem.union_left _ _ (fun σ h0 h1 => False.elim (not_eq0_and_eq1 σ h0 h1)) _ h0',
          PartialElem.union_left _ _ (fun σ h0 h1 => False.elim (not_eq0_and_eq1 σ h0 h1)) _ h0']
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have haux : ∀ (h₁ h₂ : M ⟶ CubeCat.prod K CubeCat.one) (hh : h₁ = h₂)
          (z₁ : E.fam.fiber h₁) (z₂ : E.fam.fiber h₂), HEq z₁ z₂ →
          HEq (E.fam.restr (ρ ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ CubeCat.wk M) h₁ z₁)
            (E.fam.restr (ρ ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ CubeCat.wk M) h₂ z₂) := by
        rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
      exact haux _ _ (by rw [Category.assoc, face0_cubeLift_eq, ← Category.assoc]) _ _ hv
    · have h1' : (Face.subst (CubeCat.wk (CubeCat.prod M CubeCat.one)) (Face.eq1 (CubeCat.snd M CubeCat.one 0))).holds ρ :=
        (Face.holds_subst_iff _ _ ρ).mpr h1
      rw [hpe_cast hsubst_or.symm _ ((Face.holds_or_iff _ _ _).mpr (Or.inr h1')) hρ,
          hpe_cast hsubst_or.symm _ ((Face.holds_or_iff _ _ _).mpr (Or.inr h1')) hρ,
          PartialElem.union_right _ _ (fun σ h0 h1 => False.elim (not_eq0_and_eq1 σ h0 h1)) _ h1',
          PartialElem.union_right _ _ (fun σ h0 h1 => False.elim (not_eq0_and_eq1 σ h0 h1)) _ h1']
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have haux : ∀ (h₁ h₂ : CubeCat.prod M CubeCat.one ⟶ CubeCat.prod K CubeCat.one) (hh : h₁ = h₂)
          (z₁ : E.fam.fiber h₁) (z₂ : E.fam.fiber h₂), HEq z₁ z₂ →
          HEq (E.fam.restr (CubeCat.pair (ρ ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ CubeCat.wk M)
            (ρ ≫ CubeCat.snd (CubeCat.prod M CubeCat.one) CubeCat.one)) h₁ z₁)
            (E.fam.restr (CubeCat.pair (ρ ≫ CubeCat.wk (CubeCat.prod M CubeCat.one) ≫ CubeCat.wk M)
            (ρ ≫ CubeCat.snd (CubeCat.prod M CubeCat.one) CubeCat.one)) h₂ z₂) := by
        rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
      exact haux _ _ (by simp only [Category.assoc, face1_cubeLift_eq]) _ _ hp
  · exact (cast_heq _ _).trans ((coeFill_pull_heq τ E g x₁.val x₂.val hv).trans (cast_heq _ _).symm)

private theorem step0Lid_pull_heq.{u} {L K M : CubeCat} (τ : L ⟶ K)
    (E : FibFam.{u} (CubeCat.prod K CubeCat.one)) (g : M ⟶ L)
    (b₁ : (E.pull (cubeLift τ)).fam.fiber (g ≫ CubeCat.face1 L))
    (b₂ : E.fam.fiber ((g ≫ τ) ≫ CubeCat.face1 K)) (hb : HEq b₁ b₂)
    (x₁ : FiberElem ((E.pull (cubeLift τ)).pull (CubeCat.face0 L)).fam
      ((E.pull (cubeLift τ)).pull (CubeCat.face1 L)).fam (coeMap (E.pull (cubeLift τ))) g b₁)
    (x₂ : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) (g ≫ τ) b₂)
    (hv : HEq x₁.val x₂.val) (hp : HEq x₁.path x₂.path) :
    HEq (step0Lid (E.pull (cubeLift τ)) g b₁ x₁) (step0Lid E (g ≫ τ) b₂ x₂) := by
  dsimp only [step0Lid]
  refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
  have haux : ∀ (l₁ l₂ : CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one ⟶ CubeCat.prod K CubeCat.one)
      (hl : l₁ = l₂) (z₁ : E.fam.fiber l₁) (z₂ : E.fam.fiber l₂), HEq z₁ z₂ →
      HEq (E.fam.restr (CubeCat.face1 (CubeCat.prod M CubeCat.one)) l₁ z₁)
        (E.fam.restr (CubeCat.face1 (CubeCat.prod M CubeCat.one)) l₂ z₂) := by
    rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
  exact haux _ _ (by rw [Category.assoc, ← cubeLift_comp]) _ _ (step0Fill_pull_heq τ E g b₁ b₂ hb x₁ x₂ hv hp)

private theorem step1Line_pull_heq.{u} {L K J : CubeCat} (τ : L ⟶ K)
    (E : FibFam.{u} (CubeCat.prod K CubeCat.one)) (g : J ⟶ L)
    (b₁ : (E.pull (cubeLift τ)).fam.fiber (g ≫ CubeCat.face1 L))
    (b₂ : E.fam.fiber ((g ≫ τ) ≫ CubeCat.face1 K)) (hb : HEq b₁ b₂) (ψ : Face J.dim)
    (u₁ : PartialFiber ((E.pull (cubeLift τ)).pull (CubeCat.face0 L)).fam
      ((E.pull (cubeLift τ)).pull (CubeCat.face1 L)).fam (coeMap (E.pull (cubeLift τ))) g b₁ ψ)
    (u₂ : PartialFiber (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) (g ≫ τ) b₂ ψ)
    (huv : ∀ {M} (σ : M ⟶ J) (hσ : ψ.holds σ), HEq (u₁.val σ hσ).val (u₂.val σ hσ).val)
    (hup : ∀ {M} (σ : M ⟶ J) (hσ : ψ.holds σ), HEq (u₁.val σ hσ).path (u₂.val σ hσ).path) :
    HEq (step1Line (E.pull (cubeLift τ)) g b₁ ψ u₁) (step1Line E (g ≫ τ) b₂ ψ u₂) := by
  dsimp only [step1Line]
  refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
  have haux : ∀ (l₁ l₂ : CubeCat.prod J CubeCat.one ⟶ CubeCat.prod K CubeCat.one) (hl : l₁ = l₂)
      (z₁ : E.fam.fiber l₁) (z₂ : E.fam.fiber l₂), HEq z₁ z₂ →
      HEq (E.fam.restr (cubeRev J) l₁ z₁) (E.fam.restr (cubeRev J) l₂ z₂) := by
    rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
  refine haux _ _ (by rw [Category.assoc, ← cubeLift_comp]) _ _ ?_
  refine fill_pull_heq (cubeLift τ) E _ _ (by rw [Category.assoc, ← cubeLift_comp]) ψ _ _ _ _ _ _ ?_ ?_
  · intro M ρ hρ
    dsimp only [step1Tube]
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    let σ := ρ ≫ CubeCat.wk J
    have hσ : ψ.holds σ := (Face.holds_subst_iff ψ (CubeCat.wk J) ρ).mp hρ
    have haux2 : ∀ (l₁ l₂ : CubeCat.prod M CubeCat.one ⟶ CubeCat.prod K CubeCat.one) (hl : l₁ = l₂)
        (z₁ : E.fam.fiber l₁) (z₂ : E.fam.fiber l₂), HEq z₁ z₂ →
        HEq (E.fam.restr (CubeCat.pair (𝟙 M) (ρ ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev)) l₁ z₁)
          (E.fam.restr (CubeCat.pair (𝟙 M) (ρ ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev)) l₂ z₂) := by
      rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
    have hb_r : HEq ((E.pull (cubeLift τ)).fam.restr σ (g ≫ CubeCat.face1 L) b₁)
        (E.fam.restr σ ((g ≫ τ) ≫ CubeCat.face1 K) b₂) := by
      have hr : ∀ (h₁ h₂ : J ⟶ CubeCat.prod K CubeCat.one) (hh : h₁ = h₂)
          (z₁ : E.fam.fiber h₁) (z₂ : E.fam.fiber h₂), HEq z₁ z₂ →
          HEq (E.fam.restr σ h₁ z₁) (E.fam.restr σ h₂ z₂) := by rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
      exact hr _ _ (by rw [Category.assoc, face1_cubeLift_eq, ← Category.assoc]) _ _ hb
    have hstep := step0Lid_pull_heq τ E (σ ≫ g) _ _ hb_r (u₁.val σ hσ)
      (by
        have hfe : ∀ (g₁ g₂ : M ⟶ K) (hg : g₁ = g₂) (b' : E.fam.fiber (g₁ ≫ CubeCat.face1 K)),
            FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g₁ b' →
            FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g₂
              (cast (congrArg (fun k => E.fam.fiber (k ≫ CubeCat.face1 K)) hg) b') := by
          rintro _ _ rfl _ x; exact x
        exact hfe (σ ≫ g ≫ τ) ((σ ≫ g) ≫ τ) (Category.assoc σ g τ).symm _ (u₂.val σ hσ))
      (by
        have h1 : ∀ (g₁ g₂ : M ⟶ K) (hg : g₁ = g₂) (b' : E.fam.fiber (g₁ ≫ CubeCat.face1 K))
            (x : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g₁ b'),
            HEq x.val (Eq.recOn (motive := fun g₂ hg => FiberElem _ _ _ g₂ (cast (congrArg (fun k => E.fam.fiber (k ≫ CubeCat.face1 K)) hg) b')) hg x).val := by
          rintro _ _ rfl _ _; rfl
        exact (huv σ hσ).trans (h1 _ _ (Category.assoc σ g τ).symm _ (u₂.val σ hσ)))
      (by
        exact (hup σ hσ).trans (by
          have h1 : ∀ (g₁ g₂ : M ⟶ K) (hg : g₁ = g₂) (b' : E.fam.fiber (g₁ ≫ CubeCat.face1 K))
              (x : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g₁ b'),
              HEq x.path (Eq.recOn (motive := fun g₂ hg => FiberElem _ _ _ g₂ (cast (congrArg (fun k => E.fam.fiber (k ≫ CubeCat.face1 K)) hg) b')) hg x).path := by
            rintro _ _ rfl _ _; rfl
          exact h1 _ _ (Category.assoc σ g τ).symm _ (u₂.val σ hσ)))
    have hstep2 : ∀ (g₁ g₂ : M ⟶ K) (hg : g₁ = g₂) (b' : E.fam.fiber (g₁ ≫ CubeCat.face1 K))
        (x : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g₁ b'),
        HEq (step0Lid E g₂ (cast (congrArg (fun k => E.fam.fiber (k ≫ CubeCat.face1 K)) hg) b')
          (Eq.recOn (motive := fun g₂ hg => FiberElem _ _ _ g₂ (cast (congrArg (fun k => E.fam.fiber (k ≫ CubeCat.face1 K)) hg) b')) hg x))
          (step0Lid E g₁ b' x) := by rintro _ _ rfl _ _; rfl
    exact haux2 _ _ (by rw [← cubeLift_comp, Category.assoc]) _ _
      (hstep.trans (hstep2 (σ ≫ g ≫ τ) ((σ ≫ g) ≫ τ) (Category.assoc σ g τ).symm _ (u₂.val σ hσ)))
  · exact (cast_heq _ _).trans (hb.trans (cast_heq _ _).symm)

private theorem step1Val_pull_heq.{u} {L K J : CubeCat} (τ : L ⟶ K)
    (E : FibFam.{u} (CubeCat.prod K CubeCat.one)) (g : J ⟶ L)
    (b₁ : (E.pull (cubeLift τ)).fam.fiber (g ≫ CubeCat.face1 L))
    (b₂ : E.fam.fiber ((g ≫ τ) ≫ CubeCat.face1 K)) (hb : HEq b₁ b₂) (ψ : Face J.dim)
    (u₁ : PartialFiber ((E.pull (cubeLift τ)).pull (CubeCat.face0 L)).fam
      ((E.pull (cubeLift τ)).pull (CubeCat.face1 L)).fam (coeMap (E.pull (cubeLift τ))) g b₁ ψ)
    (u₂ : PartialFiber (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) (g ≫ τ) b₂ ψ)
    (huv : ∀ {M} (σ : M ⟶ J) (hσ : ψ.holds σ), HEq (u₁.val σ hσ).val (u₂.val σ hσ).val)
    (hup : ∀ {M} (σ : M ⟶ J) (hσ : ψ.holds σ), HEq (u₁.val σ hσ).path (u₂.val σ hσ).path) :
    HEq (step1Val (E.pull (cubeLift τ)) g b₁ ψ u₁) (step1Val E (g ≫ τ) b₂ ψ u₂) := by
  dsimp only [step1Val]
  refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
  have haux : ∀ (l₁ l₂ : CubeCat.prod J CubeCat.one ⟶ CubeCat.prod K CubeCat.one) (hl : l₁ = l₂)
      (z₁ : E.fam.fiber l₁) (z₂ : E.fam.fiber l₂), HEq z₁ z₂ →
      HEq (E.fam.restr (CubeCat.face0 J) l₁ z₁) (E.fam.restr (CubeCat.face0 J) l₂ z₂) := by
    rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
  exact haux _ _ (cubeLift_comp g τ).symm _ _ (step1Line_pull_heq τ E g b₁ b₂ hb ψ u₁ u₂ huv hup)

private theorem step2Path_pull_heq.{u} {L K J : CubeCat} (τ : L ⟶ K)
    (E : FibFam.{u} (CubeCat.prod K CubeCat.one)) (g : J ⟶ L)
    (b₁ : (E.pull (cubeLift τ)).fam.fiber (g ≫ CubeCat.face1 L))
    (b₂ : E.fam.fiber ((g ≫ τ) ≫ CubeCat.face1 K)) (hb : HEq b₁ b₂) (ψ : Face J.dim)
    (u₁ : PartialFiber ((E.pull (cubeLift τ)).pull (CubeCat.face0 L)).fam
      ((E.pull (cubeLift τ)).pull (CubeCat.face1 L)).fam (coeMap (E.pull (cubeLift τ))) g b₁ ψ)
    (u₂ : PartialFiber (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) (g ≫ τ) b₂ ψ)
    (huv : ∀ {M} (σ : M ⟶ J) (hσ : ψ.holds σ), HEq (u₁.val σ hσ).val (u₂.val σ hσ).val)
    (hup : ∀ {M} (σ : M ⟶ J) (hσ : ψ.holds σ), HEq (u₁.val σ hσ).path (u₂.val σ hσ).path) :
    HEq (step2Path (E.pull (cubeLift τ)) g b₁ ψ u₁) (step2Path E (g ≫ τ) b₂ ψ u₂) := by
  dsimp only [step2Path]
  refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
  refine comp_pull_heq (cubeLift τ) E _ _ (by rw [Category.assoc, ← cubeLift_comp]) _ _ _ _ _ _ _ ?_ ?_
  · intro M ρ hρ
    dsimp only [step2Tube]
    have hsubst_or : Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one))
          (Face.or (Face.or (Face.eq0 (CubeCat.snd J CubeCat.one 0)) (Face.eq1 (CubeCat.snd J CubeCat.one 0)))
            (Face.subst (CubeCat.wk J) ψ)) =
        Face.or (Face.or (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq0 (CubeCat.snd J CubeCat.one 0)))
          (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq1 (CubeCat.snd J CubeCat.one 0))))
          (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.subst (CubeCat.wk J) ψ)) := by ext _; rfl
    have hpe_cast : ∀ {I' : CubeCat} {F : HSFam.{u} I'} {gF : CubeCat.prod (CubeCat.prod J CubeCat.one) CubeCat.one ⟶ I'}
        {φ₁ φ₂ : Face (CubeCat.prod (CubeCat.prod J CubeCat.one) CubeCat.one).dim} (hφ : φ₁ = φ₂)
        (v : PartialElem F gF φ₁) (h₁ : φ₁.holds ρ) (h₂ : φ₂.holds ρ),
        (cast (congrArg (PartialElem F gF) hφ) v).val ρ h₂ = v.val ρ h₁ := by rintro _ _ _ _ _ rfl _ _ _; rfl
    rcases (Face.holds_or_iff _ _ _).mp ((Face.holds_subst_iff _ _ ρ).mp hρ) with h01 | hψ
    · rcases (Face.holds_or_iff _ _ _).mp h01 with h0 | h1
      · have h0' : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq0 (CubeCat.snd J CubeCat.one 0))).holds ρ :=
          (Face.holds_subst_iff _ _ ρ).mpr h0
        rw [hpe_cast hsubst_or.symm _ ((Face.holds_or_iff _ _ _).mpr (Or.inl ((Face.holds_or_iff _ _ _).mpr (Or.inl h0')))) hρ,
            hpe_cast hsubst_or.symm _ ((Face.holds_or_iff _ _ _).mpr (Or.inl ((Face.holds_or_iff _ _ _).mpr (Or.inl h0')))) hρ,
            union_val_left _ _ _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inl h0')),
            union_val_left _ _ _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inl h0')),
            PartialElem.union_left _ _ (fun σ h0 h1 => False.elim (not_eq0_and_eq1 σ h0 h1)) _ h0',
            PartialElem.union_left _ _ (fun σ h0 h1 => False.elim (not_eq0_and_eq1 σ h0 h1)) _ h0']
        refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
        have haux : ∀ (l₁ l₂ : CubeCat.prod J CubeCat.one ⟶ CubeCat.prod K CubeCat.one) (hl : l₁ = l₂)
            (z₁ : E.fam.fiber l₁) (z₂ : E.fam.fiber l₂), HEq z₁ z₂ →
            HEq (E.fam.restr (CubeCat.pair (ρ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J)
              (ρ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one)) l₁ z₁)
              (E.fam.restr (CubeCat.pair (ρ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J)
              (ρ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one)) l₂ z₂) := by
          rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
        exact haux _ _ (cubeLift_comp g τ).symm _ _
          (coeFill_pull_heq τ E g _ _ (step1Val_pull_heq τ E g b₁ b₂ hb ψ u₁ u₂ huv hup))
      · have h1' : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq1 (CubeCat.snd J CubeCat.one 0))).holds ρ :=
          (Face.holds_subst_iff _ _ ρ).mpr h1
        rw [hpe_cast hsubst_or.symm _ ((Face.holds_or_iff _ _ _).mpr (Or.inl ((Face.holds_or_iff _ _ _).mpr (Or.inr h1')))) hρ,
            hpe_cast hsubst_or.symm _ ((Face.holds_or_iff _ _ _).mpr (Or.inl ((Face.holds_or_iff _ _ _).mpr (Or.inr h1')))) hρ,
            union_val_left _ _ _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inr h1')),
            union_val_left _ _ _ _ ((Face.holds_or_iff _ _ _).mpr (Or.inr h1')),
            PartialElem.union_right _ _ (fun σ h0 h1 => False.elim (not_eq0_and_eq1 σ h0 h1)) _ h1',
            PartialElem.union_right _ _ (fun σ h0 h1 => False.elim (not_eq0_and_eq1 σ h0 h1)) _ h1']
        refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
        have haux : ∀ (l₁ l₂ : CubeCat.prod J CubeCat.one ⟶ CubeCat.prod K CubeCat.one) (hl : l₁ = l₂)
            (z₁ : E.fam.fiber l₁) (z₂ : E.fam.fiber l₂), HEq z₁ z₂ →
            HEq (E.fam.restr (CubeCat.pair (ρ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J)
              (ρ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one)) l₁ z₁)
              (E.fam.restr (CubeCat.pair (ρ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J)
              (ρ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one)) l₂ z₂) := by
          rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
        exact haux _ _ (cubeLift_comp g τ).symm _ _ (step1Line_pull_heq τ E g b₁ b₂ hb ψ u₁ u₂ huv hup)
    · have hψ' : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.subst (CubeCat.wk J) ψ)).holds ρ :=
        (Face.holds_subst_iff _ _ ρ).mpr hψ
      rw [hpe_cast hsubst_or.symm _ ((Face.holds_or_iff _ _ _).mpr (Or.inr hψ')) hρ,
          hpe_cast hsubst_or.symm _ ((Face.holds_or_iff _ _ _).mpr (Or.inr hψ')) hρ,
          union_val_right _ _ _ _ hψ', union_val_right _ _ _ _ hψ']
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      let σ : M ⟶ J := ρ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J
      have hσ : ψ.holds σ := (Face.holds_subst_iff ψ (CubeCat.wk J) _).mp hψ
      have haux : ∀ (l₁ l₂ : CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one ⟶ CubeCat.prod K CubeCat.one)
          (hl : l₁ = l₂) (z₁ : E.fam.fiber l₁) (z₂ : E.fam.fiber l₂), HEq z₁ z₂ →
          HEq (E.fam.restr (CubeCat.pair (CubeCat.pair (𝟙 M) (ρ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
            (ρ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one)) l₁ z₁)
            (E.fam.restr (CubeCat.pair (CubeCat.pair (𝟙 M) (ρ ≫ CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one))
            (ρ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one)) l₂ z₂) := by
        rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
      have hb_r : HEq ((E.pull (cubeLift τ)).fam.restr σ (g ≫ CubeCat.face1 L) b₁)
          (E.fam.restr σ ((g ≫ τ) ≫ CubeCat.face1 K) b₂) := by
        have hr : ∀ (h₁ h₂ : J ⟶ CubeCat.prod K CubeCat.one) (hh : h₁ = h₂)
            (z₁ : E.fam.fiber h₁) (z₂ : E.fam.fiber h₂), HEq z₁ z₂ →
            HEq (E.fam.restr σ h₁ z₁) (E.fam.restr σ h₂ z₂) := by rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
        exact hr _ _ (by rw [Category.assoc, face1_cubeLift_eq, ← Category.assoc]) _ _ hb
      let b₂' : E.fam.fiber ((σ ≫ g ≫ τ) ≫ CubeCat.face1 K) := (E.pull (CubeCat.face1 K)).fam.restr σ (g ≫ τ) b₂
      have hstep := step0Fill_pull_heq τ E (σ ≫ g) _ _ hb_r (u₁.val σ hσ)
        (Eq.recOn (motive := fun g₂ hg => FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g₂
            (cast (congrArg (fun k => E.fam.fiber (k ≫ CubeCat.face1 K)) hg) b₂'))
          (Category.assoc σ g τ).symm (u₂.val σ hσ))
        ((huv σ hσ).trans (by
          have h1 : ∀ (g₁ g₂ : M ⟶ K) (hg : g₁ = g₂) (b' : E.fam.fiber (g₁ ≫ CubeCat.face1 K))
              (x : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g₁ b'),
              HEq x.val (Eq.recOn (motive := fun g₂ hg => FiberElem _ _ _ g₂ (cast (congrArg (fun k => E.fam.fiber (k ≫ CubeCat.face1 K)) hg) b')) hg x).val := by
            rintro _ _ rfl _ _; rfl
          exact h1 (σ ≫ g ≫ τ) ((σ ≫ g) ≫ τ) (Category.assoc σ g τ).symm b₂' (u₂.val σ hσ)))
        ((hup σ hσ).trans (by
          have h1 : ∀ (g₁ g₂ : M ⟶ K) (hg : g₁ = g₂) (b' : E.fam.fiber (g₁ ≫ CubeCat.face1 K))
              (x : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g₁ b'),
              HEq x.path (Eq.recOn (motive := fun g₂ hg => FiberElem _ _ _ g₂ (cast (congrArg (fun k => E.fam.fiber (k ≫ CubeCat.face1 K)) hg) b')) hg x).path := by
            rintro _ _ rfl _ _; rfl
          exact h1 (σ ≫ g ≫ τ) ((σ ≫ g) ≫ τ) (Category.assoc σ g τ).symm b₂' (u₂.val σ hσ)))
      have hstep2 : ∀ (g₁ g₂ : M ⟶ K) (hg : g₁ = g₂) (b' : E.fam.fiber (g₁ ≫ CubeCat.face1 K))
          (x : FiberElem (E.pull (CubeCat.face0 K)).fam (E.pull (CubeCat.face1 K)).fam (coeMap E) g₁ b'),
          HEq (step0Fill E g₂ (cast (congrArg (fun k => E.fam.fiber (k ≫ CubeCat.face1 K)) hg) b')
            (Eq.recOn (motive := fun g₂ hg => FiberElem _ _ _ g₂ (cast (congrArg (fun k => E.fam.fiber (k ≫ CubeCat.face1 K)) hg) b')) hg x))
            (step0Fill E g₁ b' x) := by rintro _ _ rfl _ _; rfl
      exact haux _ _ (by rw [Category.assoc, ← cubeLift_comp, Category.assoc σ g τ]) _ _
        (hstep.trans (hstep2 (σ ≫ g ≫ τ) ((σ ≫ g) ≫ τ) (Category.assoc σ g τ).symm b₂' (u₂.val σ hσ)))
  · refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have hr : ∀ (h₁ h₂ : J ⟶ CubeCat.prod K CubeCat.one) (hh : h₁ = h₂)
        (z₁ : E.fam.fiber h₁) (z₂ : E.fam.fiber h₂), HEq z₁ z₂ →
        HEq (E.fam.restr (CubeCat.wk J) h₁ z₁) (E.fam.restr (CubeCat.wk J) h₂ z₂) := by
      rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
    exact hr _ _ (by rw [Category.assoc, face0_cubeLift_eq, ← Category.assoc]) _ _
      (step1Val_pull_heq τ E g b₁ b₂ hb ψ u₁ u₂ huv hup)

private theorem cubicalEquiv_heq.{u} {I : CubeCat} {A₁ A₂ B₁ B₂ : FibFam.{u} I}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (e₁ : CubicalEquiv A₁ B₁) (e₂ : CubicalEquiv A₂ B₂)
    (hmap : ∀ {J} (g : J ⟶ I) (a₁ : A₁.fam.fiber g) (a₂ : A₂.fam.fiber g),
      HEq a₁ a₂ → HEq (e₁.toMap.map g a₁) (e₂.toMap.map g a₂))
    (hext : ∀ {J} (g : J ⟶ I) (b₁ : B₁.fam.fiber g) (b₂ : B₂.fam.fiber g), HEq b₁ b₂ →
      ∀ (ψ : Face J.dim)
        (u₁ : PartialFiber A₁.fam B₁.fam e₁.toMap g b₁ ψ)
        (u₂ : PartialFiber A₂.fam B₂.fam e₂.toMap g b₂ ψ),
      (∀ {M} (σ : M ⟶ J) (hσ : ψ.holds σ), HEq (u₁.val σ hσ).val (u₂.val σ hσ).val ∧
        HEq (u₁.val σ hσ).path (u₂.val σ hσ).path) →
      HEq (e₁.extend g b₁ ψ u₁).val (e₂.extend g b₂ ψ u₂).val ∧
      HEq (e₁.extend g b₁ ψ u₁).path (e₂.extend g b₂ ψ u₂).path) :
    HEq e₁ e₂ := by
  subst hA; subst hB
  have htm : e₁.toMap = e₂.toMap := by
    rcases e₁ with ⟨m₁, _, _, _⟩; rcases e₂ with ⟨m₂, _, _, _⟩
    dsimp only at hmap ⊢
    rcases m₁ with ⟨f₁, _⟩; rcases m₂ with ⟨f₂, _⟩
    congr; funext J g a; exact eq_of_heq (hmap g a a HEq.rfl)
  rcases e₁ with ⟨m₁, ext₁, _, _⟩; rcases e₂ with ⟨m₂, ext₂, _, _⟩
  dsimp only at htm hext; subst htm
  have hext_eq : @ext₁ = @ext₂ := by
    funext J g b ψ u
    obtain ⟨hv, hp⟩ := hext g b b HEq.rfl ψ u u (fun _ _ => ⟨HEq.rfl, HEq.rfl⟩)
    exact FiberElem.ext (eq_of_heq hv) (eq_of_heq hp)
  subst hext_eq; rfl

/-- Base-change naturality of `coeEquiv`: pulling back `coeEquiv E` along `τ : L ⟶ K`
    equals `coeEquiv (E.pull (cubeLift τ))`! -/
public theorem coeEquiv_pull.{u} {L K : CubeCat} (τ : L ⟶ K)
    (E : FibFam.{u} (CubeCat.prod K CubeCat.one)) :
    HEq (coeEquiv (E.pull (cubeLift τ))) ((coeEquiv E).pull τ) := by
  have hA : (E.pull (cubeLift τ)).pull (CubeCat.face0 L) = (E.pull (CubeCat.face0 K)).pull τ := by
    rw [← FibFam.pull_comp, ← FibFam.pull_comp, face0_cubeLift_eq]
  have hB : (E.pull (cubeLift τ)).pull (CubeCat.face1 L) = (E.pull (CubeCat.face1 K)).pull τ := by
    rw [← FibFam.pull_comp, ← FibFam.pull_comp, face1_cubeLift_eq]
  refine cubicalEquiv_heq hA hB _ _ (fun g a₁ a₂ ha => coeMap_pull_heq τ E g a₁ a₂ ha) ?_
  intro J g b₁ b₂ hb ψ u₁ u₂ hu
  dsimp only [coeEquiv, CubicalEquiv.pull, CubicalEquiv.FiberElem.repull, CubicalEquiv.PartialFiber.unpull]
  exact ⟨step1Val_pull_heq τ E g b₁ b₂ hb ψ u₁ _ (fun σ hσ => (hu σ hσ).1) (fun σ hσ => (hu σ hσ).2),
    step2Path_pull_heq τ E g b₁ b₂ hb ψ u₁ _ (fun σ hσ => (hu σ hσ).1) (fun σ hσ => (hu σ hσ).2)⟩

/-- Base-change naturality of `coeBackEquiv`: pulling back `coeBackEquiv E` along `τ : L ⟶ K`
    equals `coeBackEquiv (E.pull (cubeLift τ))`! -/
public theorem coeBackEquiv_pull.{u} {L K : CubeCat} (τ : L ⟶ K)
    (E : FibFam.{u} (CubeCat.prod K CubeCat.one)) :
    HEq (coeBackEquiv (E.pull (cubeLift τ))) ((coeBackEquiv E).pull τ) := by
  dsimp only [coeBackEquiv]
  have hcast : ∀ {I : CubeCat} {A₁ A₂ B₁ B₂ : FibFam.{u} I} (hA : A₁ = A₂) (hB : B₁ = B₂)
      (e : CubicalEquiv A₁ B₁), HEq (hA ▸ hB ▸ e : CubicalEquiv A₂ B₂) e := by
    rintro _ _ _ _ _ rfl rfl _; rfl
  have hcast_pull : ∀ {A₁ A₂ B₁ B₂ : FibFam.{u} K} (hA : A₁ = A₂) (hB : B₁ = B₂)
      (e : CubicalEquiv A₁ B₁), HEq ((hA ▸ hB ▸ e : CubicalEquiv A₂ B₂).pull τ) (e.pull τ) := by
    rintro _ _ _ _ rfl rfl _; rfl
  refine (hcast _ _ _).trans ((?_ : HEq _ _).trans (hcast_pull _ _ _).symm)
  have hrev : (E.pull (cubeLift τ)).pull (cubeRev L) = (E.pull (cubeRev K)).pull (cubeLift τ) := by
    rw [← FibFam.pull_comp, ← FibFam.pull_comp, cubeRev_natural]
  have hcong : ∀ (E₁ E₂ : FibFam.{u} (CubeCat.prod L CubeCat.one)), E₁ = E₂ →
      HEq (coeEquiv E₁) (coeEquiv E₂) := by rintro _ _ rfl; rfl
  exact (hcong _ _ hrev).trans (coeEquiv_pull τ (E.pull (cubeRev K)))

end CoePull

end Cubical
