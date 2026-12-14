module

public import HoTTLean.Cubical.PresheafModel

/-!
# CCHM Kan Composition (`CompStruct`), Partial Elements, and Kan Filling

Implements the core CCHM Kan fibration infrastructure over `HSFam`:
- **Exact face-satisfaction (`Face.holds`)** with complete iff characterizations:
  `holds_bot`, `holds_top`, `holds_and_iff`, `holds_or_iff` (primality via `K3.mid`),
  `holds_eq0_iff`, and `holds_eq1_iff`.
- **Partial elements (`PartialElem`)** and **tubes (`Tube`)**, including empty partial
  elements (`bot`), restriction/pullback, and binary gluing (`union`) of compatible
  partial elements on `φ ∨ ψ`.
- **CCHM Kan composition (`CompStruct A`)** on `A : HSFam.{u} I` with face agreement
  (`comp_face`) and uniformity/naturality (`comp_natural`), plus strict `rfl`-functorial
  pullback `CompStruct.pull`.
- **Derived operations:**
  - `CompStruct.coe` (transport along a line `g : J × 1 ⟶ I`),
  - `CompStruct.hcomp` (homogeneous composition in a constant fiber),
  - `CompStruct.fill` (Kan filling via the De Morgan meet connection `⊓`, with exact
    `0`-face, `1`-face, and `φ`-face equations),
  - `CompStruct.ofDiscrete` (all constant discrete families — e.g. `Empty`, `Unit`,
    `Bool`, `Nat` — are canonically fibrant).
-/

noncomputable section

open CategoryTheory Opposite

namespace Cubical

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe u

/-! ## 1. Specialization Order on `K3` & Exact `Face.holds` Characterizations -/

namespace K3

/-- Specialization preorder on `K3`: `mid ≤ bot`, `mid ≤ mid`, `mid ≤ top`, `bot ≤ bot`, `top ≤ top`. -/
def le : K3 → K3 → Prop
  | .mid, _ => True
  | .bot, .bot => True
  | .top, .top => True
  | _, _ => False

theorem le_refl (x : K3) : le x x := by cases x <;> trivial

theorem mid_le (x : K3) : le .mid x := trivial

theorem inf_mono {x₁ x₂ y₁ y₂ : K3} (hx : le x₁ x₂) (hy : le y₁ y₂) :
    le (inf x₁ y₁) (inf x₂ y₂) := by
  cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> simp [le, inf] at hx hy ⊢

theorem sup_mono {x₁ x₂ y₁ y₂ : K3} (hx : le x₁ x₂) (hy : le y₁ y₂) :
    le (sup x₁ y₁) (sup x₂ y₂) := by
  cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> simp [le, sup] at hx hy ⊢

theorem inv_mono {x₁ x₂ : K3} (hx : le x₁ x₂) : le (inv x₁) (inv x₂) := by
  cases x₁ <;> cases x₂ <;> simp [le, inv] at hx ⊢

theorem eval_mono {n : Nat} (r : FreeDM n) {ρ₁ ρ₂ : Fin n → K3} (hρ : ∀ i, le (ρ₁ i) (ρ₂ i)) :
    le (eval r ρ₁) (eval r ρ₂) := by
  rcases r with ⟨f, hf⟩
  induction hf with
  | bot => exact le_refl .bot
  | top => exact le_refl .top
  | var i =>
    change le (eval (FreeDM.var i) ρ₁) (eval (FreeDM.var i) ρ₂)
    rw [eval_var, eval_var]; exact hρ i
  | inf hf₁ hf₂ ih₁ ih₂ =>
    change le (eval (FreeDM.inf ⟨_, hf₁⟩ ⟨_, hf₂⟩) ρ₁) (eval (FreeDM.inf ⟨_, hf₁⟩ ⟨_, hf₂⟩) ρ₂)
    rw [eval_inf, eval_inf]; exact inf_mono ih₁ ih₂
  | sup hf₁ hf₂ ih₁ ih₂ =>
    change le (eval (FreeDM.sup ⟨_, hf₁⟩ ⟨_, hf₂⟩) ρ₁) (eval (FreeDM.sup ⟨_, hf₁⟩ ⟨_, hf₂⟩) ρ₂)
    rw [eval_sup, eval_sup]; exact sup_mono ih₁ ih₂
  | inv hf₁ ih =>
    change le (eval (FreeDM.inv ⟨_, hf₁⟩) ρ₁) (eval (FreeDM.inv ⟨_, hf₁⟩) ρ₂)
    rw [eval_inv, eval_inv]; exact inv_mono ih

/-- A De Morgan term evaluating to `bot` at the generic interior point `fun _ => mid` is identically `bot`. -/
theorem eq_bot_and_top_of_eval_mid {n : Nat} (r : FreeDM n) :
    (eval r (fun _ => .mid) = .bot → r = FreeDM.bot) ∧
    (eval r (fun _ => .mid) = .top → r = FreeDM.top) := by
  rcases r with ⟨f, hf⟩
  induction hf with
  | bot => exact ⟨fun _ => rfl, fun h => by simp [eval, DM4.bot] at h⟩
  | top => exact ⟨fun h => by simp [eval, DM4.top] at h, fun _ => rfl⟩
  | var i =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · change eval (FreeDM.var i) (fun _ => .mid) = .bot at h; rw [eval_var] at h; cases h
    · change eval (FreeDM.var i) (fun _ => .mid) = .top at h; rw [eval_var] at h; cases h
  | inf hf₁ hf₂ ih₁ ih₂ =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · change eval (FreeDM.inf ⟨_, hf₁⟩ ⟨_, hf₂⟩) (fun _ => .mid) = .bot at h
      rw [eval_inf] at h
      change FreeDM.inf ⟨_, hf₁⟩ ⟨_, hf₂⟩ = FreeDM.bot
      cases h₁ : eval ⟨_, hf₁⟩ (fun _ => .mid) <;> cases h₂ : eval ⟨_, hf₂⟩ (fun _ => .mid) <;>
        simp [h₁, h₂, inf] at h
      · rw [ih₁.1 h₁]; exact FreeDM.bot_inf _
      · rw [ih₁.1 h₁]; exact FreeDM.bot_inf _
      · rw [ih₁.1 h₁]; exact FreeDM.bot_inf _
      · rw [ih₂.1 h₂]; exact FreeDM.inf_bot _
      · rw [ih₂.1 h₂]; exact FreeDM.inf_bot _
    · change eval (FreeDM.inf ⟨_, hf₁⟩ ⟨_, hf₂⟩) (fun _ => .mid) = .top at h
      rw [eval_inf] at h
      change FreeDM.inf ⟨_, hf₁⟩ ⟨_, hf₂⟩ = FreeDM.top
      cases h₁ : eval ⟨_, hf₁⟩ (fun _ => .mid) <;> cases h₂ : eval ⟨_, hf₂⟩ (fun _ => .mid) <;>
        simp [h₁, h₂, inf] at h
      rw [ih₁.2 h₁, ih₂.2 h₂]; exact FreeDM.inf_top _
  | sup hf₁ hf₂ ih₁ ih₂ =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · change eval (FreeDM.sup ⟨_, hf₁⟩ ⟨_, hf₂⟩) (fun _ => .mid) = .bot at h
      rw [eval_sup] at h
      change FreeDM.sup ⟨_, hf₁⟩ ⟨_, hf₂⟩ = FreeDM.bot
      cases h₁ : eval ⟨_, hf₁⟩ (fun _ => .mid) <;> cases h₂ : eval ⟨_, hf₂⟩ (fun _ => .mid) <;>
        simp [h₁, h₂, sup] at h
      rw [ih₁.1 h₁, ih₂.1 h₂]; exact FreeDM.sup_bot _
    · change eval (FreeDM.sup ⟨_, hf₁⟩ ⟨_, hf₂⟩) (fun _ => .mid) = .top at h
      rw [eval_sup] at h
      change FreeDM.sup ⟨_, hf₁⟩ ⟨_, hf₂⟩ = FreeDM.top
      cases h₁ : eval ⟨_, hf₁⟩ (fun _ => .mid) <;> cases h₂ : eval ⟨_, hf₂⟩ (fun _ => .mid) <;>
        simp [h₁, h₂, sup] at h
      · rw [ih₂.2 h₂]; exact FreeDM.sup_top _
      · rw [ih₂.2 h₂]; exact FreeDM.sup_top _
      · rw [ih₁.2 h₁]; exact FreeDM.top_sup _
      · rw [ih₁.2 h₁]; exact FreeDM.top_sup _
      · rw [ih₁.2 h₁]; exact FreeDM.top_sup _
  | inv hf₁ ih =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · change eval (FreeDM.inv ⟨_, hf₁⟩) (fun _ => .mid) = .bot at h
      rw [eval_inv] at h
      change FreeDM.inv ⟨_, hf₁⟩ = FreeDM.bot
      cases h₁ : eval ⟨_, hf₁⟩ (fun _ => .mid) <;> simp [h₁, inv] at h
      rw [ih.2 h₁]; exact FreeDM.inv_top
    · change eval (FreeDM.inv ⟨_, hf₁⟩) (fun _ => .mid) = .top at h
      rw [eval_inv] at h
      change FreeDM.inv ⟨_, hf₁⟩ = FreeDM.top
      cases h₁ : eval ⟨_, hf₁⟩ (fun _ => .mid) <;> simp [h₁, inv] at h
      rw [ih.1 h₁]; exact FreeDM.inv_bot

end K3

namespace Face

/-- Every face formula is monotone under the `K3` specialization order. -/
theorem mono {n : Nat} (φ : Face n) {ρ₁ ρ₂ : Fin n → K3} (hρ : ∀ i, K3.le (ρ₁ i) (ρ₂ i))
    (h : φ.1 ρ₁ = true) : φ.1 ρ₂ = true := by
  rcases φ with ⟨f, hf⟩
  induction hf with
  | bot => cases h
  | top => rfl
  | eq0 r =>
    simp only [decide_eq_true_eq] at h ⊢
    have hm := K3.eval_mono r hρ
    rw [h] at hm
    cases hk : K3.eval r ρ₂ <;> simp [hk, K3.le] at hm ⊢
  | eq1 r =>
    simp only [decide_eq_true_eq] at h ⊢
    have hm := K3.eval_mono r hρ
    rw [h] at hm
    cases hk : K3.eval r ρ₂ <;> simp [hk, K3.le] at hm ⊢
  | and _ _ ih₁ ih₂ =>
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ ih₁ ih₂ =>
    simp only [Bool.or_eq_true] at h ⊢
    exact h.imp ih₁ ih₂

/-- A face formula equals `top` iff it holds at the generic interior point `fun _ => K3.mid`. -/
theorem eq_top_iff_mid {n : Nat} (φ : Face n) : φ = top ↔ φ.1 (fun _ => .mid) = true := by
  constructor
  · intro h; rw [h]; rfl
  · intro h; ext ρ; exact mono φ (fun _ => K3.mid_le _) h

/-- Predicate that cube morphism `σ : K ⟶ J` lies in the face `φ : Face J.dim`. -/
def holds {K J : CubeCat} (φ : Face J.dim) (σ : K ⟶ J) : Prop :=
  Face.subst σ φ = Face.top

theorem holds_comp {L K J : CubeCat} {φ : Face J.dim} {σ : K ⟶ J}
    (h : L ⟶ K) (hσ : φ.holds σ) : φ.holds (h ≫ σ) :=
  (Face.subst_comp h σ φ).symm.trans (by rw [hσ]; rfl)

theorem holds_subst_iff {L K J : CubeCat} (φ : Face J.dim) (f : K ⟶ J) (σ : L ⟶ K) :
    (Face.subst f φ).holds σ ↔ φ.holds (σ ≫ f) := by
  dsimp only [holds]
  rw [Face.subst_comp σ f φ]; rfl

theorem holds_top {K J : CubeCat} (σ : K ⟶ J) : Face.top.holds σ := rfl

theorem not_holds_bot {K J : CubeCat} {σ : K ⟶ J} : ¬ Face.bot.holds σ := by
  intro h
  have := congrFun (congrArg Subtype.val h) (fun _ => .mid)
  cases this

theorem holds_and_iff {K J : CubeCat} (φ ψ : Face J.dim) (σ : K ⟶ J) :
    (Face.and φ ψ).holds σ ↔ φ.holds σ ∧ ψ.holds σ := by
  simp only [holds, eq_top_iff_mid]
  change ((Face.subst σ φ).1 (fun _ => .mid) && (Face.subst σ ψ).1 (fun _ => .mid)) = true ↔ _
  exact (Bool.and_eq_true ..).to_iff

/-- Primality / disjunction property of CCHM face formulas! -/
theorem holds_or_iff {K J : CubeCat} (φ ψ : Face J.dim) (σ : K ⟶ J) :
    (Face.or φ ψ).holds σ ↔ φ.holds σ ∨ ψ.holds σ := by
  simp only [holds, eq_top_iff_mid]
  change ((Face.subst σ φ).1 (fun _ => .mid) || (Face.subst σ ψ).1 (fun _ => .mid)) = true ↔ _
  exact (Bool.or_eq_true ..).to_iff

theorem holds_eq0_iff {K J : CubeCat} (r : FreeDM J.dim) (σ : K ⟶ J) :
    (Face.eq0 r).holds σ ↔ FreeDM.subst σ r = FreeDM.bot := by
  rw [holds, eq_top_iff_mid]
  change decide (K3.eval r (fun i => K3.eval (σ i) (fun _ => .mid)) = .bot) = true ↔ _
  rw [← K3.eval_subst, decide_eq_true_eq]
  exact ⟨(K3.eq_bot_and_top_of_eval_mid _).1, fun h => by rw [h]; rfl⟩

theorem holds_eq1_iff {K J : CubeCat} (r : FreeDM J.dim) (σ : K ⟶ J) :
    (Face.eq1 r).holds σ ↔ FreeDM.subst σ r = FreeDM.top := by
  rw [holds, eq_top_iff_mid]
  change decide (K3.eval r (fun i => K3.eval (σ i) (fun _ => .mid)) = .top) = true ↔ _
  rw [← K3.eval_subst, decide_eq_true_eq]
  exact ⟨(K3.eq_bot_and_top_of_eval_mid _).2, fun h => by rw [h]; rfl⟩

end Face

/-! ## 2. Partial Elements `PartialElem` & Tubes `Tube` -/

/-- A partial element of `A : HSFam I` at `g : J ⟶ I` defined on face `φ : Face J.dim`. -/
structure PartialElem {I J : CubeCat} (A : HSFam.{u} I) (g : J ⟶ I) (φ : Face J.dim) : Type u where
  val : ∀ {K : CubeCat} (σ : K ⟶ J), φ.holds σ → A.fiber (σ ≫ g)
  nat : ∀ {L K : CubeCat} (h : L ⟶ K) (σ : K ⟶ J) (hσ : φ.holds σ),
    A.restr h (σ ≫ g) (val σ hσ) = val (h ≫ σ) (Face.holds_comp h hσ)

namespace PartialElem

@[ext]
theorem ext {I J : CubeCat} {A : HSFam.{u} I} {g : J ⟶ I} {φ : Face J.dim}
    {u v : PartialElem A g φ} (h : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ), u.val σ hσ = v.val σ hσ) :
    u = v := by
  cases u; cases v; congr
  funext K σ hσ; exact h σ hσ

/-- The unique empty partial element on `Face.bot`. -/
def bot {I J : CubeCat} (A : HSFam.{u} I) (g : J ⟶ I) : PartialElem A g Face.bot where
  val _ h := False.elim (Face.not_holds_bot h)
  nat _ _ h := False.elim (Face.not_holds_bot h)

/-- Restrict a total element `a : A.fiber g` to a partial element on any face `φ`. -/
def ofTotal {I J : CubeCat} (A : HSFam.{u} I) (g : J ⟶ I) (φ : Face J.dim) (a : A.fiber g) :
    PartialElem A g φ where
  val σ _ := A.restr σ g a
  nat h σ _ := (A.restr_comp h σ g a).symm

/-- Pull back a partial element along `f : K ⟶ J`. -/
def pull {I K J : CubeCat} {A : HSFam.{u} I} {g : J ⟶ I} {φ : Face J.dim}
    (f : K ⟶ J) (u : PartialElem A g φ) : PartialElem A (f ≫ g) (Face.subst f φ) where
  val σ hσ := u.val (σ ≫ f) ((Face.holds_subst_iff φ f σ).mp hσ)
  nat h σ hσ := u.nat h (σ ≫ f) ((Face.holds_subst_iff φ f σ).mp hσ)

/-- Glue two compatible partial elements on `φ` and `ψ` into one on `φ ∨ ψ`
    (using `Face.holds_or_iff` primality!). -/
def union {I J : CubeCat} {A : HSFam.{u} I} {g : J ⟶ I} {φ ψ : Face J.dim}
    (u : PartialElem A g φ) (v : PartialElem A g ψ)
    (hcompat : ∀ {K : CubeCat} (σ : K ⟶ J) (hφ : φ.holds σ) (hψ : ψ.holds σ), u.val σ hφ = v.val σ hψ) :
    PartialElem A g (Face.or φ ψ) where
  val {K} σ hσ :=
    if hφ : (Face.subst σ φ).1 (fun _ => .mid) = true then
      u.val σ ((Face.eq_top_iff_mid _).mpr hφ)
    else
      v.val σ (by
        rcases (Face.holds_or_iff φ ψ σ).mp hσ with h1 | h2
        · exact False.elim (hφ ((Face.eq_top_iff_mid _).mp h1))
        · exact h2)
  nat {L K} h σ hσ := by
    by_cases hφ : (Face.subst σ φ).1 (fun _ => .mid) = true
    · have hφ' : φ.holds σ := (Face.eq_top_iff_mid _).mpr hφ
      have hφh : (Face.subst (h ≫ σ) φ).1 (fun _ => .mid) = true :=
        (Face.eq_top_iff_mid _).mp (Face.holds_comp h hφ')
      simp only [hφ, hφh, ↓reduceDIte]
      exact u.nat h σ hφ'
    · have hψ' : ψ.holds σ := by
        rcases (Face.holds_or_iff φ ψ σ).mp hσ with h1 | h2
        · exact False.elim (hφ ((Face.eq_top_iff_mid _).mp h1))
        · exact h2
      by_cases hφh : (Face.subst (h ≫ σ) φ).1 (fun _ => .mid) = true
      · simp [hφ, hφh]
        exact (v.nat h σ hψ').trans (hcompat (h ≫ σ) ((Face.eq_top_iff_mid _).mpr hφh) (Face.holds_comp h hψ')).symm
      · simp [hφ, hφh]
        exact v.nat h σ hψ'

theorem union_left {I J : CubeCat} {A : HSFam.{u} I} {g : J ⟶ I} {φ ψ : Face J.dim}
    (u : PartialElem A g φ) (v : PartialElem A g ψ)
    (hcompat : ∀ {K : CubeCat} (σ : K ⟶ J) (hφ : φ.holds σ) (hψ : ψ.holds σ), u.val σ hφ = v.val σ hψ)
    {K : CubeCat} (σ : K ⟶ J) (hφ : φ.holds σ) :
    (union u v hcompat).val σ ((Face.holds_or_iff φ ψ σ).mpr (Or.inl hφ)) = u.val σ hφ := by
  dsimp only [union]
  simp [(Face.eq_top_iff_mid _).mp hφ]

theorem union_right {I J : CubeCat} {A : HSFam.{u} I} {g : J ⟶ I} {φ ψ : Face J.dim}
    (u : PartialElem A g φ) (v : PartialElem A g ψ)
    (hcompat : ∀ {K : CubeCat} (σ : K ⟶ J) (hφ : φ.holds σ) (hψ : ψ.holds σ), u.val σ hφ = v.val σ hψ)
    {K : CubeCat} (σ : K ⟶ J) (hψ : ψ.holds σ) :
    (union u v hcompat).val σ ((Face.holds_or_iff φ ψ σ).mpr (Or.inr hψ)) = v.val σ hψ := by
  dsimp only [union]
  by_cases hφ : (Face.subst σ φ).1 (fun _ => .mid) = true
  · simp [hφ]; exact hcompat σ ((Face.eq_top_iff_mid _).mpr hφ) hψ
  · simp [hφ]

end PartialElem

/-- A Kan tube in `A : HSFam I` over a line `g : J × 1 ⟶ I` with face `φ : Face J.dim`:
    a partial element of `A` at `g` defined on `wk* φ`. -/
abbrev Tube {I J : CubeCat} (A : HSFam.{u} I) (g : CubeCat.prod J CubeCat.one ⟶ I) (φ : Face J.dim) : Type u :=
  PartialElem A g (Face.subst (CubeCat.wk J) φ)

namespace Tube

/-- Restrict a tube `u : Tube A g φ` to its `0`-face `PartialElem A (face0 J ≫ g) φ`. -/
def at0 {I J : CubeCat} {A : HSFam.{u} I} {g : CubeCat.prod J CubeCat.one ⟶ I} {φ : Face J.dim}
    (u : Tube A g φ) : PartialElem A (CubeCat.face0 J ≫ g) φ where
  val σ hσ := u.val (σ ≫ CubeCat.face0 J) (by
    rw [Face.holds_subst_iff, Category.assoc, CubeCat.face0_wk, Category.comp_id]; exact hσ)
  nat h σ hσ := u.nat h (σ ≫ CubeCat.face0 J) _

/-- Restrict a tube `u : Tube A g φ` to its `1`-face `PartialElem A (face1 J ≫ g) φ`. -/
def at1 {I J : CubeCat} {A : HSFam.{u} I} {g : CubeCat.prod J CubeCat.one ⟶ I} {φ : Face J.dim}
    (u : Tube A g φ) : PartialElem A (CubeCat.face1 J ≫ g) φ where
  val σ hσ := u.val (σ ≫ CubeCat.face1 J) (by
    rw [Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id]; exact hσ)
  nat h σ hσ := u.nat h (σ ≫ CubeCat.face1 J) _

/-- Pull a tube back along a cube morphism `f : K ⟶ J`. -/
def pull {I K J : CubeCat} {A : HSFam.{u} I} {g : CubeCat.prod J CubeCat.one ⟶ I} {φ : Face J.dim}
    (f : K ⟶ J) (u : Tube A g φ) : Tube A (cubeLift f ≫ g) (Face.subst f φ) where
  val σ hσ := u.val (σ ≫ cubeLift f) (by
    rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk, ← Category.assoc]
    rw [Face.holds_subst_iff, Face.holds_subst_iff] at hσ
    exact hσ)
  nat h σ hσ := u.nat h (σ ≫ cubeLift f) _

end Tube

/-! ## 3. CCHM Kan Composition Structure `CompStruct` -/

/-- A CCHM uniform Kan composition structure on a cubical family `A : HSFam.{u} I`.
    Every open box `(g : J × 1 ⟶ I, φ : Face J, u : Tube A g φ, a₀ : A(g ∘ face0))`
    has a lid `comp g φ u a₀ hagree : A(g ∘ face1)` agreeing with `u` on `φ` and
    natural (uniform) under all cube morphisms `f : K ⟶ J`. -/
structure CompStruct {I : CubeCat} (A : HSFam.{u} I) : Type (u + 1) where
  comp : ∀ {J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (φ : Face J.dim)
    (u : Tube A g φ) (a₀ : A.fiber (CubeCat.face0 J ≫ g)),
    (∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ), A.restr σ (CubeCat.face0 J ≫ g) a₀ = u.at0.val σ hσ) →
    A.fiber (CubeCat.face1 J ≫ g)
  comp_face : ∀ {J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (φ : Face J.dim)
    (u : Tube A g φ) (a₀ : A.fiber (CubeCat.face0 J ≫ g))
    (hagree : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ), A.restr σ (CubeCat.face0 J ≫ g) a₀ = u.at0.val σ hσ)
    {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
    A.restr σ (CubeCat.face1 J ≫ g) (comp g φ u a₀ hagree) = u.at1.val σ hσ
  comp_natural : ∀ {K J : CubeCat} (f : K ⟶ J) (g : CubeCat.prod J CubeCat.one ⟶ I) (φ : Face J.dim)
    (u : Tube A g φ) (a₀ : A.fiber (CubeCat.face0 J ≫ g))
    (hagree : ∀ {L : CubeCat} (σ : L ⟶ J) (hσ : φ.holds σ), A.restr σ (CubeCat.face0 J ≫ g) a₀ = u.at0.val σ hσ),
    HEq (A.restr f (CubeCat.face1 J ≫ g) (comp g φ u a₀ hagree))
      (comp (cubeLift f ≫ g) (Face.subst f φ) (u.pull f)
        (cast (congrArg A.fiber (by rw [← Category.assoc, ← face0_cubeLift, Category.assoc]))
          (A.restr f (CubeCat.face0 J ≫ g) a₀))
        (fun {L} σ hσ => by
          have h0 : Face.holds φ (σ ≫ f) := (Face.holds_subst_iff φ f σ).mp hσ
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
            (by rw [Category.assoc, ← face0_cubeLift, ← Category.assoc]) _ _))

namespace CompStruct

/-- Pullback of a Kan composition structure along `σ : K ⟶ I` (strictly functorial by `rfl`!). -/
def pull {K I : CubeCat} (σ : K ⟶ I) {A : HSFam.{u} I} (c : CompStruct A) :
    CompStruct (A.pull σ) where
  comp g φ u a₀ hagree := c.comp (g ≫ σ) φ ⟨u.val, u.nat⟩ a₀ hagree
  comp_face {_} g φ u a₀ hagree {_} τ hτ := c.comp_face (g ≫ σ) φ ⟨u.val, u.nat⟩ a₀ hagree τ hτ
  comp_natural f g φ u a₀ hagree := c.comp_natural f (g ≫ σ) φ ⟨u.val, u.nat⟩ a₀ hagree

theorem pull_id {I : CubeCat} {A : HSFam.{u} I} (c : CompStruct A) :
    pull (𝟙 I) c = c := rfl

theorem pull_comp {L K I : CubeCat} (τ : L ⟶ K) (σ : K ⟶ I) {A : HSFam.{u} I} (c : CompStruct A) :
    pull (τ ≫ σ) c = pull τ (pull σ c) := rfl

/-- Coercion / transport (`coe`) along a line `g : J × 1 ⟶ I` from `i = 0` to `i = 1`. -/
def coe {I J : CubeCat} {A : HSFam.{u} I} (c : CompStruct A)
    (g : CubeCat.prod J CubeCat.one ⟶ I) (a₀ : A.fiber (CubeCat.face0 J ≫ g)) :
    A.fiber (CubeCat.face1 J ≫ g) :=
  c.comp g Face.bot (PartialElem.bot A g) a₀ (fun _ h => False.elim (Face.not_holds_bot h))

/-- Homogeneous Kan composition (`hcomp`) in a constant fiber `wk J ≫ g`. -/
def hcomp {I J : CubeCat} {A : HSFam.{u} I} (c : CompStruct A)
    (g : J ⟶ I) (φ : Face J.dim)
    (u : Tube A (CubeCat.wk J ≫ g) φ) (a₀ : A.fiber (CubeCat.face0 J ≫ CubeCat.wk J ≫ g))
    (hagree : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
      A.restr σ (CubeCat.face0 J ≫ CubeCat.wk J ≫ g) a₀ = u.at0.val σ hσ) :
    A.fiber (CubeCat.face1 J ≫ CubeCat.wk J ≫ g) :=
  c.comp (CubeCat.wk J ≫ g) φ u a₀ hagree

/-- Connection morphism `connMeet J : (J × 1) × 1 ⟶ J × 1` sending `(γ, i, j) ↦ (γ, i ⊓ j)`. -/
def connMeet (J : CubeCat) :
    CubeCat.prod (CubeCat.prod J CubeCat.one) CubeCat.one ⟶ CubeCat.prod J CubeCat.one :=
  CubeCat.pair
    (CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J)
    (fun _ => FreeDM.inf
      ((CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.snd J CubeCat.one) 0)
      ((CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one) 0))

theorem face0_connMeet (J : CubeCat) :
    CubeCat.face0 (CubeCat.prod J CubeCat.one) ≫ connMeet J =
      CubeCat.wk J ≫ CubeCat.face0 J := by
  apply CubeCat.prod_hom_ext
  · dsimp only [connMeet, CubeCat.face0, CubeCat.wk]
    rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.pair_fst, Category.id_comp,
      Category.assoc, CubeCat.pair_fst, Category.comp_id]
  · dsimp only [connMeet, CubeCat.face0, CubeCat.wk]
    rw [Category.assoc, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd]
    funext k
    have h0 : FreeDM.subst (CubeCat.pair (𝟙 (CubeCat.prod J CubeCat.one))
        (CubeCat.toZero (CubeCat.prod J CubeCat.one) ≫ CubeCat.i0))
        (CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one 0) = FreeDM.bot :=
      congrFun (CubeCat.pair_snd (𝟙 (CubeCat.prod J CubeCat.one))
        (CubeCat.toZero (CubeCat.prod J CubeCat.one) ≫ CubeCat.i0)) 0
    change FreeDM.inf _ (FreeDM.subst _ (CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one 0)) = FreeDM.bot
    rw [h0, FreeDM.inf_bot]

theorem face1_connMeet (J : CubeCat) :
    CubeCat.face1 (CubeCat.prod J CubeCat.one) ≫ connMeet J = 𝟙 (CubeCat.prod J CubeCat.one) := by
  apply CubeCat.prod_hom_ext
  · dsimp only [connMeet, CubeCat.face1, CubeCat.wk]
    rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.pair_fst, Category.id_comp]
  · dsimp only [connMeet, CubeCat.face1, CubeCat.wk]
    rw [Category.assoc, CubeCat.pair_snd, Category.id_comp]
    funext k
    rcases k with ⟨k, hk⟩
    match k, hk with
    | 0, hk =>
      have h1 : FreeDM.subst (CubeCat.pair (𝟙 (CubeCat.prod J CubeCat.one))
          (CubeCat.toZero (CubeCat.prod J CubeCat.one) ≫ CubeCat.i1))
          (CubeCat.snd (CubeCat.prod J CubeCat.one) CubeCat.one 0) = FreeDM.top :=
        congrFun (CubeCat.pair_snd (𝟙 (CubeCat.prod J CubeCat.one))
          (CubeCat.toZero (CubeCat.prod J CubeCat.one) ≫ CubeCat.i1)) 0
      have h2 : FreeDM.subst (CubeCat.pair (𝟙 (CubeCat.prod J CubeCat.one))
          (CubeCat.toZero (CubeCat.prod J CubeCat.one) ≫ CubeCat.i1))
          ((CubeCat.fst (CubeCat.prod J CubeCat.one) CubeCat.one ≫ CubeCat.snd J CubeCat.one) 0) =
          CubeCat.snd J CubeCat.one 0 := by
        have hp : CubeCat.pair (𝟙 (CubeCat.prod J CubeCat.one))
            (CubeCat.toZero (CubeCat.prod J CubeCat.one) ≫ CubeCat.i1) ≫
            CubeCat.fst (CubeCat.prod J CubeCat.one) CubeCat.one ≫ CubeCat.snd J CubeCat.one =
            CubeCat.snd J CubeCat.one := by
          rw [← Category.assoc, CubeCat.pair_fst, Category.id_comp]
        exact congrFun hp 0
      show FreeDM.subst _ (FreeDM.inf _ _) = CubeCat.snd J CubeCat.one ⟨0, hk⟩
      rw [FreeDM.subst_inf, h1, h2, FreeDM.inf_top]; rfl

theorem connMeet_of_eq0 {K J : CubeCat} (σ : K ⟶ CubeCat.prod (CubeCat.prod J CubeCat.one) CubeCat.one)
    (hσ : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq0 ((CubeCat.snd J CubeCat.one) 0))).holds σ) :
    σ ≫ connMeet J = (σ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J) ≫ CubeCat.face0 J := by
  apply CubeCat.prod_hom_ext
  · dsimp only [connMeet, CubeCat.face0, CubeCat.wk]
    rw [Category.assoc, CubeCat.pair_fst, Category.assoc, CubeCat.pair_fst, Category.comp_id]
  · dsimp only [connMeet, CubeCat.face0, CubeCat.wk]
    rw [Category.assoc, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd]
    rw [Face.holds_subst_iff, Face.holds_eq0_iff] at hσ
    funext _
    show FreeDM.subst σ (FreeDM.inf _ _) = FreeDM.bot
    rw [FreeDM.subst_inf]
    have h0 : FreeDM.subst σ ((CubeCat.fst (CubeCat.prod J CubeCat.one) CubeCat.one ≫ CubeCat.snd J CubeCat.one) 0) =
        FreeDM.bot := hσ
    rw [h0, FreeDM.bot_inf]

/-- Left branch of the filler tube along `connMeet J ≫ g` (on `wk* φ`). -/
def fillTubeLeft {I J : CubeCat} {A : HSFam.{u} I}
    (g : CubeCat.prod J CubeCat.one ⟶ I) (φ : Face J.dim) (u : Tube A g φ) :
    Tube A (connMeet J ≫ g) (Face.subst (CubeCat.wk J) φ) where
  val σ hσ := u.val (σ ≫ connMeet J) (by
    rw [Face.holds_subst_iff, Category.assoc]
    have hw : connMeet J ≫ CubeCat.wk J = CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J :=
      CubeCat.pair_fst ..
    rw [hw, ← Category.assoc]
    rw [Face.holds_subst_iff, Face.holds_subst_iff] at hσ
    exact hσ)
  nat h σ hσ := u.nat h (σ ≫ connMeet J) _

/-- Right branch of the filler tube along `connMeet J ≫ g` (on `i = 0`). -/
def fillTubeRight {I J : CubeCat} {A : HSFam.{u} I}
    (g : CubeCat.prod J CubeCat.one ⟶ I) (a₀ : A.fiber (CubeCat.face0 J ≫ g)) :
    Tube A (connMeet J ≫ g) (Face.eq0 ((CubeCat.snd J CubeCat.one) 0)) where
  val {K} σ hσ :=
    cast (congrArg A.fiber (by rw [← Category.assoc, ← connMeet_of_eq0 σ hσ, Category.assoc]))
      (A.restr (σ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J) (CubeCat.face0 J ≫ g) a₀)
  nat {L K} h σ hσ := by
    refine eq_of_heq ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have haux : ∀ (g' : K ⟶ I)
        (hg' : (σ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J) ≫ CubeCat.face0 J ≫ g = g'),
        HEq (A.restr h g' (cast (congrArg A.fiber hg')
          (A.restr (σ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J) (CubeCat.face0 J ≫ g) a₀)))
          (A.restr ((h ≫ σ) ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J) (CubeCat.face0 J ≫ g) a₀) := by
      rintro _ rfl
      exact heq_of_eq ((A.restr_comp h (σ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J)
        (CubeCat.face0 J ≫ g) a₀).symm)
    exact haux (σ ≫ connMeet J ≫ g) (by rw [← Category.assoc, ← connMeet_of_eq0 σ hσ, Category.assoc])

theorem fillTubeCompat {I J : CubeCat} {A : HSFam.{u} I}
    (g : CubeCat.prod J CubeCat.one ⟶ I) (φ : Face J.dim)
    (u : Tube A g φ) (a₀ : A.fiber (CubeCat.face0 J ≫ g))
    (hagree : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
      A.restr σ (CubeCat.face0 J ≫ g) a₀ = u.at0.val σ hσ)
    {M : CubeCat} (τ : M ⟶ CubeCat.prod (CubeCat.prod J CubeCat.one) CubeCat.one)
    (hφ : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.subst (CubeCat.wk J) φ)).holds τ)
    (h0 : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq0 ((CubeCat.snd J CubeCat.one) 0))).holds τ) :
    (fillTubeLeft g φ u).val τ hφ = (fillTubeRight g a₀).val τ h0 := by
  have hφ' : φ.holds (τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J) := by
    rw [Face.holds_subst_iff, Face.holds_subst_iff] at hφ; exact hφ
  dsimp only [fillTubeLeft, fillTubeRight]
  rw [hagree (τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J) hφ']
  dsimp only [Tube.at0]
  have h2 : ∀ (ρ₁ ρ₂ : M ⟶ CubeCat.prod J CubeCat.one) (hρ : ρ₁ = ρ₂)
      (h₁ : (Face.subst (CubeCat.wk J) φ).holds ρ₁) (h₂ : (Face.subst (CubeCat.wk J) φ).holds ρ₂),
      u.val ρ₁ h₁ = cast (congrArg A.fiber (by rw [hρ])) (u.val ρ₂ h₂) := by
    rintro _ _ rfl _ _; rfl
  exact h2 (τ ≫ connMeet J) ((τ ≫ CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J) ≫ CubeCat.face0 J)
    (connMeet_of_eq0 τ h0) _ _

/-- Kan filling (`fill`): given an open box `(g, φ, u, a₀)`, produces a full line
    `fill g φ u a₀ hagree : A.fiber g` over `J × 𝕀` connecting `a₀` (at `0`) to
    `comp g φ u a₀ hagree` (at `1`), agreeing with `u` on `φ`! -/
def fill {I J : CubeCat} {A : HSFam.{u} I} (c : CompStruct A)
    (g : CubeCat.prod J CubeCat.one ⟶ I) (φ : Face J.dim)
    (u : Tube A g φ) (a₀ : A.fiber (CubeCat.face0 J ≫ g))
    (hagree : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
      A.restr σ (CubeCat.face0 J ≫ g) a₀ = u.at0.val σ hσ) :
    A.fiber g :=
  let φ_fill : Face (CubeCat.prod J CubeCat.one).dim :=
    Face.or (Face.subst (CubeCat.wk J) φ) (Face.eq0 ((CubeCat.snd J CubeCat.one) 0))
  let u_φ := fillTubeLeft g φ u
  let u_0 := fillTubeRight g a₀
  let u_fill : Tube A (connMeet J ≫ g) φ_fill :=
    { val := fun {K} σ hσ =>
        (PartialElem.union u_φ u_0 (fillTubeCompat g φ u a₀ hagree)).val σ (by
          rw [Face.holds_subst_iff, Face.holds_or_iff] at hσ
          rw [Face.holds_or_iff]
          exact hσ.imp (fun h => (Face.holds_subst_iff _ _ _).mpr h) (fun h => (Face.holds_subst_iff _ _ _).mpr h))
      nat := fun h σ hσ =>
        (PartialElem.union u_φ u_0 (fillTubeCompat g φ u a₀ hagree)).nat h σ _ }
  let base_fill : A.fiber (CubeCat.face0 (CubeCat.prod J CubeCat.one) ≫ connMeet J ≫ g) :=
    cast (congrArg A.fiber (by rw [← Category.assoc, ← face0_connMeet, Category.assoc]))
      (A.restr (CubeCat.wk J) (CubeCat.face0 J ≫ g) a₀)
  have hbase_agree : ∀ {K : CubeCat} (σ : K ⟶ CubeCat.prod J CubeCat.one) (hσ : φ_fill.holds σ),
      A.restr σ (CubeCat.face0 (CubeCat.prod J CubeCat.one) ≫ connMeet J ≫ g) base_fill = u_fill.at0.val σ hσ := by
    intro K σ hσ
    have hlhs : A.restr σ (CubeCat.face0 (CubeCat.prod J CubeCat.one) ≫ connMeet J ≫ g) base_fill =
        cast (congrArg A.fiber (by rw [Category.assoc, ← Category.assoc (f := CubeCat.wk J),
            ← face0_connMeet, Category.assoc]))
          (A.restr (σ ≫ CubeCat.wk J) (CubeCat.face0 J ≫ g) a₀) := by
      have haux : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I)
          (hg' : CubeCat.wk J ≫ CubeCat.face0 J ≫ g = g'),
          A.restr σ g' (cast (congrArg A.fiber hg') (A.restr (CubeCat.wk J) (CubeCat.face0 J ≫ g) a₀)) =
            cast (congrArg A.fiber (by rw [Category.assoc, hg'])) (A.restr (σ ≫ CubeCat.wk J) (CubeCat.face0 J ≫ g) a₀) := by
        rintro _ rfl; exact (A.restr_comp σ (CubeCat.wk J) (CubeCat.face0 J ≫ g) a₀).symm
      exact haux (CubeCat.face0 (CubeCat.prod J CubeCat.one) ≫ connMeet J ≫ g)
        (by rw [← Category.assoc, ← face0_connMeet, Category.assoc])
    rw [hlhs]
    rcases (Face.holds_or_iff _ _ σ).mp hσ with hφ | h0
    · have hφ_sub : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.subst (CubeCat.wk J) φ)).holds
          (σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) := by
        rw [Face.holds_subst_iff, Category.assoc, CubeCat.face0_wk, Category.comp_id]; exact hφ
      have hu_left := PartialElem.union_left u_φ u_0 (fillTubeCompat g φ u a₀ hagree) (σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) hφ_sub
      change _ = (PartialElem.union u_φ u_0 (fillTubeCompat g φ u a₀ hagree)).val (σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one))
        ((Face.holds_or_iff _ _ _).mpr (Or.inl hφ_sub))
      rw [hu_left]
      dsimp only [u_φ, fillTubeLeft]
      rw [Face.holds_subst_iff] at hφ
      rw [hagree (σ ≫ CubeCat.wk J) hφ]
      dsimp only [Tube.at0]
      have h2 : ∀ (ρ₁ ρ₂ : K ⟶ CubeCat.prod J CubeCat.one) (hρ : ρ₁ = ρ₂)
          (h₁ : (Face.subst (CubeCat.wk J) φ).holds ρ₁) (h₂ : (Face.subst (CubeCat.wk J) φ).holds ρ₂),
          cast (congrArg A.fiber (by rw [hρ])) (u.val ρ₁ h₁) = u.val ρ₂ h₂ := by
        rintro _ _ rfl _ _; rfl
      exact h2 ((σ ≫ CubeCat.wk J) ≫ CubeCat.face0 J)
        ((σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) ≫ connMeet J)
        (by rw [Category.assoc, Category.assoc, face0_connMeet]) _ _
    · have h0_sub : (Face.subst (CubeCat.wk (CubeCat.prod J CubeCat.one)) (Face.eq0 ((CubeCat.snd J CubeCat.one) 0))).holds
          (σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) := by
        rw [Face.holds_subst_iff, Category.assoc, CubeCat.face0_wk, Category.comp_id]; exact h0
      have hu_right := PartialElem.union_right u_φ u_0 (fillTubeCompat g φ u a₀ hagree) (σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) h0_sub
      change _ = (PartialElem.union u_φ u_0 (fillTubeCompat g φ u a₀ hagree)).val (σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one))
        ((Face.holds_or_iff _ _ _).mpr (Or.inr h0_sub))
      rw [hu_right]
      dsimp only [u_0, fillTubeRight]
      have hwk_eq : (σ ≫ CubeCat.face0 (CubeCat.prod J CubeCat.one)) ≫
          CubeCat.wk (CubeCat.prod J CubeCat.one) ≫ CubeCat.wk J = σ ≫ CubeCat.wk J := by
        rw [← Category.assoc, Category.assoc (f := σ), CubeCat.face0_wk, Category.comp_id]
      exact eq_of_heq ((cast_heq _ _).trans ((A.restr_heq_of_eq hwk_eq.symm (CubeCat.face0 J ≫ g) a₀).trans (cast_heq _ _).symm))
  cast (congrArg A.fiber (by rw [← Category.assoc, face1_connMeet, Category.id_comp]))
    (c.comp (connMeet J ≫ g) φ_fill u_fill base_fill hbase_agree)

/-! ## 4. Discrete Families Are Canonically Fibrant -/

/-- Constant discrete family `X` over cube `I`. -/
def discreteFam (X : Type u) (I : CubeCat) : HSFam.{u} I where
  fiber _ := X
  restr _ _ x := x
  restr_id _ _ := rfl
  restr_comp _ _ _ _ := rfl

/-- Every constant discrete family (e.g. `Empty`, `Unit`, `Bool`, `Nat`) has a canonical
    uniform Kan composition structure (when `u` agrees with `a₀` at `0`, `u` is constant
    on connected cubes, and we prove `comp_face` via connectivity of `𝕀`). -/
def ofDiscrete (X : Type u) (I : CubeCat) : CompStruct (discreteFam X I) where
  comp _ _ _ a₀ _ := a₀
  comp_face {J} g φ u a₀ hagree {K} σ hσ := by
    -- In `discreteFam X I`, `u.val (σ ≫ face0 J) = u.val (σ ≫ face1 J)` because `u` is constant along `𝕀`!
    -- Specifically, `σ ≫ face0 J = (face0 K) ≫ (cubeLift σ)` and `u.nat` shows `u.val (cubeLift σ)` equals both!
    have hσ_lift : (Face.subst (CubeCat.wk J) φ).holds (cubeLift σ) := by
      rw [Face.holds_subst_iff, cubeLift_wk]
      exact Face.holds_comp (CubeCat.wk K) hσ
    have h0 := u.nat (CubeCat.face0 K) (cubeLift σ) hσ_lift
    have h1 := u.nat (CubeCat.face1 K) (cubeLift σ) hσ_lift
    have heq0 : CubeCat.face0 K ≫ cubeLift σ = σ ≫ CubeCat.face0 J := face0_cubeLift σ
    have heq1 : CubeCat.face1 K ≫ cubeLift σ = σ ≫ CubeCat.face1 J := face1_cubeLift σ
    have hv0 : u.val (CubeCat.face0 K ≫ cubeLift σ) (Face.holds_comp (CubeCat.face0 K) hσ_lift) = u.at0.val σ hσ := by
      dsimp only [Tube.at0]
      have haux : ∀ (τ₁ τ₂ : K ⟶ CubeCat.prod J CubeCat.one) (hτ : τ₁ = τ₂)
          (h₁ : (Face.subst (CubeCat.wk J) φ).holds τ₁) (h₂ : (Face.subst (CubeCat.wk J) φ).holds τ₂),
          u.val τ₁ h₁ = u.val τ₂ h₂ := by rintro _ _ rfl _ _; rfl
      exact haux _ _ heq0 _ _
    have hv1 : u.val (CubeCat.face1 K ≫ cubeLift σ) (Face.holds_comp (CubeCat.face1 K) hσ_lift) = u.at1.val σ hσ := by
      dsimp only [Tube.at1]
      have haux : ∀ (τ₁ τ₂ : K ⟶ CubeCat.prod J CubeCat.one) (hτ : τ₁ = τ₂)
          (h₁ : (Face.subst (CubeCat.wk J) φ).holds τ₁) (h₂ : (Face.subst (CubeCat.wk J) φ).holds τ₂),
          u.val τ₁ h₁ = u.val τ₂ h₂ := by rintro _ _ rfl _ _; rfl
      exact haux _ _ heq1 _ _
    exact (hagree σ hσ).trans (hv0.symm.trans (h0.symm.trans (h1.trans hv1)))
  comp_natural _ _ _ _ _ _ := HEq.rfl

end CompStruct

end

end Cubical

end
