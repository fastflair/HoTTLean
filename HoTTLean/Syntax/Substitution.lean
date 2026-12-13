module

public import Mathlib.Tactic.Basic
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.SimpRw
public import HoTTLean.Syntax.Typing
public import HoTTLean.Tactic.MutualInduction
public import HoTTLean.Tactic.GrindCases


@[expose] public section

namespace SynthLean

variable {χ : Type*} {E : Axioms χ} {Θ Δ Γ : Ctx χ}
  {A A' B B' t t' b b' u u' : Expr χ} {σ σ' σ'' : Nat → Expr χ} {ξ ξ' : Nat → Nat}
  {i l l' : Nat}

/-! ## Universe level bounds -/

attribute [local grind cases] Lookup in
theorem le_univMax_all :
    (∀ {Γ}, WfCtx E Γ → ∀ {A i l}, Lookup Γ i A l → l ≤ univMax) ∧
    (∀ {Γ l A}, E ∣ Γ ⊢[l] A → l ≤ univMax) ∧
    (∀ {Γ l A B}, E ∣ Γ ⊢[l] A ≡ B → l ≤ univMax) ∧
    (∀ {Γ l A t}, E ∣ Γ ⊢[l] t : A → l ≤ univMax) ∧
    (∀ {Γ l A t u}, E ∣ Γ ⊢[l] t ≡ u : A → l ≤ univMax) := by
  mutual_induction WfCtx
  -- I ❤ grind and omega
  all_goals first | omega | try grind

theorem WfCtx.le_univMax_of_lookup : WfCtx E Γ → Lookup Γ i A l → l ≤ univMax :=
  fun h h' => le_univMax_all.1 h h'

theorem EqTp.le_univMax : E ∣ Γ ⊢[l] A ≡ B → l ≤ univMax :=
  le_univMax_all.2.2.1

theorem WfTp.le_univMax : E ∣ Γ ⊢[l] A → l ≤ univMax :=
  le_univMax_all.2.1

theorem WfTm.le_univMax : E ∣ Γ ⊢[l] t : A → l ≤ univMax :=
  le_univMax_all.2.2.2.1

theorem EqTm.le_univMax : E ∣ Γ ⊢[l] t ≡ u : A → l ≤ univMax :=
  le_univMax_all.2.2.2.2

/-! ## Admissibility of renaming -/

/-- The renaming `ξ : Δ ⟶ Γ` is well-formed.

This notion is only useful as an intermediate step
in establishing admissibility of substitution.
After that, use `WfSb` and `EqSb`. -/
@[irreducible]
def WfRen (Δ : Ctx χ) (ξ : Nat → Nat) (Γ : Ctx χ) :=
  ∀ {i A l}, Lookup Γ i A l → Lookup Δ (ξ i) (A.rename ξ) l

namespace WfRen

theorem lookup : WfRen Δ ξ Γ → Lookup Γ i A l → Lookup Δ (ξ i) (A.rename ξ) l := by
  unfold WfRen; intro h; exact h

theorem id (Γ : Ctx χ) : WfRen Γ id Γ := by
  unfold WfRen; intro _ _ _ lk; exact autosubst% lk

theorem wk (Γ : Ctx χ) (A l) : WfRen ((A,l) :: Γ) Nat.succ Γ := by
  unfold WfRen; intro _ _ _ lk
  exact autosubst% Lookup.succ _ lk

theorem comp : WfRen Θ ξ Δ → WfRen Δ ξ' Γ → WfRen Θ (ξ ∘ ξ') Γ := by
  unfold WfRen; intro wf wf' i A l lk
  have h := wf (wf' lk)
  have e : (A.rename ξ').rename ξ = A.rename (ξ ∘ ξ') := by autosubst
  simpa only [e, Function.comp_apply] using h

theorem upr : WfRen Δ ξ Γ → WfRen ((A.rename ξ, l) :: Δ) (Expr.upr ξ) ((A, l) :: Γ) := by
  unfold WfRen; intro wf _ _ _ lk
  cases lk
  · rw [show (A.subst Expr.wk).rename (Expr.upr ξ) = (A.rename ξ).subst Expr.wk by autosubst]
    apply Lookup.zero
  · rename_i A _ lk
    rw [show (A.subst Expr.wk).rename (Expr.upr ξ) = (A.rename ξ).subst Expr.wk by autosubst]
    apply Lookup.succ _ (wf lk)

theorem upr_empty : WfRen Δ ξ Γ → WfRen ((.empty, 0) :: Δ) (Expr.upr ξ) ((.empty, 0) :: Γ) :=
  fun h => by simpa [Expr.rename] using upr (A := .empty) (l := 0) h
theorem upr_unit : WfRen Δ ξ Γ → WfRen ((.unit, 0) :: Δ) (Expr.upr ξ) ((.unit, 0) :: Γ) :=
  fun h => by simpa [Expr.rename] using upr (A := .unit) (l := 0) h
theorem upr_bool : WfRen Δ ξ Γ → WfRen ((.bool, 0) :: Δ) (Expr.upr ξ) ((.bool, 0) :: Γ) :=
  fun h => by simpa [Expr.rename] using upr (A := .bool) (l := 0) h
theorem upr_nat : WfRen Δ ξ Γ → WfRen ((.nat, 0) :: Δ) (Expr.upr ξ) ((.nat, 0) :: Γ) :=
  fun h => by simpa [Expr.rename] using upr (A := .nat) (l := 0) h

end WfRen

attribute [local grind ←] WfCtx.snoc WfRen.upr WfRen.upr_empty WfRen.upr_unit WfRen.upr_bool WfRen.upr_nat in
theorem rename_all :
    (∀ {Γ l A}, E ∣ Γ ⊢[l] A →
      ∀ {Δ ξ}, WfCtx E Δ → WfRen Δ ξ Γ → E ∣ Δ ⊢[l] A.rename ξ) ∧
    (∀ {Γ l A B}, E ∣ Γ ⊢[l] A ≡ B →
      ∀ {Δ ξ}, WfCtx E Δ → WfRen Δ ξ Γ → E ∣ Δ ⊢[l] A.rename ξ ≡ B.rename ξ) ∧
    (∀ {Γ l A t}, E ∣ Γ ⊢[l] t : A →
      ∀ {Δ ξ}, WfCtx E Δ → WfRen Δ ξ Γ → E ∣ Δ ⊢[l] t.rename ξ : A.rename ξ) ∧
    (∀ {Γ l A t u}, E ∣ Γ ⊢[l] t ≡ u : A →
      ∀ {Δ ξ}, WfCtx E Δ → WfRen Δ ξ Γ → E ∣ Δ ⊢[l] t.rename ξ ≡ u.rename ξ : A.rename ξ) := by
  -- `grind` will pick this up to simplify goals.
  have ih_subst (B a : Expr χ) (ξ) :
      (B.subst a.toSb).rename ξ = (B.rename (Expr.upr ξ)).subst (a.rename ξ).toSb := by autosubst
  mutual_induction WfCtx
  all_goals (try dsimp only); try intros
  all_goals try simp only [Expr.rename, ih_subst] at *; clear ih_subst
  -- Cases that don't go through by `grind_cases`.
  case ax p _ Ec _ _ ihA _ _ Δ ξ =>
    have := ihA Δ ξ
    simp only [Expr.rename_eq_subst_ofRen, Expr.subst_of_isClosed _ p.2.1] at this ⊢
    apply WfTm.ax Δ Ec this
  case bvar ξ => apply WfTm.bvar _ (ξ.lookup _) <;> assumption
  case lam_app' =>
    convert EqTm.lam_app' .. using 1
    · congr 2 <;> autosubst
    all_goals grind
  -- FIXME: automation fails completely on idRec
  case idRec' ihA iht ihC ihr ihu ihh _ _ Δ ξ =>
    have ΔA := ihA Δ ξ
    convert have ΔAI := ?ΔAI; WfTm.idRec' ΔA _ (ihC ΔAI ?ξuu) _ _ _ using 1
    · autosubst
    case ΔAI =>
      have := Δ.snoc ΔA
      apply this.snoc
      have x := WfTm.bvar this (.zero ..)
      exact autosubst% WfTp.Id'
        (ihA this (WfRen.wk .. |>.comp ξ))
        (iht this (WfRen.wk .. |>.comp ξ))
        (autosubst% x)
    case ξuu =>
      convert ξ.upr.upr using 1
      congr 3 <;> autosubst
    · grind
    · exact autosubst% (ihr Δ ξ)
    all_goals grind
  case cong_idRec' ihA iht ihtt ihC ihr ihu ihh _ _ Δ ξ =>
    have ΔA := ihA Δ ξ
    convert have ΔAI := ?ΔAI; EqTm.cong_idRec' ΔA (iht Δ ξ) _ (ihC ΔAI ?ξuu) ?ξr _ _ using 1
    · autosubst
    case ΔAI =>
      have := Δ.snoc ΔA
      apply this.snoc
      have x := WfTm.bvar this (.zero ..)
      exact autosubst% WfTp.Id'
        (ihA this (WfRen.wk .. |>.comp ξ))
        (iht this (WfRen.wk .. |>.comp ξ))
        (autosubst% x)
    case ξuu =>
      convert ξ.upr.upr using 1
      congr 3 <;> autosubst
    case ξr =>
      exact autosubst% (ihr Δ ξ)
    all_goals grind
  case idRec_refl' ihA iht ihC ihr _ _ Δ ξ =>
    have ΔA := ihA Δ ξ
    convert have ΔAI := ?ΔAI; EqTm.idRec_refl' ΔA (iht Δ ξ) (ihC ΔAI ?ξuu) _ using 1
    · autosubst
    case ΔAI =>
      have := Δ.snoc ΔA
      apply this.snoc
      have x := WfTm.bvar this (.zero ..)
      exact autosubst% WfTp.Id'
        (ihA this (WfRen.wk .. |>.comp ξ))
        (iht this (WfRen.wk .. |>.comp ξ))
        (autosubst% x)
    case ξuu =>
      convert ξ.upr.upr using 1
      congr 3 <;> autosubst
    · exact autosubst% (ihr Δ ξ)
  case emptyRec' => grind [WfTm.emptyRec', WfTp.empty]
  case unitRec' => grind [WfTm.unitRec', WfTp.unit]
  case boolRec' => grind [WfTm.boolRec', WfTp.bool]
  case cong_emptyRec' => grind [EqTm.cong_emptyRec', WfTp.empty]
  case cong_unitRec' => grind [EqTm.cong_unitRec', WfTp.unit]
  case cong_boolRec' => grind [EqTm.cong_boolRec', WfTp.bool]
  case unitRec_star => grind [EqTm.unitRec_star, WfTp.unit]
  case boolRec_btrue => grind [EqTm.boolRec_btrue, WfTp.bool]
  case boolRec_bfalse => grind [EqTm.boolRec_bfalse, WfTp.bool]
  case natRec' =>
    rename_i ihM ihs ihn _ _ hΔ hξ ihz
    have hM := ihM (hΔ.snoc (.nat hΔ)) hξ.upr_nat
    have hs := ihs ((hΔ.snoc (.nat hΔ)).snoc hM) hξ.upr_nat.upr
    exact WfTm.natRec' hM (ihz hΔ hξ) (autosubst% hs) (ihn hΔ hξ)
  case cong_natRec' =>
    rename_i ihM ihM' ihs ihn _ _ hΔ hξ ihz
    have hM := ihM (hΔ.snoc (.nat hΔ)) hξ.upr_nat
    have hs := ihs ((hΔ.snoc (.nat hΔ)).snoc hM) hξ.upr_nat.upr
    exact EqTm.cong_natRec' hM (ihM' (hΔ.snoc (.nat hΔ)) hξ.upr_nat) (ihz hΔ hξ) (autosubst% hs) (ihn hΔ hξ)
  case natRec_zero =>
    rename_i ihM ihs _ _ hΔ hξ ihz
    have hM := ihM (hΔ.snoc (.nat hΔ)) hξ.upr_nat
    have hs := ihs ((hΔ.snoc (.nat hΔ)).snoc hM) hξ.upr_nat.upr
    exact EqTm.natRec_zero hM (ihz hΔ hξ) (autosubst% hs)
  case natRec_succ =>
    rename_i ihM ihs ihn _ _ hΔ hξ ihz
    have hM := ihM (hΔ.snoc (.nat hΔ)) hξ.upr_nat
    have hs := ihs ((hΔ.snoc (.nat hΔ)).snoc hM) hξ.upr_nat.upr
    have h := EqTm.natRec_succ hM (ihz hΔ hξ) (autosubst% hs) (ihn hΔ hξ)
    exact autosubst% h
  -- Run automation last to save on failed solution attempts.
  grind_cases

/-! ## Lookup well-formedness -/

theorem WfCtx.lookup_wf : WfCtx E Γ → Lookup Γ i A l → E ∣ Γ ⊢[l] A := by
  intro Γwf lk
  induction lk
  · rcases Γwf with _ | ⟨Γ, A⟩
    rw [← Expr.ofRen_succ, ← Expr.rename_eq_subst_ofRen]
    exact rename_all.1 A (Γ.snoc A) (WfRen.wk _ _ _)
  · rename_i ih
    rcases Γwf with _ | ⟨Γ, B⟩
    rw [← Expr.ofRen_succ, ← Expr.rename_eq_subst_ofRen]
    exact rename_all.1 (ih Γ) (Γ.snoc B) (WfRen.wk _ _ _)

/-! ## Admissibility of substitution -/

/-- The substitutions `σ σ' : Δ ⟶ Γ` are judgmentally equal.

This is a functional definition similar to that in the Autosubst paper,
but with a lot of preservation data added
so that we can use this before proving admissibility of substitution and inversion.

The additional data is an implementation detail;
`EqSb` should not be unfolded outside of this module.

A common alternative is to use an inductive characterization. -/
@[irreducible]
def EqSb (E : Axioms χ) (Δ : Ctx χ) (σ σ' : Nat → Expr χ) (Γ : Ctx χ) :=
  WfCtx E Δ ∧ WfCtx E Γ ∧
    ∀ {i A l}, Lookup Γ i A l →
      (E ∣ Δ ⊢[l] A.subst σ) ∧ (E ∣ Δ ⊢[l] A.subst σ') ∧ (E ∣ Δ ⊢[l] A.subst σ ≡ A.subst σ') ∧
      (E ∣ Δ ⊢[l] σ i : A.subst σ) ∧ (E ∣ Δ ⊢[l] σ' i : A.subst σ') ∧
      (E ∣ Δ ⊢[l] σ i ≡ σ' i : A.subst σ)

/-- The substitution `σ : Δ ⟶ Γ` is well-formed. -/
@[irreducible]
def WfSb (E : Axioms χ) (Δ : Ctx χ) (σ : Nat → Expr χ) (Γ : Ctx χ) := EqSb E Δ σ σ Γ

namespace EqSb

theorem refl : WfSb E Δ σ Γ → EqSb E Δ σ σ Γ := by
  unfold WfSb EqSb; grind

theorem symm : EqSb E Δ σ σ' Γ → EqSb E Δ σ' σ Γ := by
  unfold EqSb; grind [EqTp.symm_tp, EqTm.symm_tm', EqTm.conv_eq]

theorem trans : EqSb E Δ σ σ' Γ → EqSb E Δ σ' σ'' Γ → EqSb E Δ σ σ'' Γ := by
  unfold EqSb
  intro h h'
  refine ⟨h.1, h.2.1, fun lk => ?_⟩
  replace h := h.2.2 lk
  replace h' := h'.2.2 lk
  grind [EqTp.symm_tp, EqTp.trans_tp, EqTm.trans_tm', EqTm.conv_eq]

theorem lookup : EqSb E Δ σ σ' Γ → Lookup Γ i A l →
    E ∣ Δ ⊢[l] σ i ≡ σ' i : A.subst σ := by
  unfold EqSb; grind

theorem wf_dom : EqSb E Δ σ σ' Γ → WfCtx E Δ := by
  unfold EqSb; intro h; exact h.1

theorem wf_cod : EqSb E Δ σ σ' Γ → WfCtx E Γ := by
  unfold EqSb; intro h; exact h.2.1

theorem wf_left : EqSb E Δ σ σ' Γ → WfSb E Δ σ Γ := by
  unfold WfSb; intro h; exact h.trans h.symm

theorem wf_right : EqSb E Δ σ σ' Γ → WfSb E Δ σ' Γ := by
  unfold WfSb; intro h; exact h.symm.trans h

end EqSb

namespace WfSb

theorem eq_self : WfSb E Δ σ Γ → EqSb E Δ σ σ Γ :=
  fun h => .refl h

theorem ofRen : WfCtx E Δ → WfCtx E Γ → WfRen Δ ξ Γ → WfSb E Δ (Expr.ofRen χ ξ) Γ := by
  unfold WfSb EqSb
  intro Δ Γ ξ
  refine ⟨Δ, Γ, fun lk => ?_⟩
  simp only [← Expr.rename_eq_subst_ofRen]
  refine ⟨?A, ?A, EqTp.refl_tp ?A, ?i, ?i, EqTm.refl_tm ?i⟩
  · exact Δ.lookup_wf (ξ.lookup lk)
  · exact WfTm.bvar Δ (ξ.lookup lk)

theorem id : WfCtx E Γ → WfSb E Γ Expr.bvar Γ :=
  fun h => ofRen h h (WfRen.id _)

theorem lookup : WfSb E Δ σ Γ → Lookup Γ i A l → E ∣ Δ ⊢[l] σ i : A.subst σ := by
  unfold WfSb EqSb; grind

theorem wf_dom : WfSb E Δ σ Γ → WfCtx E Δ := by
  unfold WfSb; intro h; exact h.wf_dom

theorem wf_cod : WfSb E Δ σ Γ → WfCtx E Γ := by
  unfold WfSb; intro h; exact h.wf_cod

end WfSb

/- Like the primed typing rules,
notions defined in this namespace are suboptimal:
they include tons of redundant assumptions
needed to make the main induction go through.

After substitution and inversion,
we can define better versions with fewer arguments. -/
namespace SubstProof

theorem tp_wk : WfCtx E Γ → E ∣ Γ ⊢[l] A → E ∣ Γ ⊢[l'] B →
    E ∣ (A, l) :: Γ ⊢[l'] B.subst Expr.wk :=
  fun Γ A B => autosubst% rename_all.1 B (Γ.snoc A) (WfRen.wk ..)

theorem eqTp_wk : WfCtx E Γ → E ∣ Γ ⊢[l] A → E ∣ Γ ⊢[l'] B ≡ B' →
    E ∣ (A, l) :: Γ ⊢[l'] B.subst Expr.wk ≡ B'.subst Expr.wk :=
  fun Γ A BB' => autosubst% rename_all.2.1 BB' (Γ.snoc A) (WfRen.wk ..)

theorem tm_wk : WfCtx E Γ → E ∣ Γ ⊢[l] A → E ∣ Γ ⊢[l'] b : B →
    E ∣ (A, l) :: Γ ⊢[l'] b.subst Expr.wk : B.subst Expr.wk :=
  fun Γ A b => autosubst% rename_all.2.2.1 b (Γ.snoc A) (WfRen.wk ..)

theorem eqTm_wk : WfCtx E Γ → E ∣ Γ ⊢[l] A → E ∣ Γ ⊢[l'] b ≡ b' : B →
    E ∣ (A, l) :: Γ ⊢[l'] b.subst Expr.wk ≡ b'.subst Expr.wk : B.subst Expr.wk :=
  fun Γ A eq => autosubst% rename_all.2.2.2 eq (Γ.snoc A) (WfRen.wk ..)

theorem eqSb_snoc : EqSb E Δ σ σ' Γ →
    E ∣ Γ ⊢[l] A → E ∣ Δ ⊢[l] A.subst σ → E ∣ Δ ⊢[l] A.subst σ' →
    E ∣ Δ ⊢[l] A.subst σ ≡ A.subst σ' →
    E ∣ Δ ⊢[l] t : A.subst σ → E ∣ Δ ⊢[l] t' : A.subst σ' → E ∣ Δ ⊢[l] t ≡ t' : A.subst σ →
    EqSb E Δ (Expr.snoc σ t) (Expr.snoc σ' t') ((A,l) :: Γ) := by
  unfold EqSb
  intro σσ' A; intros
  refine ⟨σσ'.1, σσ'.2.1.snoc A, fun lk => ?_⟩
  cases lk <;> (autosubst; grind)

theorem eqSb_toSb : WfCtx E Γ → E ∣ Γ ⊢[l] A →
    E ∣ Γ ⊢[l] t : A → E ∣ Γ ⊢[l] t' : A → E ∣ Γ ⊢[l] t ≡ t' : A →
    EqSb E Γ t.toSb t'.toSb ((A,l) :: Γ) := by
  intro Γ A t t' tt'
  apply eqSb_snoc (EqSb.refl <| WfSb.id Γ)
  all_goals (try autosubst); grind [EqTp.refl_tp]

theorem wfSb_snoc : WfSb E Δ σ Γ →
    E ∣ Γ ⊢[l] A → E ∣ Δ ⊢[l] A.subst σ → E ∣ Δ ⊢[l] t : A.subst σ →
    WfSb E Δ (Expr.snoc σ t) ((A,l) :: Γ) :=
  fun h A Aσ t => eqSb_snoc (EqSb.refl h) A Aσ Aσ (EqTp.refl_tp Aσ) t t (EqTm.refl_tm t) |>.wf_left

theorem wfSb_toSb : WfCtx E Γ → E ∣ Γ ⊢[l] A → E ∣ Γ ⊢[l] t : A →
    WfSb E Γ t.toSb ((A, l) :: Γ) :=
  fun Γ A t => by unfold WfSb; exact eqSb_toSb Γ A t t (EqTm.refl_tm t)

theorem eqSb_up : EqSb E Δ σ σ' Γ →
    E ∣ Γ ⊢[l] A → E ∣ Δ ⊢[l] A.subst σ → E ∣ Δ ⊢[l] A.subst σ' →
    E ∣ Δ ⊢[l] A.subst σ ≡ A.subst σ' →
    EqSb E ((A.subst σ, l) :: Δ) (Expr.up σ) (Expr.up σ') ((A,l) :: Γ) := by
  unfold EqSb
  intro σσ' A Aσ Aσ' Aσeq
  have ΔAσ := σσ'.1.snoc Aσ
  refine ⟨ΔAσ, σσ'.2.1.snoc A, fun lk => ?_⟩
  cases lk
  · rw [Expr.up_eq_snoc σ, Expr.up_eq_snoc σ']
    repeat any_goals apply And.intro
    · exact autosubst% rename_all.1 Aσ ΔAσ (WfRen.wk ..)
    · exact autosubst% rename_all.1 Aσ' ΔAσ (WfRen.wk ..)
    · exact autosubst% rename_all.2.1 Aσeq ΔAσ (WfRen.wk ..)
    · exact autosubst% WfTm.bvar ΔAσ (Lookup.zero ..)
    · dsimp
      convert WfTm.conv (WfTm.bvar ΔAσ (Lookup.zero ..)) ?_
      exact autosubst% rename_all.2.1 Aσeq ΔAσ (WfRen.wk ..)
    · exact autosubst% EqTm.refl_tm (WfTm.bvar ΔAσ (Lookup.zero ..))
  next lk =>
    have := σσ'.2.2 lk
    repeat any_goals apply And.intro
    · exact autosubst% rename_all.1 this.1 ΔAσ (WfRen.wk ..)
    · exact autosubst% rename_all.1 this.2.1 ΔAσ (WfRen.wk ..)
    · exact autosubst% rename_all.2.1 this.2.2.1 ΔAσ (WfRen.wk ..)
    · convert rename_all.2.2.1 this.2.2.2.1 ΔAσ (WfRen.wk ..) using 1 <;>
        autosubst; rfl
    · convert autosubst% rename_all.2.2.1 this.2.2.2.2.1 ΔAσ (WfRen.wk ..) using 1 <;>
        autosubst; rfl
    · rw [Expr.up_eq_snoc σ, Expr.up_eq_snoc σ']
      convert rename_all.2.2.2 this.2.2.2.2.2 ΔAσ (WfRen.wk ..) using 1 <;>
        (autosubst; try rw [Expr.comp, Function.comp])

theorem wfSb_wk {Γ A l} : WfCtx E Γ → E ∣ Γ ⊢[l] A → WfSb E ((A,l) :: Γ) Expr.wk Γ :=
  fun h h' => WfSb.ofRen (h.snoc h') h (WfRen.wk ..)

theorem wfSb_up : WfSb E Δ σ Γ →
    E ∣ Γ ⊢[l] A → E ∣ Δ ⊢[l] A.subst σ →
    WfSb E ((A.subst σ, l) :: Δ) (Expr.up σ) ((A,l) :: Γ) :=
  fun h A Aσ => eqSb_up (EqSb.refl h) A Aσ Aσ (EqTp.refl_tp Aσ) |>.wf_left

theorem Id_bvar : WfCtx E Γ → E ∣ Γ ⊢[l] A → E ∣ Γ ⊢[l] t : A →
    E ∣ (A, l) :: Γ ⊢[l] .Id (A.subst Expr.wk) (t.subst Expr.wk) (.bvar 0) :=
  fun Γ A t => WfTp.Id' (tp_wk Γ A A) (tm_wk Γ A t) (.bvar (Γ.snoc A) (.zero ..))

theorem wfSb_up_empty (h : WfSb E Δ σ Γ) :
    WfSb E ((.empty, 0) :: Δ) (Expr.up σ) ((.empty, 0) :: Γ) :=
  wfSb_up h (.empty h.wf_cod) (.empty h.wf_dom)

theorem wfSb_up_unit (h : WfSb E Δ σ Γ) :
    WfSb E ((.unit, 0) :: Δ) (Expr.up σ) ((.unit, 0) :: Γ) :=
  wfSb_up h (.unit h.wf_cod) (.unit h.wf_dom)

theorem wfSb_up_bool (h : WfSb E Δ σ Γ) :
    WfSb E ((.bool, 0) :: Δ) (Expr.up σ) ((.bool, 0) :: Γ) :=
  wfSb_up h (.bool h.wf_cod) (.bool h.wf_dom)

theorem wfSb_up_nat (h : WfSb E Δ σ Γ) :
    WfSb E ((.nat, 0) :: Δ) (Expr.up σ) ((.nat, 0) :: Γ) :=
  wfSb_up h (.nat h.wf_cod) (.nat h.wf_dom)

theorem eqSb_up_empty (h : EqSb E Δ σ σ' Γ) :
    EqSb E ((.empty, 0) :: Δ) (Expr.up σ) (Expr.up σ') ((.empty, 0) :: Γ) :=
  eqSb_up h (.empty h.wf_cod) (.empty h.wf_dom) (.empty h.wf_dom) (.refl_tp (.empty h.wf_dom))

theorem eqSb_up_unit (h : EqSb E Δ σ σ' Γ) :
    EqSb E ((.unit, 0) :: Δ) (Expr.up σ) (Expr.up σ') ((.unit, 0) :: Γ) :=
  eqSb_up h (.unit h.wf_cod) (.unit h.wf_dom) (.unit h.wf_dom) (.refl_tp (.unit h.wf_dom))

theorem eqSb_up_bool (h : EqSb E Δ σ σ' Γ) :
    EqSb E ((.bool, 0) :: Δ) (Expr.up σ) (Expr.up σ') ((.bool, 0) :: Γ) :=
  eqSb_up h (.bool h.wf_cod) (.bool h.wf_dom) (.bool h.wf_dom) (.refl_tp (.bool h.wf_dom))

theorem eqSb_up_nat (h : EqSb E Δ σ σ' Γ) :
    EqSb E ((.nat, 0) :: Δ) (Expr.up σ) (Expr.up σ') ((.nat, 0) :: Γ) :=
  eqSb_up h (.nat h.wf_cod) (.nat h.wf_dom) (.nat h.wf_dom) (.refl_tp (.nat h.wf_dom))

attribute [local grind ←] WfCtx.snoc eqSb_up wfSb_up
  wfSb_up_empty wfSb_up_unit wfSb_up_bool wfSb_up_nat
  eqSb_up_empty eqSb_up_unit eqSb_up_bool eqSb_up_nat in
attribute [local grind →] EqSb.wf_left EqSb.wf_right in
attribute [local grind .] -- TODO: fwd or bwd for properties of equality?
  EqTp.refl_tp EqTp.symm_tp EqTp.trans_tp
  EqTm.refl_tm EqTm.symm_tm' EqTm.trans_tm'
  EqSb.refl in
theorem subst_all :
    (∀ {Γ l A}, E ∣ Γ ⊢[l] A →
      (∀ {Δ σ}, WfSb E Δ σ Γ → E ∣ Δ ⊢[l] A.subst σ) ∧
        ∀ {Δ σ σ'}, EqSb E Δ σ σ' Γ → E ∣ Δ ⊢[l] A.subst σ ≡ A.subst σ') ∧
    (∀ {Γ l A B}, E ∣ Γ ⊢[l] A ≡ B →
      ∀ {Δ σ σ'}, EqSb E Δ σ σ' Γ → E ∣ Δ ⊢[l] A.subst σ ≡ B.subst σ') ∧
    (∀ {Γ l A t}, E ∣ Γ ⊢[l] t : A →
      (∀ {Δ σ}, WfSb E Δ σ Γ → E ∣ Δ ⊢[l] t.subst σ : A.subst σ) ∧
        ∀ {Δ σ σ'}, EqSb E Δ σ σ' Γ → E ∣ Δ ⊢[l] t.subst σ ≡ t.subst σ' : A.subst σ) ∧
    (∀ {Γ l A t u}, E ∣ Γ ⊢[l] t ≡ u : A →
      ∀ {Δ σ σ'}, EqSb E Δ σ σ' Γ → E ∣ Δ ⊢[l] t.subst σ ≡ u.subst σ' : A.subst σ) := by
  mutual_induction WfCtx
  all_goals try dsimp
  all_goals try intros
  all_goals try simp only [Expr.subst_toSb_subst, Expr.subst_snoc_toSb_subst, Expr.subst] at *
  case ax p _ Ec _ _ ihA =>
    constructor
    . introv σ
      have := ihA.1 σ
      simp only [Expr.subst_of_isClosed _ p.2.1] at this ⊢
      apply WfTm.ax σ.wf_dom Ec this
    . introv eq
      have := ihA.1 eq.wf_left
      simp [Expr.subst_of_isClosed _ p.2.1] at this ⊢
      apply EqTm.refl_tm <| WfTm.ax eq.wf_dom Ec this
  case bvar => grind [EqSb.lookup, WfSb.lookup]
  case pi' => grind [WfTp.pi', EqTp.cong_pi']
  case sigma' => grind [WfTp.sigma', EqTp.cong_sigma']
  case Id' => grind [WfTp.Id', EqTp.cong_Id]
  case univ => grind [WfSb.wf_dom, EqSb.wf_dom, WfTp.univ]
  case el => grind [WfTp.el, EqTp.cong_el]
  case empty => grind [WfSb.wf_dom, EqSb.wf_dom, WfTp.empty]
  case unit => grind [WfSb.wf_dom, EqSb.wf_dom, WfTp.unit]
  case bool => grind [WfSb.wf_dom, EqSb.wf_dom, WfTp.bool]
  case nat => grind [WfSb.wf_dom, EqSb.wf_dom, WfTp.nat]
  case symm_tp => grind [EqSb.symm]
  case lam' => grind [WfTm.lam', EqTm.cong_lam']
  case app' ihA _ _ _ =>
    constructor
    · grind [WfTm.app']
    · introv σ
      apply EqTm.cong_app' (ihA.1 σ.wf_left) <;> grind
  case pair' => grind [WfTm.pair', EqTm.cong_pair']
  case fst' => grind [WfTm.fst', EqTm.cong_fst']
  case snd' => grind [WfTm.snd', EqTm.cong_snd']
  case refl' => grind [WfTm.refl', EqTm.cong_refl']
  case idRec' A t _ _ _ _ ihA iht ihC _ _ _ =>
    constructor
    · introv σ
      have Γ := σ.wf_cod
      have Δ := σ.wf_dom
      have Aσ := ihA.1 σ
      apply WfTm.idRec' Aσ _ ?C
      case C =>
        apply ihC.1
        convert wfSb_up (wfSb_up σ A Aσ) (Id_bvar Γ A t) _ using 1
        · autosubst
        · exact autosubst% Id_bvar Δ Aσ (iht.1 σ)
      all_goals grind
    · introv σσ'
      have σ := σσ'.wf_left
      have σ' := σσ'.wf_right
      have Γ := σ.wf_cod
      have Δ := σ.wf_dom
      have Aσ := ihA.1 σ
      have Aσ' := ihA.1 σ'
      apply EqTm.cong_idRec' Aσ _ _ ?C
      case C =>
        apply ihC.2
        convert eqSb_up (eqSb_up σσ' A Aσ Aσ' (ihA.2 σσ')) (Id_bvar Γ A t) _ _ _ using 1
        · autosubst
        · exact autosubst% Id_bvar Δ Aσ (iht.1 σ)
        · exact autosubst% WfTp.Id' (tp_wk Δ Aσ Aσ') (tm_wk Δ Aσ (iht.1 σ'))
            (.conv (.bvar (Δ.snoc Aσ) (.zero ..)) (eqTp_wk Δ Aσ (ihA.2 σσ')))
        · have := (eqSb_up σσ' A Aσ Aσ' (ihA.2 σσ')).lookup (.zero ..)
          exact autosubst% EqTp.cong_Id
            (eqTp_wk Δ Aσ (ihA.2 σσ'))
            (eqTm_wk Δ Aσ (iht.2 σσ'))
            (autosubst% this)
      all_goals grind
  case code => grind [WfTm.code, EqTm.cong_code]
  case emptyRec' => grind [WfTp.empty, WfTm.emptyRec', EqTm.cong_emptyRec', WfSb.wf_dom, EqSb.wf_dom]
  case star => grind [WfSb.wf_dom, EqSb.wf_dom, WfTm.star]
  case unitRec' => grind [WfTp.unit, WfTm.unitRec', EqTm.cong_unitRec', WfSb.wf_dom, EqSb.wf_dom]
  case btrue => grind [WfSb.wf_dom, EqSb.wf_dom, WfTm.btrue]
  case bfalse => grind [WfSb.wf_dom, EqSb.wf_dom, WfTm.bfalse]
  case boolRec' => grind [WfTp.bool, WfTm.boolRec', EqTm.cong_boolRec', WfSb.wf_dom, EqSb.wf_dom]
  case zero => grind [WfSb.wf_dom, EqSb.wf_dom, WfTm.zero]
  case succ => grind [WfTm.succ, EqTm.cong_succ]
  case natRec' =>
    rename_i hM _ _ _ ihM ihs ihn ihz
    constructor
    · introv σ
      have hMσ := ihM.1 (wfSb_up_nat σ)
      have hsσ := ihs.1 (wfSb_up (wfSb_up_nat σ) hM hMσ)
      exact WfTm.natRec' hMσ (ihz.1 σ) (autosubst% hsσ) (ihn.1 σ)
    · introv σσ'
      have hMσ := ihM.1 (wfSb_up_nat σσ'.wf_left)
      have hMσ' := ihM.1 (wfSb_up_nat σσ'.wf_right)
      have hM_eq := ihM.2 (eqSb_up_nat σσ')
      have hs_eq := ihs.2 (eqSb_up (eqSb_up_nat σσ') hM hMσ hMσ' hM_eq)
      exact EqTm.cong_natRec' hMσ hM_eq (ihz.2 σσ') (autosubst% hs_eq) (ihn.2 σσ')
  case conv => grind [WfTm.conv, EqTm.conv_eq]
  case cong_emptyRec' => grind [WfTp.empty, EqTm.cong_emptyRec', WfSb.wf_dom, EqSb.wf_dom]
  case cong_unitRec' => grind [WfTp.unit, EqTm.cong_unitRec', WfSb.wf_dom, EqSb.wf_dom]
  case cong_boolRec' => grind [WfTp.bool, EqTm.cong_boolRec', WfSb.wf_dom, EqSb.wf_dom]
  case cong_succ => grind [EqTm.cong_succ]
  case cong_natRec' =>
    rename_i hM _ _ _ _ ihM ihMeq ihs ihn _ _ _ σσ' ihz
    have hMσ := ihM.1 (wfSb_up_nat σσ'.wf_left)
    have hMσ' := ihM.1 (wfSb_up_nat σσ'.wf_right)
    have hM_eq := ihMeq (eqSb_up_nat σσ')
    have hs_eq := ihs (eqSb_up (eqSb_up_nat σσ') hM hMσ hMσ' (ihM.2 (eqSb_up_nat σσ')))
    exact EqTm.cong_natRec' hMσ hM_eq (ihz σσ') (autosubst% hs_eq) (ihn σσ')
  case cong_idRec' A t _ _ _ _ _ ihA iht ihtt' ihC _ _ _ _ _ σσ' _ =>
    -- Note: copy-pasted from above.
    have σ := σσ'.wf_left
    have σ' := σσ'.wf_right
    have Γ := σ.wf_cod
    have Δ := σ.wf_dom
    have Aσ := ihA.1 σ
    have Aσ' := ihA.1 σ'
    apply EqTm.cong_idRec' Aσ _ _ ?C
    case C =>
      apply ihC
      convert eqSb_up (eqSb_up σσ' A Aσ Aσ' (ihA.2 σσ')) (Id_bvar Γ A t) _ _ _ using 1
      · autosubst
      · exact autosubst% Id_bvar Δ Aσ (iht.1 σ)
      · exact autosubst% WfTp.Id' (tp_wk Δ Aσ Aσ') (tm_wk Δ Aσ (iht.1 σ'))
          (.conv (.bvar (Δ.snoc Aσ) (.zero ..)) (eqTp_wk Δ Aσ (ihA.2 σσ')))
      · have := (eqSb_up σσ' A Aσ Aσ' (ihA.2 σσ')).lookup (.zero ..)
        exact autosubst% EqTp.cong_Id
          (eqTp_wk Δ Aσ (ihA.2 σσ'))
          (eqTm_wk Δ Aσ (iht.2 σσ'))
          (autosubst% this)
    all_goals grind
  case app_lam' =>
    apply EqTm.trans_tm' _ (EqTm.app_lam' ..)
    · autosubst; grind [eqSb_snoc, wfSb_snoc]
    · autosubst; grind [eqSb_snoc, wfSb_snoc]
    all_goals grind
  case fst_pair' => apply EqTm.trans_tm' _ (EqTm.fst_pair' ..) <;> grind
  case snd_pair' =>
    apply EqTm.trans_tm' _ (EqTm.snd_pair' ..)
    . grind
    · autosubst; grind [eqSb_snoc, wfSb_snoc]
    all_goals grind
  case idRec_refl' A t _ _ ihA iht ihC _ _ _ σσ' _ =>
    have σ := σσ'.wf_left
    have σ' := σσ'.wf_right
    have Γ := σ.wf_cod
    have Δ := σ.wf_dom
    have Aσ := ihA.1 σ
    have Aσ' := ihA.1 σ'
    have Id := Id_bvar Γ A t
    apply (EqTm.idRec_refl' Aσ _ ?C ..).trans_tm' ?C'
    case C =>
      apply ihC.1
      convert wfSb_up (wfSb_up σ A Aσ) Id _ using 1
      · autosubst
      · exact autosubst% Id_bvar Δ Aσ (iht.1 σ)
    case C' =>
      autosubst; apply ihC.1
      have := wfSb_snoc σ A Aσ (iht.1 σ)
      apply wfSb_snoc this Id
      · exact autosubst% WfTp.Id' Aσ (iht.1 σ) (iht.1 σ)
      · exact autosubst% WfTm.refl' Aσ (iht.1 σ)
    all_goals grind
  case unitRec_star =>
    rename_i ihM _ _ _ σσ' ihr
    have σ := σσ'.wf_left
    apply (EqTm.unitRec_star (ihM.1 (wfSb_up_unit σ)) (ihr.1 σ)).trans_tm' ?_ (ihr.2 σσ')
    have := ihM.1 (wfSb_snoc σ (.unit σ.wf_cod) (.unit σ.wf_dom) (.star σ.wf_dom))
    exact autosubst% this
  case boolRec_btrue =>
    rename_i ihM _ _ _ σσ' iht ihf
    have σ := σσ'.wf_left
    apply (EqTm.boolRec_btrue (ihM.1 (wfSb_up_bool σ)) (iht.1 σ) (ihf.1 σ)).trans_tm' ?_ (iht.2 σσ')
    have := ihM.1 (wfSb_snoc σ (.bool σ.wf_cod) (.bool σ.wf_dom) (.btrue σ.wf_dom))
    exact autosubst% this
  case boolRec_bfalse =>
    rename_i ihM _ _ _ σσ' iht ihf
    have σ := σσ'.wf_left
    apply (EqTm.boolRec_bfalse (ihM.1 (wfSb_up_bool σ)) (iht.1 σ) (ihf.1 σ)).trans_tm' ?_ (ihf.2 σσ')
    have := ihM.1 (wfSb_snoc σ (.bool σ.wf_cod) (.bool σ.wf_dom) (.bfalse σ.wf_dom))
    exact autosubst% this
  case natRec_zero =>
    rename_i hM _ _ ihM ihs _ _ _ σσ' ihz
    have σl := σσ'.wf_left
    have hMσ := ihM.1 (wfSb_up_nat σl)
    have hsσ := ihs.1 (wfSb_up (wfSb_up_nat σl) hM hMσ)
    apply (EqTm.natRec_zero hMσ (ihz.1 σl) (autosubst% hsσ)).trans_tm' ?_ (ihz.2 σσ')
    have := ihM.1 (wfSb_snoc σl (.nat σl.wf_cod) (.nat σl.wf_dom) (.zero σl.wf_dom))
    exact autosubst% this
  case natRec_succ =>
    rename_i Γ M z s n l hM _ _ _ ihM ihs ihn Δ σ σ' σσ' ihz
    have σl := σσ'.wf_left
    have σr := σσ'.wf_right
    have hMσ := ihM.1 (wfSb_up_nat σl)
    have hMσ' := ihM.1 (wfSb_up_nat σr)
    have hM_eq := ihM.2 (eqSb_up_nat σσ')
    have hsσ := ihs.1 (wfSb_up (wfSb_up_nat σl) hM hMσ)
    have hsσ' := ihs.1 (wfSb_up (wfSb_up_nat σr) hM hMσ')
    have hstep := EqTm.natRec_succ hMσ (ihz.1 σl) (autosubst% hsσ) (ihn.1 σl)
    have hsnoc_eq : EqSb E Δ (Expr.snoc (Expr.snoc σ (n.subst σ))
        (.natRec (M.subst (Expr.up σ)) (z.subst σ) (s.subst (Expr.up (Expr.up σ))) (n.subst σ)))
        (Expr.snoc (Expr.snoc σ' (n.subst σ'))
        (.natRec (M.subst (Expr.up σ')) (z.subst σ') (s.subst (Expr.up (Expr.up σ'))) (n.subst σ')))
        ((M, l) :: (.nat, 0) :: Γ) := by
      have hn_eq : EqSb E Δ (Expr.snoc σ (n.subst σ)) (Expr.snoc σ' (n.subst σ')) ((.nat, 0) :: Γ) :=
        eqSb_snoc σσ' (.nat σl.wf_cod) (.nat σl.wf_dom) (.nat σl.wf_dom) (.refl_tp (.nat σl.wf_dom))
          (ihn.1 σl) (ihn.1 σr) (ihn.2 σσ')
      have hrec_l := WfTm.natRec' hMσ (ihz.1 σl) (autosubst% hsσ) (ihn.1 σl)
      have hrec_r := WfTm.natRec' hMσ' (ihz.1 σr) (autosubst% hsσ') (ihn.1 σr)
      have hrec_eq := EqTm.cong_natRec' hMσ hM_eq (ihz.2 σσ')
        (autosubst% (ihs.2 (eqSb_up (eqSb_up_nat σσ') hM hMσ hMσ' hM_eq))) (ihn.2 σσ')
      have hMl := ihM.1 hn_eq.wf_left
      have hMr := ihM.1 hn_eq.wf_right
      have hMeq := ihM.2 hn_eq
      exact eqSb_snoc hn_eq hM hMl hMr hMeq (autosubst% hrec_l) (autosubst% hrec_r) (autosubst% hrec_eq)
    have htp : E ∣ Δ ⊢[l] (M.subst (Expr.up σ)).subst (Expr.succ (n.subst σ)).toSb := by
      have := ihM.1 (wfSb_snoc σl (.nat σl.wf_cod) (.nat σl.wf_dom) (.succ (ihn.1 σl)))
      exact autosubst% this
    have hs_eq := ihs.2 hsnoc_eq
    exact hstep.trans_tm' htp (autosubst% hs_eq)
  case code_el iha _ _ _ eq =>
    have aσ' := iha.1 eq.wf_right
    have := aσ'.le_univMax
    apply (iha.2 eq).trans_tm' (WfTp.univ eq.wf_dom <| by omega)
    apply EqTm.code_el aσ'
  case lam_app' ihA ihB ihf _ _ _ σσ' =>
    apply (ihf.2 σσ').trans_tm' (by grind [WfTp.pi'])
    have := EqTm.lam_app'
      (ihA.1 <| σσ'.wf_right)
      (ihB.1 <| by grind)
      (ihf.1 <| σσ'.wf_right)
    convert this.conv_eq _ using 3 <;> autosubst
    grind [EqTp.cong_pi', EqSb.symm, Expr.up_eq_snoc]
  case pair_fst_snd' =>
    apply EqTm.trans_tm' _ (EqTm.pair_fst_snd' ..) <;>
      grind [WfTp.sigma', EqTm.cong_pair', EqTm.cong_fst', EqTm.cong_snd']
  case symm_tm' => grind [EqTm.conv_eq, EqSb.symm]
  grind_cases

end SubstProof

/-! ## Substitution helper lemmas -/

open SubstProof

theorem WfTp.subst_eq (h : E ∣ Γ ⊢[l] A) (hσσ' : EqSb E Δ σ σ' Γ) :
    E ∣ Δ ⊢[l] A.subst σ ≡ A.subst σ' :=
  subst_all.1 h |>.2 hσσ'

theorem EqTp.subst_eq (h : E ∣ Γ ⊢[l] A ≡ B) (hσσ' : EqSb E Δ σ σ' Γ) :
    E ∣ Δ ⊢[l] A.subst σ ≡ B.subst σ' :=
  subst_all.2.1 h hσσ'

theorem WfTm.subst_eq (h : E ∣ Γ ⊢[l] t : A) (hσσ' : EqSb E Δ σ σ' Γ) :
    E ∣ Δ ⊢[l] t.subst σ ≡ t.subst σ' : A.subst σ :=
  subst_all.2.2.1 h |>.2 hσσ'

theorem EqTm.subst_eq (h : E ∣ Γ ⊢[l] t ≡ u : A) (hσσ' : EqSb E Δ σ σ' Γ) :
    E ∣ Δ ⊢[l] t.subst σ ≡ u.subst σ' : A.subst σ :=
  subst_all.2.2.2 h hσσ'

theorem WfTp.subst (h : E ∣ Γ ⊢[l] A) (hσ : WfSb E Δ σ Γ) : E ∣ Δ ⊢[l] A.subst σ :=
  subst_all.1 h |>.1 hσ

theorem EqTp.subst (h : E ∣ Γ ⊢[l] A ≡ B) (hσ : WfSb E Δ σ Γ) :
    E ∣ Δ ⊢[l] A.subst σ ≡ B.subst σ :=
  h.subst_eq (EqSb.refl hσ)

theorem WfTm.subst (h : E ∣ Γ ⊢[l] t : A) (hσ : WfSb E Δ σ Γ) :
    E ∣ Δ ⊢[l] t.subst σ : A.subst σ :=
  subst_all.2.2.1 h |>.1 hσ

theorem EqTm.subst (h : E ∣ Γ ⊢[l] t ≡ u : A) (hσ : WfSb E Δ σ Γ) :
    E ∣ Δ ⊢[l] t.subst σ ≡ u.subst σ : A.subst σ :=
  h.subst_eq (EqSb.refl hσ)

/-! ## Consequences of substitution -/

namespace WfSb

theorem snoc : WfSb E Δ σ Γ → E ∣ Γ ⊢[l] A → E ∣ Δ ⊢[l] t : A.subst σ →
    WfSb E Δ (Expr.snoc σ t) ((A,l) :: Γ) :=
  fun σ A t => wfSb_snoc σ A (A.subst σ) t

theorem up : WfSb E Δ σ Γ → E ∣ Γ ⊢[l] A →
    WfSb E ((A.subst σ, l) :: Δ) (Expr.up σ) ((A, l) :: Γ) :=
  fun σ A => wfSb_up σ A (A.subst σ)

end WfSb

namespace EqSb

theorem up : EqSb E Δ σ σ' Γ → E ∣ Γ ⊢[l] A →
    EqSb E ((A.subst σ, l) :: Δ) (Expr.up σ) (Expr.up σ') ((A, l) :: Γ) :=
  fun σσ' A => eqSb_up σσ' A (A.subst σσ'.wf_left) (A.subst σσ'.wf_right) (A.subst_eq σσ')

end EqSb

/-- The type of any axiom is closed,
so can be used in any context without weakening. -/
theorem Axioms.Wf.atCtx {c Al} : E.Wf → WfCtx E Γ → E c = some Al → E ∣ Γ ⊢[Al.val.2] Al.val.1 := by
  intro E Γwf Ec
  induction Γ
  . exact E Ec
  . rename_i ih
    rcases Γwf with _ | ⟨Γwf, A⟩
    simpa [Expr.subst_of_isClosed _ Al.2.1] using (ih Γwf).subst (SubstProof.wfSb_wk Γwf A)

end SynthLean

