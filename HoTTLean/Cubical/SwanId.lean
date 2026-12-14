module

public import HoTTLean.Cubical.UnstructuredId

/-!
# Swan's Strict Identity Type (`HoTTLean.Cubical.SwanId`)

Implements Andrew Swan's (2016) / CCHM §9.1 strict cubical identity family over any fibrant
family `A : FibFam.{u} I`, enabling **strict judgmental `J`-computation**
(`reflSubst_jElim : reflInst ≫ jElim = c`) for **every** fibrant motive `C` (including
non-discrete fibrant families such as `Glue` and universes):

1. `Face.ofMonotone` & `Face.andPartial` — constructive representation of every monotone
   `Bool`-valued predicate on `Fin n → K3` as a CCHM `Face n`, giving the conjunction
   `ψ ∧ φ_tube(1)` of a cofibration `ψ` with a partial cofibration defined on `ψ`.
2. `SwanIdElem`, `pshSwanIdFam`, `pull_pshSwanIdFam` — elements `((p, φ), hconst)` consisting
   of a cubical path `p : Path A a₀ a₁` and a cofibration `φ` on which `p` is strictly constant
   at `a₀`, with strict pullback preservation.
3. `pshSwanIdFam_comp`, `fibSwanIdFam`, `fibSwanIdFam_pull`, `fibSwanIdFam_congr` — CCHM Kan
   composition structure on `pshSwanIdFam` whose output cofibration is `ψ ∧ φ_tube(1)`.
4. `swanReflElem` — reflexivity `((constPath a, ⊤), _)` with `cof = Face.top`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Model

namespace Cubical

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe u

/-! ## 1. `Face.ofMonotone` & `Face.andPartial` -/

namespace K3

/-- Canonical cube endomorphism `K ⟶ K` specializing each coordinate `i` according to `ρ i`. -/
def toDM {K : CubeCat} (ρ : Fin K.dim → K3) : K ⟶ K :=
  fun i => match ρ i with
    | .bot => FreeDM.bot
    | .top => FreeDM.top
    | .mid => FreeDM.var i

theorem eval_toDM_mid {K : CubeCat} (ρ : Fin K.dim → K3) (i : Fin K.dim) :
    K3.eval (toDM ρ i) (fun _ => .mid) = ρ i := by
  dsimp only [toDM]
  cases ρ i
  · exact K3.eval_bot _
  · exact K3.eval_var i _
  · exact K3.eval_top _

theorem toDM_comp_of_le {K : CubeCat} {ρ ρ' : Fin K.dim → K3} (hle : ∀ i, K3.le (ρ i) (ρ' i)) :
    toDM ρ' ≫ toDM ρ = toDM ρ' := by
  funext i
  have hi := hle i
  change FreeDM.subst (toDM ρ') (toDM ρ i) = toDM ρ' i
  dsimp only [toDM]
  cases h : ρ i with
  | bot =>
    rw [h] at hi
    cases h' : ρ' i with
    | bot => rfl
    | top => rw [h'] at hi; cases hi
    | mid => rw [h'] at hi; cases hi
  | top =>
    rw [h] at hi
    cases h' : ρ' i with
    | bot => rw [h'] at hi; cases hi
    | top => rfl
    | mid => rw [h'] at hi; cases hi
  | mid => rfl

/-- Every cube morphism `σ : L ⟶ K` factors through `K3.toDM (fun i => K3.eval (σ i) mid)`. -/
theorem subst_toDM_eval_mid {L K : CubeCat} (σ : L ⟶ K) :
    σ ≫ toDM (fun j => K3.eval (σ j) (fun _ => .mid)) = σ := by
  funext i
  change FreeDM.subst σ (toDM (fun j => K3.eval (σ j) (fun _ => .mid)) i) = σ i
  dsimp only [toDM]
  cases h : K3.eval (σ i) (fun _ => .mid) with
  | bot => exact ((K3.eq_bot_and_top_of_eval_mid (σ i)).1 h).symm
  | top => exact ((K3.eq_bot_and_top_of_eval_mid (σ i)).2 h).symm
  | mid => rfl

end K3

namespace Face

/-- Characteristic face formula of a `K3`-valuation `ρ : Fin n → K3`:
    holds at `ρ'` iff `∀ i, K3.le (ρ i) (ρ' i)`. -/
def ofK3 {n : Nat} (ρ : Fin n → K3) : Face n :=
  (List.finRange n).foldl (fun acc i =>
    match ρ i with
    | .bot => Face.and acc (Face.eq0 (FreeDM.var i))
    | .top => Face.and acc (Face.eq1 (FreeDM.var i))
    | .mid => acc) Face.top

private theorem ofK3_foldl {n : Nat} (ρ ρ' : Fin n → K3) (l : List (Fin n)) (init : Face n) :
    (l.foldl (fun acc i =>
      match ρ i with
      | .bot => Face.and acc (Face.eq0 (FreeDM.var i))
      | .top => Face.and acc (Face.eq1 (FreeDM.var i))
      | .mid => acc) init).1 ρ' = true ↔
      init.1 ρ' = true ∧ ∀ i ∈ l, K3.le (ρ i) (ρ' i) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    cases h : ρ a with
    | bot =>
      simp only [Face.and, Face.eq0, Bool.and_eq_true, decide_eq_true_eq, K3.eval_var]
      constructor
      · rintro ⟨⟨hi, ha⟩, ht⟩
        refine ⟨hi, fun i hmem => ?_⟩
        rcases hmem with rfl | hmem
        · rw [h, ha]; exact K3.le_refl .bot
        · exact ht i hmem
      · rintro ⟨hi, hall⟩
        refine ⟨⟨hi, ?_⟩, fun i hmem => hall i (Or.inr hmem)⟩
        have ha := hall a (Or.inl rfl); rw [h] at ha
        cases h' : ρ' a with
        | bot => rfl
        | mid => rw [h'] at ha; cases ha
        | top => rw [h'] at ha; cases ha
    | top =>
      simp only [Face.and, Face.eq1, Bool.and_eq_true, decide_eq_true_eq, K3.eval_var]
      constructor
      · rintro ⟨⟨hi, ha⟩, ht⟩
        refine ⟨hi, fun i hmem => ?_⟩
        rcases hmem with rfl | hmem
        · rw [h, ha]; exact K3.le_refl .top
        · exact ht i hmem
      · rintro ⟨hi, hall⟩
        refine ⟨⟨hi, ?_⟩, fun i hmem => hall i (Or.inr hmem)⟩
        have ha := hall a (Or.inl rfl); rw [h] at ha
        cases h' : ρ' a with
        | bot => rw [h'] at ha; cases ha
        | mid => rw [h'] at ha; cases ha
        | top => rfl
    | mid =>
      constructor
      · rintro ⟨hi, ht⟩
        refine ⟨hi, fun i hmem => ?_⟩
        rcases hmem with rfl | hmem
        · rw [h]; exact K3.mid_le _
        · exact ht i hmem
      · rintro ⟨hi, hall⟩
        exact ⟨hi, fun i hmem => hall i (Or.inr hmem)⟩

theorem ofK3_val_iff {n : Nat} (ρ ρ' : Fin n → K3) :
    (ofK3 ρ).1 ρ' = true ↔ ∀ i, K3.le (ρ i) (ρ' i) := by
  unfold ofK3
  rw [ofK3_foldl]
  simp [Face.top, List.mem_finRange]

/-- Finite enumeration of all `K3`-valuations `Fin n → K3`. -/
def allK3Vecs : (n : Nat) → List (Fin n → K3)
  | 0 => [Fin.elim0]
  | n + 1 =>
    let prev := allK3Vecs n
    (prev.map (Fin.cons .bot)) ++ (prev.map (Fin.cons .top)) ++ (prev.map (Fin.cons .mid))

theorem mem_allK3Vecs {n : Nat} (ρ : Fin n → K3) : ρ ∈ allK3Vecs n := by
  induction n with
  | zero =>
    simp only [allK3Vecs, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ n ih =>
    have htail : (fun i : Fin n => ρ i.succ) ∈ allK3Vecs n := ih _
    have hcons : Fin.cons (ρ 0) (fun i : Fin n => ρ i.succ) = ρ := Fin.cons_self_tail ρ
    rw [← hcons]
    dsimp only [allK3Vecs]
    cases ρ 0 <;> simp only [List.mem_append, List.mem_map]
    · exact Or.inl (Or.inl ⟨fun i : Fin n => ρ i.succ, htail, rfl⟩)
    · exact Or.inr ⟨fun i : Fin n => ρ i.succ, htail, rfl⟩
    · exact Or.inl (Or.inr ⟨fun i : Fin n => ρ i.succ, htail, rfl⟩)

private theorem or_foldl_val_iff {n : Nat} (l : List (Face n)) (init : Face n) (ρ : Fin n → K3) :
    (l.foldl Face.or init).1 ρ = true ↔ init.1 ρ = true ∨ ∃ φ ∈ l, φ.1 ρ = true := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, Face.or, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((hi | ha) | ⟨φ, hmem, hφ⟩)
      · exact Or.inl hi
      · exact Or.inr ⟨a, Or.inl rfl, ha⟩
      · exact Or.inr ⟨φ, Or.inr hmem, hφ⟩
    · rintro (hi | ⟨φ, rfl | hmem, hφ⟩)
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hφ)
      · exact Or.inr ⟨φ, hmem, hφ⟩

/-- Every `K3`-monotone `Bool`-valued predicate on `Fin n → K3` is a CCHM `Face n`. -/
def ofMonotone {n : Nat} (F : (Fin n → K3) → Bool)
    (_hmono : ∀ ρ ρ', (∀ i, K3.le (ρ i) (ρ' i)) → F ρ = true → F ρ' = true) : Face n :=
  ((allK3Vecs n).filter (fun ρ => F ρ)).map ofK3 |>.foldl Face.or Face.bot

theorem ofMonotone_val {n : Nat} (F : (Fin n → K3) → Bool)
    (hmono : ∀ ρ ρ', (∀ i, K3.le (ρ i) (ρ' i)) → F ρ = true → F ρ' = true)
    (ρ : Fin n → K3) :
    (ofMonotone F hmono).1 ρ = F ρ := by
  apply Bool.eq_iff_iff.mpr
  unfold ofMonotone
  rw [or_foldl_val_iff]
  simp only [Face.bot, Bool.false_eq_true, false_or, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨_, ⟨ρ₀, ⟨_, hF⟩, rfl⟩, hle⟩
    exact hmono ρ₀ ρ ((ofK3_val_iff ρ₀ ρ).mp hle) hF
  · intro hF
    exact ⟨ofK3 ρ, ⟨ρ, ⟨mem_allK3Vecs ρ, hF⟩, rfl⟩,
      (ofK3_val_iff ρ ρ).mpr (fun i => K3.le_refl _)⟩

/-- Conjunction `ψ ∧ f` of a face `ψ : Face K.dim` with a natural partial face `f` defined on `ψ`. -/
def andPartial {K : CubeCat} (ψ : Face K.dim)
    (f : ∀ {L : CubeCat} (τ : L ⟶ K), ψ.holds τ → Face L.dim)
    (hnat : ∀ {M L : CubeCat} (h : M ⟶ L) (τ : L ⟶ K) (hτ : ψ.holds τ),
      Face.subst h (f τ hτ) = f (h ≫ τ) (Face.holds_comp h hτ)) : Face K.dim :=
  ofMonotone
    (fun ρ =>
      if h : ψ.1 ρ = true then
        have hholds : ψ.holds (K3.toDM ρ : K ⟶ K) := by
          rw [Face.holds, Face.eq_top_iff_mid]
          change ψ.1 (fun i => K3.eval (K3.toDM ρ i) (fun _ => .mid)) = true
          have heq : (fun i => K3.eval (K3.toDM ρ i) (fun _ => .mid)) = ρ :=
            funext (K3.eval_toDM_mid ρ)
          rw [heq]; exact h
        (f (K3.toDM ρ : K ⟶ K) hholds).1 (fun _ => .mid)
      else false)
    (fun ρ ρ' hle hval => by
      split_ifs at hval with hψ
      have hholds : ψ.holds (K3.toDM ρ : K ⟶ K) := by
        rw [Face.holds, Face.eq_top_iff_mid]
        change ψ.1 (fun i => K3.eval (K3.toDM ρ i) (fun _ => .mid)) = true
        rw [show (fun i => K3.eval (K3.toDM ρ i) (fun _ => .mid)) = ρ from
          funext (K3.eval_toDM_mid ρ)]
        exact hψ
      have hcomp : (K3.toDM ρ' : K ⟶ K) ≫ (K3.toDM ρ : K ⟶ K) = (K3.toDM ρ' : K ⟶ K) :=
        K3.toDM_comp_of_le hle
      have hholds' : ψ.holds (K3.toDM ρ' : K ⟶ K) := by
        rw [← hcomp]; exact Face.holds_comp (K3.toDM ρ' : K ⟶ K) hholds
      have hψ' : ψ.1 ρ' = true := by
        rw [Face.holds, Face.eq_top_iff_mid] at hholds'
        change ψ.1 (fun i => K3.eval (K3.toDM ρ' i) (fun _ => .mid)) = true at hholds'
        rwa [show (fun i => K3.eval (K3.toDM ρ' i) (fun _ => .mid)) = ρ' from
          funext (K3.eval_toDM_mid ρ')] at hholds'
      simp only [hψ', ↓reduceDIte]
      have htop : f (K3.toDM ρ : K ⟶ K) hholds = Face.top :=
        (Face.eq_top_iff_mid _).mpr hval
      have hsub := hnat (K3.toDM ρ' : K ⟶ K) (K3.toDM ρ : K ⟶ K) hholds
      rw [htop] at hsub
      have htop' : f (K3.toDM ρ' : K ⟶ K) hholds' = Face.top := by
        have h1 : f ((K3.toDM ρ' : K ⟶ K) ≫ (K3.toDM ρ : K ⟶ K))
            (Face.holds_comp (K3.toDM ρ' : K ⟶ K) hholds) = Face.top :=
          hsub.symm.trans (by ext _; rfl)
        exact Eq.trans (by congr 1; exact hcomp.symm) h1
      rw [htop']; rfl)

theorem holds_andPartial_iff {K L : CubeCat} (ψ : Face K.dim)
    (f : ∀ {M : CubeCat} (τ : M ⟶ K), ψ.holds τ → Face M.dim)
    (hnat : ∀ {M' M : CubeCat} (h : M' ⟶ M) (τ : M ⟶ K) (hτ : ψ.holds τ),
      Face.subst h (f τ hτ) = f (h ≫ τ) (Face.holds_comp h hτ))
    (σ : L ⟶ K) :
    (andPartial ψ f hnat).holds σ ↔ ∃ hσ : ψ.holds σ, (f σ hσ).holds (𝟙 L) := by
  let ρ : Fin K.dim → K3 := fun i => K3.eval (σ i) (fun _ => .mid)
  have hfac : σ ≫ (K3.toDM ρ : K ⟶ K) = σ := K3.subst_toDM_eval_mid σ
  have hρ_id : (K3.toDM ρ : K ⟶ K) ≫ (K3.toDM ρ : K ⟶ K) = (K3.toDM ρ : K ⟶ K) :=
    K3.toDM_comp_of_le (fun _ => K3.le_refl _)
  have hψ_iff : ψ.holds σ ↔ ψ.1 ρ = true := by
    rw [Face.holds, Face.eq_top_iff_mid]; rfl
  rw [Face.holds, Face.eq_top_iff_mid]
  change (andPartial ψ f hnat).1 ρ = true ↔ _
  unfold andPartial
  rw [ofMonotone_val]
  by_cases hψ : ψ.1 ρ = true
  · have hσ : ψ.holds σ := hψ_iff.mpr hψ
    have hρ : ψ.holds (K3.toDM ρ : K ⟶ K) := by
      rw [Face.holds, Face.eq_top_iff_mid]
      change ψ.1 (fun i => K3.eval (K3.toDM ρ i) (fun _ => .mid)) = true
      rw [show (fun i => K3.eval (K3.toDM ρ i) (fun _ => .mid)) = ρ from
        funext (K3.eval_toDM_mid ρ)]
      exact hψ
    simp only [hψ, ↓reduceDIte]
    have hpull : Face.subst σ (f (K3.toDM ρ : K ⟶ K) hρ) = f σ hσ := by
      have h1 := hnat σ (K3.toDM ρ : K ⟶ K) hρ
      rw [h1]; congr 1
    have hself : Face.subst (K3.toDM ρ : K ⟶ K) (f (K3.toDM ρ : K ⟶ K) hρ) =
        f (K3.toDM ρ : K ⟶ K) hρ := by
      have h1 := hnat (K3.toDM ρ : K ⟶ K) (K3.toDM ρ : K ⟶ K) hρ
      rw [h1]; congr 1
    have hval_eq : (f σ hσ).1 (fun _ => .mid) = (f (K3.toDM ρ : K ⟶ K) hρ).1 (fun _ => .mid) := by
      rw [← hpull]
      change (f (K3.toDM ρ : K ⟶ K) hρ).1 ρ = _
      have h2 := congrArg (fun φ : Face K.dim => φ.1 (fun _ => .mid)) hself
      dsimp only [Face.subst] at h2
      rwa [show (fun i => K3.eval (K3.toDM ρ i) (fun _ => .mid)) = ρ from
        funext (K3.eval_toDM_mid ρ)] at h2
    have hidL : Face.subst (𝟙 L) (f σ hσ) = f σ hσ := Face.subst_id _
    constructor
    · intro h
      refine ⟨hσ, ?_⟩
      rw [Face.holds, hidL, Face.eq_top_iff_mid, hval_eq]
      exact h
    · rintro ⟨_, h⟩
      rw [Face.holds, hidL, Face.eq_top_iff_mid, hval_eq] at h
      exact h
  · simp only [hψ, ↓reduceDIte, Bool.false_eq_true, false_iff, not_exists]
    intro hσ
    exact False.elim (hψ (hψ_iff.mp hσ))

theorem subst_andPartial {K L : CubeCat} (σ : L ⟶ K) (ψ : Face K.dim)
    (f : ∀ {M : CubeCat} (τ : M ⟶ K), ψ.holds τ → Face M.dim)
    (hnat : ∀ {M' M : CubeCat} (h : M' ⟶ M) (τ : M ⟶ K) (hτ : ψ.holds τ),
      Face.subst h (f τ hτ) = f (h ≫ τ) (Face.holds_comp h hτ)) :
    Face.subst σ (andPartial ψ f hnat) =
      andPartial (Face.subst σ ψ)
        (fun τ hτ => f (τ ≫ σ) ((Face.holds_subst_iff ψ σ τ).mp hτ))
        (fun h τ hτ => hnat h (τ ≫ σ) ((Face.holds_subst_iff ψ σ τ).mp hτ)) := by
  ext ρ
  apply Bool.eq_iff_iff.mpr
  have h1 : (Face.subst σ (andPartial ψ f hnat)).1 ρ = true ↔
      (Face.subst σ (andPartial ψ f hnat)).holds (K3.toDM ρ : L ⟶ L) := by
    rw [Face.holds, Face.eq_top_iff_mid]
    change _ ↔ (Face.subst σ (andPartial ψ f hnat)).1 (fun i => K3.eval (K3.toDM ρ i) (fun _ => .mid)) = true
    rw [show (fun i => K3.eval (K3.toDM ρ i) (fun _ => .mid)) = ρ from funext (K3.eval_toDM_mid ρ)]
  have h2 : (andPartial (Face.subst σ ψ)
        (fun τ hτ => f (τ ≫ σ) ((Face.holds_subst_iff ψ σ τ).mp hτ))
        (fun h τ hτ => hnat h (τ ≫ σ) ((Face.holds_subst_iff ψ σ τ).mp hτ))).1 ρ = true ↔
      (andPartial (Face.subst σ ψ)
        (fun τ hτ => f (τ ≫ σ) ((Face.holds_subst_iff ψ σ τ).mp hτ))
        (fun h τ hτ => hnat h (τ ≫ σ) ((Face.holds_subst_iff ψ σ τ).mp hτ))).holds (K3.toDM ρ : L ⟶ L) := by
    rw [Face.holds, Face.eq_top_iff_mid]
    change _ ↔ (andPartial (Face.subst σ ψ)
        (fun τ hτ => f (τ ≫ σ) ((Face.holds_subst_iff ψ σ τ).mp hτ))
        (fun h τ hτ => hnat h (τ ≫ σ) ((Face.holds_subst_iff ψ σ τ).mp hτ))).1
      (fun i => K3.eval (K3.toDM ρ i) (fun _ => .mid)) = true
    rw [show (fun i => K3.eval (K3.toDM ρ i) (fun _ => .mid)) = ρ from funext (K3.eval_toDM_mid ρ)]
  rw [h1, h2, Face.holds_subst_iff, holds_andPartial_iff, holds_andPartial_iff]
  constructor
  · rintro ⟨hψ, hf⟩
    exact ⟨(Face.holds_subst_iff ψ σ (K3.toDM ρ : L ⟶ L)).mpr hψ, hf⟩
  · rintro ⟨hψ, hf⟩
    exact ⟨(Face.holds_subst_iff ψ σ (K3.toDM ρ : L ⟶ L)).mp hψ, hf⟩

theorem subst_andPartial_of_holds {K L : CubeCat} (σ : L ⟶ K) (ψ : Face K.dim)
    (f : ∀ {M : CubeCat} (τ : M ⟶ K), ψ.holds τ → Face M.dim)
    (hnat : ∀ {M' M : CubeCat} (h : M' ⟶ M) (τ : M ⟶ K) (hτ : ψ.holds τ),
      Face.subst h (f τ hτ) = f (h ≫ τ) (Face.holds_comp h hτ))
    (hσ : ψ.holds σ) :
    Face.subst σ (andPartial ψ f hnat) = f σ hσ := by
  ext ρ
  apply Bool.eq_iff_iff.mpr
  have h1 : (Face.subst σ (andPartial ψ f hnat)).1 ρ = true ↔
      (andPartial ψ f hnat).holds ((K3.toDM ρ : L ⟶ L) ≫ σ) := by
    rw [← Face.holds_subst_iff, Face.holds, Face.eq_top_iff_mid]
    change _ ↔ (Face.subst σ (andPartial ψ f hnat)).1 (fun i => K3.eval (K3.toDM ρ i) (fun _ => .mid)) = true
    rw [show (fun i => K3.eval (K3.toDM ρ i) (fun _ => .mid)) = ρ from funext (K3.eval_toDM_mid ρ)]
  have h2 : (f σ hσ).1 ρ = true ↔ (f ((K3.toDM ρ : L ⟶ L) ≫ σ) (Face.holds_comp _ hσ)).holds (𝟙 L) := by
    rw [← hnat (K3.toDM ρ : L ⟶ L) σ hσ, Face.holds, Face.eq_top_iff_mid]
    have hid : Face.subst (𝟙 L) (Face.subst (K3.toDM ρ : L ⟶ L) (f σ hσ)) =
        Face.subst (K3.toDM ρ : L ⟶ L) (f σ hσ) := Face.subst_id _
    rw [hid]
    change _ ↔ (f σ hσ).1 (fun i => K3.eval (K3.toDM ρ i) (fun _ => .mid)) = true
    rw [show (fun i => K3.eval (K3.toDM ρ i) (fun _ => .mid)) = ρ from funext (K3.eval_toDM_mid ρ)]
  rw [h1, h2, holds_andPartial_iff]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Face.holds_comp _ hσ, h⟩⟩

end Face

/-! ## 2. Swan's Strict Identity Family `pshSwanIdFam` & Kan Composition -/

/-- An element of Swan's identity type `SwanId A a₀ a₁` at `g : J ⟶ I`:
    a pair `(path, cof)` of a cubical path `path : Path A a₀ a₁` at `g` and a cofibration
    `cof : Face J.dim` on which `path` is strictly constant at `a₀`.
    Defined as a `Subtype` so that `pull_pshSwanIdFam` holds as a strict equality of `HSFam`s. -/
abbrev SwanIdElem {I : CubeCat} (A : HSFam.{u} I) (a₀ a₁ : A.fiber (𝟙 I))
    {J : CubeCat} (g : J ⟶ I) : Type u :=
  { x : (pshPathFam A a₀ a₁).fiber g × Face J.dim //
    ∀ {K : CubeCat} (σ : K ⟶ J), x.2.holds σ →
      HEq (A.restr (cubeLift σ) (CubeCat.wk J ≫ g) x.1.1)
        (A.restr (CubeCat.wk K ≫ σ ≫ g) (𝟙 I) a₀) }

namespace SwanIdElem

theorem ext {I J : CubeCat} {A : HSFam.{u} I} {a₀ a₁ : A.fiber (𝟙 I)} {g : J ⟶ I}
    {x y : SwanIdElem A a₀ a₁ g}
    (hpath : x.1.1.1 = y.1.1.1) (hcof : x.1.2 = y.1.2) : x = y := by
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext hpath
  · exact hcof

/-- On `x.1.2`, the two endpoints `a₀` and `a₁` are strictly equal! -/
theorem endpoints_eq_of_holds {I J K : CubeCat} {A : HSFam.{u} I} {a₀ a₁ : A.fiber (𝟙 I)}
    {g : J ⟶ I} (x : SwanIdElem A a₀ a₁ g) {σ : K ⟶ J} (hσ : x.1.2.holds σ) :
    A.restr (σ ≫ g) (𝟙 I) a₁ = A.restr (σ ≫ g) (𝟙 I) a₀ := by
  have hline := x.2 σ hσ
  have hf1 : HEq (A.restr (CubeCat.face1 K) (cubeLift σ ≫ CubeCat.wk J ≫ g)
      (A.restr (cubeLift σ) (CubeCat.wk J ≫ g) x.1.1.1))
      (A.restr (CubeCat.face1 K) (CubeCat.wk K ≫ σ ≫ g)
        (A.restr (CubeCat.wk K ≫ σ ≫ g) (𝟙 I) a₀)) := by
    have heq : cubeLift σ ≫ CubeCat.wk J ≫ g = CubeCat.wk K ≫ σ ≫ g := by
      rw [← Category.assoc, cubeLift_wk, Category.assoc]
    have haux : ∀ (h₁ h₂ : CubeCat.prod K CubeCat.one ⟶ I) (hh : h₁ = h₂)
        (p₁ : A.fiber h₁) (p₂ : A.fiber h₂), HEq p₁ p₂ →
        HEq (A.restr (CubeCat.face1 K) h₁ p₁) (A.restr (CubeCat.face1 K) h₂ p₂) := by
      rintro _ _ rfl _ _ hp; cases hp; rfl
    exact haux _ _ heq _ _ hline
  have hl : HEq (A.restr (CubeCat.face1 K) (cubeLift σ ≫ CubeCat.wk J ≫ g)
      (A.restr (cubeLift σ) (CubeCat.wk J ≫ g) x.1.1.1))
      (A.restr (σ ≫ g) (𝟙 I) a₁) := by
    refine (heq_of_eq (A.restr_comp (CubeCat.face1 K) (cubeLift σ) (CubeCat.wk J ≫ g) x.1.1.1).symm).trans ?_
    have hface : CubeCat.face1 K ≫ cubeLift σ = σ ≫ CubeCat.face1 J := by
      apply CubeCat.prod_hom_ext
      · change (CubeCat.face1 K ≫ cubeLift σ) ≫ CubeCat.wk J = (σ ≫ CubeCat.face1 J) ≫ CubeCat.wk J
        rw [Category.assoc, cubeLift_wk, ← Category.assoc, CubeCat.face1_wk, Category.id_comp,
          Category.assoc, CubeCat.face1_wk, Category.comp_id]
      · dsimp only [CubeCat.face1, cubeLift]
        rw [Category.assoc, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd, CubeCat.pair_snd]
        rfl
    refine (A.restr_heq_of_eq hface (CubeCat.wk J ≫ g) x.1.1.1).trans ?_
    refine (heq_of_eq (A.restr_comp σ (CubeCat.face1 J) (CubeCat.wk J ≫ g) x.1.1.1)).trans ?_
    have h1 := x.1.1.2.2
    have haux2 : ∀ (h₁ h₂ : J ⟶ I) (hh : h₁ = h₂) (p₁ : A.fiber h₁) (p₂ : A.fiber h₂),
        HEq p₁ p₂ → HEq (A.restr σ h₁ p₁) (A.restr σ h₂ p₂) := by
      rintro _ _ rfl _ _ hp; cases hp; rfl
    have h1' : HEq (A.restr σ (CubeCat.face1 J ≫ CubeCat.wk J ≫ g)
        (A.restr (CubeCat.face1 J) (CubeCat.wk J ≫ g) x.1.1.1))
        (A.restr σ (g ≫ 𝟙 I) (A.restr g (𝟙 I) a₁)) :=
      haux2 _ _ (by rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp, Category.comp_id]) _ _ h1
    exact h1'.trans (heq_of_eq (A.restr_comp σ g (𝟙 I) a₁).symm)
  have hr : HEq (A.restr (CubeCat.face1 K) (CubeCat.wk K ≫ σ ≫ g)
      (A.restr (CubeCat.wk K ≫ σ ≫ g) (𝟙 I) a₀))
      (A.restr (σ ≫ g) (𝟙 I) a₀) := by
    refine (heq_of_eq (A.restr_comp (CubeCat.face1 K) (CubeCat.wk K ≫ σ ≫ g) (𝟙 I) a₀).symm).trans ?_
    exact A.restr_heq_of_eq (by rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp]) (𝟙 I) a₀
  exact eq_of_heq (hl.symm.trans (hf1.trans hr))

end SwanIdElem

/-- Hofmann–Streicher presheaf family `pshSwanIdFam A a₀ a₁ : HSFam.{u} I`. -/
def pshSwanIdFam {I : CubeCat} (A : HSFam.{u} I) (a₀ a₁ : A.fiber (𝟙 I)) : HSFam.{u} I where
  fiber g := SwanIdElem A a₀ a₁ g
  restr {K J} f g x :=
    ⟨((pshPathFam A a₀ a₁).restr f g x.1.1, Face.subst f x.1.2), fun {L} σ hσ => by
      have hfσ : x.1.2.holds (σ ≫ f) := (Face.holds_subst_iff x.1.2 f σ).mp hσ
      have hbase := x.2 (σ ≫ f) hfσ
      have hl : HEq (A.restr (cubeLift σ) (CubeCat.wk K ≫ f ≫ g)
          ((pshPathFam A a₀ a₁).restr f g x.1.1).1)
          (A.restr (cubeLift (σ ≫ f)) (CubeCat.wk J ≫ g) x.1.1.1) := by
        dsimp only [pshPathFam]
        have hcast : ∀ (h₁ h₂ : CubeCat.prod K CubeCat.one ⟶ I) (hh : h₁ = h₂) (p : A.fiber h₁),
            HEq (A.restr (cubeLift σ) h₂ (cast (congrArg A.fiber hh) p))
              (A.restr (cubeLift σ) h₁ p) := by
          rintro _ _ rfl _; rfl
        have hwk : cubeLift f ≫ CubeCat.wk J ≫ g = CubeCat.wk K ≫ f ≫ g := by
          rw [← Category.assoc, cubeLift_wk, Category.assoc]
        refine (hcast (cubeLift f ≫ CubeCat.wk J ≫ g) (CubeCat.wk K ≫ f ≫ g) hwk _).trans ?_
        refine (heq_of_eq (A.restr_comp (cubeLift σ) (cubeLift f) (CubeCat.wk J ≫ g) x.1.1.1).symm).trans ?_
        exact A.restr_heq_of_eq (cubeLift_comp σ f).symm (CubeCat.wk J ≫ g) x.1.1.1
      exact hl.trans hbase⟩
  restr_id g x := SwanIdElem.ext (congrArg Subtype.val ((pshPathFam A a₀ a₁).restr_id g x.1.1))
    (Face.subst_id x.1.2)
  restr_comp h f g x :=
    SwanIdElem.ext (congrArg Subtype.val ((pshPathFam A a₀ a₁).restr_comp h f g x.1.1))
      (Face.subst_comp h f x.1.2).symm

/-- Canonical reflexivity element `((constPath a, ⊤), _)` in `pshSwanIdFam A a a` at `𝟙 I`. -/
def swanReflElem {I : CubeCat} (A : HSFam.{u} I) (a : A.fiber (𝟙 I)) :
    SwanIdElem A a a (𝟙 I) :=
  ⟨(⟨A.restr (CubeCat.wk I) (𝟙 I) a,
      (heq_of_eq (A.restr_comp (CubeCat.face0 I) (CubeCat.wk I) (𝟙 I) a).symm).trans
        (A.restr_heq_of_eq (CubeCat.face0_wk I) (𝟙 I) a),
      (heq_of_eq (A.restr_comp (CubeCat.face1 I) (CubeCat.wk I) (𝟙 I) a).symm).trans
        (A.restr_heq_of_eq (CubeCat.face1_wk I) (𝟙 I) a)⟩,
    Face.top),
   fun {K} σ _ => by
     refine (heq_of_eq (A.restr_comp (cubeLift σ) (CubeCat.wk I) (𝟙 I) a).symm).trans ?_
     exact A.restr_heq_of_eq (by rw [cubeLift_wk, Category.comp_id]) (𝟙 I) a⟩

/-- Helper: under `pull_pshPathFam`, the constancy predicate of `SwanIdElem` is equivalent
    before and after pulling back `A` along `σ : K ⟶ I`. -/
private theorem swanIdPred_pull_iff {K I J : CubeCat} (σ : K ⟶ I) (A : HSFam.{u} I)
    (a₀ a₁ : A.fiber (𝟙 I)) (g : J ⟶ K)
    (x₁ : ((pshPathFam A a₀ a₁).pull σ).fiber g × Face J.dim)
    (x₂ : (pshPathFam (A.pull σ) (A.restr σ (𝟙 I) a₀) (A.restr σ (𝟙 I) a₁)).fiber g × Face J.dim)
    (hx : HEq x₁ x₂) :
    (∀ {M : CubeCat} (τ : M ⟶ J), x₁.2.holds τ →
      HEq (A.restr (cubeLift τ) (CubeCat.wk J ≫ g ≫ σ) x₁.1.1)
        (A.restr (CubeCat.wk M ≫ τ ≫ g ≫ σ) (𝟙 I) a₀)) ↔
    (∀ {M : CubeCat} (τ : M ⟶ J), x₂.2.holds τ →
      HEq ((A.pull σ).restr (cubeLift τ) (CubeCat.wk J ≫ g) x₂.1.1)
        ((A.pull σ).restr (CubeCat.wk M ≫ τ ≫ g) (𝟙 K) (A.restr σ (𝟙 I) a₀))) := by
  have hpf : ((pshPathFam A a₀ a₁).pull σ).fiber g =
      (pshPathFam (A.pull σ) (A.restr σ (𝟙 I) a₀) (A.restr σ (𝟙 I) a₁)).fiber g := by
    rw [pull_pshPathFam]
  have hprod_heq : ∀ {α β : Type u} (hαβ : α = β) {a : α} {b : β} {φ₁ φ₂ : Face J.dim},
      HEq (a, φ₁) (b, φ₂) → HEq a b ∧ φ₁ = φ₂ := by
    rintro α _ rfl _ _ _ _ h; cases h; exact ⟨HEq.rfl, rfl⟩
  rcases x₁ with ⟨p₁, φ₁⟩; rcases x₂ with ⟨p₂, φ₂⟩
  obtain ⟨hp_heq, rfl⟩ := hprod_heq hpf hx
  have hp1_eq : p₁.1 = p₂.1 := by
    have hsub_val : ∀ {α : Type u} {P₁ P₂ : α → Prop} (hP : P₁ = P₂)
        (u₁ : Subtype P₁) (u₂ : Subtype P₂), HEq u₁ u₂ → u₁.1 = u₂.1 := by
      rintro _ _ _ rfl _ _ h; cases h; rfl
    have hP : (fun p : A.fiber (CubeCat.wk J ≫ g ≫ σ) =>
          HEq (A.restr (CubeCat.face0 J) (CubeCat.wk J ≫ g ≫ σ) p) (A.restr (g ≫ σ) (𝟙 I) a₀) ∧
          HEq (A.restr (CubeCat.face1 J) (CubeCat.wk J ≫ g ≫ σ) p) (A.restr (g ≫ σ) (𝟙 I) a₁)) =
        (fun p : (A.pull σ).fiber (CubeCat.wk J ≫ g) =>
          HEq ((A.pull σ).restr (CubeCat.face0 J) (CubeCat.wk J ≫ g) p)
            ((A.pull σ).restr g (𝟙 K) (A.restr σ (𝟙 I) a₀)) ∧
          HEq ((A.pull σ).restr (CubeCat.face1 J) (CubeCat.wk J ≫ g) p)
            ((A.pull σ).restr g (𝟙 K) (A.restr σ (𝟙 I) a₁))) := by
      funext p
      have h0 : A.restr (g ≫ σ) (𝟙 I) a₀ = (A.pull σ).restr g (𝟙 K) (A.restr σ (𝟙 I) a₀) :=
        A.restr_comp g σ (𝟙 I) a₀
      have h1 : A.restr (g ≫ σ) (𝟙 I) a₁ = (A.pull σ).restr g (𝟙 K) (A.restr σ (𝟙 I) a₁) :=
        A.restr_comp g σ (𝟙 I) a₁
      exact congrArg₂ And
        (propext ⟨fun h => h.trans (heq_of_eq h0), fun h => h.trans (heq_of_eq h0.symm)⟩)
        (propext ⟨fun h => h.trans (heq_of_eq h1), fun h => h.trans (heq_of_eq h1.symm)⟩)
    exact hsub_val hP p₁ p₂ hp_heq
  constructor <;> intro h M τ hτ
  · have hbase := h τ hτ
    have ha₀ : (A.pull σ).restr (CubeCat.wk M ≫ τ ≫ g) (𝟙 K) (A.restr σ (𝟙 I) a₀) =
        A.restr (CubeCat.wk M ≫ τ ≫ g ≫ σ) (𝟙 I) a₀ :=
      (A.restr_comp (CubeCat.wk M ≫ τ ≫ g) σ (𝟙 I) a₀).symm
    rw [← hp1_eq, ha₀]; exact hbase
  · have hbase := h τ hτ
    have ha₀ : (A.pull σ).restr (CubeCat.wk M ≫ τ ≫ g) (𝟙 K) (A.restr σ (𝟙 I) a₀) =
        A.restr (CubeCat.wk M ≫ τ ≫ g ≫ σ) (𝟙 I) a₀ :=
      (A.restr_comp (CubeCat.wk M ≫ τ ≫ g) σ (𝟙 I) a₀).symm
    rw [hp1_eq, ← ha₀]; exact hbase

/-- Helper: `HEq` between two `SwanIdElem`s across `pull_pshPathFam` iff their `.1` pairs are `HEq`. -/
theorem swanIdElem_pull_heq_iff {K I J : CubeCat} (σ : K ⟶ I) (A : HSFam.{u} I)
    (a₀ a₁ : A.fiber (𝟙 I)) (g : J ⟶ K)
    (u : SwanIdElem A a₀ a₁ (g ≫ σ))
    (v : SwanIdElem (A.pull σ) (A.restr σ (𝟙 I) a₀) (A.restr σ (𝟙 I) a₁) g) :
    HEq u v ↔ HEq u.1.1 v.1.1 ∧ u.1.2 = v.1.2 := by
  have hpf : ((pshPathFam A a₀ a₁).pull σ).fiber g =
      (pshPathFam (A.pull σ) (A.restr σ (𝟙 I) a₀) (A.restr σ (𝟙 I) a₁)).fiber g := by
    rw [pull_pshPathFam]
  have hsub : ∀ {α β : Type u} (hαβ : α = β) {P : α → Prop} {Q : β → Prop}
      (hPQ : ∀ a b, HEq a b → (P a ↔ Q b)) (x : Subtype P) (y : Subtype Q),
      HEq x y ↔ HEq x.1 y.1 := by
    rintro α _ rfl P Q hPQ ⟨a, ha⟩ ⟨b, hb⟩
    have hP : P = Q := funext fun z => propext (hPQ z z HEq.rfl)
    subst hP
    constructor
    · intro h; cases h; rfl
    · intro h; cases eq_of_heq h; rfl
  have hprod : ∀ {α β : Type u} (hαβ : α = β) {a : α} {b : β} {φ₁ φ₂ : Face J.dim},
      HEq (a, φ₁) (b, φ₂) ↔ HEq a b ∧ φ₁ = φ₂ := by
    rintro α _ rfl _ _ _ _
    constructor
    · intro h; cases h; exact ⟨HEq.rfl, rfl⟩
    · rintro ⟨ha, rfl⟩; cases eq_of_heq ha; rfl
  exact (hsub (congrArg (fun T => T × Face J.dim) hpf) (swanIdPred_pull_iff σ A a₀ a₁ g) u v).trans
    (hprod hpf)

/-- Pullback law for `pshSwanIdFam`: strictly preserves `pull`! -/
theorem pull_pshSwanIdFam {K I : CubeCat} (σ : K ⟶ I) (A : HSFam.{u} I) (a₀ a₁ : A.fiber (𝟙 I)) :
    (pshSwanIdFam A a₀ a₁).pull σ =
      pshSwanIdFam (A.pull σ) (A.restr σ (𝟙 I) a₀) (A.restr σ (𝟙 I) a₁) := by
  have hpath := pull_pshPathFam σ A a₀ a₁
  have hsub_eq : ∀ {α β : Type u} (hαβ : α = β) (P : α → Prop) (Q : β → Prop)
      (hPQ : ∀ (a : α) (b : β), HEq a b → (P a ↔ Q b)),
      Subtype P = Subtype Q := by
    rintro α _ rfl P Q hPQ
    have h : P = Q := funext fun a => propext (hPQ a a HEq.rfl)
    subst h; rfl
  refine HSFam.ext (fun {J} g => ?_) (fun {L J} f g x y hxy => ?_)
  · have hpf : ((pshPathFam A a₀ a₁).pull σ).fiber g =
        (pshPathFam (A.pull σ) (A.restr σ (𝟙 I) a₀) (A.restr σ (𝟙 I) a₁)).fiber g := by
      rw [hpath]
    exact hsub_eq (congrArg (fun T => T × Face J.dim) hpf) _ _ (swanIdPred_pull_iff σ A a₀ a₁ g)
  · obtain ⟨hpx, hcofx⟩ := (swanIdElem_pull_heq_iff σ A a₀ a₁ g x y).mp hxy
    refine (swanIdElem_pull_heq_iff σ A a₀ a₁ (f ≫ g) _ _).mpr ⟨?_, ?_⟩
    · have haux : ∀ (F₁ F₂ : HSFam.{u} K) (hF : F₁ = F₂) (p₁ : F₁.fiber g) (p₂ : F₂.fiber g),
          HEq p₁ p₂ → HEq (F₁.restr f g p₁) (F₂.restr f g p₂) := by
        rintro _ _ rfl _ _ hp; cases eq_of_heq hp; rfl
      exact haux _ _ hpath.symm (x : SwanIdElem A a₀ a₁ (g ≫ σ)).1.1
        (y : SwanIdElem (A.pull σ) (A.restr σ (𝟙 I) a₀) (A.restr σ (𝟙 I) a₁) g).1.1 hpx
    · exact congrArg (Face.subst f) hcofx

/-- Kan composition structure on `pshSwanIdFam A.fam a₀ a₁`:
    - path component: `pshPathFam_comp A.comp a₀ a₁` applied to the underlying paths,
    - cofibration component: `Face.andPartial φ (fun τ hτ => (u.at1.val τ hτ).1.2)`. -/
def pshSwanIdFam_comp {I : CubeCat} (A : FibFam.{u} I) (a₀ a₁ : A.fam.fiber (𝟙 I)) :
    CompStruct (pshSwanIdFam A.fam a₀ a₁) where
  comp {J} g φ u base hagree :=
    let uPath : Tube (pshPathFam A.fam a₀ a₁) g φ :=
      { val := fun σ hσ => (u.val σ hσ : SwanIdElem A.fam a₀ a₁ _).1.1
        nat := fun h σ hσ => congrArg (fun z : SwanIdElem A.fam a₀ a₁ _ => z.1.1) (u.nat h σ hσ) }
    let base' : SwanIdElem A.fam a₀ a₁ (CubeCat.face0 J ≫ g) := base
    let hagreePath : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
        (pshPathFam A.fam a₀ a₁).restr σ (CubeCat.face0 J ≫ g) base'.1.1 = uPath.at0.val σ hσ :=
      fun σ hσ => congrArg (fun z : SwanIdElem A.fam a₀ a₁ _ => z.1.1) (hagree σ hσ)
    let pOut := (pshPathFam_comp A.comp a₀ a₁).comp g φ uPath base'.1.1 hagreePath
    let cofOut : Face J.dim :=
      Face.andPartial φ (fun τ hτ => (u.at1.val τ hτ : SwanIdElem A.fam a₀ a₁ _).1.2)
        (fun h τ hτ => congrArg (fun z : SwanIdElem A.fam a₀ a₁ _ => z.1.2) (u.at1.nat h τ hτ))
    show SwanIdElem A.fam a₀ a₁ (CubeCat.face1 J ≫ g) from
    ⟨(pOut, cofOut), fun {K} σ hσ => by
      obtain ⟨hφ, hucof⟩ := (Face.holds_andPartial_iff _ _ _ σ).mp hσ
      have htube : (pshPathFam A.fam a₀ a₁).restr σ (CubeCat.face1 J ≫ g) pOut =
          uPath.at1.val σ hφ :=
        (pshPathFam_comp A.comp a₀ a₁).comp_face g φ uPath base'.1.1 hagreePath σ hφ
      have hconst_u := (u.at1.val σ hφ : SwanIdElem A.fam a₀ a₁ _).2 (𝟙 K) hucof
      have hl : HEq (A.fam.restr (cubeLift σ) (CubeCat.wk J ≫ CubeCat.face1 J ≫ g) pOut.1)
          (A.fam.restr (cubeLift (𝟙 K)) (CubeCat.wk K ≫ σ ≫ CubeCat.face1 J ≫ g)
            (uPath.at1.val σ hφ).1) := by
        have h1 := congrArg Subtype.val htube
        dsimp only [pshPathFam] at h1
        have hcast : ∀ (h₁ h₂ : CubeCat.prod K CubeCat.one ⟶ I) (hh : h₁ = h₂) (p : A.fam.fiber h₁),
            HEq (cast (congrArg A.fam.fiber hh) p) p := by
          rintro _ _ rfl _; rfl
        have hwk : cubeLift σ ≫ CubeCat.wk J ≫ CubeCat.face1 J ≫ g =
            CubeCat.wk K ≫ σ ≫ CubeCat.face1 J ≫ g := by
          rw [← Category.assoc, cubeLift_wk, Category.assoc]
        have h2 : HEq (uPath.at1.val σ hφ).1
            (A.fam.restr (cubeLift σ) (CubeCat.wk J ≫ CubeCat.face1 J ≫ g) pOut.1) :=
          (heq_of_eq h1.symm).trans (hcast _ _ hwk _)
        have hid : cubeLift (𝟙 K) = 𝟙 (CubeCat.prod K CubeCat.one) := cubeLift_id K
        have h3 : HEq (A.fam.restr (cubeLift (𝟙 K)) (CubeCat.wk K ≫ σ ≫ CubeCat.face1 J ≫ g)
            (uPath.at1.val σ hφ).1) (uPath.at1.val σ hφ).1 :=
          (A.fam.restr_heq_of_eq hid _ _).trans (heq_of_eq (A.fam.restr_id _ _))
        exact h2.symm.trans h3.symm
      exact hl.trans (hconst_u.trans (A.fam.restr_heq_of_eq (by simp) (𝟙 I) a₀))⟩
  comp_face {J} g φ u base hagree {K} σ hσ := by
    apply SwanIdElem.ext
    · exact congrArg Subtype.val ((pshPathFam_comp A.comp a₀ a₁).comp_face g φ
        { val := fun τ hτ => (u.val τ hτ : SwanIdElem A.fam a₀ a₁ _).1.1
          nat := fun h τ hτ => congrArg (fun z : SwanIdElem A.fam a₀ a₁ _ => z.1.1) (u.nat h τ hτ) }
        (base : SwanIdElem A.fam a₀ a₁ _).1.1
        (fun τ hτ => congrArg (fun z : SwanIdElem A.fam a₀ a₁ _ => z.1.1) (hagree τ hτ))
        σ hσ)
    · exact Face.subst_andPartial_of_holds σ φ _ _ hσ
  comp_natural {K J} f g φ u base hagree := by
    have hface : f ≫ CubeCat.face1 J ≫ g = CubeCat.face1 K ≫ cubeLift f ≫ g := by
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply CubeCat.prod_hom_ext
      · change (f ≫ CubeCat.face1 J) ≫ CubeCat.wk J = (CubeCat.face1 K ≫ cubeLift f) ≫ CubeCat.wk J
        rw [Category.assoc, CubeCat.face1_wk, Category.comp_id,
          Category.assoc, cubeLift_wk, ← Category.assoc, CubeCat.face1_wk, Category.id_comp]
      · dsimp only [CubeCat.face1, cubeLift]
        rw [Category.assoc, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd, CubeCat.pair_snd]
        rfl
    have hmk : ∀ {h₁ h₂ : K ⟶ I} (hh : h₁ = h₂)
        (x : SwanIdElem A.fam a₀ a₁ h₁) (y : SwanIdElem A.fam a₀ a₁ h₂),
        HEq x.1.1 y.1.1 → x.1.2 = y.1.2 → HEq x y := by
      rintro _ _ rfl x y hp hc
      exact heq_of_eq (SwanIdElem.ext (congrArg Subtype.val (eq_of_heq hp)) hc)
    refine hmk hface _ _ ?_ ?_
    · have hbase_cast : ∀ {h₁ h₂ : K ⟶ I} (hh : h₁ = h₂) (z : SwanIdElem A.fam a₀ a₁ h₁),
          (cast (congrArg (SwanIdElem A.fam a₀ a₁) hh) z).1.1 =
            cast (congrArg (pshPathFam A.fam a₀ a₁).fiber hh) z.1.1 := by
        rintro _ _ rfl _; rfl
      have hcomp := (pshPathFam_comp A.comp a₀ a₁).comp_natural f g φ
        { val := fun σ hσ => (u.val σ hσ : SwanIdElem A.fam a₀ a₁ _).1.1
          nat := fun h σ hσ => congrArg (fun z : SwanIdElem A.fam a₀ a₁ _ => z.1.1) (u.nat h σ hσ) }
        (base : SwanIdElem A.fam a₀ a₁ _).1.1
        (fun σ hσ => congrArg (fun z : SwanIdElem A.fam a₀ a₁ _ => z.1.1) (hagree σ hσ))
      have hf0 : f ≫ CubeCat.face0 J ≫ g = CubeCat.face0 K ≫ cubeLift f ≫ g := by
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        apply CubeCat.prod_hom_ext
        · change (f ≫ CubeCat.face0 J) ≫ CubeCat.wk J = (CubeCat.face0 K ≫ cubeLift f) ≫ CubeCat.wk J
          rw [Category.assoc, CubeCat.face0_wk, Category.comp_id,
            Category.assoc, cubeLift_wk, ← Category.assoc, CubeCat.face0_wk, Category.id_comp]
        · dsimp only [CubeCat.face0, cubeLift]
          rw [Category.assoc, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd, CubeCat.pair_snd]
          rfl
      have hbe := hbase_cast hf0
        ((pshSwanIdFam A.fam a₀ a₁).restr f (CubeCat.face0 J ≫ g) base)
      dsimp only [pshSwanIdFam]
      refine hcomp.trans (heq_of_eq ?_)
      congr 1
      exact hbe.symm
    · dsimp only [pshSwanIdFam]
      refine (Face.subst_andPartial f φ _ _).trans ?_
      ext ρ
      dsimp only [Face.andPartial]
      rw [Face.ofMonotone_val, Face.ofMonotone_val]
      split_ifs with hψ
      · have hface1 : K3.toDM ρ ≫ CubeCat.face1 K ≫ cubeLift f = (K3.toDM ρ ≫ f) ≫ CubeCat.face1 J := by
          rw [Category.assoc]
          have hf1 : CubeCat.face1 K ≫ cubeLift f = f ≫ CubeCat.face1 J := by
            apply CubeCat.prod_hom_ext
            · change (CubeCat.face1 K ≫ cubeLift f) ≫ CubeCat.wk J = (f ≫ CubeCat.face1 J) ≫ CubeCat.wk J
              rw [Category.assoc, cubeLift_wk, ← Category.assoc, CubeCat.face1_wk, Category.id_comp,
                Category.assoc, CubeCat.face1_wk, Category.comp_id]
            · dsimp only [CubeCat.face1, cubeLift]
              rw [Category.assoc, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd, CubeCat.pair_snd]
              rfl
          rw [hf1]
        have hu_eq : ∀ {τ₁ τ₂ : K ⟶ CubeCat.prod J CubeCat.one} (hτ : τ₁ = τ₂)
            (h₁ : (Face.subst (CubeCat.wk J) φ).holds τ₁) (h₂ : (Face.subst (CubeCat.wk J) φ).holds τ₂),
            (u.val τ₁ h₁ : SwanIdElem A.fam a₀ a₁ _).1.2 = (u.val τ₂ h₂ : SwanIdElem A.fam a₀ a₁ _).1.2 := by
          rintro _ _ rfl _ _; rfl
        exact congrArg (fun φ : Face K.dim => φ.1 (fun _ => .mid)) (hu_eq hface1.symm _ _)
      · rfl

/-- Fibrant Swan identity family `fibSwanIdFam A a₀ a₁ : FibFam.{u} I`. -/
def fibSwanIdFam {I : CubeCat} (A : FibFam.{u} I) (a₀ a₁ : A.fam.fiber (𝟙 I)) : FibFam.{u} I where
  fam := pshSwanIdFam A.fam a₀ a₁
  comp := pshSwanIdFam_comp A a₀ a₁

/-- Pullback law for `fibSwanIdFam`: strictly preserves `pull`! -/
theorem fibSwanIdFam_pull {K I : CubeCat} (σ : K ⟶ I) (A : FibFam.{u} I)
    (a₀ a₁ : A.fam.fiber (𝟙 I)) :
    (fibSwanIdFam A a₀ a₁).pull σ =
      fibSwanIdFam (A.pull σ) (A.fam.restr σ (𝟙 I) a₀) (A.fam.restr σ (𝟙 I) a₁) := by
  have hfam := pull_pshSwanIdFam σ A.fam a₀ a₁
  have hpath_pull := fibPathFam_pull σ A a₀ a₁
  refine fibFam_ext hfam ?_
  intro J g φ u₁ u₂ hu base₁ base₂ hbase hagree₁ hagree₂
  refine (swanIdElem_pull_heq_iff σ A.fam a₀ a₁ (CubeCat.face1 J ≫ g)
    (((fibSwanIdFam A a₀ a₁).pull σ).comp.comp g φ u₁ base₁ hagree₁)
    ((fibSwanIdFam (A.pull σ) (A.fam.restr σ (𝟙 I) a₀) (A.fam.restr σ (𝟙 I) a₁)).comp.comp
      g φ u₂ base₂ hagree₂)).mpr ⟨?_, ?_⟩
  · -- Path component: follows from `fibPathFam_pull`!
    dsimp only [fibSwanIdFam, pshSwanIdFam_comp, FibFam.pull, CompStruct.pull]
    have haux : ∀ (F₁ F₂ : FibFam.{u} K) (hF : F₁ = F₂)
        (u₁' : Tube F₁.fam g φ) (b₁' : F₁.fam.fiber (CubeCat.face0 J ≫ g)) (ha₁' : _)
        (u₂' : Tube F₂.fam g φ) (b₂' : F₂.fam.fiber (CubeCat.face0 J ≫ g)) (ha₂' : _),
        (∀ {L : CubeCat} (τ : L ⟶ CubeCat.prod J CubeCat.one) (hτ : (Face.subst (CubeCat.wk J) φ).holds τ),
          HEq (u₁'.val τ hτ) (u₂'.val τ hτ)) →
        HEq b₁' b₂' →
        HEq (F₁.comp.comp g φ u₁' b₁' ha₁') (F₂.comp.comp g φ u₂' b₂' ha₂') := by
      rintro _ _ rfl u₁' b₁' ha₁' u₂' b₂' ha₂' hu' hb'
      cases eq_of_heq hb'
      have hu_eq : u₁' = u₂' := by
        rcases u₁' with ⟨v₁, _⟩; rcases u₂' with ⟨v₂, _⟩
        congr; funext L τ hτ; exact eq_of_heq (hu' τ hτ)
      subst hu_eq; rfl
    refine haux _ _ hpath_pull
      { val := fun τ hτ => (u₁.val τ hτ : SwanIdElem A.fam a₀ a₁ _).1.1
        nat := fun h τ hτ => congrArg (fun z : SwanIdElem A.fam a₀ a₁ _ => z.1.1) (u₁.nat h τ hτ) }
      (base₁ : SwanIdElem A.fam a₀ a₁ _).1.1
      (fun τ hτ => congrArg (fun z : SwanIdElem A.fam a₀ a₁ _ => z.1.1) (hagree₁ τ hτ))
      { val := fun τ hτ => (u₂.val τ hτ : SwanIdElem (A.fam.pull σ) _ _ _).1.1
        nat := fun h τ hτ => congrArg (fun z : SwanIdElem (A.fam.pull σ) _ _ _ => z.1.1) (u₂.nat h τ hτ) }
      (base₂ : SwanIdElem (A.fam.pull σ) _ _ _).1.1
      (fun τ hτ => congrArg (fun z : SwanIdElem (A.fam.pull σ) _ _ _ => z.1.1) (hagree₂ τ hτ))
      (fun τ hτ => ((swanIdElem_pull_heq_iff σ A.fam a₀ a₁ (τ ≫ g) _ _).mp
        (by
          have h := hu
          have hval : ∀ {F₁ F₂ : HSFam.{u} K} (hF : F₁ = F₂) (t₁ : Tube F₁ g φ) (t₂ : Tube F₂ g φ),
              HEq t₁ t₂ → HEq (t₁.val τ hτ) (t₂.val τ hτ) := by
            rintro _ _ rfl _ _ ht; cases eq_of_heq ht; rfl
          exact hval hfam u₁ u₂ h)).1)
      ((swanIdElem_pull_heq_iff σ A.fam a₀ a₁ (CubeCat.face0 J ≫ g) _ _).mp hbase).1
  · -- Cofibration component: both are `Face.andPartial φ` on pointwise equal faces!
    dsimp only [fibSwanIdFam, pshSwanIdFam_comp, FibFam.pull, CompStruct.pull]
    ext ρ
    dsimp only [Face.andPartial]
    rw [Face.ofMonotone_val, Face.ofMonotone_val]
    split_ifs with hψ
    · have hτ : (Face.subst (CubeCat.wk J) φ).holds (K3.toDM ρ ≫ CubeCat.face1 J) := by
        rw [Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id,
          Face.holds, Face.eq_top_iff_mid]
        change φ.1 (fun i => K3.eval (K3.toDM ρ i) (fun _ => .mid)) = true
        rw [show (fun i => K3.eval (K3.toDM ρ i) (fun _ => .mid)) = ρ from
          funext (K3.eval_toDM_mid ρ)]
        exact hψ
      have hval : ∀ {F₁ F₂ : HSFam.{u} K} (hF : F₁ = F₂) (t₁ : Tube F₁ g φ) (t₂ : Tube F₂ g φ),
          HEq t₁ t₂ → HEq (t₁.val (K3.toDM ρ ≫ CubeCat.face1 J) hτ) (t₂.val (K3.toDM ρ ≫ CubeCat.face1 J) hτ) := by
        rintro _ _ rfl _ _ ht; cases eq_of_heq ht; rfl
      have h := ((swanIdElem_pull_heq_iff σ A.fam a₀ a₁ ((K3.toDM ρ ≫ CubeCat.face1 J) ≫ g)
        (u₁.val (K3.toDM ρ ≫ CubeCat.face1 J) hτ) (u₂.val (K3.toDM ρ ≫ CubeCat.face1 J) hτ)).mp
        (hval hfam u₁ u₂ hu)).2
      exact congrArg (fun φ : Face J.dim => φ.1 (fun _ => .mid)) h
    · rfl

/-- Congruence lemma for `fibSwanIdFam`. -/
theorem fibSwanIdFam_congr {I : CubeCat} {A₁ A₂ : FibFam.{u} I} (hA : A₁ = A₂)
    {a₁ b₁ : A₁.fam.fiber (𝟙 I)} {a₂ b₂ : A₂.fam.fiber (𝟙 I)}
    (ha : HEq a₁ a₂) (hb : HEq b₁ b₂) :
    fibSwanIdFam A₁ a₁ b₁ = fibSwanIdFam A₂ a₂ b₂ := by
  subst hA; cases eq_of_heq ha; cases eq_of_heq hb; rfl

end

end Cubical
