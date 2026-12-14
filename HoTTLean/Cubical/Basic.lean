module

public import Mathlib.CategoryTheory.Limits.Presheaf
public import HoTTLean.ForMathlib
public import HoTTLean.Cubical.CubeCat

/-!
# Cubical Sets `cSet`, Interval `𝕀`, and Face-Lattice Cofibrations `𝔽`

Defines the category of CCHM De Morgan cubical sets `cSet.{u} := CubeCatᵒᵖ ⥤ Type u`,
together with:
- Chosen terminal object `terminalCSet` (`ChosenTerminal cSet.{u}`),
- The representable interval object `II : cSet.{u}` with De Morgan algebra structure
  (`i0`, `i1`, `meet`, `join`, `rev`) and interval disjunction (`i0 ≠ i1`),
- The 3-element Kleene subalgebra `K3 ⊂ DM4` and the quotient-free face-lattice
  cofibration classifier `Cof : cSet.{u}` satisfying all CCHM / Orton–Pitts axioms:
  `⊥`, `⊤`, `∧`, `∨`, `(r = 0)`, `(r = 1)`, disjointness `(r = 0) ∧ (r = 1) = ⊥`,
  non-degeneracy `∂𝕀 ≠ ⊤`, and presheaf functoriality.
-/

noncomputable section

open CategoryTheory Opposite

namespace Cubical

@[expose] public section

universe u

/-! ## 1. The Category of Cubical Sets `cSet` -/

/-- The category of De Morgan cubical sets at universe level `u`. -/
abbrev cSet : Type (u + 1) := CubeCatᵒᵖ ⥤ Type u

/-- Terminal cubical set `1 : cSet.{u}`. -/
def terminalCSet : cSet.{u} where
  obj _ := PUnit.{u + 1}
  map _ := TypeCat.ofHom id

/-- `terminalCSet` is terminal in `cSet.{u}`. -/
def isTerminalCSet : Limits.IsTerminal terminalCSet.{u} :=
  Limits.IsTerminal.ofUniqueHom
    (fun _ => { app := fun _ => TypeCat.ofHom (fun _ => PUnit.unit) })
    (fun _ _ => by ext; rfl)

instance : ChosenTerminal cSet.{u} where
  terminal := terminalCSet.{u}
  isTerminal := isTerminalCSet.{u}

/-! ## 2. The Interval Object `𝕀` in `cSet` -/

/-- The representable interval cubical set `𝕀 = y(1) : cSet.{u}`. -/
def II : cSet.{u} where
  obj I := ULift.{u} (FreeDM I.unop.dim)
  map f := TypeCat.ofHom (fun x => ULift.up (FreeDM.subst f.unop x.down))
  map_id _ := rfl
  map_comp _ _ := rfl

namespace II

/-- Global endpoint `0 : 1 ⟶ 𝕀`. -/
def i0 : ChosenTerminal.terminal ⟶ II.{u} where
  app _ := TypeCat.ofHom (fun _ => ULift.up FreeDM.bot)

/-- Global endpoint `1 : 1 ⟶ 𝕀`. -/
def i1 : ChosenTerminal.terminal ⟶ II.{u} where
  app _ := TypeCat.ofHom (fun _ => ULift.up FreeDM.top)

/-- Reversal endomorphism `~ : 𝕀 ⟶ 𝕀`. -/
def rev : II.{u} ⟶ II.{u} where
  app _ := TypeCat.ofHom (fun x => ULift.up (FreeDM.inv x.down))

/-- Pointwise meet `⊓` on `𝕀`-valued morphisms `Γ ⟶ 𝕀`. -/
def meetHom {Γ : cSet.{u}} (r s : Γ ⟶ II.{u}) : Γ ⟶ II.{u} where
  app I := TypeCat.ofHom (fun γ => ULift.up (FreeDM.inf (r.app I γ).down (s.app I γ).down))
  naturality I J f := by
    ext γ
    have hr := congrArg (fun h => h γ) (r.naturality f)
    have hs := congrArg (fun h => h γ) (s.naturality f)
    change ULift.up (FreeDM.inf ((r.app J) (Γ.map f γ)).down ((s.app J) (Γ.map f γ)).down) =
      ULift.up (FreeDM.subst f.unop (FreeDM.inf (r.app I γ).down (s.app I γ).down))
    change (r.app J) (Γ.map f γ) = ULift.up (FreeDM.subst f.unop (r.app I γ).down) at hr
    change (s.app J) (Γ.map f γ) = ULift.up (FreeDM.subst f.unop (s.app I γ).down) at hs
    rw [hr, hs]; rfl

/-- Pointwise join `⊔` on `𝕀`-valued morphisms `Γ ⟶ 𝕀`. -/
def joinHom {Γ : cSet.{u}} (r s : Γ ⟶ II.{u}) : Γ ⟶ II.{u} where
  app I := TypeCat.ofHom (fun γ => ULift.up (FreeDM.sup (r.app I γ).down (s.app I γ).down))
  naturality I J f := by
    ext γ
    have hr := congrArg (fun h => h γ) (r.naturality f)
    have hs := congrArg (fun h => h γ) (s.naturality f)
    change ULift.up (FreeDM.sup ((r.app J) (Γ.map f γ)).down ((s.app J) (Γ.map f γ)).down) =
      ULift.up (FreeDM.subst f.unop (FreeDM.sup (r.app I γ).down (s.app I γ).down))
    change (r.app J) (Γ.map f γ) = ULift.up (FreeDM.subst f.unop (r.app I γ).down) at hr
    change (s.app J) (Γ.map f γ) = ULift.up (FreeDM.subst f.unop (s.app I γ).down) at hs
    rw [hr, hs]; rfl

/-- Interval disjunction: `i0 ≠ i1` in `cSet.{u}`. -/
theorem i0_ne_i1 : (i0 : ChosenTerminal.terminal ⟶ II.{u}) ≠ i1 := by
  intro h
  have h0 := congrArg (fun f => (f PUnit.unit).down) (NatTrans.congr_app h (op CubeCat.zero))
  exact FreeDM.bot_ne_top h0

theorem rev_rev : rev.{u} ≫ rev.{u} = 𝟙 II.{u} := by
  ext I x
  exact congrArg ULift.up (FreeDM.inv_inv x.down)

theorem i0_rev : i0.{u} ≫ rev.{u} = i1.{u} := rfl
theorem i1_rev : i1.{u} ≫ rev.{u} = i0.{u} := rfl

end II

/-! ## 3. The 3-Element Kleene Subalgebra `K3 ⊂ DM4` & Face Lattice `𝔽` -/

/-- The 3-element Kleene algebra `K3 = {bot, mid, top}`, embedded as a De Morgan
subalgebra of `DM4` (`bot ↦ (false, false)`, `mid ↦ (true, false)`, `top ↦ (true, true)`). -/
inductive K3 : Type where
  | bot : K3
  | mid : K3
  | top : K3
deriving DecidableEq

namespace K3

def toDM4 : K3 → DM4
  | .bot => (false, false)
  | .mid => (true, false)
  | .top => (true, true)

def inf : K3 → K3 → K3
  | .bot, _ => .bot
  | _, .bot => .bot
  | .mid, .mid => .mid
  | .mid, .top => .mid
  | .top, .mid => .mid
  | .top, .top => .top

def sup : K3 → K3 → K3
  | .top, _ => .top
  | _, .top => .top
  | .mid, .mid => .mid
  | .mid, .bot => .mid
  | .bot, .mid => .mid
  | .bot, .bot => .bot

def inv : K3 → K3
  | .bot => .top
  | .mid => .mid
  | .top => .bot

theorem toDM4_injective : Function.Injective toDM4 := by
  intro x y h; cases x <;> cases y <;> simp [toDM4] at h ⊢

theorem toDM4_bot : toDM4 .bot = DM4.bot := rfl
theorem toDM4_top : toDM4 .top = DM4.top := rfl

theorem toDM4_inf (x y : K3) : toDM4 (inf x y) = DM4.inf (toDM4 x) (toDM4 y) := by
  cases x <;> cases y <;> rfl

theorem toDM4_sup (x y : K3) : toDM4 (sup x y) = DM4.sup (toDM4 x) (toDM4 y) := by
  cases x <;> cases y <;> rfl

theorem toDM4_inv (x : K3) : toDM4 (inv x) = DM4.inv (toDM4 x) := by
  cases x <;> rfl

/-- Evaluate a `FreeDM n` term on a `K3`-valuation, staying inside `K3`. -/
theorem eval_mem_K3 {n : Nat} (r : FreeDM n) (ρ : Fin n → K3) :
    ∃ k : K3, r.1 (fun i => toDM4 (ρ i)) = toDM4 k := by
  rcases r with ⟨f, hf⟩
  induction hf with
  | bot => exact ⟨.bot, rfl⟩
  | top => exact ⟨.top, rfl⟩
  | var i => exact ⟨ρ i, rfl⟩
  | inf _ _ ih₁ ih₂ =>
    obtain ⟨k₁, h₁⟩ := ih₁; obtain ⟨k₂, h₂⟩ := ih₂
    exact ⟨inf k₁ k₂, by dsimp only at h₁ h₂ ⊢; rw [h₁, h₂, ← toDM4_inf]⟩
  | sup _ _ ih₁ ih₂ =>
    obtain ⟨k₁, h₁⟩ := ih₁; obtain ⟨k₂, h₂⟩ := ih₂
    exact ⟨sup k₁ k₂, by dsimp only at h₁ h₂ ⊢; rw [h₁, h₂, ← toDM4_sup]⟩
  | inv _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨inv k, by dsimp only at hk ⊢; rw [hk, ← toDM4_inv]⟩

/-- Decidable `K3`-valued evaluation of `r : FreeDM n` at `ρ : Fin n → K3`. -/
def eval {n : Nat} (r : FreeDM n) (ρ : Fin n → K3) : K3 :=
  match r.1 (fun i => toDM4 (ρ i)) with
  | (false, false) => .bot
  | (true, true) => .top
  | _ => .mid

theorem toDM4_eval {n : Nat} (r : FreeDM n) (ρ : Fin n → K3) :
    toDM4 (eval r ρ) = r.1 (fun i => toDM4 (ρ i)) := by
  obtain ⟨k, hk⟩ := eval_mem_K3 r ρ
  dsimp only [eval]
  rw [hk]
  cases k <;> rfl

theorem eval_bot {n : Nat} (ρ : Fin n → K3) : eval FreeDM.bot ρ = .bot := rfl
theorem eval_top {n : Nat} (ρ : Fin n → K3) : eval FreeDM.top ρ = .top := rfl
theorem eval_var {n : Nat} (i : Fin n) (ρ : Fin n → K3) : eval (FreeDM.var i) ρ = ρ i := by
  apply toDM4_injective; rw [toDM4_eval]; rfl

theorem eval_inf {n : Nat} (r s : FreeDM n) (ρ : Fin n → K3) :
    eval (FreeDM.inf r s) ρ = inf (eval r ρ) (eval s ρ) := by
  apply toDM4_injective
  rw [toDM4_eval, toDM4_inf, toDM4_eval, toDM4_eval]; rfl

theorem eval_sup {n : Nat} (r s : FreeDM n) (ρ : Fin n → K3) :
    eval (FreeDM.sup r s) ρ = sup (eval r ρ) (eval s ρ) := by
  apply toDM4_injective
  rw [toDM4_eval, toDM4_sup, toDM4_eval, toDM4_eval]; rfl

theorem eval_inv {n : Nat} (r : FreeDM n) (ρ : Fin n → K3) :
    eval (FreeDM.inv r) ρ = inv (eval r ρ) := by
  apply toDM4_injective
  rw [toDM4_eval, toDM4_inv, toDM4_eval]; rfl

theorem eval_subst {m n : Nat} (σ : Fin n → FreeDM m) (r : FreeDM n) (ρ : Fin m → K3) :
    eval (FreeDM.subst σ r) ρ = eval r (fun i => eval (σ i) ρ) := by
  apply toDM4_injective
  rw [toDM4_eval, toDM4_eval]
  exact congrArg r.1 (funext fun i => (toDM4_eval (σ i) ρ).symm)

end K3

/-- Predicate characterizing CCHM face formulas on the `n`-cube as `Bool`-valued
functions on `Fin n → K3`. -/
inductive IsFace (n : Nat) : ((Fin n → K3) → Bool) → Prop where
  | bot : IsFace n (fun _ => false)
  | top : IsFace n (fun _ => true)
  | eq0 (r : FreeDM n) : IsFace n (fun ρ => decide (K3.eval r ρ = .bot))
  | eq1 (r : FreeDM n) : IsFace n (fun ρ => decide (K3.eval r ρ = .top))
  | and {φ ψ} : IsFace n φ → IsFace n ψ → IsFace n (fun ρ => φ ρ && ψ ρ)
  | or {φ ψ} : IsFace n φ → IsFace n ψ → IsFace n (fun ρ => φ ρ || ψ ρ)

/-- The CCHM face lattice `𝔽(n)` on the `n`-cube (quotient-free via `K3` evaluation). -/
def Face (n : Nat) : Type :=
  { φ : (Fin n → K3) → Bool // IsFace n φ }

namespace Face

@[ext]
theorem ext {n : Nat} {φ ψ : Face n} (h : ∀ ρ, φ.1 ρ = ψ.1 ρ) : φ = ψ :=
  Subtype.ext (funext h)

def bot {n : Nat} : Face n := ⟨fun _ => false, .bot⟩
def top {n : Nat} : Face n := ⟨fun _ => true, .top⟩
def eq0 {n : Nat} (r : FreeDM n) : Face n := ⟨fun ρ => decide (K3.eval r ρ = .bot), .eq0 r⟩
def eq1 {n : Nat} (r : FreeDM n) : Face n := ⟨fun ρ => decide (K3.eval r ρ = .top), .eq1 r⟩
def and {n : Nat} (φ ψ : Face n) : Face n := ⟨fun ρ => φ.1 ρ && ψ.1 ρ, .and φ.2 ψ.2⟩
def or {n : Nat} (φ ψ : Face n) : Face n := ⟨fun ρ => φ.1 ρ || ψ.1 ρ, .or φ.2 ψ.2⟩

/-- Pullback of a face formula along a cube morphism `σ : Fin n → FreeDM m`. -/
def subst {m n : Nat} (σ : Fin n → FreeDM m) (φ : Face n) : Face m :=
  ⟨fun ρ => φ.1 (fun i => K3.eval (σ i) ρ), by
    rcases φ with ⟨f, hf⟩
    induction hf with
    | bot => exact .bot
    | top => exact .top
    | eq0 r =>
      have h : (fun ρ => decide (K3.eval r (fun i => K3.eval (σ i) ρ) = .bot)) =
          (fun ρ => decide (K3.eval (FreeDM.subst σ r) ρ = .bot)) := by
        funext ρ; rw [K3.eval_subst]
      rw [h]; exact .eq0 (FreeDM.subst σ r)
    | eq1 r =>
      have h : (fun ρ => decide (K3.eval r (fun i => K3.eval (σ i) ρ) = .top)) =
          (fun ρ => decide (K3.eval (FreeDM.subst σ r) ρ = .top)) := by
        funext ρ; rw [K3.eval_subst]
      rw [h]; exact .eq1 (FreeDM.subst σ r)
    | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
    | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂⟩

theorem subst_id {n : Nat} (φ : Face n) : subst FreeDM.var φ = φ := by
  ext ρ
  exact congrArg φ.1 (funext fun i => K3.eval_var i ρ)

theorem subst_comp {k m n : Nat} (σ : Fin m → FreeDM k) (τ : Fin n → FreeDM m) (φ : Face n) :
    subst σ (subst τ φ) = subst (fun i => FreeDM.subst σ (τ i)) φ := by
  ext ρ
  exact congrArg φ.1 (funext fun i => (K3.eval_subst σ (τ i) ρ).symm)

-- Key CCHM face-lattice identities
theorem eq0_and_eq1 {n : Nat} (r : FreeDM n) : and (eq0 r) (eq1 r) = bot := by
  ext ρ; dsimp [and, eq0, eq1, bot]; cases K3.eval r ρ <;> rfl

theorem eq0_bot {n : Nat} : eq0 (n := n) FreeDM.bot = top := by ext ρ; rfl
theorem eq1_top {n : Nat} : eq1 (n := n) FreeDM.top = top := by ext ρ; rfl
theorem eq0_top {n : Nat} : eq0 (n := n) FreeDM.top = bot := by ext ρ; rfl
theorem eq1_bot {n : Nat} : eq1 (n := n) FreeDM.bot = bot := by ext ρ; rfl

theorem eq0_inf {n : Nat} (r s : FreeDM n) : eq0 (FreeDM.inf r s) = or (eq0 r) (eq0 s) := by
  ext ρ; dsimp [eq0, or]; rw [K3.eval_inf]
  cases K3.eval r ρ <;> cases K3.eval s ρ <;> rfl

theorem eq1_inf {n : Nat} (r s : FreeDM n) : eq1 (FreeDM.inf r s) = and (eq1 r) (eq1 s) := by
  ext ρ; dsimp [eq1, and]; rw [K3.eval_inf]
  cases K3.eval r ρ <;> cases K3.eval s ρ <;> rfl

theorem eq0_sup {n : Nat} (r s : FreeDM n) : eq0 (FreeDM.sup r s) = and (eq0 r) (eq0 s) := by
  ext ρ; dsimp [eq0, and]; rw [K3.eval_sup]
  cases K3.eval r ρ <;> cases K3.eval s ρ <;> rfl

theorem eq1_sup {n : Nat} (r s : FreeDM n) : eq1 (FreeDM.sup r s) = or (eq1 r) (eq1 s) := by
  ext ρ; dsimp [eq1, or]; rw [K3.eval_sup]
  cases K3.eval r ρ <;> cases K3.eval s ρ <;> rfl

theorem eq0_inv {n : Nat} (r : FreeDM n) : eq0 (FreeDM.inv r) = eq1 r := by
  ext ρ; dsimp [eq0, eq1]; rw [K3.eval_inv]; cases K3.eval r ρ <;> rfl

theorem eq1_inv {n : Nat} (r : FreeDM n) : eq1 (FreeDM.inv r) = eq0 r := by
  ext ρ; dsimp [eq0, eq1]; rw [K3.eval_inv]; cases K3.eval r ρ <;> rfl

/-- Boundary `∂𝕀 = (i = 0) ∨ (i = 1)` on the 1-cube is strictly smaller than `⊤`! -/
theorem boundary_ne_top : or (eq0 (FreeDM.var (0 : Fin 1))) (eq1 (FreeDM.var 0)) ≠ top := by
  intro h
  have hmid := congrFun (congrArg Subtype.val h) (fun _ => K3.mid)
  simp [or, eq0, eq1, top, K3.eval_var] at hmid

end Face

/-- The CCHM cofibration classifier presheaf `𝔽 : cSet.{u}`. -/
def Cof : cSet.{u} where
  obj I := ULift.{u} (Face I.unop.dim)
  map f := TypeCat.ofHom (fun φ => ULift.up (Face.subst f.unop φ.down))
  map_id _ := by ext x ρ; exact congrArg x.down.1 (funext fun i => K3.eval_var i ρ)
  map_comp _ _ := by ext x ρ; exact congrArg x.down.1 (funext fun i => K3.eval_subst _ _ ρ)

namespace Cof

def bot : ChosenTerminal.terminal ⟶ Cof.{u} where
  app _ := TypeCat.ofHom (fun _ => ULift.up Face.bot)

def top : ChosenTerminal.terminal ⟶ Cof.{u} where
  app _ := TypeCat.ofHom (fun _ => ULift.up Face.top)

def eq0 : II.{u} ⟶ Cof.{u} where
  app _ := TypeCat.ofHom (fun r => ULift.up (Face.eq0 r.down))
  naturality _ _ f := by
    ext r
    apply congrArg ULift.up
    ext ρ
    exact congrArg (fun k => decide (k = .bot)) (K3.eval_subst f.unop r.down ρ)

def eq1 : II.{u} ⟶ Cof.{u} where
  app _ := TypeCat.ofHom (fun r => ULift.up (Face.eq1 r.down))
  naturality _ _ f := by
    ext r
    apply congrArg ULift.up
    ext ρ
    exact congrArg (fun k => decide (k = .top)) (K3.eval_subst f.unop r.down ρ)

/-- Pointwise conjunction `∧` on `Cof`-valued morphisms `Γ ⟶ Cof`. -/
def andHom {Γ : cSet.{u}} (φ ψ : Γ ⟶ Cof.{u}) : Γ ⟶ Cof.{u} where
  app I := TypeCat.ofHom (fun γ => ULift.up (Face.and (φ.app I γ).down (ψ.app I γ).down))
  naturality I J f := by
    ext γ
    have hφ := congrArg (fun h => h γ) (φ.naturality f)
    have hψ := congrArg (fun h => h γ) (ψ.naturality f)
    change ULift.up (Face.and ((φ.app J) (Γ.map f γ)).down ((ψ.app J) (Γ.map f γ)).down) =
      ULift.up (Face.subst f.unop (Face.and (φ.app I γ).down (ψ.app I γ).down))
    change (φ.app J) (Γ.map f γ) = ULift.up (Face.subst f.unop (φ.app I γ).down) at hφ
    change (ψ.app J) (Γ.map f γ) = ULift.up (Face.subst f.unop (ψ.app I γ).down) at hψ
    rw [hφ, hψ]; rfl

/-- Pointwise disjunction `∨` on `Cof`-valued morphisms `Γ ⟶ Cof`. -/
def orHom {Γ : cSet.{u}} (φ ψ : Γ ⟶ Cof.{u}) : Γ ⟶ Cof.{u} where
  app I := TypeCat.ofHom (fun γ => ULift.up (Face.or (φ.app I γ).down (ψ.app I γ).down))
  naturality I J f := by
    ext γ
    have hφ := congrArg (fun h => h γ) (φ.naturality f)
    have hψ := congrArg (fun h => h γ) (ψ.naturality f)
    change ULift.up (Face.or ((φ.app J) (Γ.map f γ)).down ((ψ.app J) (Γ.map f γ)).down) =
      ULift.up (Face.subst f.unop (Face.or (φ.app I γ).down (ψ.app I γ).down))
    change (φ.app J) (Γ.map f γ) = ULift.up (Face.subst f.unop (φ.app I γ).down) at hφ
    change (ψ.app J) (Γ.map f γ) = ULift.up (Face.subst f.unop (ψ.app I γ).down) at hψ
    rw [hφ, hψ]; rfl

theorem bot_ne_top : (bot : ChosenTerminal.terminal ⟶ Cof.{u}) ≠ top := by
  intro h
  have h0 := congrArg (fun f => (f PUnit.unit).down.1 (fun j : Fin 0 => j.elim0))
    (NatTrans.congr_app h (op CubeCat.zero))
  simp [bot, top, Face.bot, Face.top] at h0

end Cof

end

end Cubical

end
