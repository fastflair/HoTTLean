module

public meta import Lean.Meta.Tactic.Simp.Attr
public import Lean.Meta.Tactic.Simp


@[expose] public section

universe u

namespace SynthLean

variable (χ : Type u) in
/-- A HoTT0 expression with axioms indexed by `χ`. -/
inductive Expr where
  /-- An axiom (i.e., a closed term constant in the theory) of the given type. -/
  | ax (c : χ) (A : Expr)
  /-- De Bruijn index. -/
  | bvar (i : Nat)
  /-- Dependent product. -/
  | pi (l l' : Nat) (A B : Expr)
  /-- Lambda with the specified argument type. -/
  | lam (l l' : Nat) (A b : Expr)
  /-- Application at the specified output type family `B`. -/
  | app (l : Nat) (B fn arg : Expr)
  /-- Dependent sum. -/
  | sigma (l l' : Nat) (A B : Expr)
  /-- Pair formation. -/
  | pair (l l' : Nat) (B t u : Expr)
  /-- First component of a pair. -/
  | fst (l l' : Nat) (A B p : Expr)
  /-- Second component of a pair. -/
  | snd (l l' : Nat) (A B p : Expr)
  /-- Identity type. -/
  -- TODO: capitalize all the types
  | Id (A t u : Expr)
  /-- A reflexive identity. -/
  | refl (t : Expr)
  /-- Eliminates an identity. -/
  | idRec (l : Nat) (t M r u h : Expr)
  /-- A type universe. -/
  | univ (l : Nat)
  /-- Type from a code. -/
  | el (a : Expr)
  /-- Code from a type. -/
  | code (A : Expr)
  /-- Empty type (level 0). -/
  | empty
  /-- Eliminator for the empty type. -/
  | emptyRec (M e : Expr)
  /-- Unit type (level 0). -/
  | unit
  /-- Unique constructor of the unit type. -/
  | star
  /-- Eliminator for the unit type. -/
  | unitRec (M r u : Expr)
  /-- Boolean type (level 0). -/
  | bool
  /-- Boolean `true` constructor. -/
  | btrue
  /-- Boolean `false` constructor. -/
  | bfalse
  /-- Eliminator for the boolean type (`t` for `btrue`, `f` for `bfalse`). -/
  | boolRec (M t f b : Expr)
  /-- Natural numbers type (level 0). -/
  | nat
  /-- Zero constructor of `Nat`. -/
  | zero
  /-- Successor constructor of `Nat`. -/
  | succ (n : Expr)
  /-- Eliminator for `Nat` (`M` binds `k : Nat`, `s` binds `k : Nat` and `ih : M[k]`). -/
  | natRec (M z s n : Expr)
  deriving Inhabited, Repr, Lean.ToExpr

@[simp]
theorem Expr.sizeOf_pos {χ} (e : Expr χ) : 0 < sizeOf e := by
  induction e <;> simp <;> omega

/-- A convergent rewriting system for the HoTT0 σ-calculus. -/
-- The attribute has to be initialized here for use in downstream modules.
register_simp_attr autosubst

end SynthLean

