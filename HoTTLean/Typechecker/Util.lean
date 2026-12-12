import Qq
import HoTTLean.Syntax.Typing

namespace Qq
open Lean Meta

def withLetDeclQ {n : Type → Type} {u : Level} {α : Type} [Monad n] [MonadControlT MetaM n]
    (name : Name) (type : Q(Sort u)) (val : Q($type)) (k : (v : Q($type)) → $v =Q $val → n α)
    (nondep : Bool := false) (kind : LocalDeclKind := .default) : n α :=
  withLetDecl name type val (fun x => k x .unsafeIntro) nondep kind

def mkLetFVarsQ {u : Level} {T : Q(Sort u)} (xs : Array Lean.Expr) (e : Q($T))
    (usedLetOnly := true) (generalizeNondepLet := true)
    (binderInfoForMVars := BinderInfo.implicit) : MetaM Q($T) :=
  mkLetFVars xs e (usedLetOnly := usedLetOnly) (generalizeNondepLet := generalizeNondepLet)
    (binderInfoForMVars := binderInfoForMVars)

end Qq

namespace SynthLean
open Qq

/-- Syntactic list length evaluator for concrete lists and `TpEnv.toEnv`. -/
partial def evalListLengthFast (xs : Lean.Expr) : Option Nat :=
  match xs.getAppFn, xs.getAppArgs with
  | .const ``List.nil _, #[_] => some 0
  | .const ``List.cons _, #[_, _, tail] => (· + 1) <$> evalListLengthFast tail
  | .const `SynthLean.TpEnv.toEnv _, #[_, vΓ] => evalListLengthFast vΓ
  | _, _ => none

/-- Fast syntactic `Nat` evaluator avoiding `Lean.Meta.whnf` on common typechecker expressions. -/
partial def evalNatFast (e : Lean.Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | .const ``Nat.zero _ => some 0
  | .const ``univMax _ => some univMax
  | _ =>
    match e.getAppFn, e.getAppArgs with
    | .const ``Nat.succ _, #[a] => (· + 1) <$> evalNatFast a
    | .const ``OfNat.ofNat _, #[_, .lit (.natVal n), _] => some n
    | .const ``HAdd.hAdd _, #[_, _, _, _, a, b] => (· + ·) <$> evalNatFast a <*> evalNatFast b
    | .const ``Nat.add _, #[a, b] => (· + ·) <$> evalNatFast a <*> evalNatFast b
    | .const ``HSub.hSub _, #[_, _, _, _, a, b] => (· - ·) <$> evalNatFast a <*> evalNatFast b
    | .const ``Nat.sub _, #[a, b] => (· - ·) <$> evalNatFast a <*> evalNatFast b
    | .const ``Max.max _, #[_, _, a, b] => max <$> evalNatFast a <*> evalNatFast b
    | .const ``Nat.max _, #[a, b] => max <$> evalNatFast a <*> evalNatFast b
    | .const ``List.length _, #[_, xs] => evalListLengthFast xs
    | _, _ => none

/-- Evaluate a `Nat` expression, using `evalNatFast` before falling back to `Meta.whnf`. -/
def evalNatQ (n : Q(Nat)) : Lean.MetaM (Option Nat) := do
  if let some v := evalNatFast n then
    return some v
  Lean.Meta.evalNat (← Lean.Meta.whnf n)

private def mkNatEqRefl (n : Q(Nat)) : Q($n = $n) :=
  Lean.mkApp2 (.const ``Eq.refl [.succ .zero]) (.const ``Nat []) n

def equateNat (n m : Q(Nat)) : Lean.MetaM Q($n = $m) := do
  if n == m then
    return mkNatEqRefl n
  let some vn ← evalNatQ n
    | throwError "cannot evaluate Nat{Lean.indentExpr n}"
  let some vm ← evalNatQ m
    | throwError "cannot evaluate Nat{Lean.indentExpr m}"
  if vm != vn then throwError "equality does not hold{Lean.indentD ""}{n} = {m}"
  return mkNatEqRefl n

def ltNat (n m : Q(Nat)) : Lean.MetaM Q($n < $m) := do
  let some vn ← evalNatQ n
    | throwError "cannot evaluate Nat{Lean.indentExpr n}"
  let some vm ← evalNatQ m
    | throwError "cannot evaluate Nat{Lean.indentExpr m}"
  if vm <= vn then throwError "inequality does not hold{Lean.indentD ""}{n} < {m}"
  return Lean.mkApp3 (.const ``of_decide_eq_true [])
    q($n < $m)
    q(Nat.decLt $n $m)
    (Lean.mkApp2 (.const ``Eq.refl [.succ .zero]) (.const ``Bool []) (.const ``Bool.true []))

end SynthLean

-- /-- Hacks to use during development:
-- `as_aux_lemma` blocks are not elaborated and kernel typechecking is off,
-- speeding up interactive feedback. -/
-- -- FIXME: make `as_aux_lemma` or general `by` elaboration async for lower interaction latency.
-- macro_rules
--   | `(tactic| as_aux_lemma => $s:tacticSeq) => `(tactic| sorry)
-- set_option linter.unusedTactic false
-- set_option linter.unreachableTactic false
-- set_option debug.skipKernelTC true
