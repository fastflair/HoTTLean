import Qq
import HoTTLean.Syntax.Axioms
import HoTTLean.Frontend.Checked

namespace SynthLean

open Qq Lean Meta

def traceClsTranslation : Name := `SynthLean.Translation

initialize
  registerTraceClass traceClsTranslation
  registerTraceClass (traceClsTranslation ++ `tp) (inherited := true)
  registerTraceClass (traceClsTranslation ++ `tm) (inherited := true)

/-- Canonical external name for a universe-monomorphized SynthLean declaration. -/
def mkMonoName (nm : Name) (lvls : List Nat) : Name :=
  if lvls.isEmpty then nm
  else nm.appendAfter ("_u_" ++ "_".intercalate (lvls.map toString))

structure Context where
  /-- The position of an `FVarId` is its de Bruijn index. -/
  bvars : List FVarId := []
  /-- Resolve a universe-polymorphic constant `nm.{lvls}` to a monomorphic
  `CheckedDef.val` or `CheckedAx.val` expression, updating the external environment. -/
  resolvePolyConst : Name → List Nat → Environment → MetaM (Environment × Lean.Expr) :=
    fun nm _ _ =>
      throwError "unsupported constant (universe-polymorphic){indentExpr (.const nm [])}"

/-- `TranslateM` computations run in the internal environment
(otherwise operations such as type inference on internal constants wouldn't work),
while threading the external environment in state so universe-polymorphic constants
can be monomorphized on demand. -/
abbrev TranslateM := ReaderT Context (StateRefT Environment MetaM)

def TranslateM.runWith {α : Type} (x : TranslateM α) (extEnv : Environment)
    (resolvePolyConst : Name → List Nat → Environment → MetaM (Environment × Lean.Expr)) :
    MetaM (α × Environment) :=
  (ReaderT.run x { resolvePolyConst }).run extEnv

def TranslateM.run {α : Type} (x : TranslateM α) (extEnv : Environment) : MetaM α :=
  (·.1) <$> (ReaderT.run x {}).run extEnv

def withBinder {α : Type} (x : Lean.Expr) (k : TranslateM α) : TranslateM α := do
  withReader (fun s => { s with bvars := x.fvarId! :: s.bvars }) k

/-- Extract the level `u` in `Sort u`.
It must be monomorphic, i.e., may not contain universe variables. -/
def getSortLevel (l : Level) : Lean.MetaM Nat := do
  match l.normalize.toNat with
  | .some (n+1) => return n
  | .some 0 => throwError "unsupported universe{indentExpr <| .sort l}"
  | .none => throwError "unsupported polymorphic universe level in{indentExpr <| .sort l}"

/-- Syntactically check if a Lean expression should be handled by the type translator.
We use the term translator iff this returns `false`. -/
def isType : Lean.Expr → Bool
  | .mdata _ e => isType e
  | .sort .. | .forallE .. => true
  | .const ``Empty [] | .const ``Unit [] | .const ``Bool [] | .const ``Nat [] => true
  | .const ``PUnit [l] => l.normalize.toNat == some 1
  | _ => false

/-- Make the SynthLean term
`fun (A : Type l) (B : A → Type l') : Type (max l l') => code (Σ (El A) (El (B #0)))`. -/
def mkSigma {u : Level} (χ : Q(Type u)) (l l' : Nat) : Q(Expr $χ) :=
  q(.lam ($l + 1) (max $l $l' + 1) (.univ $l) <|
    .lam (max $l ($l' + 1)) (max $l $l' + 1) (.pi $l ($l' + 1) (.el <| .bvar 0) (.univ $l')) <|
      .code <|
        .sigma $l $l'
          (.el <| .bvar 1)
          (.el <| .app $l (.univ $l') (.bvar 1) (.bvar 0)))

/-- Make the SynthLean term
`fun (A : Type l) (a b : A) : Type l => code (.Id l a b)`. -/
def mkId {u : Level} (χ : Q(Type u)) (l : Nat) : Q(Expr $χ) :=
  q(.lam ($l + 1) ($l + 1) (.univ $l) <|
    .lam $l ($l + 1) (.el <| .bvar 0) <|
      .lam $l ($l + 1) (.el <| .bvar 1) <|
        .code <| .Id (.el <| .bvar 2) (.bvar 1) (.bvar 0))

/-- Convert a Lean `Nat` literal to a `SynthLean.Expr` numeral. -/
def mkNatLit : Nat → Q(Expr Lean.Name)
  | 0 => q(.zero)
  | k + 1 => let prev := mkNatLit k; q(.succ $prev)

mutual
/-- Completeness: if the argument is well-formed in Lean,
the output is well-typed in MLTT. -/
partial def translateAsTp (e : Lean.Expr) : TranslateM (Nat × Q(Expr Lean.Name)) := do
  Lean.withTraceNode (ε := Lean.Exception) (traceClsTranslation ++ `tp) (fun
    | .ok ⟨l, A⟩ => do
      let extEnv ← get
      let mA : MessageData ← withEnv extEnv <| addMessageContextPartial A
      return m!"✅️ {e} [{l}]⇒ {mA}"
    | .error _ => return m!"❌️ {e} ⇒ _") do
  if !isType e then
    let ⟨l+1, a⟩ ← translateAsTm e
      | throwError "type code should have level > 0{indentExpr e}"
    return ⟨l, q(.el $a)⟩
  match e with
  | .mdata _ e => translateAsTp e
  | .sort l => do
    let n : Nat ← getSortLevel l
    return ⟨n+1, q(.univ $n)⟩
  | .forallE _ A .. =>
    let ⟨l, A⟩ ← translateAsTp A
    let ⟨l', B⟩ ← forallBoundedTelescope e (some 1) fun xs B => do
      let #[x] := xs | throwError "internal error (forall tp)"
      withBinder x <| translateAsTp B
    return ⟨max l l', q(.pi $l $l' $A $B)⟩
  | .const ``Empty [] => return ⟨0, q(.empty)⟩
  | .const ``Unit [] => return ⟨0, q(.unit)⟩
  | .const ``PUnit [_] => return ⟨0, q(.unit)⟩
  | .const ``Bool [] => return ⟨0, q(.bool)⟩
  | .const ``Nat [] => return ⟨0, q(.nat)⟩
  | _ => throwError "internal error: should fail `isType`{indentExpr e}"

partial def translateAsTm (e : Lean.Expr) : TranslateM (Nat × Q(Expr Lean.Name)) := do
  Lean.withTraceNode (ε := Lean.Exception) (traceClsTranslation ++ `tm) (fun
    | .ok ⟨l, a⟩ => do
      let extEnv ← get
      let ma : MessageData ← withEnv extEnv <| addMessageContextPartial a
      return m!"✅️ {e} [{l}]⇒ {ma}"
    | .error _ => return m!"❌️ {e} ⇒ _") do
  if isType e then
    let ⟨l, A⟩ ← translateAsTp e
    return ⟨l+1, q(.code $A)⟩
  match e with
  | .mdata _ e => translateAsTm e
  | .fvar f => do
    let eTp ← inferType e
    let .sort l ← inferType eTp | throwError "internal error (sort)"
    let n ← getSortLevel l
    match (← read).bvars.findIdx? (· == f) with
    | some i => return ⟨n, q(.bvar $i)⟩
    | none => throwError "unexpected fvar{indentExpr e}"
  | .lam _ A .. =>
    let ⟨l, A⟩ ← translateAsTp A
    let ⟨l', b⟩ ← lambdaBoundedTelescope e 1 fun xs b => do
      let #[x] := xs | throwError "internal error (lam tm)"
      withBinder x <| translateAsTm b
    return ⟨max l l', q(.lam $l $l' $A $b)⟩
  | .app fn arg => do
    if e.isAppOfArity' ``sorryAx 3 then
      let #[A, _, _] := e.getAppArgs | throwError "internalError"
      -- Recent versions of Lean generate ``sorryAx (Name → ActualType) `«sourceLocation»``.
      -- In `Frontend.Prelude` we have defined `sorryAxₗ` for `l < univMax`.
      -- We translate the former to the latter.
      let ⟨l, A⟩ ← forallBoundedTelescope A (some 1) fun xs A' => do
        let #[x] := xs | throwError "internal error (sorryAx)"
        let tp ← inferType x
        if !(← isDefEq tp q(Lean.Name)) then
          throwError "unexpected type of sorryAx{Lean.indentExpr A}"
        translateAsTp A'
      let sl : Nat := l + 1
      let name : Q(Lean.Name) := toExpr <|
        Lean.Name.anonymous.str s!"sorryAx{Nat.subDigitChar l}"
      return ⟨l,
        q(.app $sl (.el <| .bvar 0)
          (.ax $name (.pi $sl $l (.univ $l) (.el <| .bvar 0)))
          (.code $A))⟩
    if e.isAppOfArity' ``Sigma.mk 4 then
      let #[_, B, f, s] := e.getAppArgs | throwError "internal error"
      let ⟨l', B⟩ ← lambdaBoundedTelescope B 1 fun xs B => do
        let #[x] := xs | throwError "internal error (Sigma.mk)"
        withBinder x <| translateAsTp B
      let ⟨l, f⟩ ← translateAsTm f
      let ⟨_, s⟩ ← translateAsTm s
      return ⟨max l l', q(.pair $l $l' $B $f $s)⟩
    if e.isAppOfArity' ``Sigma.fst 3 then
      let #[A, B, p] := e.getAppArgs | throwError "internal error"
      let ⟨l, A⟩ ← translateAsTp A
      let ⟨l', B⟩ ← lambdaBoundedTelescope B 1 fun xs B => do
        let #[x] := xs | throwError "internal error (Sigma.fst)"
        withBinder x <| translateAsTp B
      let ⟨_, p⟩ ← translateAsTm p
      return ⟨l, q(.fst $l $l' $A $B $p)⟩
    if e.isAppOfArity' ``Sigma.snd 3 then
      let #[A, B, p] := e.getAppArgs | throwError "internal error"
      let ⟨l, A⟩ ← translateAsTp A
      let ⟨l', B⟩ ← lambdaBoundedTelescope B 1 fun xs B => do
        let #[x] := xs | throwError "internal error (Sigma.snd)"
        withBinder x <| translateAsTp B
      let ⟨_, p⟩ ← translateAsTm p
      return ⟨l', q(.snd $l $l' $A $B $p)⟩
    -- Defined in `Syntax.Frontend.Prelude`.
    if e.isAppOfArity' `Identity.refl 2 then
      let #[_, a] := e.getAppArgs | throwError "internal error (Id.refl)"
      let ⟨l, a⟩ ← translateAsTm a
      return ⟨l, q(.refl $a)⟩
    if e.isAppOfArity' `Identity.rec 6 then
      let #[_, a, M, r, b, h] := e.getAppArgs | throwError "internal error (Id.rec)"
      let ⟨l, a⟩ ← translateAsTm a
      let ⟨l', M⟩ ← lambdaBoundedTelescope M 2 fun xs M => do
        let #[x, h] := xs | throwError "internal error (Id.rec motive)"
        withBinder x <| withBinder h <| translateAsTp M
      let ⟨_, r⟩ ← translateAsTm r
      let ⟨_, b⟩ ← translateAsTm b
      let ⟨_, h⟩ ← translateAsTm h
      return ⟨l', q(.idRec $l $a $M $r $b $h)⟩
    if e.isAppOfArity' ``Empty.rec 2 || e.isAppOfArity' ``Empty.casesOn 2 then
      let #[M, t] := e.getAppArgs | throwError "internal error (Empty.rec)"
      let ⟨l, M⟩ ← match M with
        | .lam n ty body bi =>
          withLocalDecl n bi ty fun x => withBinder x <| translateAsTp (body.instantiate1 x)
        | _ =>
          withLocalDeclD `x (.const ``Empty []) fun x => withBinder x <| translateAsTp (.app M x)
      let ⟨_, t⟩ ← translateAsTm t
      return ⟨l, q(.emptyRec $M $t)⟩
    if e.isAppOfArity' ``PUnit.rec 3 then
      let #[M, r, u] := e.getAppArgs | throwError "internal error (PUnit.rec)"
      let ⟨l, M⟩ ← match M with
        | .lam n ty body bi =>
          withLocalDecl n bi ty fun x => withBinder x <| translateAsTp (body.instantiate1 x)
        | _ =>
          withLocalDeclD `x (.const ``Unit []) fun x => withBinder x <| translateAsTp (.app M x)
      let ⟨_, r⟩ ← translateAsTm r
      let ⟨_, u⟩ ← translateAsTm u
      return ⟨l, q(.unitRec $M $r $u)⟩
    if e.isAppOfArity' ``PUnit.casesOn 3 then
      -- Note: Lean's `PUnit.casesOn` takes `(motive) (t : PUnit) (unit : motive PUnit.unit)`.
      let #[M, u, r] := e.getAppArgs | throwError "internal error (PUnit.casesOn)"
      let ⟨l, M⟩ ← match M with
        | .lam n ty body bi =>
          withLocalDecl n bi ty fun x => withBinder x <| translateAsTp (body.instantiate1 x)
        | _ =>
          withLocalDeclD `x (.const ``Unit []) fun x => withBinder x <| translateAsTp (.app M x)
      let ⟨_, r⟩ ← translateAsTm r
      let ⟨_, u⟩ ← translateAsTm u
      return ⟨l, q(.unitRec $M $r $u)⟩
    if e.isAppOfArity' ``Bool.rec 4 then
      -- Note: Lean's `Bool.rec` takes `(motive) (false : motive false) (true : motive true) (t : Bool)`.
      let #[M, f, t, b] := e.getAppArgs | throwError "internal error (Bool.rec)"
      let ⟨l, M⟩ ← match M with
        | .lam n ty body bi =>
          withLocalDecl n bi ty fun x => withBinder x <| translateAsTp (body.instantiate1 x)
        | _ =>
          withLocalDeclD `x (.const ``Bool []) fun x => withBinder x <| translateAsTp (.app M x)
      let ⟨_, t⟩ ← translateAsTm t
      let ⟨_, f⟩ ← translateAsTm f
      let ⟨_, b⟩ ← translateAsTm b
      return ⟨l, q(.boolRec $M $t $f $b)⟩
    if e.isAppOfArity' ``Bool.casesOn 4 then
      -- Note: Lean's `Bool.casesOn` takes `(motive) (t : Bool) (false : motive false) (true : motive true)`.
      let #[M, b, f, t] := e.getAppArgs | throwError "internal error (Bool.casesOn)"
      let ⟨l, M⟩ ← match M with
        | .lam n ty body bi =>
          withLocalDecl n bi ty fun x => withBinder x <| translateAsTp (body.instantiate1 x)
        | _ =>
          withLocalDeclD `x (.const ``Bool []) fun x => withBinder x <| translateAsTp (.app M x)
      let ⟨_, t⟩ ← translateAsTm t
      let ⟨_, f⟩ ← translateAsTm f
      let ⟨_, b⟩ ← translateAsTm b
      return ⟨l, q(.boolRec $M $t $f $b)⟩
    if e.isAppOfArity' ``Nat.succ 1 then
      let #[n] := e.getAppArgs | throwError "internal error (Nat.succ)"
      let ⟨_, n⟩ ← translateAsTm n
      return ⟨0, q(.succ $n)⟩
    if e.isAppOfArity' ``OfNat.ofNat 3 then
      let #[ty, lit, _] := e.getAppArgs | throwError "internal error (OfNat.ofNat)"
      if ty == .const ``Nat [] then
        if let .lit (.natVal n) := lit then
          return ⟨0, mkNatLit n⟩
    if e.isAppOfArity' ``Nat.rec 4 then
      -- Lean's `Nat.rec` takes `(motive) (zero : motive 0) (succ : (k : Nat) → motive k → motive (k + 1)) (t : Nat)`.
      let #[M, z, s, n] := e.getAppArgs | throwError "internal error (Nat.rec)"
      let ⟨l, M⟩ ← match M with
        | .lam nm ty body bi =>
          withLocalDecl nm bi ty fun x => withBinder x <| translateAsTp (body.instantiate1 x)
        | _ =>
          withLocalDeclD `x (.const ``Nat []) fun x => withBinder x <| translateAsTp (.app M x)
      let ⟨_, z⟩ ← translateAsTm z
      let ⟨_, s⟩ ← match s with
        | .lam nm₁ ty₁ (.lam nm₂ ty₂ body bi₂) bi₁ =>
          withLocalDecl nm₁ bi₁ ty₁ fun k =>
            withBinder k <|
              withLocalDecl nm₂ bi₂ (ty₂.instantiate1 k) fun ih =>
                withBinder ih <| translateAsTm (body.instantiateRev #[k, ih])
        | .lam nm₁ ty₁ body bi₁ =>
          withLocalDecl nm₁ bi₁ ty₁ fun k =>
            withBinder k <| do
              let body' := body.instantiate1 k
              let ihTy ← match ← inferType body' with
                | .forallE _ dom _ _ => pure dom
                | _ => pure (.app (e.getAppArgs[0]!) k)
              withLocalDeclD `ih ihTy fun ih =>
                withBinder ih <| translateAsTm (.app body' ih)
        | _ =>
          withLocalDeclD `k (.const ``Nat []) fun k =>
            withBinder k <|
              withLocalDeclD `ih (.app (e.getAppArgs[0]!) k) fun ih =>
                withBinder ih <| translateAsTm (.app (.app s k) ih)
      let ⟨_, n⟩ ← translateAsTm n
      return ⟨l, q(.natRec $M $z $s $n)⟩
    if e.isAppOfArity' ``Nat.casesOn 4 then
      -- Lean's `Nat.casesOn` takes `(motive) (t : Nat) (zero : motive 0) (succ : (k : Nat) → motive (k + 1))`.
      let #[M, n, z, s] := e.getAppArgs | throwError "internal error (Nat.casesOn)"
      let ⟨l, M⟩ ← match M with
        | .lam nm ty body bi =>
          withLocalDecl nm bi ty fun x => withBinder x <| translateAsTp (body.instantiate1 x)
        | _ =>
          withLocalDeclD `x (.const ``Nat []) fun x => withBinder x <| translateAsTp (.app M x)
      let ⟨_, z⟩ ← translateAsTm z
      let ⟨_, s⟩ ← match s with
        | .lam nm₁ ty₁ body bi₁ =>
          withLocalDecl nm₁ bi₁ ty₁ fun k =>
            withBinder k <|
              withLocalDeclD `ih (.app (e.getAppArgs[0]!) k) fun ih =>
                withBinder ih <| translateAsTm (body.instantiate1 k)
        | _ =>
          withLocalDeclD `k (.const ``Nat []) fun k =>
            withBinder k <|
              withLocalDeclD `ih (.app (e.getAppArgs[0]!) k) fun ih =>
                withBinder ih <| translateAsTm (.app s k)
      let ⟨_, n⟩ ← translateAsTm n
      return ⟨l, q(.natRec $M $z $s $n)⟩
    let fnTp ← inferType fn
    let ⟨_, fn⟩ ← translateAsTm fn
    let ⟨l, arg⟩ ← translateAsTm arg
    let ⟨l', B⟩ ← forallBoundedTelescope fnTp (some 1) fun xs B => do
      let #[x] := xs | throwError "internal error (app tm)"
      withBinder x <| translateAsTp B
    return ⟨l', q(.app $l $B $fn $arg)⟩
  | .const ``Sigma [l, l'] =>
    /- FIXME: To simplify the translation,
    we handle `Sigma` rather than fully applied `@Sigma α β`.
    However, `mkSigma` has to use codes
    and consequently Σ in `univMax` cannot be translated.
    But the max universe is deficient anyway -
    it can't have axiomatic function extensionality -
    so maybe this is fine. -/
    let l ← getSortLevel l.succ
    let l' ← getSortLevel l'.succ
    return ⟨max l l' + 1, mkSigma _ l l'⟩
  | .const `Identity [l] =>
    let l ← getSortLevel l.succ
    return ⟨l + 1, mkId _ l⟩
  | .const ``Unit.unit [] =>
    return ⟨0, q(.star)⟩
  | .const ``PUnit.unit [l] => do
    let 0 ← getSortLevel l
      | throwError "unsupported universe level for PUnit.unit{indentExpr e}"
    return ⟨0, q(.star)⟩
  | .const ``Bool.true [] =>
    return ⟨0, q(.btrue)⟩
  | .const ``Bool.false [] =>
    return ⟨0, q(.bfalse)⟩
  | .const ``Nat.zero [] =>
    return ⟨0, q(.zero)⟩
  | .lit (.natVal n) =>
    return ⟨0, mkNatLit n⟩
  | .const nm [] =>
    let eTp ← inferType e
    let .sort l ← inferType eTp | throwError "internal error (sort)"
    let n ← getSortLevel l
    -- We translate internal constants to projections from external constants.
    let ci ← getConstInfo nm
    let extEnv ← get
    withEnv extEnv do
      match ci with
      | .defnInfo i => return ⟨n, ← mkAppM ``CheckedDef.val #[.const i.name []]⟩
      | .axiomInfo i => return ⟨n, ← mkAppM ``CheckedAx.val #[.const i.name []]⟩
      | _ => throwError "unsupported constant (not a `def` or an `axiom`){indentExpr e}"
  | .const nm ls =>
    let eTp ← inferType e
    let .sort l ← inferType eTp | throwError "internal error (sort)"
    let n ← getSortLevel l
    let ns ← ls.mapM fun u => getSortLevel u.succ
    let extEnv ← get
    let (extEnv', deepExpr) ← (← read).resolvePolyConst nm ns extEnv
    set extEnv'
    return ⟨n, deepExpr⟩
  | e => throwError "unsupported term{indentExpr e}"

end

end SynthLean
