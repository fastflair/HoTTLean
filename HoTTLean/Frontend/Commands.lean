import Lean
import Qq
import HoTTLean.Typechecker.Synth
import HoTTLean.Frontend.EnvExt
import HoTTLean.Frontend.Translation

namespace SynthLean

open Lean Elab Command
open Qq

def envDiff (old new : Environment) : Array ConstantInfo := Id.run do
  let mut ret := #[]
  for (c, i) in new.constants.map₂ do
    if old.constants.map₂.contains c then continue
    if c.isInternal then continue
    ret := ret.push i
  return ret

/-- Collect all `CheckedAx` names transitively referenced by `es` (and `sorryAx` if used by
`origNm` in `thyEnv`), in topological dependency order. -/
private partial def collectCheckedAxOrder (thyEnv : Environment) (origNm : Name)
    (es : Array Lean.Expr) : MetaM (Array Name) := do
  let extEnv ← getEnv
  let rec visitExpr (e : Lean.Expr) : StateRefT (NameSet × Array Name) MetaM Unit := do
    for c in e.getUsedConstants do
      if let some ci := extEnv.find? c then
        if ci.type.isAppOfArity' ``CheckedAx 2 then
          if !(← get).1.contains c then
            modify fun (vis, ord) => (vis.insert c, ord)
            let #[_, axE] := ci.type.getAppArgs | pure ()
            visitExpr axE
            modify fun (vis, ord) => (vis, ord.push c)
        else if ci.type.isAppOfArity' ``CheckedDef 2 then
          let #[_, defE] := ci.type.getAppArgs | pure ()
          visitExpr defE
  let (_, (_, ord)) ← (show StateRefT (NameSet × Array Name) MetaM Unit from do
    for e in es do
      visitExpr e
    -- HACK: replace `sorryAx` with our universe-monomorphic versions.
    let thyAxioms ← withEnv thyEnv <| collectAxioms origNm
    if thyAxioms.contains ``sorryAx then
      for i in [0:univMax] do
        let sNm := Name.anonymous.str s!"sorryAx{Nat.subDigitChar i}"
        if let some ci := extEnv.find? sNm then
          if ci.type.isAppOfArity' ``CheckedAx 2 then
            if !(← get).1.contains sNm then
              modify fun (vis, ord) => (vis.insert sNm, ord)
              let #[_, axE] := ci.type.getAppArgs | pure ()
              visitExpr axE
              modify fun (vis, ord) => (vis, ord.push sNm)
  ).run (({} : NameSet), (#[] : Array Name))
  return ord

/-- Build an axiom environment `(E, Ewf)` from an ordered list of `CheckedAx` names. -/
def buildAxiomsEnv (axioms : Array Name) : MetaM ((E : Q(Axioms Name)) × Q(($E).Wf)) := do
  let mut E : Q(Axioms Name) := q(.empty _)
  let mut Ewf : Q(($E).Wf) := q(Axioms.empty_wf _)
  for axNm in axioms do
    let axCi ← getConstInfo axNm
    if !axCi.type.isAppOfArity' ``CheckedAx 2 then
      throwError "checked axiom '{axNm}' has unexpected type{indentExpr axCi.type}"
    let #[_, axE] := axCi.type.getAppArgs | throwError "internal error"
    have axE : Q(Axioms Name) := axE
    have ax : Q(CheckedAx $axE) := .const axNm []
    -- (Aux `have`s work around bugs in Qq elaboration.)
    have E' : Q(Axioms Name) := E
    have Ewf' : Q(($E').Wf) := Ewf
    let .inr get_name ← lookupAxiom q($E') q(($ax).name) | continue
    let le ← checkAxiomsLe q($axE) q($E')
    let E'' : Q(Axioms Name) :=
      q(($E').snoc ($ax).l ($ax).name ($ax).tp ($ax).wf_tp.le_univMax ($ax).wf_tp.isClosed)
    let Ewf'' : Q(($E'').Wf) :=
      q(($Ewf').snoc ($ax).name (($ax).wf_tp.of_axioms_le $le) $get_name)
    E := E''
    Ewf := Ewf''
  return ⟨E, Ewf⟩

/-- Find axioms used by the given constant in the given environment,
and return them as an axiom environment.
Assumes that all such axioms are present in the ambient environment
as definitions of type `CheckedAx _` under the same name. -/
def computeAxioms (thyEnv : Environment) (constNm : Name) : MetaM ((E : Q(Axioms Name)) × Q(($E).Wf)) := do
  let axioms ← withEnv thyEnv <| collectAxioms constNm
  -- The output includes `constNm` if it is itself an axiom.
  let axioms := axioms.filter (· != constNm)
  -- Order the axioms by '`a` uses `b`'.
  let mut axiomAxioms : Std.HashMap Name (Array Name) := {}
  for axNm in axioms do
    let axioms ← withEnv thyEnv <| collectAxioms axNm
    let axioms := axioms.filter (· != axNm)
    axiomAxioms := axiomAxioms.insert axNm axioms
  let mut axioms := axioms.qsort (fun a b => axiomAxioms[b]!.contains a)
  -- HACK: replace `sorryAx` with our universe-monomorphic versions.
  if let some i := axioms.findIdx? (· == ``sorryAx) then
    axioms := axioms.set! i `sorryAx₀
    for i in [1:univMax] do
      axioms := axioms.push (Name.anonymous.str s!"sorryAx{Nat.subDigitChar i}")
  buildAxiomsEnv axioms

mutual

/-- On-demand monomorphization of a universe-polymorphic SynthLean constant `nm.{lvls}`. -/
partial def resolvePolyConst (thyEnv : Environment) (nm : Name) (lvls : List Nat)
    (extEnv : Environment) : MetaM (Environment × Lean.Expr) := do
  let monoNm := mkMonoName nm lvls
  let lvlsL := lvls.map Level.ofNat
  withEnv extEnv do
    let ci ← withEnv thyEnv <| getConstInfo nm
    match ci with
    | .defnInfo i =>
      if !(← getEnv).contains monoNm then
        let monoVal : DefinitionVal := { i with
          name := monoNm
          levelParams := []
          type := i.type.instantiateLevelParams i.levelParams lvlsL
          value := i.value.instantiateLevelParams i.levelParams lvlsL
        }
        addCheckedDefMono thyEnv i.name monoVal
      let expr ← Meta.mkAppM ``CheckedDef.val #[.const monoNm []]
      return (← getEnv, expr)
    | .axiomInfo i =>
      if !(← getEnv).contains monoNm then
        let monoVal : AxiomVal := { i with
          name := monoNm
          levelParams := []
          type := i.type.instantiateLevelParams i.levelParams lvlsL
        }
        addCheckedAxMono thyEnv i.name monoVal
      let expr ← Meta.mkAppM ``CheckedAx.val #[.const monoNm []]
      return (← getEnv, expr)
    | _ =>
      throwError "unsupported constant (not a `def` or an `axiom`){indentExpr (.const nm lvlsL)}"

/-- Add a monomorphic axiom `ci` (originating from `origNm` in `thyEnv`)
to the Lean environment as a `CheckedAx`. -/
partial def addCheckedAxMono (thyEnv : Environment) (origNm : Name) (ci : AxiomVal) : MetaM Unit := do
  let env ← getEnv
  let ((l, T), env₁) ← withEnv thyEnv do
    try translateAsTp ci.type |>.runWith env (resolvePolyConst thyEnv)
    catch e =>
      throwError "failed to translate type{Lean.indentExpr ci.type}\nerror: {e.toMessageData}"
  setEnv env₁

  let axOrder ← collectCheckedAxOrder thyEnv origNm #[T]
  let ⟨axioms, wf_axioms⟩ ← buildAxiomsEnv axOrder
  have name : Q(Name) := toExpr ci.name
  let .inr _ ← lookupAxiom q($axioms) q($name)
    | throwError "internal error: axiom '{ci.name}' has already been added, \
      but elaboration succeeded"
  TypecheckerM.run do
  let Twf ← checkTp q($axioms) q($wf_axioms) q([]) q($l) q($T)
  let ⟨vT, vTeq⟩ ← evalTpId q(show TpEnv Lean.Name from []) q($T)
  let value : Q(CheckedAx $axioms) := q(
    { name := $name
      get_name := ‹_›
      l := $l
      tp := $T
      nfTp := $vT
      wf_nfTp := $vTeq .nil <| $Twf .nil
    }
  )

  -- TODO: `addDeclQ`
  addDecl <| .defnDecl {
    name := ci.name
    levelParams := []
    type := q(CheckedAx $axioms)
    value := ShareCommon.shareCommon' value
    hints := .regular 0 -- TODO: what height?
    safety := .safe
  }

/-- Add a monomorphic definition `ci` (originating from `origNm` in `thyEnv`)
to the Lean environment as a `CheckedDef`. -/
partial def addCheckedDefMono (thyEnv : Environment) (origNm : Name) (ci : DefinitionVal) :
    MetaM Unit := do
  let env ← getEnv
  let ((l, T), env₁) ← withEnv thyEnv do
    try translateAsTp ci.type |>.runWith env (resolvePolyConst thyEnv)
    catch e =>
      throwError "failed to translate type{Lean.indentExpr ci.type}\nerror: {e.toMessageData}"
  let ((k, t), env₂) ← withEnv thyEnv do
    try translateAsTm ci.value |>.runWith env₁ (resolvePolyConst thyEnv)
    catch e =>
      throwError "failed to translate term{Lean.indentExpr ci.value}\nerror: {e.toMessageData}"
  setEnv env₂
  if l != k then throwError "internal error: inferred level mismatch"

  let axOrder ← collectCheckedAxOrder thyEnv origNm #[T, t]
  let ⟨axioms, wf_axioms⟩ ← buildAxiomsEnv axOrder
  TypecheckerM.run do
  let Twf ← checkTp q($axioms) q($wf_axioms) q([]) q($l) q($T)
  let ⟨vT, vTeq⟩ ← evalTpId q(show TpEnv Lean.Name from []) q($T)
  let twf ← checkTm q($axioms) q($wf_axioms) q([]) q($l) q($vT) q($t)
  let value : Q(CheckedDef $axioms) := q(
    { l := $l
      tp := $T
      nfTp := $vT
      wf_nfTp := $vTeq .nil <| $Twf .nil
      val := $t
      wf_val := $twf .nil <| $vTeq .nil <| $Twf .nil
    }
  )

  addDecl <| .defnDecl {
    name := ci.name
    levelParams := []
    type := q(CheckedDef $axioms)
    /- The kernel does not max-share terms before checking them,
    and our tactics are currently bad at producing highly shared terms.
    Maximal sharing improves checking time asymptotically on some benchmarks (`bench.samplers.id`)
    and by a constant factor on others (`bench.samplers.fn`). -/
    value := ShareCommon.shareCommon' value
    hints := .regular 0 -- TODO: what height?
    safety := .safe
  }

end

/-- Add an axiom `ci` defined in environment `thyEnv`
to the Lean environment as a `CheckedAx`. -/
def addCheckedAx (thyEnv : Environment) (ci : AxiomVal) : MetaM Unit :=
  addCheckedAxMono thyEnv ci.name ci

/-- Add a definition `ci` defined in environment `thyEnv`
to the Lean environment as a `CheckedDef`. -/
def addCheckedDef (thyEnv : Environment) (ci : DefinitionVal) : MetaM Unit :=
  addCheckedDefMono thyEnv ci.name ci

def elabAxiom (thyNm : Name) (stx : Syntax) : CommandElabM Unit := do
  let thyData ← getTheoryData thyNm
  let thyEnv' ← withEnv thyData.env do Command.elabDeclaration stx; getEnv
  if ← MonadLog.hasErrors then
    return
  setTheoryData thyNm { thyData with env := thyEnv' }
  let diff := envDiff thyData.env thyEnv'
  let #[.axiomInfo i] := diff
    | throwError "expected exactly one axiom, got {diff.size}:\
      {Lean.indentD ""}{diff.map (·.name)}"
  saveShallowTheoryConst thyNm (.axiomInfo i)
  if i.levelParams.isEmpty then
    Command.liftTermElabM <| addCheckedAx thyEnv' i

def elabDeclaration (thyNm : Name) (stx : Syntax) : CommandElabM Unit := do
  let thyData ← getTheoryData thyNm
  let thyEnv' ← withEnv thyData.env do Command.elabDeclaration stx; getEnv
  if ← MonadLog.hasErrors then
    return
  setTheoryData thyNm { thyData with env := thyEnv' }
  let diff := envDiff thyData.env thyEnv'
  let #[.defnInfo i] := diff
    | throwError "expected exactly one definition, got {diff.size}:\
      {Lean.indentD ""}{diff.map (·.name)}"
  saveShallowTheoryConst thyNm (.defnInfo i)
  if i.levelParams.isEmpty then
    Command.liftTermElabM <| addCheckedDef thyEnv' i

/-- Declare a new SynthLean theory with the given name.
Theories start off with no axioms or definitions.
You can add these using `<theory> def` and `<theory> axiom`,
where `<theory>` is your chosen name. -/
elab "declare_theory " thy:ident : command => do
  let thyNm := thy.getId
  saveTheoryDecl thyNm
  let pre : TSyntax `str := quote s!"{thyNm} "
  -- Bug: `command` written directly inside the quotation is hygienized,
  -- and then the quoted command fails to run.
  let cmdId : Ident := mkIdent `command
  elabCommand <| ← `(command|
    -- TODO: this makes `thyNm` a keyword token; not great?
    elab $pre:str cmd:command : $cmdId:ident => do
      match cmd.raw[0].getKind with
      | `«#check» | `«#print» =>
        let thyData ← getTheoryData $(quote thyNm)
        withEnv thyData.env <| elabCommand cmd
        return
      | _ => pure ()

      match cmd.raw[1].getKind with
      | ``Parser.Command.definition => elabDeclaration $(quote thyNm) cmd
      | ``Parser.Command.axiom => elabAxiom $(quote thyNm) cmd
      | _ => throwError "unhandled command:{indentD cmd}"
  )

-- Reflect definitions from the prelude as `Checked*`.
run_meta do
  let thyData ← mkInitTheoryData default default
  let addAx (nm : Name) := do
    let .axiomInfo i ← withEnv thyData.env <| getConstInfo nm | throwError "internal error"
    addCheckedAx thyData.env i
  let addDef (nm : Name) := do
    let .defnInfo i ← withEnv thyData.env <| getConstInfo nm | throwError "internal error"
    addCheckedDef thyData.env i
  -- TODO: fold
  addDef `Identity.rfl₀
  addDef `Identity.rfl₁
  addDef `Identity.symm₀
  addDef `Identity.symm₁
  addDef `Identity.trans₀
  addDef `Identity.trans₁
  addAx `sorryAx₀
  addAx `sorryAx₁
  addAx `sorryAx₂

end SynthLean
