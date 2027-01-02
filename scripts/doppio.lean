import LeanExport.Basic
import LeanExport.Parse

/- Use the toolchain's exporter, but select exact kernel names (including private names)
from the compiled modules. Reopen the export in a separate process; the parser returns
an untrusted map, never declarations added to the imported environment. -/
open Lean

private structure Request where
  modules : Array String
  targets : Array String
  wholeLibrary : Bool
  deriving FromJson

private def moduleOf (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx]?

private def theorems (env : Environment) (req : Request) : IO (Array Name) := do
  let mut modules : NameSet := {}
  for m in req.modules do
    if m.toName.getRoot == `MathFinLib then
      let expected := modToFilePath ".lake/build/lib/lean" m.toName "olean"
      let actual ← findOLean m.toName
      unless (← IO.FS.realPath actual) == (← IO.FS.realPath expected) do
        throw <| IO.userError s!"unexpected olean for {m}: {actual}"
    unless (env.getModuleIdx? m.toName).isSome do
      throw <| IO.userError s!"module not imported: {m}"
    modules := modules.insert m.toName
  let mut names := req.targets.map String.toName
  if req.wholeLibrary then
    names := (env.constants.fold (init := #[]) fun ns n info ↦
      if (info matches .thmInfo _) && modules.contains ((moduleOf env n).getD .anonymous)
      then ns.push n else ns).qsort Name.lt
  if names.isEmpty then throw <| IO.userError "empty theorem scope"
  for n in names do
    unless (env.find? n matches some (.thmInfo _)) do
      throw <| IO.userError s!"requested theorem missing from compiled modules: {n}"
  return names

/- LeanExport.Basic drops metadata and resets the let optimization hint. Its expression
interner uses Expr.eqv: alpha-equivalence, not equality of hashes or pretty-printed text. -/
private partial def normalized (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ b => some (normalized b)
    | .letE n t v b true => some (.letE n (normalized t) (normalized v) (normalized b) false)
    | _ => none

private def check (env : Environment) (names : Array Name) (parsed : LeanExport.ExportedEnv) : IO Unit := do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut axioms := #[]
  for n in parsed.constOrder do
    if let some (.axiomInfo ax) := parsed.constMap[n]? then
      unless allowed.contains n do throw <| IO.userError s!"unexpected axiom: {n}"
      let some (.axiomInfo orig) := env.find? n
        | throw <| IO.userError s!"unknown compiled axiom: {n}"
      unless !ax.isUnsafe && orig.levelParams == ax.levelParams && (normalized orig.type).eqv ax.type do
        throw <| IO.userError s!"wrong axiom declaration: {n}"
      axioms := axioms.push n.toString
  let mut checked := #[]
  for n in names do
    let some (.thmInfo orig) := env.find? n
      | throw <| IO.userError s!"missing compiled theorem: {n}"
    let some (.thmInfo thm) := parsed.constMap[n]?
      | throw <| IO.userError s!"requested theorem missing from export: {n}"
    unless orig.levelParams == thm.levelParams && (normalized orig.type).eqv thm.type do
      throw <| IO.userError s!"wrong statement: {n}"
    unless (normalized orig.value).eqv thm.value do
      throw <| IO.userError s!"wrong proof: {n}"
    let some m := moduleOf env n | throw <| IO.userError s!"no defining module: {n}"
    checked := checked.push <| Json.mkObj [
      ("name", toJson n.toString), ("module", toJson m.toString),
      ("universes", toJson (orig.levelParams.map fun u ↦ u.toString)),
      ("type_hash", toJson (toString thm.type.hash)), ("proof_hash", toJson (toString thm.value.hash))]
  IO.println <| (Json.mkObj [("targets", toJson checked), ("axioms", toJson axioms),
    ("constants", toJson parsed.constOrder.size)]).compress

def main (args : List String) : IO Unit := do
  let request :: action := args | throw <| IO.userError "expected request path"
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile request)
  let req : Request ← IO.ofExcept (fromJson? json)
  -- Release the parser's index tables before loading MathFinLib.
  let parsed? ← match action with
    | ["export"] => pure none
    | ["check", file] => do
      let handle ← IO.FS.Handle.mk file .read
      pure (some (← LeanExport.parseStream (.ofHandle handle)))
    | _ => throw <| IO.userError "expected export or check FILE"
  initSearchPath (← findSysroot)
  let env ← importModules (req.modules.map fun m ↦ { module := m.toName }) {}
    (leakEnv := true) (level := .private)
  let names ← theorems env req
  match parsed? with
  | none => LeanExport.dumpEnv env (some names.toList)
  | some parsed => check env names parsed
