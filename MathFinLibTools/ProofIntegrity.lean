/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
import Lean

/-!
# Compiled proof integrity

The audit checks the kernel declarations of a list of built modules at private import level.
An axiom is checked even when nothing refers to it. Lean's collector follows types and bodies
through imported dependencies, whether or not those dependencies are part of the audited scope.

Source mode reads anonymous examples from their elaborated environments before Lean discards
them, following the approach in MathEconLib's
`CheckProofIntegrity.lean`. The Python driver supplies the complete project module inventory,
selects source files, and records source revision and fingerprints.
-/

open Lean

namespace MathFinLibTools.ProofIntegrity

private def allowedAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

private instance : MonadEnv (StateM Environment) where
  getEnv := get
  modifyEnv := modify

private def moduleOf (env : Environment) (name : Name) : Option Name := do
  let index ← env.getModuleIdxFor? name
  env.header.moduleNames[index]?

private structure Violation where
  declaration : Name
  module : Name
  dependency : Name
  dependencyModule : Option Name

private def Violation.toReportJson (v : Violation) : Json :=
  Json.mkObj [
    ("declaration", toJson v.declaration), ("module", toJson v.module),
    ("axiom", toJson v.dependency), ("axiom_module", toJson v.dependencyModule)]

private def checkAxioms (env : Environment) (module name : Name) : Array Name × Array Violation :=
  let axioms := (collectAxioms name : StateM Environment (Array Name)).run' env
  (axioms, axioms.filterMap fun axiomName ↦
    if allowedAxioms.contains axiomName then none
    else some ⟨name, module, axiomName, moduleOf env axiomName⟩)

private def writeReport (path : System.FilePath) (count : Nat) (violations : Array Violation)
    (fields : List (String × Json)) : IO UInt32 := do
  let report := Json.mkObj (fields ++ [
    ("status", toJson (if violations.isEmpty then "passed" else "failed")),
    ("toolchain", toJson Lean.versionString),
    ("axiom_collector", toJson "Lean.collectAxioms"),
    ("declarations_checked", toJson count),
    ("allowed_axioms", toJson allowedAxioms),
    ("violations", toJson (violations.map Violation.toReportJson))])
  IO.FS.writeFile path (report.pretty ++ "\n")
  for v in violations.extract 0 20 do
    IO.eprintln s!"{v.module}: {v.declaration} depends on unpermitted axiom {v.dependency}"
  if violations.size > 20 then
    IO.eprintln s!"See {path} for all {violations.size} violations."
  return if violations.isEmpty then 0 else 1

private unsafe def auditCompiled (path : System.FilePath) (modules : Array Name) : IO UInt32 := do
  let mut scope : NameMap Nat := {}
  for module in modules do
    if scope.contains module then
      throw <| IO.userError s!"Repeated module in the proof audit scope: {module}"
    scope := scope.insert module 0
  IO.println s!"Loading {modules.size} modules for the compiled proof audit."
  (← IO.getStdout).flush
  let env ← importModules (modules.map fun name ↦ { module := name }) {}
    (leakEnv := true) (loadExts := true) (level := .private)
  for module in modules do
    unless (env.getModuleIdx? module).isSome do
      throw <| IO.userError s!"Requested proof module was not loaded: {module}"
  let declarations := (env.constants.fold (init := #[]) fun decls name _ ↦
    match moduleOf env name with
    | some module => if scope.contains module then decls.push (module, name) else decls
    | none => decls).qsort fun a b ↦ Name.lt a.2 b.2
  if declarations.isEmpty then
    throw <| IO.userError "The requested modules contain no kernel declarations"
  let mut counts := scope
  let mut seenAxioms : NameSet := {}
  let mut violations : Array Violation := #[]
  for (module, name) in declarations do
    let (axioms, found) := checkAxioms env module name
    counts := counts.insert module ((counts.find? module).getD 0 + 1)
    seenAxioms := axioms.foldl (·.insert ·) seenAxioms
    violations := violations ++ found
  IO.println s!"Audited {declarations.size} kernel declarations in {modules.size} modules."
  writeReport path declarations.size violations [
    ("mode", toJson "compiled"),
    ("modules", toJson modules),
    ("axioms", toJson (seenAxioms.toArray.qsort Name.lt)),
    ("module_counts", Json.mkObj (modules.toList.map fun m ↦
      (m.toString, toJson ((counts.find? m).getD 0))))]

private def isExampleName : Name → Bool
  | .anonymous => false
  | .str parent part => part == "_example" || isExampleName parent
  | .num parent _ => isExampleName parent

private structure Examples where
  seen : NameMap (Expr × Option Expr) := {}
  count : Nat := 0
  violations : Array Violation := #[]

private def auditExample (module : Name) (ctx : Elab.ContextInfo) (report : Examples) : Examples := Id.run do
  let some name := ctx.parentDecl? | return report
  unless isExampleName name do return report
  let env := ctx.env.setExporting false
  let some info := env.checked.get.find? name | return report
  let body := (info.type, info.value? (allowOpaque := true))
  if report.seen.find? name == some body then return report
  return {
    seen := report.seen.insert name body
    count := report.count + 1
    violations := report.violations ++ (checkAxioms env module name).2
  }

private unsafe def auditSource (path source : System.FilePath) (module : Name) : IO UInt32 := do
  let input := Parser.mkInputContext (← IO.FS.readFile source) source.toString
  let options := ({} : Options)
    |>.setBool `autoImplicit false
    |>.setBool `relaxedAutoImplicit false
    |>.setBool `Elab.async false
    |>.setBool `internal.cmdlineSnapshots false
  let (header, parserState, messages) ← Parser.parseHeader input
  let (env, messages) ← Elab.processHeader header options messages input
    (leakEnv := true) (mainModule := module)
  let state ← Elab.IO.processCommands input parserState (Elab.Command.mkState env messages options)
  if state.commandState.messages.hasErrors then
    for message in state.commandState.messages.toList do
      IO.eprintln (← message.toString)
    throw <| IO.userError s!"Could not re-elaborate {source}"
  let mut count := 0
  let mut violations : Array Violation := #[]
  for tree in state.commandState.infoState.trees do
    let checked ← tree.foldInfoM (init := ({} : Examples)) fun ctx _ report ↦
      pure (auditExample module ctx report)
    count := count + checked.count
    violations := violations ++ checked.violations
  writeReport path count violations [
    ("mode", toJson "source"), ("source", toJson source.toString), ("module", toJson module)]

end MathFinLibTools.ProofIntegrity

open MathFinLibTools.ProofIntegrity in
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  Lean.enableInitializersExecution
  match args with
  | ["--source", report, source, module] => auditSource report source module.toName
  | report :: first :: rest => auditCompiled report ((first :: rest).toArray.map String.toName)
  | _ =>
    IO.eprintln "usage: mathfinlib_proof_integrity REPORT.json MODULE [MODULE ...]"
    IO.eprintln "       mathfinlib_proof_integrity --source REPORT.json FILE.lean MODULE"
    return 2
