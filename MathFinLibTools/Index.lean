/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module
-- Exe tooling that loads the built library at run time, like `MathFinLibTools/Blueprint.lean`. It
-- imports no MathFinLib module at compile time, so building it compiles only core Lean and Batteries.
-- Batteries' linter API is `meta`, so the file is a meta section; each import is both plain (its
-- initializers run in the executable) and `meta` (the meta code may call it), as in `Blueprint.lean`.

public import Lean
public meta import Lean
public import Batteries.Tactic.Lint.Basic
public meta import Batteries.Tactic.Lint.Basic

/-!
# `mathfinlib_index` — the environment's account of every MathFinLib declaration

Loads the environment of the umbrella `MathFinLib` and writes one JSON record per declaration made
in a `MathFinLib.*` module (auto-generated and internal declarations excluded): its kind, module and
line, privacy, docstring, statement (pretty-printed, and the hash of its `Expr`, which does not
depend on binder names), the library declarations it uses, the subset in its statement, whether it mentions any
MathFinLib constant, and its core attributes (`simp`, `instance`).

`tools/verify/decl_index.py` reads the file; `find`, `decl_diff` and the ratchet's index metrics
are built on it (`docs/specs/2026-11-05-library-practices-design.md` §2).

Uses look through the compiler's auxiliary constants (`foo._proof_1`, `foo.match_1`, …): an edge
`a → b` means `b` occurs in `a`'s statement or value, directly or inside an auxiliary constant
that `a` refers to. The blueprint also tags a few objects defined upstream, such as Mathlib's Brownian
motion; `upstream_uses` lists those that `a` refers to, so that a result about one of them is placed on
the map (`tools/verify/program_tree.py`).

Run on the runner after `lake build` (the load is the same as `lake lint`'s), or locally with
the daemon down:

  `lake exe mathfinlib_index decl-index.json`
  `lake exe mathfinlib_index frontier-index.json 1 MathFinLibFrontier`
  `lake exe mathfinlib_index examples-index.json 1 MathFinLibExamples`
  `lake exe mathfinlib_index --public-api api-index.json`

The optional third argument selects the root. The examples index also reports the constants in
declaration values, excluding type expressions, and the axioms Lean collects for each declaration.
The gate follows value dependencies through local helpers to check the worked proofs. The
connector library `MathFinLibFrontier` (stated, unproved bridges; never imported by `MathFinLib`) is
indexed on its own, so its statements can be placed against the library's without entering the
library's own index.

The public API inventory uses Lean's exported environment, so it records the names available
through ordinary imports. Its structural fingerprints retain implicitness and universe positions.
-/

public meta section

open Lean Meta

namespace MathFinLibTools.Index

/-- The aggregators restate the library (`#guard_msgs` pins, blueprint tags) and declare
nothing of their own worth indexing. -/
def aggregators : List Name := [`MathFinLib.AxiomAudit, `MathFinLib.AxiomAuditGen, `MathFinLib.Blueprint]

/-- The module that declares `n`, if it is imported. -/
def moduleOf (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx]?

/-- Declared in a library module (aggregators included: their auxiliary constants are still
library constants, only not indexed). The connector library counts as library too, so a
connector's uses resolve to the MathFinLib declarations it states things about. -/
def inLibrary (env : Environment) (n : Name) : Bool :=
  match moduleOf env n with
  | some m => (`MathFinLib).isPrefixOf m || (`MathFinLibFrontier).isPrefixOf m ||
      (`MathFinLibExamples).isPrefixOf m
  | none => false

/-- The declaration a reader would name: not compiler-generated, not a constructor or recursor,
declared in a non-aggregator module under `root`. A private name is judged by its user-facing
part. -/
def indexed (root : Name) (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  inLibrary env n && root.isPrefixOf ((moduleOf env n).getD .anonymous) &&
    !(aggregators.contains ((moduleOf env n).getD .anonymous)) &&
    !(ci matches .ctorInfo _ | .recInfo _ | .quotInfo _) &&
    !env.isAutoDecl (privateToUserName n) &&
    -- `deriving DecidableEq` on an enumeration adds this theorem
    !(n matches .str _ "ofNat_ctorIdx")

def kindOf (env : Environment) (n : Name) : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => if isInstanceCore env n then "instance" else "def"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => if isStructure env n then "structure" else "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quot"

/-- Follow the given edges through auxiliary constants until reaching indexed declarations. -/
def indexedUses {m : Type → Type} [Monad m] (isIndexed : Name → Bool) (self : Name) (seeds : Array Name)
    (auxiliaryUses : Name → m (Array Name)) : m NameSet := do
  let mut out : NameSet := {}
  let mut seen : NameSet := {}
  let mut stack := seeds
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    if isIndexed c then
      if c != self then out := out.insert c
    else
      stack := stack ++ (← auxiliaryUses c)
  return out

/-- The indexed declarations `ci` refers to, looking through auxiliary library constants. -/
def usesOf (env : Environment) (isIndexed : Name → Bool) (self : Name) (ci : ConstantInfo) :
    NameSet := Id.run do
  indexedUses isIndexed self ci.getUsedConstantsAsSet.toArray fun c =>
    return if inLibrary env c then
      ((env.find? c).map (·.getUsedConstantsAsSet.toArray)).getD #[]
    else #[]

/-- The constants of other packages that the blueprint tags, read from its export
(`docs/blueprint_nodes.json`); none if there is no export. -/
def upstreamNodes (env : Environment) (path : System.FilePath := "docs/blueprint_nodes.json") :
    IO NameHashSet := do
  unless ← path.pathExists do return {}
  let text ← IO.FS.readFile path
  let nodes ← IO.ofExcept ((Json.parse text).bind (·.getArr?))
  return nodes.foldl (init := {}) fun s node =>
    match node.getObjValAs? String "name" with
    | .ok name =>
      let n := name.toName
      if env.contains n && !inLibrary env n then s.insert n else s
    | .error _ => s

/-- The tagged upstream constants `ci` refers to, looking through auxiliary library constants and
through the constants of the modules that declare the tagged ones: `IsBrownianReal` extends the
tagged `IsPreBrownianReal` in the same module. -/
def upstreamUsesOf (env : Environment) (isIndexed : Name → Bool) (upstream : NameHashSet)
    (self : Name) (ci : ConstantInfo) : Array Name := Id.run do
  if upstream.isEmpty then return #[]
  let modules := upstream.fold (init := ({} : NameHashSet)) fun s n =>
    ((moduleOf env n).map s.insert).getD s
  let found ← indexedUses (fun c => upstream.contains c || isIndexed c) self
    ci.getUsedConstantsAsSet.toArray fun c =>
      return if inLibrary env c || ((moduleOf env c).map modules.contains).getD false then
        ((env.find? c).map (·.getUsedConstantsAsSet.toArray)).getD #[]
      else #[]
  return found.toArray.filter upstream.contains

/-- Constants in a value's term positions. Binder domains, type arguments and local type
annotations can repeat a statement's constants inside the value's expression. Expand let
bindings so a reference whose result is discarded or used only in a type earns no edge. -/
def valueConstants (env : Environment) (ci : ConstantInfo) : MetaM (Array Name) := do
  let some value := ci.value? (allowOpaque := true) | return #[]
  let value ← zetaReduce value
  let (_, names) ← (Meta.forEachExpr' (m := StateRefT NameHashSet MetaM) value fun e => do
    if ← Meta.isType e then
      return false
    if let .const c _ := e then
      if inLibrary env c then
        modify (·.insert c)
    return true).run {}
  return names.toArray

/-- The value dependencies of a client, expanding only auxiliary constants from its own
module. Indexed local helpers have their own value records. -/
def valueUsesOf (env : Environment) (isIndexed : Name → Bool) (self : Name) (ci : ConstantInfo) :
    MetaM NameSet := do
  let mod := moduleOf env self
  indexedUses isIndexed self (← valueConstants env ci) fun c => do
    if moduleOf env c == mod then
      if let some aux := env.find? c then
        return ← valueConstants env aux
    return #[]

-- The arity, zero-based claim position, and optional interpreter position of each price.
private def pricePositions (n : Name) : Option (Nat × Nat × Option Nat) :=
  if n == `MathFinLib.Market.price then some (8, 7, some 4)
  else if n == `MathFinLib.Contracts.HasCashflows.valueOf then some (9, 8, some 4)
  else if n == `MathFinLib.Market.exDividendPriceAt ||
      n == `MathFinLib.Market.cumDividendPriceAt then some (9, 8, some 4)
  else if n == `MathFinLib.Contracts.Contract.value ||
      n == `MathFinLib.Market.priceAt then some (7, 6, none)
  else if n == `MathFinLib.Market.americanPrice then some (7, 5, none)
  else none

/-- Discover the actual claim arguments and named interpreters of price applications in a
theorem's conclusion. Binder domains do not earn coverage, even when they contain a price. -/
def priceSubjects (type : Expr) (isIndexed : Name → Bool) : NameSet := Id.run do
  let mut names : NameSet := {}
  let mut todo := #[type]
  let mut seen : ExprSet := {}
  while let some e := todo.back? do
    todo := todo.pop
    if seen.contains e then continue
    seen := seen.insert e
    match e with
    | .app f a =>
      if let .const n _ := e.getAppFn then
        if let some (arity, claim, via) := pricePositions n then
          if e.getAppNumArgs == arity then
            let args := e.getAppArgs
            for h in (args[claim]!.getUsedConstants) do
              if isIndexed h then names := names.insert h
            if let some i := via then
              if let .const h _ := args[i]!.getAppFn then
                names := names.insert h
      todo := (todo.push f).push a
    | .forallE _ _ body _ | .lam _ _ body _ => todo := todo.push body
    | .mdata _ body | .proj _ _ body => todo := todo.push body
    | .letE _ _ value body _ => todo := todo.push (body.instantiate1 value)
    | _ => pure ()
  return names

/-- The statement on one line, or the raw `Expr` if the delaborator fails. -/
def ppType (t : Expr) : MetaM String := do
  try
    return (← ppExpr t).pretty 100000
  catch _ =>
    return toString t

def record (env : Environment) (simps : SimpTheorems) (isIndexed : Name → Bool)
    (upstream : NameHashSet) (client : Bool) (n : Name) (ci : ConstantInfo) : MetaM Json := do
  let doc ← findDocString? env n
  let line := (← findDeclarationRanges? n).map (·.range.pos.line) |>.getD 0
  let uses := usesOf env isIndexed n ci
  let typeNames := ci.type.getUsedConstants
  let typeUsesLib := typeNames.any (inLibrary env)
  let subjects := if typeNames.any (fun p ↦ (pricePositions p).isSome) then
    priceSubjects ci.type isIndexed
  else {}
  let mut attrs : Array Json := #[]
  if simps.isLemma (.decl n) then attrs := attrs.push "simp"
  if isInstanceCore env n then attrs := attrs.push "instance"
  let extra ← if client then do
    let valueUses ← valueUsesOf env isIndexed n ci
    let axioms ← Lean.collectAxioms n
    pure [("value_uses", toJson (valueUses.toArray.qsort Name.lt)), ("axioms", toJson axioms)]
  else pure []
  return Json.mkObj ([
    ("name", toJson n),
    ("kind", kindOf env n ci),
    ("module", toJson ((moduleOf env n).getD .anonymous)),
    ("line", line),
    ("private", isPrivateName n),
    ("doc", match doc with | some d => Json.str d | none => Json.null),
    ("type", ← ppType ci.type),
    ("type_hash", toString ci.type.hash),
    ("type_uses_mathfin", typeUsesLib),
    ("type_uses", toJson ((typeNames.filter isIndexed).qsort Name.lt)),
    ("uses", toJson (uses.toArray.qsort Name.lt)),
    ("upstream_uses", toJson ((upstreamUsesOf env isIndexed upstream n ci).qsort Name.lt)),
    ("attrs", Json.arr attrs)] ++
    (if subjects.isEmpty then [] else
      [("price_subjects", toJson (subjects.toArray.qsort Name.lt))]) ++ extra)

/-- The indexed declarations, sorted. -/
def indexedNames (root : Name) (env : Environment) : Array Name :=
  (env.constants.map₁.fold (init := #[]) fun acc n ci =>
    if indexed root env n ci then acc.push n else acc).qsort Name.lt

/-- The records of one slice of the declarations. -/
def records (names : Array Name) (isIndexed : Name → Bool) (upstream : NameHashSet)
    (client : Bool) : MetaM (Array Json) := do
  let env ← getEnv
  let simps := simpExtension.getState env
  names.filterMapM fun n => do
    let some ci := env.find? n | return none
    return some (← record env simps isIndexed upstream client n ci)

/-! ## Public signatures -/

/-- Hash universe occurrences by parameter position, so alpha-renaming is harmless. -/
private def universeFingerprint (params : List Name) : Level → UInt64
  | .zero => 0
  | .succ l => mixHash 1 (universeFingerprint params l)
  | .max a b => mixHash 2 (mixHash (universeFingerprint params a) (universeFingerprint params b))
  | .imax a b => mixHash 3 (mixHash (universeFingerprint params a) (universeFingerprint params b))
  | .param n => mixHash 4 (hash (params.idxOf n))
  | .mvar id => mixHash 5 (hash id)

/-- A tagged kernel-type fingerprint. `Expr.hash` ignores binder mode and merges the lambda
and forall tags. Keep those distinctions, de Bruijn indices and universe positions. Ignore
binder names and elaborator metadata. -/
private def typeFingerprint (params : List Name) : Expr → UInt64
  | .bvar i => mixHash 0 (hash i)
  | .fvar id => mixHash 1 (hash id)
  | .mvar id => mixHash 2 (hash id)
  | .sort l => mixHash 3 (universeFingerprint params l)
  | .const n levels =>
    mixHash 4 (levels.foldl (fun h l ↦ mixHash h (universeFingerprint params l)) (hash n))
  | .app f a => mixHash 5 (mixHash (typeFingerprint params f) (typeFingerprint params a))
  | .lam _ d b info =>
    mixHash 6 (mixHash info.hash (mixHash (typeFingerprint params d) (typeFingerprint params b)))
  | .forallE _ d b info =>
    mixHash 7 (mixHash info.hash (mixHash (typeFingerprint params d) (typeFingerprint params b)))
  | .letE _ t v b nondep =>
    mixHash 8 (mixHash (hash nondep) (mixHash (typeFingerprint params t)
      (mixHash (typeFingerprint params v) (typeFingerprint params b))))
  | .lit l => mixHash 9 (hash l)
  | .mdata _ e => typeFingerprint params e
  | .proj n i e => mixHash 10 (mixHash (hash n) (mixHash (hash i) (typeFingerprint params e)))

/-- The exported kernel kind deliberately uses no environment extensions. -/
private def exportedKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- Every content module can be imported directly, even if the umbrella does not re-export it.
The three aggregator modules are verification or documentation tooling. -/
private def apiModules (root : Name) : IO (Array Name) := do
  let rootSource := modToFilePath "." root "lean"
  unless ← rootSource.pathExists do
    throw <| IO.userError s!"Public API root source not found: {rootSource}"
  let dir := rootSource.withExtension ""
  let files ← if ← dir.pathExists then dir.walkDir else pure #[]
  let modules ← (files.filter (fun file ↦ file.extension == some "lean")).mapM fun file ↦
    moduleNameOfFileName file (some ".")
  return (#[root] ++ (modules.filter fun m ↦ !aggregators.contains m)).qsort Name.lt

/-- Import the root publicly and each content module ordinarily. In the exported view of this
environment only the umbrella's public import closure is visible. In its ordinary view the
direct imports contribute their public declarations too, with private contents still unloaded. -/
def writePublicAPI (outPath : System.FilePath) (root : Name) : IO UInt32 := do
  let modules ← apiModules root
  let scope := modules.foldl (fun (s : NameSet) m ↦ s.insert m) {}
  let imports : Array Import := modules.filterMap fun m ↦
    if m == root then none else some { module := m, isExported := false }
  initSearchPath (← findSysroot)
  let env ← importModules (#[{ module := root }] ++ imports) {} (level := .exported)
  let reexports ← modules.mapM fun m => do
    let some i := env.getModuleIdx? m | throw <| IO.userError s!"Public API module not loaded: {m}"
    let some data := env.header.moduleData[i]? |
      throw <| IO.userError s!"Public API module data not loaded: {m}"
    let dependencies := data.imports.filterMap fun imp ↦
      if imp.isExported && scope.contains imp.module then some imp.module else none
    return (m.toString, toJson (dependencies.qsort Name.lt))
  let umbrella := env.setExporting true
  let declarations := env.constants.map₁.fold (init := []) fun out n ci => Id.run do
    let some mod := moduleOf env n | return out
    -- Keep generated constructors, projections and recursors. Drop numbered implementation
    -- artifacts (matchers, equation lemmas, proof auxiliaries) and names with macro scopes.
    if !scope.contains mod || n.isInternalDetail || n.hasMacroScopes then return out
    let fp := mixHash (hash ci.levelParams.length) (typeFingerprint ci.levelParams ci.type)
    return (n.toString, Json.mkObj [
      ("module", toJson mod),
      ("kind", toJson (exportedKind ci)),
      ("fingerprint", toJson (toString fp)),
      ("legacy_type_hash", toJson (toString ci.type.hash)),
      ("umbrella", toJson (umbrella.contains n))]) :: out
  let revision ← IO.getEnv "MATHFINLIB_INDEX_REVISION"
  let provenance := revision.toList.map fun rev => ("revision", toJson rev)
  let json := Json.mkObj ([
    ("schema", toJson "mathfinlib-public-api-v1"),
    ("root", toJson root),
    ("toolchain", toJson Lean.versionString),
    ("modules", toJson modules),
    ("reexports", Json.mkObj reexports.toList),
    ("declarations", Json.mkObj declarations)] ++ provenance)
  IO.FS.writeFile outPath (json.compress ++ "\n")
  return 0

end MathFinLibTools.Index

open MathFinLibTools.Index in
/-- `lake exe mathfinlib_index OUT.json [JOBS] [ROOT]`: pretty-printing the statements is the cost,
so the declarations are split into `JOBS` slices (default 4) elaborated on separate threads over
the same, immutable environment. `ROOT` (default `MathFinLib`) is the module loaded and indexed. -/
private unsafe def writeDeclarationIndex (args : List String) : IO UInt32 := do
  let some outPath := args.head?
    | IO.eprintln "usage: lake exe mathfinlib_index OUT.json [JOBS] [ROOT]"; return 2
  let jobs := max 1 ((args[1]?.bind String.toNat?).getD 4)
  let root := (args[2]?.map String.toName).getD `MathFinLib
  initSearchPath (← findSysroot)
  Lean.enableInitializersExecution
  let env ← importModules #[{ module := root }] {} (trustLevel := 1024) (loadExts := true)
  let ctx : Core.Context := {
    fileName := "<mathfinlib_index>", fileMap := default, maxHeartbeats := 0,
    options := ({} : Options).setBool `pp.universes false }
  let names := indexedNames root env
  let set : NameHashSet := names.foldl (·.insert ·) {}
  -- Resolve uses of library declarations in a client without re-exporting their records.
  let set := if root == `MathFinLibFrontier || root == `MathFinLibExamples then
    (indexedNames `MathFinLib env).foldl (·.insert ·) set
  else set
  let upstream ← upstreamNodes env
  let size := (names.size + jobs - 1) / jobs
  let tasks ← (List.range jobs).toArray.mapM fun j =>
    IO.asTask (prio := .dedicated) do
      let slice := names.extract (j * size) ((j + 1) * size)
      return (←
        ((records slice set.contains upstream (root == `MathFinLibExamples)).run' {} {}).toIO
          ctx { env }).1
  let mut out : Array Json := #[]
  for t in tasks do
    out := out ++ (← IO.ofExcept (← IO.wait t))
  let revision ← IO.getEnv "MATHFINLIB_INDEX_REVISION"
  let provenance := revision.toList.map fun rev => ("revision", toJson rev)
  let json := Json.mkObj ([("toolchain", toJson Lean.versionString), ("decls", Json.arr out)] ++ provenance)
  IO.FS.writeFile outPath (json.compress ++ "\n")
  return 0

unsafe def main (args : List String) : IO UInt32 :=
  match args with
  | ["--public-api", path] => MathFinLibTools.Index.writePublicAPI path `MathFinLib
  | ["--public-api", path, root] => MathFinLibTools.Index.writePublicAPI path root.toName
  | "--public-api" :: _ => do
    IO.eprintln "usage: lake exe mathfinlib_index --public-api OUT.json [ROOT]"
    return 2
  | _ => writeDeclarationIndex args
