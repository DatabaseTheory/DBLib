/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer
-/
module

import Lean

/-!
Check the library's imports, axioms and documentation.
Read the private module data so that declarations hidden
from clients are checked as well. Each additional
`Module:proof` after `--test-proofs` selects a private
test proof for the same axiom check.

Separately, `--import-all` reports new uses of `import all`
on a pull request without loading any library modules.

Key declarations:

* `main`
-/

open Lean

/- Lean can merge proofs with the same name and type,
even when one of them is an axiom. Keep each module's
own declarations and the origins of repeated names. -/
private structure Sources where
  trees : Array (ConstTrie ConstantInfo)
  duplicates : NameMap (Array Nat)
  imports : Array Nat

/- Modules are loaded in dependency order. Bit j in row i
marks i itself or one of its transitive imports, including
private imports. -/
private def sources (env : Environment) : IO Sources := do
  let mut trees := #[]
  let mut imports : Array Nat := #[]
  for data in env.header.moduleData, i in [:env.header.moduleData.size] do
    let some tree := data.constTrie?
      | throw <| IO.userError "missing module declarations"
    trees := trees.push tree
    let mut bits := 1 <<< i
    for dep in data.imports do
      let some j := env.getModuleIdx? dep.module
        | throw <| IO.userError s!"missing import {dep.module}"
      bits := bits ||| imports[j.toNat]!
    imports := imports.push bits
  let mut duplicates : NameMap (Array Nat) := {}
  for dup in ImportedConsts.collectDuplicates (trees.mapIdx (·, ·)) do
    duplicates := duplicates.insert dup.name (dup.entries.map Prod.snd)
  return { trees, duplicates, imports }

/- Cache only completed checks. Within a single check,
visiting a declaration once also breaks dependency
cycles between inductive types and their constructors. -/
private abbrev Checked := PersistentHashSet (Nat × Name)

/- Follow the constants in each original type and body.
For a repeated name, check every version in the referring
module's imports, without bringing in unrelated clients. -/
private def checkAxioms (env : Environment) (src : Sources) (checked : Checked)
    (mod : Name) (decl : Name) : IO (Option Checked) := do
  let some idx := env.getModuleIdx? mod
    | throw <| IO.userError s!"missing module {mod}"
  let mut todo := #[(idx.toNat, decl)]
  let mut seen := checked
  let mut ok := true
  while let some (i, n) := todo.back? do
    todo := todo.pop
    if seen.contains (i, n) then continue
    seen := seen.insert (i, n)
    let some info := src.trees[i]!.find? n
      | throw <| IO.userError s!"missing declaration {n} in {mod}"
    if info.isAxiom &&
        ![``propext, ``Classical.choice, ``Quot.sound].contains n then
      IO.eprintln s!"{mod}: {decl} depends on forbidden axiom {n}"
      ok := false
    for dep in info.getUsedConstantsAsSet do
      let some first := env.getModuleIdxFor? dep
        | throw <| IO.userError s!"missing dependency {dep} of {n}"
      let owners := src.duplicates.getD dep #[first.toNat]
      let origins := owners.filter src.imports[i]!.testBit
      if origins.isEmpty then
        throw <| IO.userError s!"missing dependency {dep} of {n}"
      for j in origins do
        todo := todo.push (j, dep)
  return if ok then some seen else none

/- Lean loads dependencies before their importers.
Track reachability of Mathlib.Init and test modules
separately for each module in this shared environment. -/
private def checkLibrary (env : Environment) (modules : NameSet)
    (proofs : List (Name × Name)) : IO UInt32 := do
  let src ← sources env
  let mut verified : Checked := {}
  let mut withInit : NameSet := {}
  let mut exportsInit : NameSet := {}
  let mut viaTests : NameMap Name := {}
  let mut failed := false
  let mut checked := 0
  let mut skipped := 0
  let mut found := 0
  for mod in env.header.modules, data in env.header.moduleData do
    let name := mod.module
    -- Private imports enable linters in this module.
    -- Only public imports propagate to ordinary clients.
    if name == `Mathlib.Init || data.imports.any fun i =>
        i.isExported && exportsInit.contains i.module then
      exportsInit := exportsInit.insert name
    if name == `Mathlib.Init || data.imports.any fun i =>
        exportsInit.contains i.module ||
          (i.importAll && withInit.contains i.module) then
      withInit := withInit.insert name
    if name.getRoot == `Tests then
      viaTests := viaTests.insert name name
    else if let some test :=
        data.imports.findSome? (fun i => viaTests.find? i.module) then
      viaTests := viaTests.insert name test
    unless modules.contains name do continue
    found := found + 1
    unless mod.hasData && mod.importAll do
      throw <| IO.userError s!"missing private module data for {name}"
    unless withInit.contains name do
      IO.eprintln s!"{name} does not import Mathlib.Init"
      failed := true
    if let some test := viaTests.find? name then
      IO.eprintln s!"{name} depends on test module {test}"
      failed := true

    -- This array contains all kernel declarations.
    -- Extra names in the IR have no logical content.
    for decl in data.constants do
      if decl.isUnsafe then
        skipped := skipped + 1
        continue
      checked := checked + 1
      if let some seen ← checkAxioms env src verified name decl.name then
        verified := seen
      else
        failed := true
  unless found == modules.size do
    throw <| IO.userError s!"expected {modules.size} modules but loaded {found}"
  for (mod, decl) in proofs do
    if let some seen ← checkAxioms env src verified mod decl then
      verified := seen
    else
      failed := true
  IO.println s!"Checked {found} module(s) and {checked} declarations. \
    Unsafe declarations skipped: {skipped}. Test proofs: {proofs.length}."
  return if failed then 1 else 0

/- Only the first command after the imports can supply
the overview. Later section comments do not count. -/
private def hasOverview (env : Environment) (file : String) : IO Bool := do
  let ctx := Parser.mkInputContext (← IO.FS.readFile file) file
  let (_, state, log) ← Parser.parseHeader ctx
  let (cmd, _, log) := Parser.parseCommand ctx {env, options := {}} state log
  unless !log.hasErrors && cmd.isOfKind ``Parser.Command.moduleDoc do
    return false
  let lines := (cmd[1][0].getAtomVal.splitOn "\n").map (·.trimAscii.toString)
    |>.filter (!·.isEmpty)
  let prose := lines.takeWhile (· != "Key declarations:")
  let entry :: _ := lines.drop (prose.length + 1) | return false
  return entry.startsWith "* " && prose.any fun line =>
    !line.startsWith "#" && !line.startsWith "* " && !line.startsWith "- "

/- An overlapping parent in an extends clause generates
both a projection and copies of its unshared fields.
Those copies point to the parent in the source. -/
private def fromParent (env : Environment) (name : Name)
    (pos : Position) : Bool := Id.run do
  let some info := getStructureInfo? env name.getPrefix | return false
  for parent in info.parentInfo do
    if name == parent.projFn then return true
    if env.isProjectionFn name then
      if let some r := declRangeExt.find? (level := .server) env parent.projFn then
        if r.selectionRange.pos == pos then return true
  return false

/- Generated declarations normally have no source range
or point only to the identifier that generated them.
Fields and constructors can also have single-token
ranges. Exclude automatic parent projections and
implicit constructors pointing to the structure name. -/
private def publicSource? (env : Environment) (decl : ConstantInfo) :
    Option Position := do
  let name := decl.name
  guard (!isPrivateName name)
  let r ← declRangeExt.find? (level := .server) env name
  if let .ctorInfo ctor := decl then
    let parent ← declRangeExt.find? (level := .server) env ctor.induct
    guard (r.selectionRange.pos != parent.selectionRange.pos)
  else
    guard (!fromParent env name r.selectionRange.pos)
    guard (env.isProjectionFn name || r.range != r.selectionRange)
  return r.selectionRange.pos

/- Require a docstring on the declaration itself.
Inheriting another declaration's docs is insufficient. -/
private def hasDoc (env : Environment) (name : Name) : Bool :=
  if let some md := docStringExt.find? (level := .server) env name then
    !md.trimAscii.isEmpty
  else if let some doc :=
      versoDocStringExt.find? (level := .server) env name then
    !doc.text.isEmpty || !doc.subsections.isEmpty
  else
    false

/- Check library sources against the documentation
metadata in their freshly built modules. -/
private def checkDocs (env : Environment) (args : List String) : IO UInt32 := do
  let mut failed := false
  for mod in args do
    let file := mod.replace "." "/" ++ ".lean"
    unless ← hasOverview env file do
      IO.eprintln s!"{file}: expected a module overview after imports with \
        a paragraph and a 'Key declarations:' list starting with '* '"
      failed := true
    let some idx := env.getModuleIdx? mod.toName
      | throw <| IO.userError s!"missing module {mod}"
    for decl in env.header.moduleData[idx.toNat]!.constants do
      let some pos := publicSource? env decl | continue
      unless hasDoc env decl.name do
        IO.eprintln s!"{file}:{pos.line}:{pos.column}: \
          missing docstring for {decl.name}"
        failed := true
  return if failed then 1 else 0

/- The PR driver supplies each path and its old source,
using an empty string for a new file. -/
private structure ChangedFile where
  path : String
  previous : String
  deriving FromJson

/- Record the line of each explicit `all` token.
Parse only the header, without loading any imports. -/
private def importAllLines (path source : String) :
    IO (Array (Name × Nat)) := do
  let ctx := Parser.mkInputContext source path
  let (header, _, log) ← Parser.parseHeader ctx
  if log.hasErrors then
    throw <| IO.userError s!"{path}: invalid module header"
  let `(Parser.Module.header| $[module]? $[prelude]? $imports*) := header
    | throw <| IO.userError s!"{path}: expected module header"
  let mut lines := #[]
  for stx in imports do
    let `(Parser.Module.import| $[meta]? import all%$tk $mod) := stx
      | continue
    let some pos := tk.getPos?
      | throw <| IO.userError s!"{path}: missing position of 'all'"
    lines := lines.push (mod.getId, (ctx.fileMap.toPosition pos).line)
  return lines

/- Match one old import to each current occurrence.
Moving an import or reformatting it needs no warning. -/
private def reportImportAll : IO UInt32 := do
  let line ← (← IO.getStdin).getLine
  let files : Array ChangedFile ← IO.ofExcept (Json.parse line >>= fromJson?)
  let mut warnings := #[]
  for file in files do
    let old ← importAllLines file.path file.previous
    let mut remaining := old.toList.map Prod.fst
    let current ← IO.FS.readFile file.path
    for (mod, line) in ← importAllLines file.path current do
      if remaining.contains mod then
        remaining := remaining.erase mod
      else
        warnings := warnings.push (file.path, line)
  IO.println (toJson warnings).compress
  return 0

/-- Check built modules or report new `import all` uses. -/
public def main (args : List String) : IO UInt32 := do
  if args == ["--import-all"] then return ← reportImportAll
  let (library, extra) := args.span (· != "--test-proofs")
  if library.isEmpty then
    throw <| IO.userError "expected library module names"
  if extra == ["--test-proofs"] then
    throw <| IO.userError "expected a private test proof"
  let proofs ← (extra.drop 1).mapM fun arg => do
    let [mod, decl] := arg.splitOn ":"
      | throw <| IO.userError s!"expected Module:proof, got {arg}"
    return (mod.toName, mkPrivateNameCore mod.toName decl.toName)
  initSearchPath (← findSysroot)
  let modules := library.map String.toName
  let imports := modules ++ proofs.map Prod.fst
  -- Ordinary imports omit proof bodies. Load them here,
  -- after Lake has built the entire dependency graph.
  unsafe enableInitializersExecution
  let env ← importModules (imports.toArray.map fun m => { module := m }) {}
    (level := .private) (loadExts := true)
  let names := modules.foldl NameSet.insert {}
  let result ← checkLibrary env names proofs
  let docs ← checkDocs env library
  return max result docs
