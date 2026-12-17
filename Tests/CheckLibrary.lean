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
from clients are checked as well.

Separately, `--import-all` reports new uses of `import all`
on a pull request without loading any library modules.

Key declarations:

* `main`
-/

open Lean

/- Inspect the same transitive dependencies as
#print axioms, including those of private helpers. -/
private def checkAxioms (mod decl : Name) : CoreM Bool := do
  unless (← getEnv).contains decl do
    throwError "missing declaration {decl} in {mod}"
  let mut ok := true
  for ax in ← collectAxioms decl do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      IO.eprintln s!"{mod}: {decl} depends on forbidden axiom {ax}"
      ok := false
  return ok

/- Lean loads dependencies before their importers.
Track reachability of Mathlib.Init and test modules
separately for each module in this shared environment. -/
private def checkLibrary (modules : NameSet) : CoreM UInt32 := do
  let env ← getEnv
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
      throwError "missing private module data for {name}"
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
      unless ← checkAxioms name decl.name do
        failed := true
  unless found == modules.size do
    throwError "expected {modules.size} modules but loaded {found}"
  IO.println s!"Checked {found} module(s) and {checked} declarations. \
    Unsafe declarations skipped: {skipped}."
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
  if args.isEmpty then
    throw <| IO.userError "expected library module names"
  initSearchPath (← findSysroot)
  let modules := args.map String.toName
  -- Load the axiom extension once in this process.
  -- The private level also loads hidden declarations.
  unsafe enableInitializersExecution
  let env ← importModules (modules.toArray.map fun m => { module := m }) {}
    (level := .private) (loadExts := true)
  let ctx := { fileName := "Tests/CheckLibrary.lean", fileMap := default }
  let names := modules.foldl NameSet.insert {}
  let (result, _) ← (checkLibrary names).toIO ctx { env }
  let docs ← checkDocs env args
  return max result docs
