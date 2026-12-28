/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Lean

/-!
# Kernel replay of the library

`lake exe check_replay <module>...` sends every declaration of the given modules back through
Lean's kernel, using the toolchain's own `Lean.Kernel.Environment.replay`, which is what
`leanchecker` uses. It catches a declaration that reached a compiled file without the kernel
checking it, for instance through `set_option debug.skipKernelTC true` and `addDecl`. Such a
declaration can look clean to `#print axioms` and to the other checkers, since they read the
compiled file and trust it.

`leanchecker` loads Mathlib once for each module and runs every module at once, which needs more
memory than this machine has. Here, Mathlib and every other import from outside the given modules
is loaded once, as trusted, and the given modules' declarations are replayed together, in
dependency order. Mathlib isn't replayed, but modules of TauCeti and `Vendor` are,
so every one a given module imports must be given too.

It fails if a given module has no compiled file, imports a project module that isn't given, or if a
name is declared twice, in two given modules or in a given module and an import. Otherwise two
modules never imported together could each supply a name, and one could be replayed against the
other's definition.

`--timings <file>`, before the modules, also writes to `<file>`, as JSON, the seconds spent reading
the compiled files, importing the trusted modules, comparing with them and replaying, and the
number of declarations of each module. It changes nothing else: the same call replays the same
constants, and the output and the exit status are the same. `--timings <file> --each` is for
measuring only. It replays the constants one at a time, in the order `replay` uses, each through
`replay` itself, and adds the seconds each one took, the seconds of each module, and the 20
slowest. Without `--timings` nothing is timed.

Two more ways to run it serve a cache of verdicts kept by `mfg.py`, and neither changes a run
without them.

`--manifest <module>...` checks nothing. For each module it prints one line of JSON: its name, the
compiled files read for it, and its imports as written in the compiled file, those of the project
and the others.

`--trusted <file> <module>...` replays the given modules only. `<file>` names, one to a line, the
modules that a past run replayed with these same contents. They are read, so that the checks on
names and on imports cover them as before, and are then loaded as Mathlib is, unreplayed. A trusted
module may import only trusted modules. Each given module must also be closed: every constant its
declarations use is declared in it or in a module it imports, directly or through other imports.
Lean never writes a module that isn't, but one made by hand could use a constant of a module it
doesn't import, and a verdict remembered for its contents and its imports' would then say nothing
of that module.
-/

open Lean

namespace CheckReplay

/-- Is `mod` one of the project's modules, or of a dependency replayed with them? Only Mathlib and
the packages it depends on are trusted unreplayed. -/
def inProject (mod : Name) : Bool :=
  [`AnalysisBase, `PDEBase, `NumericsBase, `MFG, `Papers, `Challenges, `Vendor, `TauCeti].any
    (·.isPrefixOf mod)

/-- The compiled files of a module: the main one, and its server and private parts if it has
them. -/
def partFiles (mod : Name) : IO (Array System.FilePath) := do
  let file ← findOLean mod
  unless ← file.pathExists do
    throw <| IO.userError s!"{mod} has no compiled file at {file}: build it first"
  let mut files := #[file]
  let server := OLeanLevel.server.adjustFileName file
  if ← server.pathExists then
    files := files.push server
    let priv := OLeanLevel.private.adjustFileName file
    if ← priv.pathExists then
      files := files.push priv
  return files

/-- The data of a compiled module, with its server and private parts if it has them. -/
def readParts (mod : Name) : IO (Array (ModuleData × CompactedRegion)) := do
  readModuleDataParts (← partFiles mod)

/-- `--manifest`: what was read for each module, and what it imports. Nothing is checked. -/
def manifest (mods : List String) : IO UInt32 := do
  for m in mods do
    let files ← partFiles m.toName
    let some (data, _) := (← readModuleDataParts files).back?
      | throw <| IO.userError s!"{m} has no module data"
    let (project, others) := (data.imports.map (·.module)).partition inProject
    IO.println <| Json.compress <| Json.mkObj [("module", toJson m.toName),
      ("parts", toJson (files.map (·.toString))), ("project", toJson project),
      ("external", toJson others)]
  return 0

/-- The modules that `mod` imports, directly or through other imports, and `mod` itself. -/
partial def reach (graph : Std.HashMap Name (Array Name)) (mod : Name) : Std.HashSet Name :=
  go [mod] {}
where
  go : List Name → Std.HashSet Name → Std.HashSet Name
    | [], found => found
    | m :: rest, found =>
      if found.contains m then go rest found
      else go ((graph.getD m #[]).toList ++ rest) (found.insert m)

/-- The closed-reference check of `--trusted`. `modules` are the replayed modules, with their
imports and their constants, and `owners` says which of them declare a name. -/
def unclosed (env : Environment) (modules : Array (Name × Array Name × Array ConstantInfo))
    (owners : Std.HashMap Name (List Name)) : Array String := Id.run do
  let mut graph : Std.HashMap Name (Array Name) := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    graph := graph.insert name (data.imports.map (·.module))
  for (mod, imports, _) in modules do
    graph := graph.insert mod imports
  let mut problems := #[]
  for (mod, _, constants) in modules do
    let visible := reach graph mod
    for c in constants do
      for used in c.getUsedConstantsAsSet do
        let here := (owners.getD used []).any visible.contains
        -- Several imports may each declare an auxiliary declaration made on demand, such as
        -- `f.congr_simp`, and the environment names one of them. The others are looked for only
        -- when that one isn't among the module's imports, which is rare.
        let imported := (env.getModuleIdxFor? used).any fun i =>
          visible.contains env.header.moduleNames[i.toNat]! ||
            (env.header.moduleNames.zip env.header.moduleData).any fun (name, data) =>
              visible.contains name && data.constNames.contains used
        unless here || imported do
          problems := problems.push
            s!"{c.name} of {mod} uses {used}, which neither {mod} nor a module it imports declares"
  return problems

/-- Two modules may each generate the same auxiliary declaration on demand, such as an equation
lemma `f.eq_1`. That's harmless only if the two copies are identical. -/
def sameDecl (a b : ConstantInfo) : Bool :=
  a.levelParams == b.levelParams && a.type == b.type && a.value? == b.value? &&
    a.isTheorem == b.isTheorem && a.isDefinition == b.isDefinition

/-- The state of a replay one constant at a time. `todo` and `pending` are the `remaining` and
`pending` of `Lean.Kernel.Environment.Replay.State`. -/
structure Each where
  constants : Std.HashMap Name ConstantInfo
  todo : IO.Ref NameSet
  pending : IO.Ref NameSet
  env : IO.Ref Kernel.Environment
  postponed : IO.Ref (Std.HashMap Name ConstantInfo)
  nanos : IO.Ref (Array (Name × Nat))

/-- Replay `n`, after the constants it uses, as `Replay.replayConstant` does, but through one call
of `replay` on `n` alone, which is timed. An inductive type goes with the types of its block and
their constructors, which `replay` needs to state it. Constructors and recursors wait for the end,
as in `replay`, which compares them there with the ones the kernel generated. -/
partial def Each.visit (e : Each) (n : Name) : IO Unit := do
  unless (← e.todo.get).contains n do return
  e.todo.modify (·.erase n)
  e.pending.modify (·.insert n)
  let some ci := e.constants[n]? | unreachable!
  for u in ci.getUsedConstantsAsSet do e.visit u
  unless (← e.pending.get).contains n do return
  if ci matches .ctorInfo _ | .recInfo _ then
    e.postponed.modify (·.insert n ci)
    e.pending.modify (·.erase n)
    return
  let mut group : Std.HashMap Name ConstantInfo := ({} : Std.HashMap Name ConstantInfo).insert n ci
  if let .inductInfo info := ci then
    for o in info.all do
      e.todo.modify (·.erase o)
      e.pending.modify (·.erase o)
      group := group.insert o e.constants[o]!
    for o in info.all do
      for c in e.constants[o]!.inductiveVal!.ctors do
        group := group.insert c e.constants[c]!
        for u in e.constants[c]!.getUsedConstantsAsSet do e.visit u
  let start ← IO.monoNanosNow
  e.env.set (← (← e.env.get).replay group)
  e.nanos.modify (·.push (n, (← IO.monoNanosNow) - start))
  e.pending.modify (·.erase n)

/-- Replay `constants` one at a time, and return the nanoseconds each took, and the nanoseconds
of the comparison of the constructors and recursors at the end. -/
def replayEach (constants : Std.HashMap Name ConstantInfo) (env : Kernel.Environment) :
    IO (Array (Name × Nat) × Nat) := do
  let mut remaining : NameSet := {}
  for (n, ci) in constants.toList do
    if !ci.isUnsafe && !ci.isPartial then
      remaining := remaining.insert n
  let e : Each := {
    constants, todo := ← IO.mkRef remaining, pending := ← IO.mkRef {}, env := ← IO.mkRef env,
    postponed := ← IO.mkRef {}, nanos := ← IO.mkRef #[] }
  for n in remaining do e.visit n
  let start ← IO.monoNanosNow
  discard <| (← e.env.get).replay (← e.postponed.get)
  return (← e.nanos.get, (← IO.monoNanosNow) - start)

def seconds (nanos : Nat) : Json := toJson (nanos.toFloat / 1e9)

/-- The timings, as JSON. `marks` are the times at the start and after each of the four steps. -/
def report (marks : Array Nat) (constants : Std.HashMap Name ConstantInfo)
    (owner : Std.HashMap Name Name) (mods : NameSet) (each : Option (Array (Name × Nat) × Nat)) :
    Json := Id.run do
  let mut count : Std.HashMap Name Nat := {}
  let mut time : Std.HashMap Name Nat := {}
  for (n, _) in constants do
    count := count.insert owner[n]! (count.getD owner[n]! 0 + 1)
  for (n, t) in (each.map (·.1)).getD #[] do
    time := time.insert owner[n]! (time.getD owner[n]! 0 + t)
  let modules := mods.toArray.qsort (·.toString < ·.toString) |>.map fun m =>
    Json.mkObj <| [("module", toJson m), ("declarations", toJson (count.getD m 0))] ++
      (if each.isSome then [("seconds", seconds (time.getD m 0))] else [])
  let step (i : Nat) : Json := seconds (marks[i + 1]! - marks[i]!)
  let mut fields := [
    ("seconds", Json.mkObj [("read", step 0), ("import", step 1), ("compare", step 2),
      ("replay", step 3), ("total", seconds (marks[4]! - marks[0]!))]),
    ("declarations", toJson constants.size), ("modules", Json.arr modules)]
  if let some (each, last) := each then
    let sorted := each.qsort (·.2 > ·.2)
    let row (p : Name × Nat) : Json :=
      Json.mkObj [("declaration", toJson p.1), ("module", toJson owner[p.1]!),
        ("seconds", seconds p.2)]
    fields := fields ++ [("replayed one at a time", toJson sorted.size),
      ("constructors and recursors, seconds", seconds last),
      ("slowest", Json.arr (sorted.extract 0 20 |>.map row)),
      ("each", Json.arr (sorted.map fun p => Json.arr #[toJson p.1, seconds p.2]))]
  return Json.mkObj fields

end CheckReplay

open CheckReplay in
unsafe def main (args : List String) : IO UInt32 := do
  let mut marks := #[← IO.monoNanosNow]
  initSearchPath (← findSysroot)
  let (timings?, each, args) := match args with
    | "--timings" :: file :: "--each" :: rest => (some file, true, rest)
    | "--timings" :: file :: rest => (some file, false, rest)
    | _ => (none, false, args)
  if let "--manifest" :: mods := args then
    return ← manifest mods
  let (trusted?, args) ← match args with
    | "--trusted" :: file :: rest =>
      let names := (← IO.FS.lines file).filter (· != "")
      pure (some (names.foldl (fun s m => s.insert m.toName) ({} : NameSet)), rest)
    | _ => pure (none, args)
  if args.isEmpty && trusted?.isNone then
    IO.eprintln "usage: lake exe check_replay <module>..."
    return 2
  let given : NameSet := args.foldl (fun s m => s.insert m.toName) {}
  let trusted : NameSet := trusted?.getD {}
  -- Only with `--trusted`: the constants to replay, and what the closed-reference check reads.
  let mut mine : Std.HashMap Name ConstantInfo := {}
  let mut owners : Std.HashMap Name (List Name) := {}
  let mut replayed : Array (Name × Array Name × Array ConstantInfo) := #[]
  let mut external : Array Import := #[]
  let mut seen : NameSet := {}
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut owner : Std.HashMap Name Name := {}
  let mut problems : Array String := #[]
  for mod in given do
    let parts ← readParts mod
    let some (data, _) := parts.back? | throw <| IO.userError s!"{mod} has no module data"
    for imp in data.imports do
      if given.contains imp.module then continue
      if trusted.contains imp.module then continue
      if inProject imp.module then
        problems := problems.push s!"{mod} imports {imp.module}, which isn't being replayed"
      else unless seen.contains imp.module do
        seen := seen.insert imp.module
        external := external.push { module := imp.module }
    -- The last part is the most private, and contains all the others' constants.
    for c in data.constants do
      if let some other := owner[c.name]? then
        if other != mod && !(constants[c.name]?.any (sameDecl · c)) then
          problems := problems.push s!"{c.name} is declared in both {other} and {mod}"
      owner := owner.insert c.name mod
      constants := constants.insert c.name c
      if trusted?.isSome then
        mine := mine.insert c.name c
        owners := owners.insert c.name (mod :: owners.getD c.name [])
    if trusted?.isSome then
      replayed := replayed.push (mod, data.imports.map (·.module), data.constants)
  for mod in trusted do
    if given.contains mod then
      problems := problems.push s!"{mod} is both trusted and to be replayed"
      continue
    let parts ← readParts mod
    let some (data, _) := parts.back? | throw <| IO.userError s!"{mod} has no module data"
    for imp in data.imports do
      if trusted.contains imp.module then continue
      if given.contains imp.module then
        problems := problems.push s!"{mod} is trusted, but imports {imp.module}, which is replayed"
      else if inProject imp.module then
        problems := problems.push s!"{mod} imports {imp.module}, which isn't being replayed"
      else unless seen.contains imp.module do
        seen := seen.insert imp.module
        external := external.push { module := imp.module }
    for c in data.constants do
      if let some other := owner[c.name]? then
        if other != mod && !(constants[c.name]?.any (sameDecl · c)) then
          problems := problems.push s!"{c.name} is declared in both {other} and {mod}"
      owner := owner.insert c.name mod
      constants := constants.insert c.name c
  unless problems.isEmpty do
    IO.eprintln s!"check_replay: FAIL ({problems.size} problems)"
    for p in problems do IO.eprintln s!"  {p}"
    return 1
  marks := marks.push (← IO.monoNanosNow)
  -- The trusted modules are loaded as Mathlib is. From here on, `constants` are those to replay.
  let loaded := external ++ trusted.toArray.map ({ module := · })
  let env ← importModules loaded {} (trustLevel := 0)
  if trusted?.isSome then
    constants := mine
    problems := unclosed env replayed owners
  marks := marks.push (← IO.monoNanosNow)
  for (n, c) in constants do
    if let some d := env.find? n then
      if sameDecl d c then
        constants := constants.erase n
      else
        problems := problems.push s!"{n} is declared both in {owner[n]!} and in an import"
  unless problems.isEmpty do
    IO.eprintln s!"check_replay: FAIL ({problems.size} problems)"
    for p in problems do IO.eprintln s!"  {p}"
    return 1
  marks := marks.push (← IO.monoNanosNow)
  let mut nanos := none
  try
    if each then
      nanos := some (← replayEach constants env.toKernelEnv)
    else
      discard <| env.toKernelEnv.replay constants
  catch e =>
    IO.eprintln s!"check_replay: FAIL, the kernel rejects a declaration\n  {e}"
    return 1
  marks := marks.push (← IO.monoNanosNow)
  if let some file := timings? then
    try
      IO.FS.writeFile file ((report marks constants owner given nanos).compress ++ "\n")
    catch e =>  -- Timings that can't be written never change the verdict.
      IO.eprintln s!"check_replay: the timings weren't written to {file}: {e}"
  if trusted?.isSome then
    IO.println <| s!"check_replay: OK ({constants.size} declarations in {given.size} modules, " ++
      s!"{trusted.size} modules trusted)"
  else
    IO.println s!"check_replay: OK ({constants.size} declarations in {given.size} modules)"
  return 0
