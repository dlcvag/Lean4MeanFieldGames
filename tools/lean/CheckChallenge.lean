/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Lean

/-!
# Challenge checker

`lake exe check_challenge Challenges/Part/Chapter/Name.json` checks that the library proves what a
challenge states. It loads challenge and solution in separate environments, since they declare the
same names, and requires:

* a nonempty, duplicate-free list of targets, and no axiom beyond the project's three;
* that the challenge's imports don't reach its solution;
* that each target is a theorem in both environments, with an identical type;
* that every constant the statement depends on is identical in both, compared by kind and all data
  that bears on meaning, including inductive types, constructors and recursors;
* that the proof uses only the three permitted axioms;
* that the solution's source still exists, since a compiled file can outlive it.

`lake exe check_challenge --json <challenge.json>...` checks several challenges in one process and
prints one JSON line for each, with the exit code and output that checking it alone gives. Every
challenge is imported into one environment, and every solution into another, and each challenge
sees only what importing its own modules brings in.

`lake exe check_challenge --refutation <challenge.json> <target> <declaration> <module>` checks a
claim that a target is false. The declaration must prove the negation of the target's whole
statement, with its universes at level zero, since refuting that case refutes the universal claim.
A pointwise or weakened variant doesn't pass.
-/

open Lean

namespace CheckChallenge

/-- The only axioms permitted anywhere. A challenge's file can't widen this. -/
def projectAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Parsed form of the challenge's JSON file, in the format of `lake comparator`. -/
structure Spec where
  challenge_module : Name
  solution_module : Name
  theorem_names : Array Name
  permitted_axioms : Array Name

/-- Read a `Spec`, failing with a readable message on malformed input. -/
def Spec.load (path : String) : IO Spec := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let str (k : String) : IO String := IO.ofExcept (j.getObjValAs? String k)
  let arr (k : String) : IO (Array String) := IO.ofExcept (j.getObjValAs? (Array String) k)
  return {
    challenge_module := (← str "challenge_module").toName
    solution_module := (← str "solution_module").toName
    theorem_names := (← arr "theorem_names").map String.toName
    permitted_axioms := (← arr "permitted_axioms").map String.toName }

/-- Remove binder names, keeping binder annotations. The elaborator puts the module's name into
generated binder names, so they differ between a challenge and its solution, and `Expr.equal`
compares them. On the result, `Expr.equal` compares a statement including its annotations. -/
partial def withoutNames : Expr → Expr
  | .forallE _ t b i => .forallE `x (withoutNames t) (withoutNames b) i
  | .lam _ t b i => .lam `x (withoutNames t) (withoutNames b) i
  | .letE _ t v b d => .letE `x (withoutNames t) (withoutNames v) (withoutNames b) d
  | .mdata _ e => withoutNames e
  | .app f a => .app (withoutNames f) (withoutNames a)
  | .proj n i e => .proj n i (withoutNames e)
  | e => e

/-- Compare one constant across environments, by kind and all meaning-bearing data. The value of a
theorem isn't compared, since a proof doesn't affect the meaning of what mentions it. -/
def sameConstant : ConstantInfo → ConstantInfo → Bool
  | .axiomInfo a, .axiomInfo b =>
    a.levelParams == b.levelParams && a.type == b.type && a.isUnsafe == b.isUnsafe
  | .defnInfo a, .defnInfo b =>
    a.levelParams == b.levelParams && a.type == b.type && a.value == b.value &&
      a.safety == b.safety
  | .thmInfo a, .thmInfo b =>
    a.levelParams == b.levelParams && (withoutNames a.type).equal (withoutNames b.type)
  | .opaqueInfo a, .opaqueInfo b =>
    a.levelParams == b.levelParams && a.type == b.type && a.value == b.value &&
      a.isUnsafe == b.isUnsafe
  | .quotInfo a, .quotInfo b =>
    a.levelParams == b.levelParams && a.type == b.type && a.kind == b.kind
  | .inductInfo a, .inductInfo b =>
    a.levelParams == b.levelParams && a.type == b.type && a.numParams == b.numParams &&
      a.numIndices == b.numIndices && a.all == b.all && a.ctors == b.ctors &&
      a.numNested == b.numNested && a.isRec == b.isRec && a.isUnsafe == b.isUnsafe &&
      a.isReflexive == b.isReflexive
  | .ctorInfo a, .ctorInfo b =>
    a.levelParams == b.levelParams && a.type == b.type && a.induct == b.induct &&
      a.cidx == b.cidx && a.numParams == b.numParams && a.numFields == b.numFields &&
      a.isUnsafe == b.isUnsafe
  | .recInfo a, .recInfo b =>
    a.levelParams == b.levelParams && a.type == b.type && a.all == b.all &&
      a.numParams == b.numParams && a.numIndices == b.numIndices &&
      a.numMotives == b.numMotives && a.numMinors == b.numMinors && a.k == b.k &&
      a.isUnsafe == b.isUnsafe && a.rules.length == b.rules.length &&
      (a.rules.zip b.rules).all fun (x, y) =>
        x.ctor == y.ctor && x.nfields == y.nfields && x.rhs == y.rhs
  | _, _ => false

/-- The constants that the meaning of `info` depends on. -/
def meaningDeps : ConstantInfo → Array Name
  | .defnInfo a => a.type.getUsedConstants ++ a.value.getUsedConstants
  | .opaqueInfo a => a.type.getUsedConstants ++ a.value.getUsedConstants
  | .inductInfo a => a.type.getUsedConstants ++ a.ctors.toArray
  | .ctorInfo a => a.type.getUsedConstants.push a.induct
  | .recInfo a =>
    a.type.getUsedConstants ++ (a.rules.toArray.flatMap fun r => r.rhs.getUsedConstants)
  | info => info.type.getUsedConstants

/-- Walk a statement's dependencies in the challenge, comparing against the solution. -/
partial def compareClosure (ce se : Environment) (c : Name) :
    StateT NameSet (ExceptT String IO) Unit := do
  if (← get).contains c then return
  modify (·.insert c)
  let some a := ce.find? c | throw s!"{c}: missing from the challenge environment"
  let some b := se.find? c | throw s!"{c}: missing from the solution environment"
  unless sameConstant a b do
    if a.levelParams != b.levelParams then
      throw s!"{c}: universe parameters differ, {a.levelParams} against {b.levelParams}. \
        Copy the challenge's signature, and avoid file-level universe variables"
    throw s!"{c}: differs between the challenge and the solution"
  for n in meaningDeps a do compareClosure ce se n

/-- All axioms the constant `c` depends on, through proofs as well as statements. -/
partial def collectAxioms (env : Environment) (c : Name) : StateM (NameSet × NameSet) Unit := do
  if (← get).1.contains c then return
  modify fun (s, a) => (s.insert c, a)
  let some info := env.find? c | return
  if info matches .axiomInfo _ then
    modify fun (s, a) => (s, a.insert c)
  for n in info.type.getUsedConstants do collectAxioms env n
  if let some v := info.value? (allowOpaque := true) then
    for n in v.getUsedConstants do collectAxioms env n

/-- Problems with the configuration itself, which no proof can repair. -/
def configProblems (spec : Spec) : List String := Id.run do
  let mut out : List String := []
  if spec.theorem_names.isEmpty then out := "theorem_names is empty" :: out
  if spec.theorem_names.toList.eraseDups.length != spec.theorem_names.size then
    out := "theorem_names has duplicates" :: out
  for a in spec.permitted_axioms do
    unless projectAxioms.contains a do
      out := s!"permitted_axioms may not include {a}" :: out
  return out

/-- Compare levels up to normal form, since instantiating can leave forms like `max 0 1`. -/
def normalizeLevels (e : Expr) : Expr :=
  e.replaceLevel fun l => some l.normalize

/-- Whether a compiled module still has its source: in the library's folder under the working
directory, beside the compiled file, or in a paper's package, `examples/<Slug>/lean`. Otherwise, a
deleted proof would go on passing. -/
def hasSource (module : Name) : IO Bool := do
  let library := modToFilePath "lean" module "lean"
  let beside := (← findOLean module).withExtension "lean"
  if (← library.pathExists) || (← beside.pathExists) then
    return true
  let packages : System.FilePath := "examples"
  if ← packages.isDir then
    for entry in ← packages.readDir do
      if ← (modToFilePath (entry.path / "lean") module "lean").pathExists then
        return true
  return false

/-- Check that `decl`, in `module`, proves the negation of `target`'s whole statement. -/
def checkRefutation (spec : Spec) (target decl module : Name) : IO UInt32 := do
  unless ← hasSource module do
    IO.eprintln s!"FAIL config: {module} has no source, so its compiled file is stale"
    return 1
  let ce ← importModules #[{ module := spec.challenge_module }] {} (trustLevel := 0)
  let se ← importModules #[{ module := module }] {} (trustLevel := 0)
  if se.header.moduleNames.any (`Challenges).isPrefixOf then
    IO.eprintln "FAIL config: the refutation's imports reach a challenge"
    return 1
  let some (.thmInfo a) := ce.find? target
    | IO.eprintln s!"FAIL {target}: isn't a theorem in the challenge"; return 1
  let some (.thmInfo b) := se.find? decl
    | IO.eprintln s!"FAIL {decl}: isn't a theorem in {module}"; return 1
  unless b.levelParams.isEmpty do
    IO.eprintln s!"FAIL {decl}: a refutation must have no universe parameters"
    return 1
  let zeros := a.levelParams.map fun _ => Level.zero
  let statement := a.type.instantiateLevelParams a.levelParams zeros
  let expected := mkApp (mkConst ``Not) statement
  unless (normalizeLevels (withoutNames expected)).equal (normalizeLevels (withoutNames b.type)) do
    IO.eprintln s!"FAIL {decl}: isn't the negation of the whole statement of {target}"
    return 1
  for n in a.type.getUsedConstants do
    match ← (compareClosure ce se n |>.run' {}).run with
    | .error e =>
      IO.eprintln s!"FAIL {decl}: {e}"
      return 1
    | .ok () => pure ()
  let ((), (_, axs)) := (collectAxioms se decl).run ({}, {})
  let bad := axs.toList.filter (!projectAxioms.contains ·)
  unless bad.isEmpty do
    IO.eprintln s!"FAIL {decl}: forbidden axioms {bad}"
    return 1
  IO.println s!"PASS {decl} refutes {target}"
  return 0

/-- What checking one challenge found: its exit code, and its lines for standard output and for
standard error. -/
structure Outcome where
  code : UInt32 := 0
  out : Array String := #[]
  err : Array String := #[]

/-- A failed check with one message. -/
def Outcome.failure (message : String) : Outcome := { code := 1, err := #[message] }

/-- Add a failure to an outcome. -/
def Outcome.fail (o : Outcome) (message : String) : Outcome :=
  { o with code := 1, err := o.err.push message }

/-- Print an outcome as a check of one challenge always has, and return its exit code. -/
def Outcome.print (o : Outcome) : IO UInt32 := do
  for line in o.out do IO.println line
  for line in o.err do IO.eprintln line
  return o.code

/-- What can be checked before importing anything: the configuration, and the solution's source. -/
def preflight (spec : Spec) : IO (Option Outcome) := do
  let problems := configProblems spec
  unless problems.isEmpty do
    return some { code := 1, err := (problems.map fun p => s!"FAIL config: {p}").toArray }
  unless ← hasSource spec.solution_module do
    return some <| .failure
      s!"FAIL config: {spec.solution_module} has no source, so its compiled file is stale"
  return none

/-- The checks of one challenge's targets. `ce` and `se` import the challenge and the solution,
perhaps with other modules. `inC` and `inS` are the modules that importing the challenge alone, and
the solution alone, brings in. A target counts only if it's declared in one of those, so another
module in a shared environment can't supply what the solution lacks. Everything a declaration
depends on is declared in its own module's imports, so the rest of the check sees exactly what it
would in separate environments. -/
def checkTargets (spec : Spec) (ce se : Environment) (inC inS : NameSet) : IO Outcome := do
  let within (env : Environment) (modules : NameSet) (c : Name) : Bool :=
    (env.getModuleIdxFor? c).any fun i => (env.header.moduleNames[i.toNat]?).any modules.contains
  let mut o : Outcome := {}
  for t in spec.theorem_names do
    let declared := match ce.find? t, se.find? t with
      | some (.thmInfo _), some (.thmInfo _) => within ce inC t && within se inS t
      | _, _ => false
    unless declared do
      o := o.fail s!"FAIL {t}: must be a theorem in both the challenge and the solution"
      continue
    match ← (compareClosure ce se t |>.run' {}).run with
    | .error e => o := o.fail s!"FAIL {t}: {e}"
    | .ok () =>
      let ((), (_, axs)) := (collectAxioms se t).run ({}, {})
      let bad := axs.toList.filter (!projectAxioms.contains ·)
      if bad.isEmpty then
        o := { o with out := o.out.push s!"PASS {t}" }
      else
        o := o.fail s!"FAIL {t}: forbidden axioms {bad}"
  return o

/-- The set of an array of names. -/
def nameSet (names : Array Name) : NameSet := names.foldl (·.insert ·) {}

/-- Check one challenge, with the challenge and the solution each imported alone. -/
def checkOne (spec : Spec) : IO Outcome := do
  if let some o ← preflight spec then return o
  let ce ← importModules #[{ module := spec.challenge_module }] {} (trustLevel := 0)
  if ce.header.moduleNames.contains spec.solution_module then
    return .failure s!"FAIL config: the challenge's imports reach {spec.solution_module}"
  let se ← importModules #[{ module := spec.solution_module }] {} (trustLevel := 0)
  if se.header.moduleNames.any (`Challenges).isPrefixOf then
    return .failure "FAIL config: the solution's imports reach a challenge"
  checkTargets spec ce se (nameSet ce.header.moduleNames) (nameSet se.header.moduleNames)

/-- The modules that importing `root` alone brings in, itself included, read from an environment
that imports it. `importModules` loads every module a module imports, whatever its modifiers, so
these are the names `header.moduleNames` would list for that import alone. -/
def importClosure (env : Environment) (root : Name) : NameSet := Id.run do
  let names := env.header.moduleNames
  let mut index : Std.HashMap Name Nat := {}
  for i in [0:names.size] do
    index := index.insert names[i]! i
  let mut seen : NameSet := {}
  let mut stack := #[root]
  -- A module is pushed once for each module importing it, so this bound is never reached.
  for _ in [0:names.size * names.size + 1] do
    let some m := stack.back? | break
    stack := stack.pop
    if seen.contains m then continue
    seen := seen.insert m
    if let some i := index[m]? then
      if let some data := env.header.moduleData[i]? then
        stack := stack ++ data.imports.map (·.module)
  return seen

/-- The outcome of one challenge in environments shared with others, as `checkOne` would find it. -/
def checkShared (spec : Spec) (ce se : Environment) : IO Outcome := do
  let inC := importClosure ce spec.challenge_module
  if inC.contains spec.solution_module then
    return .failure s!"FAIL config: the challenge's imports reach {spec.solution_module}"
  let inS := importClosure se spec.solution_module
  if inS.toList.any (`Challenges).isPrefixOf then
    return .failure "FAIL config: the solution's imports reach a challenge"
  checkTargets spec ce se inC inS

/-- Check several challenges in one process, with one environment for all their challenges and one
for all their solutions, since importing takes most of the time. A challenge and its solution never
share one, since they declare the same names. If the shared imports fail, as when two challenges
declare the same name, each is checked alone instead. Prints one JSON line for each configuration,
in order, with the exit code and output that checking it alone gives. -/
def checkMany (paths : List String) : IO UInt32 := do
  let mut specs : Array (String × Except Outcome Spec) := #[]
  for path in paths do
    try
      let spec ← Spec.load path
      match ← preflight spec with
      | some o => specs := specs.push (path, .error o)
      | none => specs := specs.push (path, .ok spec)
    catch e =>
      specs := specs.push (path, .error (.failure s!"FAIL config: {e}"))
  let ready := specs.filterMap fun (_, s) => match s with | .ok spec => some spec | .error _ => none
  let challenges := (ready.map (·.challenge_module)).toList.eraseDups.toArray
  let solutions := (ready.map (·.solution_module)).toList.eraseDups.toArray
  let shared ← try
      let ce ← importModules (challenges.map ({ module := · })) {} (trustLevel := 0)
      let se ← importModules (solutions.map ({ module := · })) {} (trustLevel := 0)
      pure (some (ce, se))
    catch _ => pure none
  let mut failed := false
  for (path, s) in specs do
    let o ← match s with
      | .error o => pure o
      | .ok spec =>
        try
          match shared with
          | some (ce, se) => checkShared spec ce se
          | none => checkOne spec
        catch e => pure (.failure s!"FAIL: {e}")
    failed := failed || o.code != 0
    IO.println (Json.mkObj [("config", path), ("code", o.code.toNat),
      ("out", "\n".intercalate o.out.toList), ("err", "\n".intercalate o.err.toList)]).compress
  return if failed then 1 else 0

end CheckChallenge

open CheckChallenge in
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  if let ["--refutation", path, target, decl, module] := args then
    return ← checkRefutation (← Spec.load path) target.toName decl.toName module.toName
  if let "--json" :: paths := args then
    return ← checkMany paths
  let [path] := args
    | IO.eprintln "usage: lake exe check_challenge <challenge.json>, or --json <challenge.json>..."
      return 2
  (← checkOne (← Spec.load path)).print
