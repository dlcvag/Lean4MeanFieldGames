/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Lean

/-!
# Environment check for the library

`lake exe check_axioms <module>...` imports the given modules, and fails if any declaration defined
in the four production libraries depends on a non-standard axiom, or is `unsafe`, `extern` or
`implemented_by`. It reads elaborated terms, so a macro can't hide a `sorry`, and the caller passes
every module, so nothing escapes by not being imported.
-/

open Lean

namespace CheckAxioms

/-- The only axioms library code may use. -/
def permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Is `mod` part of a production library? -/
def inLibrary (mod : Name) : Bool :=
  [`AnalysisBase, `PDEBase, `NumericsBase, `MFG, `Papers].any (·.isPrefixOf mod)

/-- Axioms reachable from `c`, memoised across declarations. -/
partial def axiomsOf (env : Environment) (c : Name) : StateM (NameMap NameSet) NameSet := do
  if let some s := (← get).find? c then return s
  modify (·.insert c {})
  let some info := env.find? c | return {}
  if info matches .axiomInfo _ then
    let s : NameSet := ({} : NameSet).insert c
    modify (·.insert c s)
    return s
  let used := info.type.getUsedConstants ++
    (match info.value? (allowOpaque := true) with
      | some v => v.getUsedConstants
      | none => #[])
  let mut acc : NameSet := {}
  for u in used do
    for a in (← axiomsOf env u).toList do
      acc := acc.insert a
  modify (·.insert c acc)
  return acc

end CheckAxioms

open CheckAxioms in
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let imports := args.toArray.map fun m => ({ module := m.toName } : Import)
  let env ← importModules imports {} (trustLevel := 0)
  if env.header.moduleNames.any (`Challenges).isPrefixOf then
    IO.eprintln "check_axioms: FAIL (production code reaches a challenge)"
    return 1
  let mut problems : Array String := #[]
  let mut checked := 0
  let mut memo : NameMap NameSet := {}
  -- Computed once: `moduleNames` rebuilds an array of every imported module on each use.
  let names := env.header.moduleNames
  for (c, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? c | continue
    unless inLibrary names[idx.toNat]! do continue
    checked := checked + 1
    let (axs, memo') := (axiomsOf env c).run memo
    memo := memo'
    for a in axs.toList do
      unless permitted.contains a do
        problems := problems.push s!"{c} depends on {a}"
    if info.isUnsafe then problems := problems.push s!"{c} is unsafe"
    if isExtern env c then problems := problems.push s!"{c} is extern"
    if (Compiler.getImplementedBy? env c).isSome then
      problems := problems.push s!"{c} uses implemented_by"
  if problems.isEmpty then
    IO.println s!"check_axioms: OK ({checked} declarations)"
    return 0
  IO.eprintln s!"check_axioms: FAIL ({problems.size} problems)"
  for p in problems do IO.eprintln s!"  {p}"
  return 1
