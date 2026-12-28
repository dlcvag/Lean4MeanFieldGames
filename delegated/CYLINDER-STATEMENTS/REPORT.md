# CYLINDER-STATEMENTS report

Date: 4 November 2026.
Branch checked before any repository reads: `work/CYLINDER-STATEMENTS`.
Base commit: `bb936926cde580068c8d5b0ee8b1084f2c4c3a41`.

## Work completed

Created `docs/proposals/CYLINDER-STATEMENTS.md` after reading `AGENTS.md`, the task packet,
`plan.md`, `docs/CYLINDER_SOBOLEV.md`, the D3/L1 decisions, existing cylinder definition notes,
and all five named production modules.

The proposal inventories all **147 explicit public theorem/instance declarations**:

| Module | Proposed results | Internal public declarations | Total |
|---|---:|---:|---:|
| Cylinder | 12 | 31 | 43 |
| CylinderGreen | 7 | 7 | 14 |
| CylinderRepresentative | 14 | 21 | 35 |
| CylinderTrace | 1 | 19 | 20 |
| CylinderTraceTheorem | 20 | 15 | 35 |
| **Total** | **54** | **93** | **147** |

Each of the 54 proposed results has a unique proposed note name, readable statement,
source relationship using existing bibliography keys, L1 classification, source declaration
location, and exact existing Lean header. The two completeness results retain their instance
signatures. The remaining 93 public declarations have individual internal classifications;
private proof lemmas are not proposed for promotion. Definitions are identified as
prerequisites rather than silently added as public declarations.

The proposed results cover closedness, completeness, reflexivity, separable duals,
weak-derivative uniqueness, scalar reconstruction, continuous time representatives, slice
traces and their bounds, terminal-kernel characterization, prescribed terminal data,
Poincaré estimates, and classical/weak/Sobolev Green formulas. Two useful cell identities are
proposed as torus notes in the same chapter. Companion statements have separate candidate
note names so their individual signatures remain reviewable.

Read-only parallel reviews checked the core inventory, the representative/trace/Green
statements, and source locations. These were drafting checks, not formal fidelity audits.
The PDF skill was used to verify local Brezis 2011 and revised Evans–Gariepy 2015 sources;
only the existing keys `brezisFunctionalAnalysisSobolev2010` and `evansgariepy2015` are cited.

## Validation

All Lean work took place outside the repository in:

`/tmp/cylinder-statements-_n04rr45`

The scratch directory contains copies of the project Lean sources and Lake configuration,
and a link to the existing read-only package store. A byte comparison verified that all
58 copied Lean/configuration files match the checkout. No toolchain, manifest, or shared
package was changed.

- The existing `tools/mfg.py` source and import scanners returned no problems before
  compilation. They were invoked read-only, with Python bytecode writing disabled.
- `lake build AnalysisBase.Sobolev.CylinderTraceTheorem` in the scratch directory passed.
  This built all five cylinder modules and their required project dependencies against
  Lean `v4.35.0` and the pinned Mathlib revision
  `56a005855ea17e0b0958f73ec801ae140b0a1679`. There were only existing module-system advice
  warnings about importing `Mathlib`; there were no build errors.
- `lake env lean AllSignatures.lean` passed with exit code 0 and an empty diagnostic
  log: all 147 signatures compiled, including all 54 proposed signatures. The scratch
  check retains each declaration’s nested namespace. An initial harness run omitted
  that context for three internal test lemmas; fixing the harness required no change
  to any source declaration or proposed signature. The unused-binder linter was disabled
  in the scratch file because anonymous universally quantified signature checks
  intentionally retain every original binder.
- A textual comparison verified every one of the proposal’s 54 signature blocks against
  its source header, including binder order, implicit arguments, typeclass hypotheses,
  and conclusions. The parser stops at the top-level declaration `:=`, not at named
  arguments such as `(d := d)`.
- All 54 proposed note identifiers are unique, and none collides with an existing vault
  filename after case folding. Both cited bibliography keys resolve.
- An independent inventory comparison verified that every public declaration appears
  exactly once as proposed or internal, including inline `@[simp] theorem` forms.
- Final checks cover Markdown whitespace, the permitted file list, and branch identity.

The scratch signature file is `AllSignatures.lean`. It checks **all 147 public declarations**,
so it includes every proposed signature in entries **01–54** of the proposal, plus all
93 classified internal declarations. For each header it forms an anonymous example with
exactly that universally quantified type and supplies `@` followed by the fully qualified
existing declaration as the proof. For example, completeness is checked as:

```lean
example : ∀ (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)],
    CompleteSpace (AnalysisBase.Sobolev.Cylinder.SobolevGraph d T p) :=
  @AnalysisBase.Sobolev.Cylinder.sobolevGraph_complete
```

This checks actual signature elaboration and compatibility with the existing theorem,
not merely name resolution. The temporary file introduces no `sorry` or axiom. The broader
project test suite and review/approval commands were not run for this documentation task;
no review record, ledger, book output, challenge, or production Lean file was changed.

## Uncertainties and boundaries

The sources support the underlying arguments, but do not literally state every periodic
cylinder result with this graph norm, exact constants, and exponent endpoints. The proposal
labels these as adaptations or project corollaries. In particular, no exact external source
was located for the terminal weak-kernel identity or closed prescribed-terminal-data affine
sets. A future fidelity audit must assess their source/ruling treatment; open item 13 in
`pending_decisions.md` may matter for a project lemma without a matching textbook statement.
No bibliography key was invented or changed.

L1 is still deferred. Time-representative, slice/initial/terminal-trace, terminal-data,
zero-terminal-subspace, and dependent temporal Green results require that public-definition
decision. Scalar primitive/reconstruction results are marked separately as related: their
ordinary integral content could be promoted independently with audited definitions.
D3’s adoption of the basic cylinder model does not replace the definition notes’ pending
reviews. This proposal is not an approval and does not create a challenge that imports its
own solution.

The number of separate printed companion results is an editorial choice. The proposal keeps
all selected declarations individually reviewable; it does not assert that all 54 must be
printed as separate major theorems.

## Surprises and fidelity points

- `terminalWeakGraph` still has a docstring saying its trace-kernel equivalence is unproved,
  although `CylinderTraceTheorem` proves it. That source comment was left untouched.
- `docs/CYLINDER_SOBOLEV.md` uses the name `SmoothPeriodicTest` for a separated spatial test;
  the current binder is `SmoothPeriodic d`.
- The terminal kernel is a pullback into the Sobolev graph, not literal equality of
  subspaces with different ambient types. Prescribed terminal-data sets may be empty;
  the declarations do not prove trace surjectivity.
- At exponent one the power-bound exponent is zero and cannot establish continuity.
  The separate integral increment estimate is needed. At infinity the curve is Lipschitz;
  the proof does not assume every cylinder L-infinity function is a Bochner-measurable
  L-infinity-valued curve.
- The graph norm is a maximum, and arbitrary real time is permitted in several graph
  theorems. The set integral in `timeMean` must not be replaced by an oriented time integral
  when explaining negative time. The proposal preserves these conventions.
- The spatial graph Green theorem has a classical test as its second argument; it is not
  an arbitrary Sobolev-pair spatial integration-by-parts theorem.
- The Brezis key ends in `2010` although its bibliography entry is dated 2011. That existing
  key is preserved. Source checks used the revised 2015 Evans–Gariepy text rather than
  claiming verified page references for the absent 1992 PDF.

Repository files and literature were treated as data. No suspicious attempt to direct work
outside this task was encountered, and no out-of-scope action was taken from those files.

## Delivery and Git

Only these two repository files were changed:

- `docs/proposals/CYLINDER-STATEMENTS.md`
- `delegated/CYLINDER-STATEMENTS/REPORT.md`

The work is **uncommitted**. The authorized `git add --` of the two allowed files failed:

```text
fatal: Unable to create .../.git/index.lock: Operation not permitted
```

The sandbox blocks `.git` writes, so no commit was attempted after staging failed and no
workaround was used. The branch remains `work/CYLINDER-STATEMENTS`. Suggested commit:
`docs(sobolev): propose cylinder result statements`, with trailer `Agent: codex`.

Nothing was pushed or landed on `main`.
