# GR-COUPLING report

Date: 4 November 2026. Branch verified before reading the packet: `work/GR-COUPLING`.

## Scope and statements

The packet implements G3 and G4 of the external `GR_VARIATIONAL_PLAN.md`: seven independent
challenge statements and JSON targets, two production modules, and one theorem note per target.
All seven challenge signatures were compared with the plan and match exactly modulo whitespace.
Every binder and hypothesis is preserved.
The notes refer to the aggregate `GR-COUPLING` packet. The current coherence checker instead
requires a separate task with a matching note and challenge for each result. Those task files are
outside the authorized file list; the concrete follow-up patch below has not been applied.
No existing challenge, specification, interface, bibliography, toolchain or dependency was changed.

The targets are `coupling_primitive`, `coupling_endpoint`, `continuous_coupling_primitive`,
`continuous_halfLine_conjugate`, `continuous_conjugate`, `conjugate_optimizer` and
`halfLine_conjugate_optimizer`, all in `AnalysisBase.Convex`.

## Mathematical choices and provenance

- The endpoint slope is the finite right limit `f(0+)`, independently of the originally assigned
  value at zero. No joint continuity of the coupling's endpoint extension is asserted.
- A half-line conjugate is strictly convex only on `(f(0),∞)`. For `F(m)=m²/2` on `m≥0`,
  the conjugate is `(max s 0)²/2`, so global strictness would be false. This is the plan's
  recommended form, not a modification of its proposed contract.
- The optimizer theorem does not assume `F(0)=0`; its inactive plateau has value `−F(0)`.
- The full-space optimizer theorem remains on all of Euclidean space. No unsupported extension
  to arbitrary convex domains is made.
- Arbitrary topological parameter spaces are retained. Uniform approximation by primitives
  truncated away from zero supplies primitive continuity without a first-countability assumption.
- A finite admissible point excludes minus infinity, while attained maxima or explicit finite
  bounds exclude plus infinity before the conjugate's `toReal` is used.

Mathlib was searched first. Main reused results include its monotone endpoint limit and
fundamental theorem of calculus, interval integrals of real powers, Young's inequality,
`StrictMonoOn.strictConvexOn_of_deriv`, `IsCompact.continuous_sSup`, compact attainment,
compactness/unique-cluster-point convergence, and continuity of monotone surjections.
The optimizer proofs reuse the already proved project theorem
`hasFDerivAt_of_continuous_subgradient`. Uniform power decay and supporting-slope helpers
are proved locally. No theorem from a pending packet is assumed or privately copied.

The notes identify the plan's exact paper line numbers and the scope of the verified book
references. Only existing bibliography keys are used; the Rockafellar references remain in
prose. No source encountered instructed action outside this delegated task.

## Validation

- `python3 tools/mfg.py doctor`: passed.
- The exact required six-target `lake build` command: passed (9058 build jobs).
- Both `lake exe check_challenge ...` commands: passed, all seven targets.
- Both `lake exe check_axioms ...` commands: passed (53 and 36 declarations).
- Full project kernel replay: passed, 1259 declarations in 50 modules.
- Full project axiom check: passed, 1259 declarations.
- Both book PDFs built successfully.
- Static source, import, structure, dependency and registry checks passed.
- Full `mfg.py check`: blocked only by task metadata outside the allowlist. Using the aggregate
  task gives 14 back-reference errors (a mismatched note and challenge per result). Leaving
  the task field empty gives seven “a stated target has no task” errors, even for proved results.
  Thus the optional-task behavior described for proved results in `plan.md` is not implemented
  by the current checker. The notes retain their actual packet association.

The full check ran in `/tmp/gr-coupling-validation`, a local clone with the packet changes,
using `LEAN4MFG_JOBS=1`. This keeps its regenerated ledger, book and other files outside this
packet's allowlist out of the source checkout. No proof or source policy was bypassed.
Only the seven allowed notes’ generated sections were copied back.
No approval, audit, review, refutation, landing or push command was used.

A read-only review independently compared every signature and note against the plan. No
substantive fidelity discrepancies were found. This is not a formal cross-family fidelity audit.

## Concrete metadata follow-up (not applied)

The [prepared patch](/tmp/gr-coupling-task-records.patch) adds the following seven task records and changes
the corresponding allowed note's `task` field to that record's ID. It leaves the aggregate task
unchanged. Each record has `stage = "done"`, `status = "done"`, `review = "agent"`, and the
matching production and challenge module; this records proof completion, not fidelity approval.

| New task ID under `tasks/` | Note | Module suffix |
|---|---|---|
| GR-COUPLING-PRIMITIVE | Coupling-Primitive | CouplingPrimitive |
| GR-COUPLING-ENDPOINT | Coupling-Endpoint | CouplingPrimitive |
| GR-COUPLING-CONTINUOUS-PRIMITIVE | Continuous-Coupling-Primitive | CouplingPrimitive |
| GR-COUPLING-CONTINUOUS-HALFLINE | Continuous-HalfLine-Conjugate | CouplingPrimitive |
| GR-COUPLING-CONTINUOUS-CONJUGATE | Continuous-Conjugate | ConjugateOptimizer |
| GR-COUPLING-CONJUGATE-OPTIMIZER | Conjugate-Optimizer | ConjugateOptimizer |
| GR-COUPLING-HALFLINE-OPTIMIZER | HalfLine-Conjugate-Optimizer | ConjugateOptimizer |

## Commit

The authorized staging attempt failed with exit 128:

```
fatal: Unable to create '.../GR-COUPLING/.git/index.lock': Operation not permitted
```

All fourteen allowed files are therefore left uncommitted on `work/GR-COUPLING`.
No push was made. A person can use `python3 tools/mfg.py commit-worker GR-COUPLING`
from the owning checkout. Suggested commit subject: `feat(convex): prove coupling and conjugate optimizers`,
with trailer `Agent: codex`.
