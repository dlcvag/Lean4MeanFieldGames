# TORUS-W1INF report

Date: 2026-11-05. Agent: codex. Branch: `work/TORUS-W1INF`.

## Completed

All three requested theorems are proved in
`lean/AnalysisBase/Sobolev/TorusLipschitz.lean`, in namespace
`AnalysisBase.Sobolev`, with the exact signatures from `TASK.md`:

- `norm_torusTranslate_value_sub_le_top`
- `torus_rellich_compact_top`
- `torus_rellich_subsequence_top`

The file has 336 lines, with no `sorry`, additional axioms, metaprogramming,
or lines longer than 100 columns. The zero-dimensional case is included.
No definition, existing challenge, interface, dependency, or toolchain was changed.

`docs/proposals/TORUS-W1INF.md` contains the three requested proposed notes,
using the existing bibliography keys and page references; all three future unified
Lean sketches; and the proved helper lemmas with possible shared locations.
The notes omit generated sections. Their challenge module is explicitly identified
as proposed and not yet created.

## Proof construction

The original endpoint Sobolev function and weak derivatives are first viewed in
`W¹,¹`. Existing finite-exponent smoothing then applies without assuming density in
the `W¹,∞` graph norm. Positive normalized convolution preserves the original
essential bounds on the value and every coordinate weak derivative.

The coordinate bounds control the Euclidean derivative norm, hence give a common
Lipschitz bound by Mathlib's mean-value theorem. Equicontinuity descends through the
open Euclidean-to-torus quotient map. Arzelà–Ascoli gives a uniformly convergent
subsequence, and continuity of the map to `L¹` identifies its limit almost everywhere
with the original value.

The representative yields the stronger translation estimate

```text
‖u(· + q(h)) - u‖∞ ≤ ‖h‖₂ * Σᵢ ‖∂ᵢu‖∞.
```

This is `TorusLipschitz.norm_translate_sub_le`; the requested estimate follows by
handling dimension zero separately and using `1 ≤ d` in positive dimension.
For bounded Sobolev sets, the representatives lie in a single compact family of
bounded continuous functions with uniformly Lipschitz lifts. Its continuous image
in `L∞` contains the closure of the original values. Sequential compactness gives
the third theorem.

## Verification

Every Lean invocation used `LEAN_NUM_THREADS=4`. Dependencies and the target were
compiled one file at a time; no full `lake build` or `mfg.py check` was run.

The final target compilation passed without warnings:

```bash
LEAN_NUM_THREADS=4 lake env lean \
  -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -DmaxSynthPendingDepth=3 -Dweak.linter.mathlibStandardSet=true \
  -o .lake/build/lib/lean/AnalysisBase/Sobolev/TorusLipschitz.olean \
  lean/AnalysisBase/Sobolev/TorusLipschitz.lean
```

Additional checks passed:

- The three signatures were extracted directly from `TASK.md` and checked as
  anonymous examples using the compiled theorems, through `lean --stdin`.
- `CheckAxioms.lean` on the new module: `check_axioms: OK (433 declarations)`.
- `CheckReplay.lean` on the complete local import closure:
  `check_replay: OK (433 declarations in 14 modules)`.
- The project's masked-source forbidden-token and metaprogramming checks on the
  new Lean file; line length and trailing-whitespace checks.
- Proposed-note frontmatter parsing and bibliography-key resolution.
- Final changed-file scope check: only the three authorized files.

The checker scripts were run with `lake env lean --run`; no checker source was
changed. Tooling unit tests were not run because no tooling changed.

## Remaining work and uncertainties

None of the three requested proofs remains unfinished, and no signature correction
was necessary. Independent challenge creation, review records, installing the notes,
and combining these results with finite-exponent proofs remain coordinator work
outside this packet. No approval, formal fidelity-audit record, landing, or push was
performed. The weak-gradient endpoint subsequence statement was not added.

The book citations were copied from the corresponding finite-exponent notes as
requested; the books themselves were not independently rechecked. The proposed
unified sketches are for the future combined environment and were not compiled here.

Two useful implementation observations:

- The existing `W¹,¹` smoothing identities suffice at the endpoint when the original
  `L∞` bounds are retained; no endpoint Bochner-translation integral is needed.
- Equicontinuity can be descended through the quotient directly, avoiding an
  additional comparison between the Euclidean metric and the torus product metric.

Direct compilation must carry Lake's `maxSynthPendingDepth=3` option. An initial
dependency invocation with Lean's defaults failed in the existing
`FunctionalAnalysis/Reflexive.lean`; recompilation with the configured project
options passed without changing that file. This is not an outstanding source error.

No suspicious repository content attempting to redirect the task was found.

## Commit status

The work is **uncommitted**. The authorized staging attempt failed with:

```text
fatal: Unable to create '.../TORUS-W1INF/.git/index.lock': Operation not permitted
```

The sandbox prohibits writing `.git`. Nothing was pushed. A suggested commit message
for collection is:

```text
feat(sobolev): prove torus W1inf translation and compactness

Agent: codex
```
