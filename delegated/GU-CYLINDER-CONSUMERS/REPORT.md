# GU-CYLINDER-CONSUMERS report

Date: 4 November 2026. Branch: `work/GU-CYLINDER-CONSUMERS`.
Base commit: `6c6432f42cebf3eb3f9b124f0a2a5346c17317d2`.

## Work completed

Proved all three D1–D3 targets in
`lean/AnalysisBase/Sobolev/CylinderTransport.lean`, in namespace
`AnalysisBase.Sobolev`:

- `cylinder_quotient_measurePreserving`: product of the measure-preserving time
  identity and the existing fundamental-cell quotient.
- `cylinder_quotient_eLpNorm`: native seminorm preservation under D1.
- `memLp_cylinder_gradient`: finite Euclidean assembly of the native scalar
  `Lp` spatial derivative coordinates.

The proofs reuse Mathlib's `MeasurePreserving.prod`,
`eLpNorm_comp_measurePreserving`, `MemLp.of_eval_piLp`, and `Lp.memLp`, together
with the existing `torusQuotient_measurePreserving`. The file imports only Mathlib
and the existing cylinder specification. It adds no definitions, instances,
auxiliary lemmas or extra assumptions.

`docs/proposals/GU-CYLINDER-CONSUMERS.md` supplies proposed note names, readable
statements, precise paper source labels and lines, proof dependencies, endpoint
conventions, and the exact Lean signatures. A scripted comparison confirmed that
all three signatures match the early plan and the production file character for
character, before `:= by`; only the requested surrounding namespace differs from
the plan. The single paper citation key is the existing
`gomesExistenceStructureFirstOrder2026`.

## Validation

- `git branch --show-current`: the required branch, checked before other work.
- `python3 tools/mfg.py doctor`: passed.
- `lake build AnalysisBase.Sobolev.CylinderTransport check_axioms`: passed.
- `lake exe check_axioms AnalysisBase.Sobolev.CylinderTransport`: passed
  (`check_axioms: OK (255 declarations)`).
- `python3 -m unittest discover -s tests`: passed (361 tests).
- `python3 tools/mfg.py check`: passed (exit code 0) in the temporary snapshot.
  It built the production libraries, challenges and checkers; kernel replay
  passed for 1,309 declarations in 56 modules, the axiom check passed for 1,309
  declarations, both book PDFs were generated, and coherence reported 173 notes
  with zero problems.
- Exact-signature comparison, the 100-column Lean check, whitespace checks and
  the final three-file scope check: passed.

The full project check runs in the temporary snapshot
`/private/tmp/GU-CYLINDER-CONSUMERS-check-km8flkm4`, with unchanged tracked inputs,
the new source and proposals, and the same read-only shared Mathlib packages.
`python3 tools/mfg.py check` calls `refresh`, which rewrites notes, book fragments,
the review queue and the ledger. Running it in that copy preserves this task's
three-file limit in the delegated clone. The checked Lean source is byte-for-byte
identical to the delivered source. Its log is
`/private/tmp/GU-CYLINDER-CONSUMERS-mfg-check.log`.

## Fidelity, uncertainties and observations

No false statement or missing mathematical hypothesis was found. D1–D2 are
encoding adapters supporting the paper's cylinder, rather than separately
numbered paper theorems. D3 supplies the coordinate-to-vector integrability used
at `main.tex:1472`. An internal independent source/signature review found no
substantive issue; it is not an official fidelity audit or owner approval.

The planned endpoint generality needs no extra proof work: D1 permits dimension
zero and any real time horizon, D2 includes zero and infinite exponents, and D3
includes exponents one and infinity. Empty time intervals and the convention
`eLpNorm` at exponent zero are stated explicitly in the proposal. The vector
gradient has the Euclidean norm; no equality with the graph's maximum norm is
claimed. No remaining mathematical uncertainty or unfinished proof is known.

The early plan's section 12 discusses exposing definitions and creating
challenges/notes before the later G1/G2 work. Those directions are outside this
packet and were treated as planning data, not authorization. No such files were
changed. No suspicious instruction was found in the examined paper excerpts.

The build emits the existing Mathlib module-system migration warning for files
using the project's required `import Mathlib` convention. Compilation succeeds.

## Delivery

Only the three authorized files are changed. The work is uncommitted: `git add`
for those exact files failed with exit code 128 because the sandbox could not
create `.git/index.lock` (`Operation not permitted`). No commit was attempted
after that refusal. Suggested commit message:

```text
feat(sobolev): prove cylinder transport and gradient integrability

Agent: codex
```

Nothing has been pushed or landed on `main`.
