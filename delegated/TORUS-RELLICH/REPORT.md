# TORUS-RELLICH report

Date: 2026-11-04. Branch verified before all other work: `work/TORUS-RELLICH`.

## Work

Implemented `lean/AnalysisBase/Sobolev/TorusRellich.lean` (644 lines) with five public
results in namespace `AnalysisBase.Sobolev`:

- A quantitative Lp translation estimate for every 1 ≤ p < ∞.
- Compact closure of the Lp values of every bounded W¹,p set, including p = 1.
- A strongly convergent Lp subsequence for every bounded W¹,p sequence.
- For 1 < p < ∞, one subsequence with strong value convergence and weak convergence
  of every gradient coordinate to the gradients of a Sobolev limit.
- Closure of the Sobolev graph under strong convergence of values and weak convergence
  of gradients, valid for all 1 ≤ p ≤ ∞ when those convergences are given.

The translation proof uses straight-line integration, Jensen, Haar invariance, and
existing smooth approximation in the full graph norm. The periodic compactness
criterion is proved internally using convolution, Mathlib's Arzelà–Ascoli theorem,
and finite nets. Existing Sobolev reflexivity and weak subsequence extraction assemble
the joint strong/weak result. There are no new public definitions and no new dependency.
Mathlib and the existing project were searched first; no torus Rellich theorem or
periodic Kolmogorov–Riesz criterion was found to reuse directly.

`docs/proposals/TORUS-RELLICH.md` records readable statements, proposed note names,
verified source pages, and the five exact Lean signatures. The signatures use only
Mathlib and the existing Spec layer, including explicit native Lp composition for
translation. No challenges, vault notes, approval records, or refutation records were
created. No source tried to redirect the work outside the task.

## Correction and limitations

The requested weak-gradient conclusion is false at p = 1. The proposal gives a
periodic Lipschitz counterexample u_n(x)=min(nx,1)-x, whose gradients concentrate at
the seam. The values converge strongly in L¹ but the gradients have no weak L¹
subsequence, and the limit is not periodic W¹,¹. Thus value compactness retains
p = 1; the joint strong/weak conclusion uses 1 < p < ∞. This counterexample is
explained mathematically, not certified as a Lean refutation.

The translation constant d times the sum of coordinate derivative norms is deliberately
nonoptimal. The references are Euclidean-domain theorems adapted to the torus. The
Evans OCR loses some inequality signs; rendered pages were checked as well as
NFKC-normalized text. The bibliography's existing keys were preserved.

## Validation

- `python3 tools/mfg.py doctor`: passed.
- Separate translation, periodic compactness, kernel, bridge, and weak-limit proof
  components: checked with Lean during development.
- All five proposal signatures match their source declarations character for character.
- `lake build AnalysisBase.Sobolev.TorusRellich check_axioms`: passed.
- `lake exe check_axioms AnalysisBase.Sobolev.TorusRellich`: passed, 441 declarations.
- A separate elaboration of all five signatures using only `Mathlib` and
  `AnalysisBase.Spec.Sobolev.Torus`: passed.
- Full `python3 tools/mfg.py check`: passed in
  `/tmp/TORUS-RELLICH-check-2tzoisj_`, with the same Lean sources as this clone.
  Kernel replay checked 1,344 declarations in 56 modules; the full axiom check
  passed for 1,344 declarations; both book editions built; coherence checked
  173 notes with zero problems.
- Final whitespace, source-signature, and allowed-file checks: passed.

Parallel Lean imports encountered severe machine memory pressure, including other
builds on the machine. Final validation used `LEAN_NUM_THREADS=1` and
`LEAN4MFG_JOBS=1`. The full gate ran in an exact temporary mirror because it
regenerates notes and book files outside the delegated file list. Build artifacts
were shared through `.lake/build`; generated notes and book files stayed in the mirror.
The ordinary pinned-Mathlib module-system style warning remains; there are no proof
warnings in the new production module.

There are no remaining proof gaps in the five proposed results. Their independent
statement audit and admission on main remain outside this delegated task.

## Delivery

Only the three allowed files are changed. No push or landing was attempted.
The requested local commit could not be created: `git add` failed with
`Unable to create .../.git/index.lock: Operation not permitted` (exit 128).
All three files are therefore left uncommitted on `work/TORUS-RELLICH`.

Suggested commit message for the collecting process:

```text
feat(sobolev): prove Rellich compactness on the torus

Agent: codex
```
