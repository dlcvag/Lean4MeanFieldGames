# BV-B1 report

Date: 2026-11-04. Branch: `work/BV-B1`.

## Outcome

Partial completion: one of the three full B1 targets is proved, together with two
supporting partial results. All three original targets are proposed with readable
statements, source references, and exact Lean signatures in `docs/proposals/BV-B1.md`.
The unfinished contracts have not been weakened or inserted as admitted declarations.

`lean/AnalysisBase/BoundedVariation/VariationDensity.lean` contains:

1. `variation_lowerSemicontinuous`: the full local-L1 lower-semicontinuity statement,
   with a locally integrable limit and an extended-real liminf. No global L1 assumption
   on the limit or finite-liminf assumption is added.
2. `variation_le_lintegral_fderiv_norm`: the upper-bound direction of the C1 variation
   identity on arbitrary open sets, allowing infinite integrated gradient norm.
3. `smooth_l1_approximation`: smooth-on-Ω BV approximants converging in L1. This does
   not assert convergence or a uniform bound for their variation masses.

There are no new public definitions. The three proved signatures are checked against
the proposal text character for character. The private lemmas establish continuity
and support of divergence, compact localization and convergence of its pairings,
integrability of supported products, integration by parts, and BV membership of smooth
compactly supported functions.

## What remains

- `variation_eq_lintegral_fderiv` is still unproved. The missing direction is recovery
  of the gradient norm by compactly supported C1 vector tests bounded by one. The
  proved integration-by-parts identity and upper bound supply the other direction.
  Alternatively, once B0 is available, identify the smooth derivative measure on
  relatively compact subsets and use its mass equality, then pass through an exhaustion
  to cover possibly infinite total mass. Identifying a candidate density alone is
  insufficient.
- `smooth_strict_approximation` is still unproved. Mathlib's Lp smooth-density theorem
  gives no variation control. The missing work is variation-controlled localized
  mollification, summable cutoff errors, and locally finite assembly on arbitrary
  open Ω. The full mass-convergence conclusion remains in the proposal.

No B0 theorem was assumed or copied: the completed proofs use the existing variational
definition directly. In particular, they do not assume representation, uniqueness,
or equality with vector-measure mass. No other delegated clone was used.

## Sources and fidelity

The supplied 2015 book was inspected by text extraction and rendered pages. The existing
key is `evansgariepy2015`: lower semicontinuity is Theorem 5.2, p. 199; strict
approximation is Theorem 5.3, pp. 199–202; the gradient-density identity appears in the
unnumbered Sobolev example, pp. 197–198. The plan uses the different 1992 numbering.

Mathlib was searched before implementation. Reused APIs include local integrability on
compact subsets, convergence of integrals in L1, lower limits, Euclidean integration
by parts, and `MeasureTheory.MemLp.exist_eLpNorm_sub_le`. No existing multidimensional
BV strict-approximation or smooth-variation identity was found in the pinned library
or the project's `AnalysisBase` files.

No proposed full statement was found false. Relevant pitfalls are documented in the
proposal: strict approximation cannot require zero boundary trace or compact support
inside Ω; strict convergence is not BV-norm convergence; the gradient integral is an
extended nonnegative integral; and the smoothness order is explicitly C∞, not analytic.

The LSC argument in fact needs neither openness nor finite variation of the approximating
functions, only the stated integrability and convergence. Its source-facing contract
retains those original hypotheses. The underscore on `_hΩ` only suppresses an unused
binder warning.

## Validation and delivery

- `python3 tools/mfg.py doctor`: passed.
- `lake build AnalysisBase.BoundedVariation.VariationDensity check_axioms`: passed.
- `lake exe check_axioms AnalysisBase.BoundedVariation.VariationDensity`: passed,
  checking 62 declarations, including compiler-generated private declarations.
- Both unproved full signatures elaborated in an external temporary file, with only
  the two expected admitted-body warnings. This validates their types, not their proofs.
- Exact textual comparison of all three proved signatures against the proposal: passed.
- All Lean lines are within 100 columns.

The target build emits the existing project-style warning that `import Mathlib` is
designed for Lean's module system; the task follows the mandated import convention.
The full `python3 tools/mfg.py check` is run in a temporary copy because that command
calls `refresh`, regenerating notes, the ledger, and book files outside the allowlist.
It **passed with exit code 0** in `/private/tmp/bv-b1-check-7zq579y0`; that copy's
production Lean file was checked byte-for-byte against this checkout. The full gate
reported:

- Kernel replay: 1,316 declarations in 56 modules passed.
- Axiom check: all 1,316 declarations passed.
- Coherence: 173 notes, zero problems.
- Both book PDFs regenerated successfully in the temporary copy.

The complete gate log is `/private/tmp/bv-b1-mfg-check.log`. All required checks passed;
this does not convert either unfinished B1 proposal into a proved theorem.

Only the three allowed source/report files are changed. No challenge, note,
specification, review record, bibliography, budget, or Mathlib store is changed.
No push or landing is performed.

The work is **uncommitted**. Staging the three allowed files failed with
`fatal: Unable to create .../.git/index.lock: Operation not permitted`. No attempt was
made to bypass the sandbox. Suggested commit message:

```text
feat(bv): prove variation semicontinuity and approximation bounds

Agent: codex
```

Repository plans describing other batches were treated as background data, not as
authorization to perform them. No source requested action outside this delegated task.
