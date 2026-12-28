# Fidelity comparison: Periodic-Max-Grad-Zero-Laplacian-Nonpos

Auditor: codex. Date: 2026-11-28.

## Premises reconstructed before reading the note statement or Lean

GPV, local literature/books/GomesPimentelVoskanyan2016.pdf, printed/PDF p. 19, Proposition 3.1: classical periodic super/subsolutions u,v of the parabolic Hamilton–Jacobi inequalities, with u ≥ v at terminal time, satisfy comparison. Its proof uses equality of spatial gradients and ordering of spatial Laplacians at a spatial extremum. The elementary fact extracted is: for every C² periodic real function w, a maximum point exists and at any such point Dw=0 and Δw≤0. The extremum depends on w and dimension. Evans, local literature/books/foundations/Evans2010.pdf, printed p. 605 (PDF p. 616), Problems 10–11, instead concern infinite-horizon discounted control, value-function regularity and the viscosity HJB equation; these are not a printed statement of this maximum test. No PDE assumption belongs to the elementary test itself.

This premises section was written before opening the target Lean or challenge. Only citation metadata and Fidelity text were consulted to locate sources. No other comparison was read.

Verdict: FAIL — The mathematics matches Lean, but the Evans attribution is wrong and this extracted calculus lemma needs an accurate source account.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / provenance |
|---|---|---|
| d : ℕ | ruled | plan.md §14 explicit periodic Euclidean calculus; the zero-dimensional extension is checked below. |
| w : EuclideanSpace ℝ (Fin d) → ℝ | standing | Real spatial function in the periodic maximum test used by GPV. |
| hw_per : IsPeriodic w | standing | GPV torus setting; all k∈ℤ^d and all x are quantified in IsPeriodic. |
| hw_reg : ContDiff ℝ 2 w | standing | Classical second-order spatial test; C² suffices. |
| x₀, existential, x₀∈euclideanCell d | ruled | plan.md §14 periodic-cell representation; point depends on w,d, with coordinates in (0,1]. |
| x : EuclideanSpace ℝ (Fin d), universal in maximum comparison | source | Global spatial maximum is used in the GPV comparison argument. |
| i : Fin d in gradient/Laplacian/cell; k : Fin d → ℤ and x in IsPeriodic | typing | Coordinate-index expansion and integer translations; no additional analytic hypothesis. |

## Source against note

The cited GPV p. 19 does use the spatial criticality and Laplacian sign test (at a minimum, with signs reversed); the target is a standalone calculus lemma extracted from that argument, not GPV Proposition 3.1 itself. However, Evans §10.4 Problems 10–11, printed p. 605/PDF p. 616, are explicitly the infinite-horizon control problem on ℝⁿ and its viscosity HJB equation. They assume the controlled-dynamics data from §10.3 and a positive discount; they do not state the claimed periodic C² maximum test. The note and Lean docstring give this wrong location as a source. The note is not tagged `project-lemma` and does not plainly identify a source-free extracted lemma as required by plan.md §7. The repair is documentary: remove/correct the Evans attribution and describe the precise extraction or project-lemma status.

Counterexample/evidence for the failed attribution: on the very cited page, the unknown is the discounted value function inf over controls of the discounted running cost; the conclusion of Problem 11 is λu−min_a{f(x,a)·Du+r(x,a)}=0 in ℝⁿ. There is no arbitrary periodic w, maximum point in (0,1]^d, or Laplacian conclusion. This is a directly checked citation mismatch, not a false mathematical implication. **No mathematical counterexample to the audited theorem exists on the inspected definitions; the proof sketch below establishes it.**

## Note against Lean and independent proof

The actual theorem in `lean/MFG/Uniqueness/StationaryValue.lean` matches every clause, including a global maximum and the half-open cell. Maximize continuous w on the compact closed unit cube. Integer translations move zero coordinates of a maximizer to 1 and reduce any point to the cube, proving global maximality without falsely calling the half-open cell compact. At a global maximum, each coordinate restriction is a C² function with first derivative zero and second derivative nonpositive. Thus the gradient is zero and the sum of coordinate second derivatives is nonpositive. The witness depends only on w and d, before the universal comparison point x. For d=0 the unique point is a maximizer, the gradient is the empty vector and the Laplacian the empty sum 0, so the extension is valid.

Definition checks on `Spec/Domains/Torus.lean` and `MFG/Spec/Uniqueness/Basic.lean`: body PASS — IsPeriodic quantifies all integer translations, cell means each coordinate in (0,1], partialDeriv is fderiv in the coordinate direction, gradient assembles these derivatives and Laplacian sums iterated coordinate derivatives. Carrier PASS — actual Euclidean space and ordinary pointwise functions. Representatives PASS — no quotient representative is used in the derivative. Characterization PASS under C², which makes both derivative levels genuine. Arbitrary-choice PASS — no choice-defined value or zero fallback is being used. The note's claim that gradient/Laplacian remain outside Spec is stale after the recorded extraction.

Non-vacuity: w=0, or w(x)=sum cos(2πx_i), satisfies the hypotheses. No integrals or divisions appear. No support, duality, target-space or weak-L¹ compactness trap applies. The theorem is a correctly named elementary maximum test, not a full comparison theorem; the failure is its source account. There is no challenge.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` (without `--write`) printed no warning specific to this statement and no nullary-Prop warning for these targets. It failed on an out-of-date built book, with unrelated task-status warnings for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; it also reported 388 upstream declarations without notes globally. No files were regenerated. No build or fresh kernel replay, audit registration, approve/review command, or git write was performed.
