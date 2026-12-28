# Fidelity comparison: Has-Approx-FDeriv-At

Auditor: codex (OpenAI), 2026-11-28.

## Source premises recorded before Lean inspection

Source: literature/books/foundations/EvansGariepy2015.pdf, Definition 6.1 p.262 and Definition 1.27 pp.56–57. For each f:R^n→R^m, each x, and linear L:R^n→R^m, L is an approximate derivative if the approximate limit of |f(y)-f(x)-L(y-x)|/|y-x| is zero. Equivalently for every epsilon>0, the bad set has density zero as r decreases to zero through positive radii. Balls and norms are Euclidean, measure is Lebesgue. The >= epsilon convention in Definition 1.27 is equivalent to > epsilon for all positive epsilon. The base value f(x) is fixed: this is not invariant under changing f at x.

These premises were written before opening the Lean or challenge. Front matter was read first to locate the sources. The full note/code comparison follows. No other comparison or audit fixture was read.

## Binder and hypothesis table

Rows include quantified variables inside the body; repeated uses of the same binder have the same classification. Standard Mathlib bundles are not project-defined structures.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n : ℕ | standing | Euclidean source dimension; the zero-dimensional extension is checked below. |
| m : ℕ | standing | Euclidean target dimension, including the harmless zero space. |
| f | source | Arbitrary pointwise map R^n→R^m. |
| L | source | Real linear map; continuity is automatic in finite dimension. |
| x | source | Point of approximate differentiation. |
| ε : ℝ | source | Every positive tolerance. |
| 0 < ε | source | Definition of approximate limit. |
| r : ℝ in the density function | source | Limit through positive radii. |
| y in the bad set | source | All points in the ball; actual f(x) is retained. |

## Comparison and verdict

Verdict: PASS

The body at `lean/AnalysisBase/Spec/Lp/Approximate.lean:54` matches the note exactly. Closed balls replace open balls without changing volume or bad-set measure, since spheres are null in positive dimension. The strict tolerance is equivalent to the source's non-strict version by using ε/2. No measurability hypothesis has been smuggled in: Lebesgue outer measure applies to arbitrary subsets in both density definitions.

Definition checks: **body PASS** (the precise first-order remainder); **carrier/type PASS** (finite-dimensional real Euclidean spaces and a continuous linear map); **representatives PASS** (pointwise data, not an alleged operation on a.e. classes); **characterization PASS** (equivalent density-zero condition); **arbitrary choice PASS** (no chosen derivative or fallback). For n=0 the space has one point, the ball has volume one, every linear map out of it is zero, and the remainder at its sole point is zero; this is the unique trivial derivative. For m=0 the same condition is automatically and correctly true.

For every r>0 the denominator is finite and strictly positive, so ENNReal division introduces no junk value. The one-sided neighbourhood filter is nontrivial. Affine functions f(y)=L(y)+b satisfy the definition; no vacuous universal hypothesis is involved. Changing f only at x can destroy this property, as it should: for f=0 off x and f(x)=1 in dimension one, L=0 does not work. This is not a definition on unpointed Lp equivalence classes. There is no integral, fderiv, duality, compact-support, vector-completeness, or weak-compactness trap. No stronger theorem is advertised in place of this definition.

## Mechanical check

`python3 tools/mfg.py coherence` completed on 2026-11-28: no warning specific to this statement or an argument-free Prop in its closure. The command exited 1 for two stale generated book editions; its five task-status warnings concerned other papers. Those failures do not verify or refute this statement. This was a source/code fidelity audit, not a new compilation; no audit-recording command was run.
