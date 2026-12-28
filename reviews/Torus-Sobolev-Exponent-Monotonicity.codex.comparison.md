# Fidelity comparison: Torus-Sobolev-Exponent-Monotonicity

Auditor: codex. Date: 2026-11-23.

## Source premises reconstructed before opening the statement or Lean

I first identified the citation and then read
`literature/books/foundations/Brezis2011.pdf`, printed pp. 263–264 (PDF
pp. 278–279). The canonical key `brezisFunctionalAnalysisSobolev2010`
refers to the 2011 Springer book. This source record was written before
opening the note's Statement, Lean, or challenge.

Brezis defines scalar W^{1,p}(Omega), 1 <= p <= infinity, on arbitrary open
Omega in R^N using u and one weak partial derivative per coordinate in L^p,
with integration by parts against every compactly supported C^1 test (equivalently smooth tests by Remark 1).
The displayed norm is ||u||_p + sum_i ||partial_i u||_p. The weak
derivatives are uniquely determined a.e. Remark 2 on printed p. 264
concerns classical C^1 functions and their weak derivatives. It does not
state exponent monotonicity. Exponent monotonicity on a probability space
is a project consequence: for every 1 <= q <= p <= infinity, Holder gives
||f||_q <= ||f||_p; applying it to u and each weak derivative gives
W^{1,p} inclusion in W^{1,q} with constant one. The derivative identity
does not depend on which of these exponents is used. No such constant-one
claim holds for arbitrary-volume domains without a measure factor.

## Comparison after recording the source premises

Verdict: PASS

The note is explicitly tagged `project-lemma`, and its Fidelity section
says that Brezis does not print this result. That is accurate: the cited
p. 264 discusses classical versus weak derivatives. The note supplies a
clear probability-measure explanation rather than attributing a nonexistent
theorem to Brezis. This meets the project-lemma decision in plan.md
section 7 (22 November 2026). The independent proof below verifies the
intended claim. The Lean theorem and independent challenge have identical
binders and conclusions, including equality of each weak derivative a.e.

## Binder and bundled-field table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled | plan.md section 14 permits explicit periodic Sobolev spaces; the zero-dimensional extension is checked below. |
| `{p : ℝ≥0∞}` | typing | Extended exponent notation for the source convention p<=infinity. |
| `{q : ℝ≥0∞}` | typing | Extended exponent notation for the target Sobolev space. |
| `[Fact (1 ≤ p)]`, including its `out` proof | standing | The W^{1,p} convention of Brezis §9.1 is p>=1. |
| `[Fact (1 ≤ q)]`, including its `out` proof | standing | The same Sobolev-space convention at exponent q. |
| `hqp : q ≤ p` | ruled | Project-lemma decision of plan.md section 7, 22 November 2026; this is the precise range justified by Holder below. |
| Input `u : Torus.W1p d p` | ruled | plan.md section 14, periodic Sobolev setting, and the project-lemma decision of section 7. |
| Existential `v : Torus.W1p d q` | ruled | Project-lemma decision of plan.md section 7, 22 November 2026: the lowered-exponent element constructed below. |
| Conclusion coordinate binder `i : Fin d` | source | Every coordinate weak derivative from the source definition is retained. |
| `Torus.W1p` underlying function component `u.val.1 : Lp ℝ p μ` | source | The function is in L^p, Brezis §9.1, p. 263. |
| `Torus.W1p` underlying derivative component `u.val.2 : Fin d → Lp ℝ p μ` | source | Every weak partial derivative is in L^p. |
| `Torus.W1p` membership proof `u.property` | ruled | plan.md section 14, torus-model decision: the graph requires integration by parts for every coordinate and periodic test, rather than assuming an unconstrained product. |
| Coordinate binder `i : Fin d` inside the graph | source | One weak derivative for each of the d coordinates. |
| Test binder `φ : SmoothPeriodic d` inside the graph | ruled | plan.md section 14, periodic Sobolev setting and torus-model decision; corresponds to all smooth tests on the compact torus. |
| `SmoothPeriodic.toFun : EuclideanSpace ℝ (Fin d) → ℝ` | ruled | plan.md section 14, torus-model decision: real Euclidean lift of a torus test. |
| `SmoothPeriodic.smooth : ContDiff ℝ ∞ toFun` | standing | Brezis §9.1, Remark 1 permits smooth tests in the weak derivative characterization. |
| `SmoothPeriodic.periodic : IsPeriodic toFun` | ruled | plan.md section 14, torus-model decision: integer-periodic lifts represent functions on the unit torus. |
| Lattice binder `k : Fin d → ℤ` inside `periodic` | ruled | plan.md section 14, unit-torus decision: periodicity is required for every integer translation. |
| Point binder `x : EuclideanSpace ℝ (Fin d)` inside `periodic` | typing | Pointwise expression of the periodicity law. |
| Fixed measure `μ = torusMeasure d` | ruled | plan.md section 14, adopted torus-model decision: normalized Haar measure, with mass one. |
| Inherited maximum graph norm | ruled | plan.md section 14, graph realization of the torus Sobolev space; the linked space note explicitly specifies this equivalent norm. The proof sketch below checks norm transfer. |

The output bundle is expanded separately as well:

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `v.val.1 : Lp ℝ q μ` | ruled | Project-lemma decision of plan.md section 7, 22 November 2026; the same function belongs to L^q by the proof below. |
| `v.val.2 : Fin d → Lp ℝ q μ` | ruled | Project-lemma decision of plan.md section 7, 22 November 2026; every original weak derivative belongs to L^q. |
| `v.property : v.val ∈ weakGradientGraph d q` | ruled | Project-lemma decision of plan.md section 7, 22 November 2026; the original weak-test identities are preserved unchanged. |

## Witness dependence, endpoints, and independent proof sketch

The witness v may depend on d,p,q and the given u. Its function class and
all its derivative classes are prescribed by the a.e. equalities; hence
there is no freedom to substitute a zero element for a nonzero u. The
bound has the fixed constant one, independent of all these parameters.
The note does not merely claim that some Sobolev element of small norm
exists: it requires the original function and all of its weak derivatives.

Here is an independent proof of the project lemma. First, p=q gives
identity, including the infinite endpoint. If μ(X)=1 and
1<=q<p<infinity, Holder with exponent p/q>1 shows
integral |f|^q <= (integral |f|^p)^(q/p), hence ||f||_q<=||f||_p.
For p=infinity and finite q, use |f|<=||f||_infinity a.e.
Apply this to the function component f of u and separately to each
coordinate derivative g_i. Construct v from their L^q classes. The weak
test integrals are unchanged because the representative functions agree
a.e.; all products are integrable. Taking the maximum of the component
norm inequalities gives the fixed constant one for the actual graph
norm. Thus the claim is true for the exact project definition, not merely
for an equivalent source norm.

All endpoint cases are present: p=q, p=infinity, q=1, and
q=infinity (which forces p=infinity). For d=0, the torus is a singleton
probability space and the derivative tuple is empty; the assertion reduces
to equality of scalar norms. For positive d, constants and smooth periodic
functions are nonzero admissible inputs; `Torus.const` explicitly constructs
them. The comparison is therefore nonvacuous even at infinity and in zero
dimension. No quotient exponent or division occurs in the theorem. No
endpoint is omitted and no finite-dimensional target assumption is hidden.
The conclusion is the actual inclusion with its quantitative bound and
identification of derivatives, not a weak surrogate.

## Definition closure and junk-value checks

I inspected `Spec/Sobolev/Torus.lean`, `Spec/Domains/Torus.lean`, and the
relevant identifications in `Sobolev/Torus.lean` and
`Domains/TorusWeakDerivative.lean`. The only project-defined structure in
this closure is `SmoothPeriodic`; all three fields appear in the table.
`W1p` is a submodule subtype: its underlying function, derivative tuple,
and membership proof are also expanded there. The submodule's algebraic
closure fields are constructed proofs, not extra assumptions on u.

Body: PASS. The graph is the intersection of kernels of
`integral(g_i * φ) + integral(u * partial_i φ)`. The sign is therefore the
usual weak-derivative sign. Carrier: PASS. Native scalar L^p classes are
used for both function and gradient components; no extra regularity or
conclusion is hidden in their types. Representative independence: PASS.
The pairing is on L^p classes, and `hasWeakDeriv_congr` gives a.e.
invariance. Characterization: PASS. `mem_weakGradientGraph_iff` identifies
the graph with the integrable weak derivative relation, and
`value_injective` excludes an independently selectable fake gradient.
Choice dependence: PASS. A.e. representatives may be chosen by native Lp,
but every assertion is a.e.-invariant. The fixed Ioc cell section does not
change a periodic test or its derivative across a seam.

The `fderiv` in `partialDeriv` is evaluated only on the smooth test
function, so it never uses the nondifferentiability fallback. Tests and
their derivatives are bounded on the compact torus. Since p>=1 and μ is a
probability measure, each L^p component is L^1; its product with a bounded
test is genuinely integrable. The explicit integrability theorems for
both weak-test products confirm this. No equality is rescued by Lean's
zero integral convention. The pairing uses the genuine Holder conjugate,
including p=1 and p=infinity, without claiming that the full dual of
L^infinity is L^1.

The norm is max(||u||_p, max_i ||g_i||_p), as explicitly stated in the
linked Torus-Sobolev-Space note; it is not Brezis's sum norm. If M is this
maximum and S is the source sum, then M <= S <= (d+1)M. Thus a uniform
embedding with S gives one with M after multiplying its constant by d+1.
The empty gradient has norm zero when d=0. Scalar targets are real, so no
unstated vector-valued target hypothesis is needed. No compact-support
condition is being mistaken for an interior-support condition: periodic
tests are intentional. No weak subsequence claim is deduced from an L^1
bound.

## Mechanical checks and scope

The centrally run `python3 tools/mfg.py coherence` emitted no warning for
this statement and no zero-argument Prop warning in its closure. It
exited 1 because the built book edition is out of date; its reported task
warnings concerned GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and
GPSM16-Lemma-Parameters, not this note. The global report of 331 upstream
declarations without notes is not a statement-specific warning. I did
not rebuild, run an audit-recording command, edit a source, or read
another system's comparison.
