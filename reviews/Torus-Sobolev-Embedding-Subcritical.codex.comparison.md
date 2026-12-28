# Fidelity comparison: Torus-Sobolev-Embedding-Subcritical

Auditor: codex. Date: 2026-11-23.

## Source premises reconstructed before opening the statement or Lean

I first read the citation metadata, then the local source
`literature/books/foundations/Brezis2011.pdf`, printed pp. 263–264, 278, 281,
284–285 (PDF pp. 278–279, 293, 296, 299–300). The bibliography key
`brezisFunctionalAnalysisSobolev2010` resolves to the 2011 Springer book.
These premises were written before opening the note's Statement, its Lean, or
the challenge.

Chapter 9 works with real scalar functions, dimension N a positive integer,
and an open subset of R^N. W^{1,p} consists of a.e. classes u in L^p with one
L^p weak partial derivative g_i per coordinate; the integration-by-parts
identity is required for every compactly supported C^1 test and every i; Remark 1 permits C^infinity tests.
The displayed Sobolev norm is ||u||_p + sum_i ||g_i||_p.
Theorem 9.9 assumes 1 <= p < N, sets 1/p* = 1/p - 1/N, and asserts a finite
constant C depending only on p,N such that every u in W^{1,p}(R^N) belongs to
L^{p*} and ||u||_{p*} <= C ||grad u||_p. Corollary 9.10 quantifies every
q in [p,p*] and gives a continuous embedding into L^q with a full Sobolev
norm bound. These are whole-space assertions, not printed torus assertions.
For a torus adaptation, periodic localization on finitely many fixed charts
introduces the zeroth-order norm; constants may depend on dimension and
exponents, but not on u. Finite probability volume also permits q < p.

## Comparison after recording the source premises

Verdict: PASS

The note clearly labels its result as the periodic adaptation of Brezis,
and says precisely the sharp-exponent embedding it proves. The theorem
and its independent challenge have matching signatures. Both assert
`MemLp` as well as the extended norm estimate, for every element of the
full Sobolev space. The value coercion refers to the function component,
not to an arbitrary representative with pointwise assertions.

## Binder and bundled-field table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | standing | Source dimension; the actual inequalities force d>=2. |
| `{p : ℝ≥0∞}` | typing | Uniform encoding of the exponent; the two bounds force a finite real p. |
| `[Fact (1 ≤ p)]`, including its `out` proof | source | Theorem 9.9 assumes p>=1. |
| `hpd : p < d` | source | The subcritical range p<N. |
| Existential `C : ℝ` | source | A finite embedding constant. |
| `0 < C` | source | A positive choice of the source bound, enlarged if needed. |
| Universal `u : Torus.W1p d p` | ruled | plan.md section 14 permits the explicit periodic adaptation of the source Sobolev domain. |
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

## Quantifiers, endpoints, and independent proof sketch

C is chosen after d,p and before u; it may depend only on d,p and the
fixed unit-torus/norm conventions, never on u. This matches the note.
For every d>=2 and 1<=p<d, p is finite and d-p is a strictly positive
finite real. Hence the ENNReal subtraction and division really give
p*=dp/(d-p), which is finite and >=1. Neither infinity nor zero division
can change the exponent. The endpoint p=1 and sharp target p* are both
included. The hypotheses exclude p=infinity because this is exactly the
subcritical case, not an unexplained finite-p restriction. Dimensions
0 and 1 admit no p satisfying 1<=p<d, exactly as the note states.

Independently of the Lean proof: lift a smooth periodic u to R^d, multiply
by one fixed smooth cutoff equal to one on the unit cell, and apply
Brezis 9.9 to that compactly supported function. Its derivative is
cutoff*grad(u)+u*grad(cutoff). The fixed support meets finitely many unit
cells, so periodicity bounds its W^{1,p} norm by a constant depending only
on d,p times the torus graph norm. Smooth periodic density for finite p
then extends the estimate to every W^{1,p} element, with a.e. identification
and Fatou, or by Cauchy completeness in L^{p*}. This verifies the permitted
periodic generalization and preserves the actual integrability conclusion.
It also explains why the full graph norm is necessary: nonzero constants
on the torus would refute a gradient-only estimate.

Nonvacuity: d=2,p=1 is admissible, and every real constant, including the
nonzero function one, lies in the space with zero weak gradient. The
production `Torus.const` supplies such elements at all p>=1. More general
smooth periodic functions also belong. The estimate is a genuine Sobolev
integrability gain, not an assumed estimate or a smooth-only surrogate.
All hypotheses are conventional and readable.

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
