# Fidelity comparison: Torus-Sobolev-Embedding-Subcritical-Le

Auditor: codex. Date: 2026-11-23.

## Source premises reconstructed before opening the statement or Lean

I first read citation metadata, then the local source
`literature/books/foundations/Brezis2011.pdf`, printed pp. 263–264, 278, 281,
284–285 (PDF pp. 278–279, 293, 296, 299–300). The canonical bibliography
key `brezisFunctionalAnalysisSobolev2010` denotes the 2011 Springer book.
This record preceded opening the note's Statement, Lean, and challenge.

The standing setting is scalar real W^{1,p} on an open subset of R^N,
with positive integer dimension, 1 <= p <= infinity, and weak partial
derivatives defined against all compactly supported smooth tests. Functions
and derivatives are a.e. classes. The displayed norm is the L^p norm of u
plus the sum of its weak partial derivative L^p norms.
Corollary 9.10 states for every 1 <= p < N and every q in [p,p*], where
1/p* = 1/p - 1/N, that W^{1,p}(R^N) continuously embeds into L^q(R^N).
Corollary 9.14 assumes a C^1 open set with bounded boundary, or a half-space,
and gives the p* embedding for p<N, every finite q>=p for p=N, and L^infinity
for p>N. Its constants may depend on the fixed domain, dimension, and
exponents and are uniform over all u. The torus is an adaptation, not the
literal domain in the printed result. Finite-chart localization proves the
adaptation, and normalized finite volume supplies the lower q range.

## Comparison after recording the source premises

Verdict: PASS

The note accurately states the full range 1<=r<=p* on the normalized
torus, clearly described as an adaptation. Its formal statement and the
independent challenge match. The citation to Corollary 9.14 starts at
printed p. 284; its actual displayed conclusions continue on p. 285,
which I checked. The lower range r<p comes from probability measure,
not from pretending that the whole-space source states that range.

## Binder and bundled-field table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | standing | Source dimension, forced to be >=2 by the exponent bounds. |
| `{p : ℝ≥0∞}` | typing | Exponent encoding; its assumptions force finiteness. |
| `{r : ℝ≥0∞}` | typing | Target exponent encoding; its assumptions force finiteness. |
| `[Fact (1 ≤ p)]`, including its `out` proof | source | Source lower Sobolev exponent bound. |
| `hpd : p < d` | source | Subcritical range. |
| `hr : 1 ≤ r` | ruled | plan.md section 14 permits the probability-torus adaptation, extending the source range down to 1; proof below. |
| `hr_le : r ≤ d*p/(d-p)` | source | Upper endpoint of Corollary 9.10. |
| Existential `C : ℝ` | source | Finite continuous embedding bound. |
| `0 < C` | source | Positive enlargement of that bound. |
| Universal `u : Torus.W1p d p` | ruled | plan.md section 14, explicit periodic Sobolev setting. |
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

The signature fixes d,p,r before choosing C, then quantifies every u.
Thus the formal contract permits C to depend on d,p,r, and never on u;
this matches the note's Statement. The docstrings say that C can be chosen
independently of r. The written proof does in fact reuse the same C from
the p* theorem, but the signature alone does not express that stronger
uniform quantifier ordering. This is a documentation-strength nuance,
not a false promise in the audited note's Statement or a weakened version
of the cited continuous embedding theorem, whose fixed-q constant may
depend on q. A separate uniform-in-r statement would place `forall r`
after `exists C`.

Independently: the cutoff/localization proof from Brezis 9.9 produces
||u||_{p*}<=C(d,p)||u||_{W^{1,p}} on the fixed unit torus. Since its Haar
measure is one, Holder gives ||u||_r<=||u||_{p*} for every 1<=r<=p*,
including r=1 and r=p*. Composing yields both L^r membership and the
estimate. The norm equivalence below absorbs the source's sum norm.
This establishes the permitted domain adaptation and the additional
lower exponent range without extra assumptions.

The bounds imply finite p,p*,r and a strictly positive denominator d-p.
There is no ENNReal subtraction/division fallback. Infinity is genuinely
outside this subcritical target range; at the exponent p* the endpoint is
included. For larger exponents the continuous embedding generally fails,
as local rescaled smooth bumps on the torus show. The p=1 endpoint is
included. d=0,1 cannot satisfy the explicit assumptions. d=2,p=1,r=1 or 2
and the constant one give concrete nonvacuous instances, and arbitrary
smooth periodic functions supply many more. The conclusion concerns all
Sobolev elements, not only a dense subclass; membership prevents any
infinite norm from being treated as a finite real via `toReal`.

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
