# Fidelity comparison: Torus-Sobolev-Subquadratic-Power-Bound

Source premises reconstructed before opening the Lean or challenge

Source: GPV, *Regularity Theory for Mean-Field Game Systems* (2016),
`literature/books/GomesPimentelVoskanyan2016.pdf`, Chapter 4; bibliography key
`GPV` checked in `bibliography/mfgv10_nn.bib`. The chapter opening, printed p. 35,
fixes the unit torus, a smooth drift b, a finite time interval [0,T], and the
forward equation m_t + div(bm) = Δm. Unless weak solutions are explicitly
mentioned, solutions are positive and smooth. Initial data are smooth,
nonnegative, and have mass one. Space integrals use torus volume. These are
standing assumptions, not extra information inferred from the Lean.

Proposition 4.10, pp. 38–39: for every 0<r<2 there exists Cr>0 such that all f∈W^{1,2}(T^d) satisfy ||f||_(2*)≤Cr(||Df||_2+||f||_r). For d>2, 2*=2d/(d−2). Applying this to f=m^(β/2), β>1, unit-mass nonnegative m gives r=2/β and the squared estimate ||m^(β/2)||_(2*)²≤C(∫|D(m^(β/2))|²+1). Requiring positive smooth m is a restricted corollary.

Source reconstruction recorded before statement inspection. Only citation-location searches in notes preceded it; no other audit comparison was consulted.

## Audit result

Verdict: PASS

The actual note and Lean state Proposition 4.10 for all W1,2 functions, not
merely the smooth power corollary considered as an application in the source
reconstruction. d≥3 makes 2*=2d/(d−2)>2 finite. The note discloses the
restriction to that dimensional range, the full quasi-norm range 0<r<2 and
the use of extended nonnegative norms. The coefficient C is chosen before u;
it depends only on d,r, exactly as needed. The coordinate expression
sqrt(Σ_i ||∂_i u||₂²) equals the L2 norm of the Euclidean weak gradient by
finite summation under the integral, even though the ambient graph uses a
maximum norm. It is not the norm of a fictitious classical derivative.

Independent proof: ordinary torus Sobolev embedding gives A≤C₀(G+||u||₂),
where A=||u||_(2*), G=||Du||₂. Hölder interpolation gives
||u||₂≤B^λ A^(1−λ), B=||u||_r, with
λ=((2*−2)r)/(2(2*−r)) in (0,1). This is Hölder on nonnegative powers and
remains valid for r<1. Weighted Young absorbs half of A, yielding
A≤2C₀G+(2C₀)^(1/λ)B. Take C to be the maximum of those two coefficients.
The proof in `lean/PDEBase/FokkerPlanck/IntegrabilityEstimates.lean:740`
first establishes finiteness before taking ENNReal.toReal; it does not use
infinity.toReal=0. This is a different valid proof of the same source result.

Definition body check: PASS. `weakGradientGraph` is the intersection of the
kernels expressing ∫g_i φ+∫f ∂iφ=0 for every smooth periodic test.
Carrier/type check: PASS. W1p d 2 consists of an L2 function and L2 coordinate
weak derivatives satisfying those equations, not an unconstrained product.
Representative independence: PASS. All pairings are on native Lp classes;
changing representatives on null sets changes none of the integrals or norms.
Characterization: PASS. `mem_weakGradientGraph_iff` and `value_injective` in
`lean/AnalysisBase/Sobolev/Torus.lean:67` and `:99` identify exactly the ordinary
weak derivatives and their uniqueness; `ofWeakGradient` constructs every
such element. This is not just one possible model satisfying a few axioms.
Arbitrary-choice check: PASS. `value` and `gradient` are projections, not
Classical.choose of unspecified witnesses; any representative choice in native
Lp coercions is eliminated by a.e.-invariant quantities. The torus section is
the fixed half-open measurable representative, and periodic tests and their
derivatives give the same values for other lattice representatives.

`torusMeasure` is the product of normalized Haar measures
(`lean/AnalysisBase/Spec/Domains/Torus.lean:24`). `SmoothPeriodic` has exactly
toFun, smooth and periodic fields, all expanded in the table; no extra fixed
Prop is hidden. `HasWeakDeriv` includes integrability of both representatives.
The Sobolev graph definitions are at `lean/AnalysisBase/Spec/Sobolev/Torus.lean:28`,
`:32`, `:46`, `:49` and `:54`. At p=2 all pairing instances have the required
conjugate exponents and smooth tests are bounded, so no junk integrals arise.

The right side is finite because both u and its derivatives are L2 and on a
probability space L2 embeds into Lr for 0<r<2. Thus the extended-real
inequality really forces finite critical norm; it is not infinity≤infinity.
The constant Sobolev functions (including u=1) and smooth nonconstant periodic
functions witness a nonempty nontrivial domain. There is no missing
L-infinity endpoint for this subcritical-in-dimension embedding: 2* is finite
for every d in the target. Low dimensions are expressly outside its scope.

Inspection: `vault/PDEBase/FokkerPlanck/Torus-Sobolev-Subquadratic-Power-Bound.md`, its Statement and Fidelity sections, and the following actual declarations:

- `lean/PDEBase/FokkerPlanck/IntegrabilityEstimates.lean:740` and `Challenges/PDEBase/FokkerPlanck/IntegrabilityEstimates.lean:88`: `torus_sobolev_subquadratic_power_bound`.

Their signatures match after whitespace normalization; this includes every hypothesis and conclusion, not merely theorem names. No new challenge check was run.

Binder inventory for `torus_sobolev_subquadratic_power_bound` (repeated local dummy names have the indicated role at every occurrence):

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | standing |
| `hd : 3 ≤ d` | source |
| `r : ℝ` | source |
| `hr0 : 0 < r` | source |
| `hr2 : r < 2` | source |
| C : R, existential positive, before u | source |
| u : W1p d 2, universal after C | source |
| W1p: function component f in native L2 | source |
| W1p: each coordinate component g_i in native L2 | source |
| W1p: membership in weakGradientGraph, all weak-test identities | source |
| weakGradientGraph index i : Fin d | typing |
| weakGradientGraph test φ : SmoothPeriodic d | source |
| SmoothPeriodic.toFun : R^d → R | typing |
| SmoothPeriodic.smooth : ContDiff R infinity toFun | source |
| SmoothPeriodic.periodic : IsPeriodic toFun | standing |
| HasWeakDeriv: Integrable f (torusMeasure d) | source |
| HasWeakDeriv: Integrable g_i (torusMeasure d) | source |
| HasWeakDeriv: for every smooth periodic φ, ∫g_i φ = −∫f ∂iφ | source |
| Fact (1≤2), instance for W1p and native L2 pairings | typing |
| pairing test MemLp infinity proof, derived from smooth periodic tests | typing |
| conjugate pairing exponent and its Fact (1≤q), fixed by p=2 | typing |
| torusMeasure dimension d and coordinate index i | typing |
| torusSection point x and cell coordinate index i | typing |
| IsPeriodic integer-vector binder k | standing |
| IsPeriodic Euclidean-point binder x | standing |

Mechanical warnings: `mfg.py coherence` was run without `--write`. It reported
no warning for this statement or its local definition closure, including no
argument-free Prop assumption. Its only two failures were stale built book and
status editions; it also reported the project-wide upstream-note inventory.
These do not certify mathematical fidelity and were not repaired in this audit.

Readability and known traps: real scalar functions and finite-dimensional
Euclidean vectors have their standard meanings. There is no claim about the
dual of L-infinity, weak sequential compactness from an L1 bound, or compact
support relative to a restricted measure. There is no unspecified vector-valued
Banach-space hypothesis. Any weak-target limitation is discussed explicitly
above. This is a statement audit, not a new kernel replay or build.

Validation: checked with `mfg.py audit-form`. No audit/approval/review record was
made, and no other system's comparison was read.
