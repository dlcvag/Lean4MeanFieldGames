# Fidelity comparison: Regularized-Norm-Power-Hessian-Bound

Auditor: codex. Date: 2026-12-16.

## Premises reconstructed before opening the project Lean or challenge

Citation metadata identifies a project lemma with `sources: []`. No printed
source is claimed. The checkout lacks `literature/`; the main checkout's literature
inventory is accessible, but there is no cited passage to verify. The provenance
task is `tasks/CONVEX-PSD-TRACE-SQUARE-INEQUALITIES.toml`, item (v).
The harvest locator identifies the private mass-coordinates formalization's
`Papers/mass_coordinates_mfg_convexity/MultiDimCongestion.lean:929`
(relative to that source repository).

The source universally quantifies over a natural dimension d, real epsilon and
beta with epsilon >= 0 and beta > 1, a vector p in R^d with
R(p) = sum_i p_i^2 + epsilon > 0, and an arbitrary direction xi in R^d.
Set h(w) = R(w)^(beta/2)/beta. Its conclusion is
((beta-1)/beta)(grad h(p) dot xi)^2 <= h(p) xi^T Hess h(p) xi.
The sum is the Euclidean squared length, not the supremum norm on a function
space. The gradient and Hessian are coordinate derivatives. No positivity of d,
unit-length condition on xi, PDE solution bundle, or measure assumption is a
binder. The formula fixes every coefficient; there is no existential constant.

The provenance and Fidelity metadata were inspected to locate the source; the
project statement and Lean have not yet been used. These premises come from
the actual source signature and task description. Because the result is explicitly
a project lemma, plan.md section 7 permits an independent proof; any change of
setting must also be justified as required by section 14.

## Verdict and correspondence

Verdict: PASS

The note correctly states the Lean inequality, including epsilon >= 0, beta > 0,
strict positivity of the power's base at p, and every direction xi. The source's
coordinate setting and beta > 1 have been generalized explicitly in the Fidelity
section. The independent proof below justifies both changes under plan.md
section 7's project-lemma ruling and section 14's inner-product-space and
endpoint rules. This is an elementary norm/inner-product estimate used for the
stated congestion Hamiltonians; neither finite dimension nor completeness is
needed. Specializing to Euclidean space recovers the coordinate source, without
mistaking the supremum norm on `Fin d → ℝ` for Euclidean length.

The exact statement is at
`lean/AnalysisBase/Convex/TraceSquareInequalities.lean:312`; the matching target
is at `Challenges/AnalysisBase/Convex/TraceSquareInequalities.lean:76`.
Their hypotheses, local function h, coefficient, and iterated derivative agree.
`fderiv ℝ (fderiv ℝ h) p ξ ξ` is the derivative at p of the continuous-linear-map
valued function Dh, applied twice to xi. Thus it is the stated Hessian quadratic
form. The challenge imports Mathlib alone. No source theorem or printed-paper
coverage is being claimed beyond the explicitly identified project lemma.

## Binder and hypothesis table

There are no project-defined bundles or structures in the statement's closure.

| Binder or hypothesis | Classification |
| --- | --- |
| Universe parameter `u_1` | typing |
| `E : Type u_1`, arbitrary real inner product space instead of coordinate space | ruled (plan.md section 14, target spaces; section 7, project lemmas; proof below) |
| `[NormedAddCommGroup E]`, the normed additive structure underlying the inner product space | typing |
| `[InnerProductSpace ℝ E]`, compatible real inner product structure | ruled (plan.md section 14, target spaces; section 7, project lemmas; proof below) |
| `ε : ℝ`, universal regularization parameter | source |
| `β : ℝ`, universal exponent | source |
| `hε : 0 ≤ ε` | source |
| `hβ : 0 < β`, extending the source's beta > 1 | ruled (plan.md section 14, endpoints; section 7, project lemmas; proof below) |
| `p : E`, universal evaluation point in the generalized space | ruled (plan.md section 14, target spaces; proof below) |
| `hp : 0 < ‖p‖^2 + ε` | source |
| `ξ : E`, universal direction in the generalized space | ruled (plan.md section 14, target spaces; proof below) |
| Let-bound `h : E → ℝ := fun w ↦ (‖w‖^2 + ε)^(β/2)/β` | source |
| Lambda-bound `w : E` in that definition | typing |

The compatibility of norm and inner product is substantive: an arbitrary normed
space would not suffice. The typeclass supplies that compatibility, rather than
assuming the conclusion. Its fields are upstream Mathlib structure, not a local
bundle hiding an analytic estimate. There is no probability measure, unit-vector
normalization, finite-dimensionality, or completeness binder.

All quantities are determined by E, its inner product, epsilon, beta, p and xi.
The coefficient (beta-1)/beta depends only on beta. No existential constant can
depend improperly on p, xi, dimension, or regularization, and no witness is
chosen after seeing xi.

## Independent proof of the generalized statement

Set R=||p||^2+epsilon>0 and s=<p,xi>. The map w -> ||w||^2 is the continuous
quadratic form <w,w> on any real inner product space. It is smooth without
completeness or finite dimension. Its continuity gives a neighborhood of p on
which ||w||^2+epsilon is strictly positive. Real powers are smooth there, so
the chain and product rules give genuine Frechet derivatives:

    Dh(p) xi = R^(beta/2-1) s,
    D²h(p)(xi,xi) = R^(beta/2-1)||xi||²
                    + (beta-2)R^(beta/2-2)s².

Multiplying out, using beta != 0 and positive-base power identities, yields

    h(p) D²h(p)(xi,xi) - ((beta-1)/beta)(Dh(p)xi)²
      = (R^(beta-2)/beta) (R||xi||² - s²).

Cauchy-Schwarz gives s² <= ||p||²||xi||² <= R||xi||². The prefactor is positive
for every beta > 0, so the difference is nonnegative. This proves the abstract
statement and the range 0 < beta <= 1, independently of any finite-dimensional
argument. In particular, beta=1 gives positive semidefiniteness of the Hessian,
because h(p)>0. For 0<beta<1 the theorem still holds; it does not assert that
the Hessian itself is positive semidefinite.

The source used beta>1, but the bracket identity does not need that restriction.
At beta=0 the defining quotient has no ordinary mathematical meaning; Lean's
zero-division convention is deliberately excluded. For negative beta the
inequality generally reverses: E=R, epsilon=1, beta=-1, p=0, xi=1 gives h(0)=-1,
Dh(0)=0, and D²h(0)(1,1)=1, so the proposed inequality would be 0 <= -1.
There is no real-exponent value beta=infinity to add to this formula.

Epsilon=0 is included when p != 0. The excluded point epsilon=0, p=0 can lack
second differentiability for permitted beta, so it cannot be added uniformly.
Some exceptional powers, such as beta=2, do extend there, but the source and
note explicitly state a positive-base local estimate rather than claim a
maximal classification of every smooth exceptional case. Xi=0 gives equality.
The zero vector space with epsilon>0 also gives equality, without making the
theorem vacuous in nonzero spaces.

## Definitions, junk values, and nonvacuity

Definition body: PASS. The let-bound h is exactly the claimed regularized norm
power, with division outside the power. Carrier/type: PASS. It is real-valued
on the stated real inner product space, with no accidental use of a coordinate
supremum norm. Representative-independence: PASS. There is no quotient or
representative. Characterization: PASS. The actual first and second Frechet
derivatives occur, not arbitrary maps asserted to behave like them. Choice:
PASS. There is no `Classical.choose`, branch selecting a fallback formula, or
arbitrary witness in h.

The function is defined globally, but differentiability is required only near p.
Nonnegative epsilon makes every base nonnegative, and `hp` makes bases strictly
positive throughout a neighborhood of p. Thus `fderiv` of h and of Dh at p are
genuine derivatives, not the totalized zero of a nondifferentiable map. The
proof in the Lean file establishes this neighborhood equality explicitly before
differentiating Dh. Beta>0 prevents zero denominators. No integrals occur.

Nonvacuity: take E=R, epsilon=1, beta=2 and arbitrary p,xi. Then
h(w)=(w²+1)/2, Dh(p)xi=p xi and D²h(p)(xi,xi)=xi²; the difference of the two
sides is xi²/2. Taking p=0, xi=1 makes the inequality strictly 0 <= 1/2.
Epsilon=0, p=1 also realizes the unregularized positive-base case. These examples
use differentiable functions and nonzero directions.

## Readability, strength, and mechanical checks

The hypotheses have standard mathematical meanings. The result is the full
quadratic-form inequality for all xi, equivalent in finite dimension to positive
semidefiniteness of h Hess h - ((beta-1)/beta) Dh tensor Dh. No matrix coefficient,
direction, or multiplicative factor has been dropped. Its role as an auxiliary
project lemma is stated openly. The normed target and inner product requirements
meet the vector-space trap; the support/density, L-infinity duality and L^1 weak
compactness traps do not occur.

The current compiled export was inspected without rebuilding (`export_current`
returned true). Its local statement closure contains only the theorem. The
warning functions used by `mfg.py coherence` report no disguised fixed-Prop
assumption and no unclosed-task warning for this note. The upstream-note check
does report that `fderiv` has no note; its actual meaning and the conditions
excluding its junk value have been checked above. This is a documentation
warning, not a hidden hypothesis.

No other system's comparison was read. No new build, kernel replay, or audit
record is claimed. Final comparison-form validation uses `mfg.py audit-form`.

Validation result: `mfg.py audit-form` accepted this comparison (PASS).
