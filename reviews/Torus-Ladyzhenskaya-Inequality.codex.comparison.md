# Fidelity comparison: Torus-Ladyzhenskaya-Inequality

## Premises recorded before project Lean

No printed source is cited (`sources: []`). The task record
`tasks/TORUS-LOW-DIMENSION-LADYZHENSKAYA.toml` gives project targets: for every
real C^1, 1-periodic g, integral_0^1 |g|^6 <= 2 (integral_0^1 g^2)^2
(integral_0^1 g^2 + 4 integral_0^1 |g'|^2); in dimension two, a constant
independent of the periodic C^1 function v bounds its fourth-power integral
by its squared L2 norm times its squared gradient L2 norm, plus its fourth
L2 norm power. The cells have unit side length and Lebesgue measure. Before
reading the note or Lean, periodicity is not actually necessary for these
cell inequalities: the elementary one-dimensional bound is
sup |u|^2 <= integral |u|^2 + 2 sqrt(integral |u|^2 integral |u'|^2).
Apply it to the whole interval for the first estimate, and in each coordinate
for the second. Constants may depend on fixed dimension/cell, never on the
function. A project lemma giving this stronger nonperiodic statement needs
its own proof sketch, not a fictitious paper citation.

The checkout has no `literature/` directory. There are no bibliography keys to
resolve for this note; no fidelity to a printed source is claimed or certified.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
| --- | --- |
| L6 theorem: `g : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| L6 theorem: `hg : ContDiff ℝ 1 g` | ruled (plan.md section 7, project-lemma ruling) |
| L6 integral variable x in the sixth-power integral | typing |
| L6 integral variable x in the first squared-function integral | typing |
| L6 integral variable x in the second squared-function integral | typing |
| L6 integral variable x in the squared-derivative integral | typing |
| L4 theorem: `v : EuclideanSpace ℝ (Fin 2) → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| L4 theorem: `hv : ContDiff ℝ 1 v` | ruled (plan.md section 7, project-lemma ruling) |
| L4 integral variable x in the fourth-power integral | typing |
| L4 integral variable x in the first squared-function integral | typing |
| L4 integral variable x in the gradient-energy integral | typing |
| L4 integral variable x in the final squared-function integral | typing |
| `partialDeriv`: dimension parameter d, here fixed to 2 | typing |
| `partialDeriv`: coordinate index i, here 0 or 1 | typing |
| `partialDeriv`: function parameter f, here v | typing |
| `partialDeriv`: evaluation point x | typing |
| `euclideanCell`: dimension parameter d, here 2 | typing |
| `euclideanCell`: member x : E_d | typing |
| `euclideanCell`: coordinate i : Fin d, with 0 < x i ≤ 1 | standing |
| Standard unit cells, Euclidean norm and Lebesgue measure | standing |

No project bundle is a hypothesis. In particular `SmoothPeriodic` is not used
in either theorem's signature or in the definitions of partialDeriv and
euclideanCell: neither its smoothness nor its periodicity field is secretly
assumed. The link to the smooth-periodic note explains calculus notation only.
Global C^1 is explicitly stated, not inferred from such a link.

## Independent proof and comparison

For a real C^1 u on [0,1], the fundamental theorem applied to u^2 gives
u(a)^2 <= u(b)^2 + 2 integral_0^1 abs(u u') for every a,b. Average over b
and use Cauchy-Schwarz, with N=integral u^2 and D=integral (u')^2:
sup u^2 <= N+2 sqrt(N D). Consequently
integral abs(u)^6 <= N (N+2 sqrt(N D))^2
<= 2 N^3 + 8 N^2 D = 2 N^2 (N+4D), using (A+B)^2<=2A^2+2B^2.
This gives exactly the constants in the first target.

For C^1 v on the unit square, applying the same pointwise argument on each
coordinate slice gives v(s,t)^2<=A(t) and v(s,t)^2<=B(s). With
N=integral v^2 and K_i=integral abs(v partial_i v), Fubini yields
integral v^4 <= (N+2K_0)(N+2K_1).
By the arithmetic-geometric mean inequality applied to these two factors,
then (N+2K_i)^2<=2N^2+8K_i^2, the product is at most
2N^2+4(K_0^2+K_1^2). Cauchy-Schwarz bounds K_i^2 by N D_i, where
D_i=integral (partial_i v)^2. This is at most
4(N(D_0+D_1)+N^2), the advertised bound. Periodicity is never used.
All steps take place on a compact square with continuous integrands.

The first formula matches
`lean/AnalysisBase/Sobolev/TorusLadyzhenskaya.lean:171` and
`Challenges/AnalysisBase/Sobolev/TorusLadyzhenskaya.lean:23`.
The second matches production line 305 and challenge line 32, with the exact
parentheses placing the whole gradient integral next to integral v^2 and
adding its square. Absolute values in even powers have the same meaning.
The challenge imports only Mathlib and `AnalysisBase.Spec.Domains.Torus`.
The project note explicitly states the stronger nonperiodic unit-cell result;
it does not claim to prove a general Sobolev-space inequality on arbitrary
domains. Its title and Fidelity section disclose both the C^1 setting and
the absence of a printed source. The proof above justifies the extension
beyond the original periodic target under the project-lemma ruling.

There is no existential constant depending on the test function: the constants
2, 4 and 4 are literal numerical constants for the fixed dimensions and
unit cells. A change of domain size would require rescaling; none is silently
quantified. Constants and nonzero affine functions are admitted, so the
lower-order N^2 term is necessary and is actually present. For g=1 the first
inequality is 1<=2; for v=1 the second is 1<=4.

## Definition checks and analytic traps

The only local definitions in the target are
`lean/AnalysisBase/Spec/Domains/Torus.lean:31` (`partialDeriv`) and line 43
(`euclideanCell`). Body: PASS, partialDeriv is fderiv applied to the standard
coordinate unit vector, and euclideanCell is the coordinatewise condition
0<x_i<=1. Carrier/type: PASS, real Euclidean functions and the usual unit
cell in R^2. Representative independence: PASS, these targets use ordinary
functions on Euclidean space and do not descend an arbitrary nonperiodic
function to a quotient torus. Characterization: PASS, for C^1 functions the
definition is exactly the classical partial derivative, not an unrelated
quantity. Choice dependence: PASS under the stated C^1 hypotheses; there is
no arbitrary choice or nondifferentiability fallback in an evaluated derivative.
The claim is not that partialDeriv alone guarantees differentiability for
arbitrary f.

The half-open cell is measurable and bounded, with compact closure [0,1]^2.
Its difference from that closure consists of boundary faces of zero volume.
C^1 functions and their classical first derivatives are continuous on the
closure; their products and powers are bounded and integrable there, hence
on the half-open cell. Every displayed integral is therefore genuine. The
first theorem likewise has finite integrals on [0,1]. No formal integral-zero
or derivative-zero convention drives these inequalities. No zero mean,
periodicity, boundary condition or compact support is hidden. There is no
L-infinity dual identification or weak compactness claim, and the target is
real scalar throughout. The result is the announced pair of interpolation
inequalities, not a norm comparison assumed in a bundle.

## Mechanical checks and verdict

`mfg.py coherence` warns that the proved note's task
`TORUS-LOW-DIMENSION-LADYZHENSKAYA` remains `claimed`. This is a workflow
warning only. It reports no nullary-Prop or disguised-theorem warning. The
global ledger is out of date; no records were edited. These checks are not a
new build or kernel replay.

Verdict: PASS — both explicit inequalities follow independently, match the note and challenge, and use actual derivatives and integrable functions on the stated unit cells.

Validation: `mfg.py audit-form` accepted this comparison. All audited target
signatures match their challenge signatures after whitespace normalization.
