# Independent fidelity comparison (codex)

## Source reconstruction, written before reading the note or Lean

Source: `literature/books/foundations/EvansGariepy2015.pdf`, revised 2015 edition,
citekey `evansgariepy2015`. Printed page numbers below are PDF page numbers minus 16.
Read the source first, including Definitions 2.1 (pp. 81–82), 3.4 and 3.6
(pp. 111, 114), and the standing dimension inequalities in §§3.3–3.4.
The spaces are Euclidean with their Euclidean norms. Lebesgue measurability
includes completion. Hausdorff measure is normalized by
alpha(s) = pi^(s/2)/Gamma(s/2+1), using alpha(s)(diameter/2)^s in covers;
H^0 counts points. Jf is defined almost everywhere using the derivative;
Rademacher supplies differentiability for Lipschitz maps. For n <= m,
Jf = sqrt(det(Df* Df)); for n >= m, Jf = sqrt(det(Df Df*)).
No injectivity, noncriticality, bounded domain or finite measure is implicit
in the area/coarea formula itself. All quantifiers below are universal unless
explicitly existential. These are source premises, not hypotheses inferred
from the formalization.

Theorem 3.13, pp. 140–141, visually checked at p. 140:
for globally Lipschitz f : R^n -> R, (i) integral |Df| equals the integral
over all real t of H^{n-1}({f=t}), as extended nonnegative integrals.
For (ii) and (iii), additionally ess inf |Df| > 0 and g : R^n -> R
Lebesgue summable. For EVERY real t, integral_{f>t} g equals the integral
from t to infinity of integral_{f=s} g/|Df| dH^{n-1} ds.
For ALMOST EVERY t, the derivative of t -> integral_{f>t} g exists and
equals minus integral_{f=t} g/|Df| dH^{n-1}. The positive essential
infimum means some c > 0 bounds |Df| below a.e.; c is independent of x
and t. The dimension is positive for scalar coarea. There is no global
pointwise lower bound at nondifferentiability points. The denominator
must not be justified solely by the totalized convention 1/0 = 0.

## Verdict and comparisons

Verdict: PASS

All three conclusions of Theorem 3.13 are present with their different
quantifiers: (i) an extended integral identity, (ii) the superlevel-set
identity for every t, and (iii) actual differentiability for almost every
t. The positive essential infimum is retained in (ii) and (iii), and no
pointwise nonvanishing assumption or integrability premise for the desired
slice expression is substituted for it. Additional integrability claims
in (ii) are conclusions justified by the source's proof.

Compared `vault/AnalysisBase/GeometricMeasure/Coarea-Scalar-Level-Sets.md`,
`lean/AnalysisBase/GeometricMeasure/ScalarCoarea.lean:42`, `:86`, `:147`,
and `Challenges/AnalysisBase/GeometricMeasure/ScalarCoarea.lean:24`, `:38`,
`:54`. All three current exported elaborated statement digests match and
all three stored target checks pass. No fresh build or audit recording
was performed.

## Binder table

Shared rows apply to each listed theorem. No project-defined structures,
bundles, universe parameters or hidden section assumptions occur.

| Binder or hypothesis | Classification | Meaning and justification |
|---|---|---|
| `n : ℕ`, (i), (ii), (iii) | ruled (plan.md, section 14) | Source positive dimension, with the disclosed zero-dimensional extension checked below. |
| `f : ℝⁿ → ℝ`, all three | source | A real-valued Lipschitz function. |
| `K : ℝ≥0`, all three | standing | A finite nonnegative Lipschitz bound. |
| `hf : LipschitzWith K f`, all three | source | Global Lipschitz continuity. |
| `hess : 0 < essInf (fun x => ‖fderiv ℝ f x‖ₑ) volume`, (ii), (iii) | source | Positive essential infimum over the whole domain. |
| `g : ℝⁿ → ℝ`, (ii), (iii) | source | Real-valued weight. |
| `hg : Integrable g volume`, (ii), (iii) | source | The source's Lebesgue summability. |
| `x : ℝⁿ` in the essential infimum | source | The lower bound is uniform a.e. in x. |
| Integration variable `x : ℝⁿ`, all three | source | Whole domain, level set or superlevel set as displayed. |
| Integration variable `t : ℝ` in (i) | source | The entire real line. |
| `s : ℝ` in a.e. slice-integrability and outer slice integrals, (ii) | source | Almost every level for integrability; all levels for integration. |
| `t : ℝ` in the last clause of (ii) | source | Every threshold, not just almost every threshold. |
| `t : ℝ` in (iii) | source | Almost every threshold where differentiability is asserted. |
| `τ : ℝ` in the differentiated function, (iii) | source | Variable of the superlevel-set integral being differentiated. |

No arbitrary constant is added to the hypotheses. A uniform c>0 can be
derived from hess; it may depend on f, not on x or the threshold. The
public conclusions contain no free c or existentially selected derivative.

## Comparison and independent mathematical checks

The Euclidean dual norm of Df is the Euclidean length of the gradient,
so `‖fderiv ℝ f x‖` is exactly the source's |Df|. The scalar target is R,
not a higher-dimensional space with an unjustified determinant-norm
identity. The equality Jf=|Df| in target dimension one follows because
Df Df* is scalar multiplication by |Df|². It gives (i) by coarea with
A the whole domain.

For (ii), choose 0<c<ess inf |Df|. Then |Df|>=c a.e., so h=g/|Df| is
measurable and dominated in absolute value by |g|/c a.e.; h is integrable
and h|Df|=g a.e. Apply the signed scalar coarea formula first to h and
then to the indicator of {f>t} times h. On {f=s}, that indicator is the
constant indicator of s>t. This yields the stated equality for EVERY t,
as well as a.e. slice integrability and integrability of the slice
function Phi. The source integral over {f>t} is integrable because g is
integrable; the tail of Phi is integrable because Phi is integrable.
The choice between (t,infinity) and [t,infinity) does not change Lebesgue
integration. The formal statement uses `Ioi t` consistently on both sides.

For (iii), F(t)=integral_{s>t} Phi(s) ds is a constant minus an indefinite
integral of an L¹ function. The Lebesgue differentiation theorem gives
F'(t)=-Phi(t) a.e. Lean asserts `HasDerivAt`, which includes existence of
the derivative, instead of an equality involving a totalized `deriv`.
The negative sign and the a.e. quantifier are correct. This argument also
shows why demanding the derivative at every t would be too strong.

## Definitions, choices and exceptional sets

Body: PASS; the derivative norm, essential infimum, restricted measures
and quotient are the source's objects. Carrier/type: PASS; the essential
infimum is taken in [0,infinity] with respect to n-dimensional volume,
and H^{n-1} is normalized Hausdorff measure on the domain. The nonnegative
extended norm is the finite operator norm embedded in [0,infinity].
Representative independence: PASS; the exceptional set where f is not
differentiable or |Df|<c is Lebesgue null. Lemma 3.5 shows it has
H^{n-1}-null intersection with almost every fiber, so changing quotient
values there does not change Phi a.e. Characterization: PASS; hess is
equivalent to a uniform positive a.e. lower bound, not merely to nonzero
gradient a.e. Choice independence: PASS; a c can be selected in the proof,
but no conclusion depends on which valid c is selected. No project-defined
choice-based gradient or fiber is used.

The fallback `fderiv=0` at nondifferentiability points and real division
by zero are therefore harmless precisely on null exceptional sets. The
conclusions do not pretend that g/|Df| has a meaningful nonzero-denominator
value at every point of every fiber. The inner Bochner integral can take
its default value on exceptional nonintegrable fibers only; (ii) proves
those levels form a null set. The outer signed integrals are integrable,
and (i) uses extended nonnegative integrals throughout.

The source's proof writes boundary({f>s}) in place of {f=s}, but its
statement uses {f=s}, as do the note and Lean. At a differentiability
point with nonzero gradient, a level-set point has points with f>s
arbitrarily near it and hence lies on that boundary. Thus the discrepancy
is contained in the same null exceptional set and is slice-null for a.e.
s. For f(x)=-|x| in dimension one the sets do differ at level zero:
{f=0}={0} but boundary({f>0}) is empty. This demonstrates why the a.e.
qualification matters and confirms the note's explanation.

## Zero dimension, non-vacuity and strength

My section 14 endpoint check: when n=0, R⁰ is a point, every derivative to
R is zero, and the left side of (i) is zero. Lean's natural subtraction
n-1 is zero, so its right integrand is the counting measure of a fiber:
one at the single value f(point), zero elsewhere. Its Lebesgue integral
is zero. The note's Fidelity explicitly discloses this convention and
extension; it is not a claim about a negative-dimensional Hausdorff
measure. In (ii) and (iii) hess is impossible for n=0, since the point has
volume one and the essential infimum of the zero norm is zero. The
positive-dimensional cases remain nonvacuous. This endpoint extension
retains the concrete Euclidean setting and uniform dimension indexing.

For n>=1 take f(x)=x_1 and g the indicator of [0,1]^n. Then hess=1,
Phi(s)=1 on (0,1), F(t)=1-t on [0,1], and F'=-1 on (0,1). This tests the
uniform lower bound, the slice measure and the derivative sign with
finite nonzero integrals. For (i) a compact tent function
max(1-|x|,0) gives a nonzero finite integral, and constant functions give
zero with a single exceptional level, as the theorem permits.

All three source conclusions are targets, including existence of the
a.e. derivative, so this is not a weak substitute. The known traps about
compact support, duality, Banach-valued integration and L¹ weak compactness
are absent. No new source misprint affecting the statement was found.

## Mechanical warnings and scope of verification

Ran `mfg.py coherence` without its write option against the current export.
It printed no zero-argument-Prop or other disguised-theorem warnings for
this statement. The export's local statement closure contains only the
requested theorem itself (for a multi-target note, this is true of each
target); there is no project-defined structure whose fields could hide
an assumption. Standard Mathlib types and predicates were checked for
the relevant mathematical meanings above.

The whole-tree command exited 1 for a stale `docs/ledger.csv`, unrecognized
citation relations in the two decomposition notes audited in this batch,
and a malformed citation locus in `Distance-Function-Gradient-Norm-One`.
These are the complete printed coherence problems, not passing gate
results. The two relevant citation findings are explained in their own
comparisons; neither supplies a mathematical counterexample to the
statements. No ledger, note, source, Lean or audit record was changed.

The existing export was checked to be current before reading its digests
and stored challenge results. This establishes the versions being compared;
it does not claim a new kernel replay. The assessment above is an independent
source/statement audit. No other system's comparison or seeded-test fixture
was read. The requested comparison form is checked with `mfg.py audit-form`.
