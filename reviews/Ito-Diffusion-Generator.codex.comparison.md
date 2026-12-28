# Codex fidelity comparison

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/foundations/Oksendal2003.pdf`, bibliography key
`MR2001996`, sixth edition, sixth corrected printing. I read Definition 7.1.1
(pp. 116-117), Definition 7.3.1 and Lemma 7.3.2 (p. 124), Theorem 7.3.3
and Examples 7.3.4-7.3.5 (pp. 126-127) first, and inspected the rendered
p. 124. This section was written before opening either audited note or its
Lean files. Definitions 4.1.1 and 4.2 (pp. 44, 48) and Theorem 5.2.1
(pp. 70-71) supply the standing stochastic-integral conventions.

The standing setting is a probability space with an m-dimensional Brownian
motion, its admissible filtration, and an n-dimensional continuous adapted
process. A time-homogeneous Ito diffusion solves dX=b(X)dt+sigma(X)dB from
each deterministic initial point x. The deterministic coefficients are globally
Lipschitz; their linear growth follows. Expectations E^x are with respect to
the law of the diffusion started at x; they may equivalently be computed on
the original Brownian probability space using that solution.

For every x in R^n and real function f for which the displayed expectations
and finite right limit exist, Definition 7.3.1 assigns
A f(x)=lim_(t down to 0) (E^x[f(X_t)]-f(x))/t. D_A(x) consists of functions
for which this finite limit exists; D_A means existence at every x. The
source does not assume f is C^2 or compactly supported in this definition.
It defines a partial operator rather than selecting a default value when
the limit or expectation is undefined.

The differential expression L on pp. 126-127 is
b(x) dot grad f(x)+(1/2) sum_(i,j)(sigma sigma^T)_(i,j)(x) d_(i,j)f(x).
It is a classical second-order expression on twice differentiable functions;
Theorem 7.3.3 identifies it with A on C_c^2(R^n). The notation C_0^2 here
explicitly means C^2 with compact support, not merely vanishing at infinity.

## Comparison and verdict

Verdict: PASS

The note correctly presents the pointwise generator as a partial notion and
`HasGeneratorAt` as its graph, not as a total selected limit. Its two fields
encode both meaningful expectations and the finite right limit. The constructor
`HasGeneratorAt.mk` adds no condition: it introduces precisely these two
fields. `diffusionOperator` is the coordinate expression in (7.3.3), with
sigma represented by its entries and the covariance by its finite sum. The
note expressly limits the classical meaning of this total Lean expression to
functions twice differentiable at the point, and states its mathematical
formula on C^2 functions. No source condition or conclusion is silently lost.

Examined declarations: `lean/AnalysisBase/Spec/Stochastic/Generator.lean:44`
and `lean/AnalysisBase/Spec/Stochastic/Generator.lean:54`. The constructor is
Lean-generated from the structure at line 44. There is no challenge for this
definition note. The examples and uniqueness are separate targets in
`Challenges/AnalysisBase/Stochastic/Generator.lean`, not checked proofs cited
as evidence here. The cited bibliography entry is
`bibliography/mfgv10_nn.bib:11622`; the source passages match its sixth edition.

## Binder and hypothesis table

The parameter rows cover the structure and the identically parameterized
constructor; the constructor's two explicit proof arguments are listed
separately. Bound time and integration variables are also recorded.

| Binder or hypothesis | Classification |
|---|---|
| `HasGeneratorAt` and `.mk`: `Ω : Type*` | standing |
| `HasGeneratorAt` and `.mk`: `E : Type*`, arbitrary state carrier | ruled (plan.md section 14, measure theory; proof sketch below) |
| `HasGeneratorAt` and `.mk`: `mΩ : MeasurableSpace Ω` | typing |
| `HasGeneratorAt` and `.mk`: `X : ℝ≥0 → Ω → E` | ruled (plan.md section 14, measure theory; proof sketch below) |
| `HasGeneratorAt` and `.mk`: `P : Measure Ω`, without a probability instance in the definition | ruled (plan.md section 14, general measures; proof sketch below) |
| `HasGeneratorAt` and `.mk`: `f : E → ℝ` | source |
| `HasGeneratorAt` and `.mk`: `x : E` | source |
| `HasGeneratorAt` and `.mk`: `a : ℝ`, the proposed finite generator value | source |
| `HasGeneratorAt.eventually_integrable` | standing |
| `HasGeneratorAt.tendsto` | source |
| `.mk` proof argument `eventually_integrable` | standing |
| `.mk` proof argument `tendsto` | source |
| Time `t : ℝ≥0` in the two fields, restricted by `𝓝[>] 0` | source |
| Integration variable `ω : Ω` in the two fields | standing |
| `diffusionOperator`: `n : ℕ`, state dimension | source |
| `diffusionOperator`: `m : ℕ`, noise dimension | source |
| `diffusionOperator`: `b : ℝⁿ → ℝⁿ` | source |
| `diffusionOperator`: `σ : ℝⁿ → Fin n → Fin m → ℝ` | source |
| `diffusionOperator`: `f : ℝⁿ → ℝ` | source |
| `diffusionOperator`: `x : ℝⁿ` | source |
| Summation index `i : Fin n` | source |
| Summation index `j : Fin n` | source |
| Summation index `l : Fin m` | source |
| `y : ℝⁿ` in the first-derivative function differentiated again | typing |

`eventually_integrable` makes explicit the source's expectation convention:
p. 9 defines E[f(X)] when the measurable composite has finite absolute
integral. It is not a new moment assumption on the source's domain.
There are no other project bundles in either definition.

## Separate definition checks

For `HasGeneratorAt` and its constructor:

- **Body: PASS.** The numerator is E[f(X_t)] minus f(x), divided by the
  elapsed time; parentheses place subtraction inside the quotient.
  The filter is the punctured right neighbourhood of zero, not the full
  neighbourhood or a time-infinity limit. Existence means existence of a
  real `a` satisfying the structure.
- **Carrier/type: PASS.** The state variable need not have topology or a
  measurable-space instance: only the real composite is integrated.
  Time is nonnegative real time and the output is a real number. This is
  the pointwise, scalar generator, not the norm generator of a semigroup.
- **Independence of representatives: PASS.** Replacing X_t by an a.e.-equal
  process at each sufficiently small positive time preserves both fields.
  There is no quotient in the state/function carrier; f(x) is deliberately
  pointwise data, and no invariance under arbitrary a.e. changes to f is
  asserted. That matches the source's pointwise domain.
- **Characterization: PASS.** On a diffusion started at x, the conjunction
  is equivalent to finite small-time expectations and the source limit
  being a. Membership of D_A(x) is `∃ a`, and membership of D_A for a family
  started at every x is `∀ x, ∃ a`. The predicate alone does not assert
  X_0=x or that X is a diffusion; both the docstring and note say exactly
  where that interpretation is supplied. The constructor neither assumes
  uniqueness nor selects an operator value.
- **Arbitrary choice: PASS.** No `Classical.choose`, unspecified limit, or
  default generator value occurs. The value a is an explicit argument.
  Division at t=0 is irrelevant because zero is outside the limiting filter.

For `diffusionOperator`:

- **Body: PASS.** The first term is the drift applied to the gradient.
  Its second term contracts the Hessian with sigma sigma-transpose and
  divides the whole contraction by 2. Directions and matrix indices match
  (7.3.3); mixed derivatives commute under the stated C^2 use.
- **Carrier/type: PASS.** Finite Euclidean state and noise coordinates, real
  scalar output, arbitrary b and sigma as inputs. Lipschitz conditions
  belong to the diffusion theorem, not to this algebraic expression.
- **Independence of representatives: PASS.** Inputs are actual functions
  and points, with canonical standard basis directions. There is no
  quotient representative, matrix factorization choice, or coordinate
  enumeration selected by the definition.
- **Characterization: PASS.** On the note's C^2 carrier this is precisely L.
  It is not a definition of the generator domain, and it does not assert
  A=L for arbitrary nonsmooth functions. That assertion is separately
  stated under C^2 and compact-support hypotheses in the formula note.
- **Arbitrary choice: PASS.** The expression uses no arbitrary choice.
  `fderiv` is total and can be zero at nondifferentiable functions; the note
  warns of this explicitly and restricts its mathematical claim accordingly.

## Generality, non-vacuity and failure-mode checks

The plan section 14 generalizations have the following direct justification.
For any carrier E and measure P, once f composed with X_t is integrable the
quotient is an ordinary real function of t. Its right limit uses only real
analysis; no geometry, diffusion structure or probability normalization is
needed to define its graph. Equal composites a.e. give equal integrals and
limits. Specializing to the probability law of a diffusion started at x gives
the printed definition exactly. The identified use is the shared generator
notation for the diffusion, Brownian and Brownian-graph statements. The
extension asserts no stochastic theorem for an arbitrary measure. The
19 December entry in `docs/SPEC_CHANGES.md:1486` documents this design but
expressly records no approval; this audit does not treat it as an approval.

On any probability space, constant f has generator value zero for every
process and every point. For deterministic X_t=x+t in one dimension, a
right-differentiable f gives its right derivative. For b=0 and sigma=0,
`diffusionOperator b σ f x=0`; with identity sigma and C^2 f it is half the
Laplacian. These supply concrete mathematical witnesses. The separately
stated Brownian theorem is further intended behaviour, not a proof of
non-vacuity already checked by this audit.

No Bochner integral fallback can create the generator value: integrability
holds eventually on the entire punctured neighbourhood. The value of the
quotient at zero cannot affect the limit. No inverse covariance, ellipticity,
or nonzero dimension is required. Empty coordinate sums in dimension zero
have their consistent deterministic interpretation. Readability is good: the
fields mean existence of expectations and convergence of one real quotient.
None of the compact-support-on-restricted-measure, L-infinity duality,
vector-valued target-space, or weak L1 compactness traps is used; derivatives
are real-valued on finite-dimensional Euclidean space.

`mfg.py coherence` reported `coherence: 1839 notes, 0 problems`, with only the
global notice that 441 upstream declarations lack notes. No warning about a
zero-argument Prop in these statements' closure was printed. Inspection of
the definitions confirms that no fixed theorem is hidden in a parameterless
Prop. There is no weakened theorem target in this definition note.

Validation: `mfg.py audit-form` was run on this comparison and accepted it.
