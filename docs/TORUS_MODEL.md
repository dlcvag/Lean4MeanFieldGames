# Hybrid torus model: consumer test

Date: 2 November 2026. Agent: Codex. Branch: `work/TORUS-MODEL`.
Baseline: `41f4a643addd39aa0273eb3527a68fae59d6f144`.
Lean v4.35.0; Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

This is experimental evidence, not an approved public Sobolev specification.
The three modules use native `Lp` and `MemLp` on
`UnitAddTorus (Fin d)` with `torusMeasure d`, the product normalized Haar measure.
Calculus uses `EuclideanSpace ℝ (Fin d)` and the bridge cell is `(0,1]^d`.
No challenge or existing paper specification is changed.

## 1. Full-cell integration by parts

**Compiled:** `periodic_cell_integration_by_parts` proves, for arbitrary dimension
and globally smooth lattice-periodic real functions,

\[
\int_Q D_i f\,g=-\int_Q f\,D_i g.
\]

The proof transfers to coordinate space by a volume-preserving linear equivalence,
splits off coordinate `i` using `piFinSuccAbove`, applies coordinate Fubini and the
fundamental theorem of calculus, and cancels the endpoint values by periodicity.
The product rule then gives integration by parts. Continuity on the compact closed
cube proves every required integrability statement; `integral_add` receives actual
integrability proofs. The final hypothesis is C∞, meaning `ContDiff ℝ ∞`, not analytic.
There is no positive-dimension assumption: specifying `i : Fin d` supplies the needed
nonempty coordinate in the proof.

`torusQuotient_measurePreserving`, `integral_lift`, `quotient_eLpNorm` and
`lift_ae_eq_iff` give the measure, integral, norm and a.e. bridges.
`IsPeriodic.eq_of_quotient_eq`, `.periodize_restrict` and `.partialDeriv` justify
pointwise descent and periodicity of derivatives. The quotient preserves measure
from the restricted cell, not from global Euclidean volume.

**Judgment:** the hybrid carrier does not obstruct full-cell calculus. The Fubini
argument largely ports from the sibling; coordinate conversion occurs at its
boundary, not in every line of the calculation.

## 2. Representative-independent weak derivatives

**Compiled:** `SmoothPeriodic` bundles a globally C∞ Euclidean function and its
integer-periodicity. `HasWeakDeriv i f g` requires both torus representatives to be
integrable and tests their Euclidean lifts against every such function. Native
`HasWeakDerivLp` specializes the relation to `Lp ℝ 1 (torusMeasure d)`.

The test and differentiated-test products are integrable: the lifts preserve L1,
and the smooth functions and derivatives are bounded on the compact cell closure.
`hasWeakDeriv_congr` proves invariance under changes to either representative on a
Haar-null set. `HasWeakDeriv.unique` gives a.e. equality; `HasWeakDerivLp.unique`
gives equality of actual L1 classes. `hasWeakDeriv_zero` is a basic behavior example.
`SmoothPeriodic.hasWeakDeriv` proves classical-to-weak compatibility, and
`HasWeakDeriv.integral_eq` expresses the same equation using native Haar integrals.

Uniqueness is proved, not assumed through a separating-test hypothesis. A smooth
compactly supported function in the open cube has a positive margin from its
boundary. Its lattice periodization is locally one translate and is globally smooth.
These periodic tests recover all compactly supported interior tests. Mathlib's
`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` then gives vanishing on the
interior; the half-open cell differs from it by a null set. This avoids adding an
independent Fourier uniqueness theory.

**Judgment:** the candidate relation survives this test. Keeping both L1
requirements inside the relation removes the existing specification's documented
nonintegrable-right-hand-side ambiguity. Native classes make derivative uniqueness
an ordinary equality. Interior bump periodization is reusable proof infrastructure,
not a second Lp implementation.

## 3. Smoothing compatibility and approximation

**Compiled compatibility:** `cellKernel` periodizes a Euclidean kernel supported in
Q by evaluation at the measurable cell section. `cellKernel_convolution_lift`
proves, in every dimension,

\[
(K *_\mathbb T f)(q(x))=(\kappa *_{\mathbb R^d}(f\circ q))(x).
\]

This identity itself is valid for totalized integrals. The separate theorem
`cellKernel_smoothing` proves existence of both convolutions, and smoothness and
periodicity of their common lift, when κ is compactly supported and C∞ and f is
continuous on the torus. `exists_normalized_cellKernel` constructs a nonnegative
normalized smooth bump inside the cell, centered at `(1/2,…,1/2)` with outer radius
`1/4`; the hypotheses are therefore nonvacuous. `integral_cellKernel` preserves
normalization. This is a concrete periodized-kernel compatibility theorem, not just
a rewrite of convolution of two arbitrary group functions into a cell integral.

**Compiled approximation:** `torusAverage` is a Bochner integral of translated
native Lp classes. `integrable_torusAverage` proves existence for continuous kernels
and finite exponents. `torusAverage_tendsto` proves norm convergence to the original
class for `1 ≤ p < ∞`, with continuous nonnegative normalized kernels converging
uniformly to zero outside every neighborhood of the identity. It uses native strong
continuity of translations and Mathlib's peak-function integration theorem.
`torusDistanceKernel_properties` and `torusDistanceAverage_tendsto` also give a
concrete sequence: normalized powers of `exp(-dist(a,0))`, with positive normalization
integral, converge to every native finite-exponent Lp class. These distance kernels
are continuous; their smoothness is not claimed.

**Remaining distinctions:** the Lp-valued averages are not yet identified with the
a.e. class of the pointwise convolution for arbitrary Lp inputs. The smoothness
result currently uses continuous f. To obtain a single smooth-density theorem for
arbitrary Lp data, prove local Euclidean integrability of a Haar-Lp lift using
translated cell covers, and identify the Lp-valued Bochner integral with pointwise
convolution. General compact kernels crossing several cells additionally need a
locally finite lattice-sum periodization and an integral/sum interchange. The fixed
normalized bump above is not itself a shrinking approximate-identity family.
No convergence at `p = ∞`, Sobolev-density theorem, or derivative-commutation theorem
is claimed.

**Judgment:** the carrier supports real compatibility and native norm approximation,
but a complete smooth regularization theorem for arbitrary Lp remains an interface
obligation. This limits how strongly the model can yet be endorsed for Sobolev ports.

## 4. Stationary-paper definitions

The consumer definitions are compiled in `TorusWeakDerivative.lean` under
`AnalysisBase.Domains`; they do not import the higher `Papers` layer. The existing
`Papers/FerreiraGomesUcer2025/Spec` files remain untouched. These are candidate
restatements, not proved equivalences to those specifications and not restatements
or proofs of the three headline theorems.

| Source concept | Hybrid candidate | Consequence |
|---|---|---|
| Periodic real function | `IsPeriodic` on Euclidean space | Same integer-lattice meaning; pointwise descent and lift roundtrip are proved. |
| Smooth test | `SmoothPeriodic`, with `toTorus`, `derivToTorus`, `gradientToTorus` | The function and its regularity travel together; derivatives use Euclidean calculus. |
| Weak derivative | `HasWeakDeriv`, `HasWeakDerivLp` | Both inputs are L1; representative invariance and uniqueness are proved. |
| Strong HJB | `IsStationaryStrongHJB` | HJB is an a.e. group relation, using Euclidean momentum and an actual zero-mass extension. |
| Strong transport | `IsStationaryStrongTransport` | Haar integration and Euclidean inner product; product integrability follows from integrable flux. |
| Strong solution | `IsStationaryStrongSolution` | Conjunction of the two equations; positivity and Sobolev/exponent requirements stay separate. |
| Weak test pair | `IsStationaryWeakTestPair` | Native L∞ membership and native weak derivatives; the positive lower bound is a.e. |
| Weak solution | `IsStationaryWeakSolution` | An integrable variational inequality for every admissible pair. |

The density, value function and each weak gradient component are native L1 classes.
The paper's stronger exponent assumptions can be imposed by native `MemLp` on their
representatives. On this probability space, the paper's exponents greater than one
already imply L1. No `MemLpPer`, `eLpNormPer` or parallel norm implementation is added.
Coefficients take a torus point directly, so spatial periodicity does not need to be
restated for each coefficient. `torusMomentum` assembles gradient components into
`EuclideanSpace ℝ (Fin d)`; inner products use `inner ℝ`.

There are three deliberate semantic/API repairs beyond the carrier change:

1. The weak-derivative predicate requires f as well as g to be L1.
2. The weak test density has an essential positive lower bound. The old predicate
   asks for a bound at every point of a representative; that cannot express a
   property of a.e. classes. The candidate matches the paper's `ess inf μ > 0`.
3. The weak variational definition explicitly requires integrability. The old
   specification documents that a nonintegrable integrand otherwise gives a
   trivially true inequality. Deriving integrability from the three growth regimes
   has not been proved here. The strong transport integrability is proved here.

`StationaryHamiltonianExtension` also packages a genuine right limit at zero mass
and agreement with H at positive mass. This avoids making an unproved `limUnder`
value part of the candidate HJB semantics. It is an input carrying proofs; no
existence theorem for the extension has been proved. Behavior at negative mass is
irrelevant under the separately required nonnegativity of solutions.

**Euclidean growth:** `StationaryPowerGrowthBounds` compiles the numerical simple
power bounds with Euclidean norms on momentum and on DpH. It does not stand in for
the full Hamiltonian regularity hypothesis. `momentum_norm_bounds` proves

\[
\|p\|_\infty\leq\|p\|_2\leq\sqrt d\,\|p\|_\infty.
\]

Thus the power and congestion exponents are unchanged, but the exact constant C
from the sup-norm statement cannot in general be reused. For d ≥ 1, a sup-norm
coercivity bound with exponent r yields Euclidean coercivity with the safe
denominator constant `C d^(r/2)`; here r is α or `α(1+τ/β)`. This is a sufficient
choice from norm comparison, not a necessary minimum for each Hamiltonian.
An upper bound on DpH acquires a factor at most `sqrt d`, while replacing
`‖p‖∞` by `‖p‖₂` in positive powers only enlarges its right side. A single shared C
can be enlarged to dominate all these requirements. In the weak-growth version,
the continuous majorant is transported by the coordinate equivalence and multiplied
by `sqrt d`. These growth-transfer arguments are judgments based on the proved norm
comparison, not compiled equivalences of the full growth structures. In dimension
zero the momentum space is trivial; formulas dividing by `sqrt d` are inapplicable.

**Simpler:** a.e. conditions, class equality, essential bounds, normalized measure,
translation estimates, and coefficient periodicity. **More work:** the test-function
lift/descent interface, vector assembly from coordinate L1 classes, and proofs
connecting an Lp average to a smooth pointwise convolution. The definitions retain
the PDE's Euclidean momentum and inner product visibly.

No time-boundary traces were added. A cylinder would still use restricted time
Lebesgue measure times this Haar measure. An arbitrary space-time Lp class does not
have a fixed-time evaluation; continuity into an appropriate spatial space or a
trace theorem remains necessary. Nothing in these stationary definitions resolves
that earlier obstruction, nor does the class carrier create a new trace theorem.

## 5. Measured conversion cost

The selected sibling proof is `Periodic/Lp.lean`, `eLpNormPer_add_le` (lines 143–150
at inspection). It unfolds its local norm wrapper and applies Mathlib
`eLpNorm_add_le`.

| Version | Carrier/measure conversions in the consumer proof | Other work |
|---|---:|---|
| Sibling/cell-native extended-norm triangle inequality | 0 | One wrapper unfolding, then Mathlib. |
| `torus_eLpNorm_add_le` on Haar functions | 0 | Direct Mathlib application; no wrapper unfolding. |
| `lifted_eLpNorm_add_le`, displaying the same estimate on Euclidean lifts | 3 | One `quotient_eLpNorm` rewrite for each of the sum, f, and g, then the group theorem. |

These counts measure explicit norm-bridge applications, not individual coercions or
lines inside a shared foundational bridge. Both hybrid proofs compile. At the current Mathlib pin even the source
proof’s measurability hypotheses are unnecessary for this extended-norm inequality.
Starting instead from arbitrary cell representatives would require a chosen
periodization or Lp class transport to formulate a group-side assertion. This tiny norm estimate does not measure the cost of a Poincaré
or Sobolev-density port.

**Porting recommendation:** use Mathlib directly for measure-generic estimates;
retain and refactor the sibling's coordinate-Fubini and bump-periodization proofs
for calculus. Porting every `MemLpPer` wrapper would add work without adding meaning.

## Provenance and validation

The provided `delegated/TORUS-MODEL/source/TorusTrial.lean` supplies the starting
measure/coordinate/translation interfaces and Euclidean smoothing argument; retained
declarations have real names rather than `trial*` names. The read-only sibling is
`<sibling folders>/stationary MFG/StationaryMFG/Periodic`.
The coordinate-Fubini/product-rule proof is adapted from `WeakDerivative.lean`
349–543 and 935–1059. Interior-bump periodization and the uniqueness strategy come
from 584–890 and 1062–1180, refactored onto the current Mathlib and the Ioc cell.
The short estimate comes from `Lp.lean` 143–150. Attribution is retained in the
permitted Lean files. The project's normal central `NOTICE.md` update is outside
this task's five-file allowlist; it remains an integration follow-up.

Primary local Mathlib APIs used include `measurePreserving_pi`,
`PiLp.volume_preserving_toLp`, `volume_preserving_piFinSuccAbove`,
`UnitAddTorus.measurableEquivPiIoc`, `integral_prod_symm`,
`intervalIntegral.integral_eq_sub_of_hasDerivAt`,
`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `ContDiffBump.normed`,
`HasCompactSupport.contDiff_convolution_left`,
`Continuous.compMeasurePreservingLp`, and the integral peak-function convergence
lemmas. No new dependency was added.

All three module axiom checks, the full library and challenge builds, 224 tooling
tests, and the complete project gate passed. The latter checked 376 project
declarations and found no coherence problems among 46 notes. Detailed commands
and the Git-write blocker are recorded in `delegated/TORUS-MODEL/REPORT.md`.
The full `mfg.py check` was run in a disposable checkout because it regenerates
notes, the ledger and book files outside this task's allowlist. The task checkout's
source modifications remain limited to the five permitted paths. No person-only
review/approval command, public promotion, landing or push is part of this work.

## Recommendation and proposed public interface

**Keep the hybrid model provisionally.** Full-cell integration by parts,
representative-independent unique weak derivatives, and the stationary solution
consumer all survive. The extra conversion work is concentrated in reusable
measure/test bridges. This evidence does not justify replacing native torus classes
with a separate cell-native Lp implementation.

Before a large Sobolev port, finish one theorem identifying the native Lp averages
with pointwise convolution and proving smooth approximation of arbitrary finite-p
classes. The proved continuous-input compatibility and native norm approximation
should be joined, not treated as already interchangeable. Cylinder traces remain
a separate later test.

For a future reviewed public layer, propose only: the explicit normalized
`torusMeasure`; Euclidean `IsPeriodic` and bundled `SmoothPeriodic` tests; the
coordinate derivative and proved test descent; `HasWeakDeriv` with both L1
requirements and its native-class form; and the cell measure-preserving bridge.
Keep the bump-periodization construction internal. Keep the paper's solution and
Hamiltonian definitions in its own `Spec/` layer when approved, with Euclidean
momentum, essential lower bounds, and justified integrals. Do not promote the
experimental stationary consumer from `AnalysisBase` as its permanent location.
The exact reviewed zero-mass extension API and variational-integrability formulation
still need to be selected before replacing any existing public definition.
