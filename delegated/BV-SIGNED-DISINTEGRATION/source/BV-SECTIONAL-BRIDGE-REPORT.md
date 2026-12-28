# BV-SECTIONAL-BRIDGE report

Date: 11 November 2026. Agent: Codex. Branch: `work/BV-SECTIONAL-BRIDGE`.

## Outcome

**Partial delivery. The full temporal reconstruction target remains open.**

The second attempt proves the specific missing marginal absolute-continuity step identified
in the task. It preserves every theorem from the first attempt, with all 17 original theorem
signatures unchanged. Production contains no proof placeholders.

| Fixed challenge target | Result |
| --- | --- |
| `interval_derivative_iff_normalized` | Proved; exact challenge signature preserved. |
| `temporal_sectional_reconstruction` | Unproved; not declared in production. |
| `sectional_variation_eq` | Proved; exact challenge signature preserved. |

The new theorem `temporal_variation_marginal_absolutelyContinuous` proves

```lean
μ.variation.map Prod.snd ≪ torusMeasure d
```

from exactly the temporal target's `hT`, `hu`, `hμ`, and `htime`. It assumes neither a density
for the derivative nor a pre-existing family of sections. The whole challenge still cannot
land until `temporal_sectional_reconstruction` is proved.

## New marginal proof

The argument does not apply the existing Haar-density fundamental lemma to an unknown
singular measure.

1. Smooth periodic functions separate points of the torus. Translates of an exponential of
   a sum of cosines give explicit separating functions. The smooth descents form a
   `StarSubalgebra` of bounded continuous functions. Mathlib's finite-measure separation
   theorem identifies arbitrary finite Borel measures from these tests. Applying it to the
   two Jordan parts gives the corresponding signed-measure result.
2. A private integration adapter proves the bounded-test formula for a signed measure
   specified by its set integrals. The proof starts with simple functions and passes to
   bounded measurable functions by dominated convergence. All integrability and domination
   hypotheses are supplied explicitly. This covers signed weighting and the ordinary
   measure's signed-density construction without assuming a density for `μ`.
3. Fix an interior time test `ψ`. Weight `μ` by `ψ(t)` and push it to the torus. Add the
   spatial projection of the signed measure with cylinder density `u(t,x) * ψ'(t)`.
   The weak time identity annihilates every smooth periodic spatial test, so the sum of
   the spatial signed measures is zero. On a Haar-null spatial set, the density term is
   zero by the product-measure formula. Hence the restricted signed integral of `ψ(t)`
   against `μ` vanishes there.
4. For such a null set `B`, restrict `μ` to `Prod.snd ⁻¹' B` and project to time. The projected
   measure is supported in `(0,T)`; this uses the variation inequality for a measurable
   map, not an incorrect equality for a noninjective map. It annihilates all interior time
   tests. The completed interval theorem, applied to the zero function and its zero
   competitor, forces the projected measure to be zero.
5. Thus `μ(A × B) = 0` for every measurable `A` and every measurable Haar-null `B`.
   Rectangle uniqueness, also applied with spatial sets `C ∩ B`, makes the entire signed
   restriction to `Prod.snd ⁻¹' B` zero. Its variation is therefore zero, proving the
   desired marginal absolute continuity. Merely proving cancellation of the signed
   marginal would not have sufficed.

The new public supporting lemmas are:

- `interval_signedMeasure_eq_zero`;
- `variation_snd_absolutelyContinuous_of_null_rectangles`;
- `measure_eq_of_smoothPeriodic`;
- `signedMeasure_eq_zero_of_smoothPeriodic`.

## Preserved interval and variation proofs

The interval proof constructs the cumulative primitive `t ↦ ν (Iic t)` from the finite
Jordan parts. Support gives constant exterior extensions and continuity at `T`.
Stieltjes interval formulas identify its vector measure. Fubini on the triangular set
proves integration by parts with explicit integrability. A support-preserving primitive
and an interior normalized bump show that a zero weak derivative is a.e. constant.
Right-limit comparisons with every a.e.-equal competitor prove minimal variation; endpoint
normalization removes exterior mass.

The sectional variation proof derives measurable Jordan evaluations, normalizes the two
kernels by `1 + |ν_x|(univ)`, and weights the base measure by the same factor. Their
composition products are mutually singular. Rectangle uniqueness identifies their signed
difference with the coordinate swap of `μ`; their sum is its variation. Cancelling the
normalizing factor proves the exact rectangle identity, including singular time measures.

Also preserved are `normalized_vectorMeasure_supported`,
`normalized_vectorMeasure_variation`, `rightContinuous_variation_eq_iInf`,
`signed_cumulative_regular`, `supported_signed_cumulative`, `signed_cumulative_ibp`, and
`sectional_cdf_measurable`.

## Reuse and private copies

No complete lemma from the supplied BV-B2 `Sectional.lean` was copied in either attempt.
The first attempt adapted its private dense one-sided-limit argument inside
`variation_le_of_ae_eq_rightContinuous`, allowing restricted a.e. equality and competitors
with variation only on the open set. Its interval zero-derivative proof adapts the strategy
of the existing private global lemma in `SobolevLines.lean`.

The second attempt adds private adapters for smooth periodic point separation, bounded
signed-density integration, supported time projections, bounded signed integrability,
and localized weak tests. It imports the existing `TorusDensity` and `Cylinder` modules
to reuse continuity of descended smooth tests and the separated-cylinder-test formulas.
Mathlib provides the measure separation, simple-function approximation, dominated
convergence, Jordan decomposition, and restriction/map/variation APIs. No unavailable
BV-B2 module is imported, and no third-party source was ported.

## Remaining temporal reconstruction gap

The previous principal gap, marginal absolute continuity, is now closed. The following
construction is still unproved in this packet:

1. Construct a Haar-based measurable family of finite signed time measures, with measurable
   signed and variation evaluations, integrable total variation, and the rectangle identity.
   Mathlib supplies positive conditional kernels, but the signed construction is not already
   available as a theorem. A candidate route disintegrates the coordinate swap of
   `μ.variation`, restricts its fibers to a global Hahn decomposition and its complement,
   and weights by the Radon–Nikodym derivative of its spatial marginal with respect to Haar
   measure. That route was investigated; it is not a checked result in the delivered module.
2. Derive the interval weak identity on one common full-measure set for every admissible
   time test, together with support and integrability. An uncountable intersection of
   fixed-test full-measure sets is insufficient. A separable space of the test/derivative
   pairs is one possible route, but no such upgrade is claimed here.
3. Assemble a jointly Borel normalized representative equal to `u` a.e. The existing
   `sectional_cdf_measurable` supplies the cumulative primitive once the sections exist.
   The additive constants can be defined using time averages of a Borel representative
   of `u` minus that primitive. Measurability, equality to `u`, and all the simultaneous
   section properties still require proofs.

No counterexample was found. These are remaining proof obligations, not additional
hypotheses or weakened replacements for the target. The module has 1,125 lines, slightly
above the task's approximate 1,000-line guideline. No additional source file was introduced
outside the authorized packet. No private BV-B2 proof was copied in this attempt.

## Validation and scope

- `lake build AnalysisBase.BoundedVariation.SectionalBridge`: passed after the marginal
  proof was assembled. Only the existing Mathlib module-system advisory remains.
- All 17 original theorem signatures match `HEAD`; both completed challenge signatures
  match the challenge text exactly. The missing temporal target is explicitly absent.
- Source inspection found no forbidden proof escapes or metaprogramming and no lines over
  100 columns. `git diff --check` passed.
- Collaborating agents reviewed the new measure-separation, integration, support, and
  marginal arguments read-only and found no mathematical or non-vacuity defect. These
  reviews are not recorded independent fidelity audits or landing gates.
- Only the permitted module build was run, sequentially. No full project check, approval,
  audit record, dependency update, landing, or push was run.
- The Evans–Gariepy PDF is absent from this clone, so no new book-page comparison was
  performed. The challenge and notes supplied the fixed contracts.
- Changes are confined to the two authorized files. No inspected source requested an
  unrelated action, and repository data was not used to expand the task.

Commit status: **uncommitted**. Staging exactly the two authorized files failed with exit 128:

```text
fatal: Unable to create '.../.git/index.lock': Operation not permitted
```

The sandbox blocks writes to `.git`. No escalation, commit, landing, or push followed this
refusal. Both files remain unstaged on `work/BV-SECTIONAL-BRIDGE`. Suggested commit message:

```text
feat(bv): prove absolute continuity of temporal variation marginal

Agent: codex
```
