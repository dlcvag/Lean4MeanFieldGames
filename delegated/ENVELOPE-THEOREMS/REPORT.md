# ENVELOPE-THEOREMS: report

File: `lean/AnalysisBase/Convex/EnvelopeTheorems.lean` (about 600 lines), parts A, B (unique
maximizer and differentiable maximizer), C and D proved; no `sorry`, axioms only
`propext`, `Classical.choice`, `Quot.sound`. Proofs of C and D adapted from existing
one-dimensional proofs; B is a new argument.

## Statements and changes from TASK.md

* **A** `hasFDerivAt_eq_of_le_of_eq`: as proposed.
* **B** `danskin_hasDerivAt`: as proposed except that `I` need only be open (not an interval).
  Proof: lower bound from the maximizer `k₀`; upper bound from maximizers `k_h` at `r₀ + h`
  (compactness), `k_h -> k₀` by `tendsto_nhds_of_unique_mapClusterPt`, mean value theorem and
  joint continuity of `∂ᵣf`. Also `hasDerivAt_iSup_of_maximizer`: differentiable-maximizer
  version, for `F` a normed space, `(z, r) ↦ f z r` Fréchet differentiable at `(k r₀, r₀)` with
  derivative `D`, conclusion derivative `D (0, 1)`.
  NOT done: the one-sided derivatives with a set-valued argmax (the optional part).
* **C** stated for a real inner product space `E` that is complete and (not used by the proofs)
  can be finite dimensional; no finite dimension needed since attainment is not asserted
  (only the supremum is finite, from the lower growth). The upper growth bound
  `H ≤ C (1 + ‖p‖^q)` of TASK.md is not needed and is not assumed (so the theorem is stronger).
  Names: `legendre` (new definition), `legendre_feedback` (duality part 1),
  `gradient_legendre_of_feedback` (converse), `gradient_legendre_position` (envelope identity),
  `tangent_inequality` (part 3, for any convex function differentiable at a point),
  `convexOn_legendre`, `fenchel_young_legendre`, `legendre_neg_gradient`.
  Differentiability of `L x` at `v` (with `HasGradientAt ... (-p)`) and of `y ↦ L y v`, `y ↦ H y p`
  at `x` are hypotheses, not derived (gradient is `0` where not differentiable).
  The statement 1 "attainment of the supremum" is in the form `H x p = -⟪p,v⟫ - L x v`.
* **D** as proposed, for `x ≥ 0`; plus `strictAntiOn_powerMinusLinear_argmax`.

## Already available

Mathlib: `IsLocalMin.hasFDerivAt_eq_zero`, Bernoulli for real powers, `exists_hasDerivAt_eq_slope`.
Library `conjugate`/`ConjugateOptimizer` use `EReal`; the real-valued transform was proved
directly (short).

## New definitions (owner approval needed)

`AnalysisBase.Convex.legendre`.

## Doubts

None known.
