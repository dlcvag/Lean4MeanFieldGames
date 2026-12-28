# Report: `NEMYTSKII-MIXED`

## 1. What was stated and proved

All five items in `delegated/NEMYTSKII-MIXED/TASK.md` were stated and proved without `sorry` or
non-standard axioms across 14 public theorems (with matching proposed notes, readable statements,
and exact Lean signatures in `docs/proposals/NEMYTSKII-MIXED.md`):

### `lean/AnalysisBase/Lp/NemytskiiMixed.lean` (`namespace AnalysisBase.Lp`)

1. **Scalar two-exponent boundedness (`memLp_nemytskii_mixed`):** for `F : Ω → E → ℝ → ℝ`,
   `0 < a`, `0 < b`, `1 ≤ s`, `g ∈ L^s(μ)`, and
   `|F x p m| ≤ C * (‖p‖ ^ a + |m| ^ b + g x)` a.e., `P ∈ L^{a s}(μ; E)` and `M ∈ L^{b s}(μ)` imply
   `x ↦ F x (P x) (M x)` belongs to `L^s(μ)`.
2. **Scalar two-exponent strong continuity (`tendsto_nemytskii_mixed`):** under the same hypotheses
   together with `1 ≤ a * s` and `1 ≤ b * s`, convergence `P n → P₀` in `L^{a s}(μ; E)` and
   `M n → M₀` in `L^{b s}(μ)` implies `F(·, P n, M n) → F(·, P₀, M₀)` in `L^s(μ)`.
3. **Scalar nonnegative-density boundedness and continuity (`memLp_nemytskii_mixed_nonneg`,
   `tendsto_nemytskii_mixed_nonneg`):** same conclusions when section measurability
   (`∀ p m, 0 ≤ m → AEStronglyMeasurable (fun x => F x p m) μ`), continuity
   (`ContinuousOn ... {pm | 0 ≤ pm.2}`), and growth (`0 ≤ m → |F x p m| ≤ C * (‖p‖ ^ a + m ^ b + g x)`)
   hold only for `0 ≤ m` and `M`, `M n`, `M₀` are nonnegative `μ`-a.e., proved by extending `F` via
   `F_ext x p m := F x p (max m 0)`.
4. **Vector-valued versions (`memLp_nemytskii_mixed_vec`, `tendsto_nemytskii_mixed_vec`,
   `memLp_nemytskii_mixed_nonneg_vec`, `tendsto_nemytskii_mixed_nonneg_vec`):** the general normed
   codomain `F : Ω → E → ℝ → V` (`[NormedAddCommGroup V]`) versions, proved first as the core
   theorems so the scalar `ℝ` theorems follow as one-line corollaries via `Real.norm_eq_abs`.

Because `StronglyMeasurable.approx`, `MemLp.norm_rpow_div`, `exists_subseq_ae_tendsto_dominated`,
and `tendsto_lintegral_of_dominated_convergence'` do not require finite measure or finite
dimensionality when `g ∈ L^s(μ)` is given, all eight theorems are stated on arbitrary measure spaces
`(Ω, μ)` and normed groups `E`, `V`.

### `lean/AnalysisBase/Convex/StrictMonotoneGradient.lean` (`namespace AnalysisBase.Convex`)

5. **Strict convexity and strictly monotone gradients (both directions):**
   - General normed spaces (`E →L[ℝ] ℝ`): `fderiv_strictMono_of_strictConvexOn` and
     `strictConvexOn_of_fderiv_strictMono`.
   - Real inner product spaces (`innerSL ℝ` / `inner ℝ`):
     `gradient_strictMono_inner_of_strictConvexOn` and `strictConvexOn_of_gradient_strictMono_inner`.
   - Coordinate space `Fin d → ℝ` (`dotProduct` with the challenge gradient functional
     `(∑ i : Fin d, g i • ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)`):
     `gradient_strictMono_dotProduct_of_strictConvexOn` and
     `strictConvexOn_of_gradient_strictMono_dotProduct`.
   All six theorems take explicit `HasFDerivAt` derivative/gradient witnesses and never use bare
   `fderiv`.

## 2. What Mathlib and the library already had

- **Mathlib (`Mathlib.Analysis.Convex.Deriv`):** 1D `StrictConvexOn.lt_slope_of_hasDerivAt`,
  `StrictConvexOn.slope_lt_of_hasDerivAt`, and `StrictMonoOn.strictConvexOn_of_deriv` on `ℝ`, which
  were used along line segments `t ↦ q + t • (p - q)` to prove both directions of item 5.
- **Library (`AnalysisBase.Lp.Nemytskii`):** single-argument, single-exponent Carathéodory
  measurability (`aestronglyMeasurable_nemytskii` for `H : α → E → ℝ`), boundedness
  (`memLp_nemytskii`), and continuity (`tendsto_nemytskii`). Its simple-function approximation and
  `eLpNorm` dominated-convergence patterns were adapted to arbitrary `[NormedAddCommGroup V]`
  codomains as private helpers in `NemytskiiMixed.lean`.
- **Library (`AnalysisBase.Lp.GrowthExponents`):** fixed-exponent MFG majorant lemmas using
  `MemLp.norm_rpow_div`, whose real-power division pattern (`memLp_norm_rpow_of_mul`) was reused for
  general `a, b > 0`.
- **Library (`AnalysisBase.Lp.DominatedSubsequence`):** `exists_subseq_ae_tendsto_dominated`,
  imported and applied twice along any subsequence (first to `x ↦ ‖P (ns k) x - P₀ x‖` in
  `L^{a s}`, then to `x ↦ M (ns (φ₁ k)) x` in `L^{b s}`) to obtain a common subsequence with a.e.
  convergence and an `L^s` envelope.
- **Library (`AnalysisBase.Convex.Conjugate`):** non-strict `subdifferential_monotone`, but no
  strict monotonicity characterization for `StrictConvexOn`.

## 3. What is left out

Nothing from `TASK.md` was left out.

## 4. Uncertainties and design notes

- **Section measurability for `0 ≤ m`:** in items 3 and 4 (`*_nonneg*`), section measurability is
  required only on `{m ≥ 0}` (`∀ p m, 0 ≤ m → AEStronglyMeasurable (fun x => F x p m) μ`), matching
  `AnalysisBase.Lp.aestronglyMeasurable_sections_nonnegative_density` in
  `CaratheodoryComposition.lean`.
- **Unused-hypothesis hygiene in `memLp_*`:** `1 ≤ a * s` and `1 ≤ b * s` are needed for subsequence
  extraction in `tendsto_*` (`exists_subseq_ae_tendsto_dominated` requires `1 ≤ p`), whereas
  `memLp_*` holds for all `0 < a`, `0 < b`, `1 ≤ s`; omitting `has` and `hbs` from `memLp_*` avoids
  unused-variable warnings and makes the boundedness lemmas more general.
