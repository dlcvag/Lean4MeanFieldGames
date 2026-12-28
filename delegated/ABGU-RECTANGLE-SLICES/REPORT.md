# ABGU-RECTANGLE-SLICES Report

Date: 19 November 2026. Branch: `work/ABGU-RECTANGLE-SLICES`.

## 1. What Was Stated and Proved

All six requested calculus items on a non-degenerate closed rectangle
`Icc a b ×ˢ Icc c d` in `ℝ × ℝ` (`hab : a < b`, `hcd : c < d`) were formulated in
`docs/proposals/ABGU-RECTANGLE-SLICES.md` and proved in full without `sorry` in
`lean/AnalysisBase/Domains/RectangleCalculus.lean` (`namespace AnalysisBase.Domains`):

1. **Unique differentiability, partial continuity, slice derivatives, and interior derivatives:**
   - `rect_uniqueDiffOn` (`Rectangle-Unique-Diff`): `UniqueDiffOn ℝ (Icc a b ×ˢ Icc c d)`.
   - `rect_continuousOn_partials` (`Rectangle-C1-Partials-Continuous`): continuity on
     `Icc a b ×ˢ Icc c d` of both within-rectangle partial derivatives
     `z ↦ fderivWithin ℝ f (Icc a b ×ˢ Icc c d) z (1, 0)` and `… (0, 1)` for `ContDiffOn ℝ 1 f R`.
   - `rect_hasDerivWithinAt_slices` (`Rectangle-C1-Slice-Derivatives`): `HasDerivWithinAt` and
     `derivWithin` equalities along `[a, b]` and `[c, d]` at every `(t, x) ∈ Icc a b ×ˢ Icc c d`
     (including edges and corners).
   - `rect_hasDerivAt_interior` (`Rectangle-C1-Interior-Partials`): two-sided `HasDerivAt` and
     identifications with `fderiv ℝ f (t, x) (1, 0)`, `fderiv ℝ f (t, x) (0, 1)`,
     `deriv (fun s => f (s, x)) t`, and `deriv (fun y => f (t, y)) x` on `Ioo a b ×ˢ Ioo c d`.
2. **`C²` partial regularity and symmetry of mixed partial derivatives up to the boundary:**
   - `rect_contDiffOn_partials` (`Rectangle-C2-Partials-Regularity`): `ContDiffOn ℝ 1` of both
     first partial derivatives on `R` for `ContDiffOn ℝ 2 f R`.
   - `rect_mixed_partials_symm` (`Rectangle-C2-Mixed-Partials`): `(f_t)_x z = (f_x)_t z` at all
     `z ∈ Icc a b ×ˢ Icc c d` (including edges and corners).
3. **Fundamental theorem of calculus along slices:**
   - `rect_ftc_slice_snd` (`Rectangle-Slice-FTC-Second`): `IntervalIntegrable` and
     `f (t, x₂) - f (t, x₁) = ∫ y in x₁..x₂, f_x (t, y)` for `t ∈ Icc a b` and
     `x₁, x₂ ∈ Icc c d` (giving `c..x` at `x₁ = c`, `x₂ = x` and `c..d` at `x₁ = c`, `x₂ = d`).
   - `rect_ftc_slice_fst` (`Rectangle-Slice-FTC-First`): `IntervalIntegrable` and
     `f (t₂, x) - f (t₁, x) = ∫ s in t₁..t₂, f_t (s, x)` for `t₁, t₂ ∈ Icc a b` and
     `x ∈ Icc c d` (giving `a..t` at `t₁ = a`, `t₂ = t`).
4. **Differentiation of parametric slice integrals up to the boundary (in both coordinates):**
   - `rect_c1_integral_snd` (`Rectangle-Parametric-Integral-Second-C1`): for `ContDiffOn ℝ 1 g R`,
     `Φ (t, x) = ∫ y in c..x, g (t, y)` is `ContDiffOn ℝ 1` on `R`, with explicit
     `IntervalIntegrable` witnesses on `c..x`, `Φ_x = g`, and
     `Φ_t (t, x) = ∫ y in c..x, g_t (t, y)` on all of `R`.
   - `rect_c2_integral_snd` (`Rectangle-Parametric-Integral-Second-C2`): `ContDiffOn ℝ 2 Φ R` when
     moreover `(t, x) ↦ ∫ y in c..x, g_t (t, y)` is `ContDiffOn ℝ 1` on `R`.
   - `rect_c1_integral_fst` (`Rectangle-Parametric-Integral-First-C1`) and `rect_c2_integral_fst`
     (`Rectangle-Parametric-Integral-First-C2`): symmetric results for
     `Ψ (t, x) = ∫ s in a..t, g (s, x)` derived via `ContinuousLinearEquiv.prodComm ℝ ℝ ℝ`.
5. **Constancy from vanishing interior partial derivatives:**
   - `rect_is_const_of_partials_eq_zero` (`Rectangle-Const-Of-Zero-Partials`): if
     `ContDiffOn ℝ 1 f R` and both partial derivatives vanish on `Ioo a b ×ˢ Ioo c d`, then
     `f z₁ = f z₂` for all `z₁, z₂ ∈ R`.
6. **Converse `C²` criterion:**
   - `rect_contDiffOn_two_of_partials` (`Rectangle-C2-Of-C1-Partials`): if `ContDiffOn ℝ 1 f R`
     and both `f_t` and `f_x` satisfy `ContDiffOn ℝ 1` on `R`, then `ContDiffOn ℝ 2 f R`.

## 2. What Mathlib, TauCeti, and the Library Already Had

- **Mathlib:**
  - `uniqueDiffOn_Icc` and `UniqueDiffOn.prod` (`rect_uniqueDiffOn` is a thin restatement of their
    combination on `Icc a b ×ˢ Icc c d`).
  - `ContDiffWithinAt.isSymmSndFDerivWithinAt` (`Mathlib/Analysis/Calculus/FDeriv/Symmetric.lean`),
    which proves second-derivative symmetry at any point of `s` accumulated by `interior s` via
    interior symmetry (`ContDiffAt.isSymmSndFDerivAt`) and continuity of `fderivWithin` of
    `fderivWithin`; combined with `fderivWithin_clm_apply` and
    `closure (interior (Icc a b ×ˢ Icc c d)) = Icc a b ×ˢ Icc c d`, this yields
    `rect_mixed_partials_symm`.
  - `intervalIntegral.integral_eq_sub_of_hasDeriv_right` and
    `intervalIntegral.integral_derivWithin_uIcc_of_contDiffOn_uIcc` for 1D FTC; neither unpacks
    `fderivWithin` of a 2D function along slices of a closed rectangle.
  - `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le` and
    `intervalIntegral.integral_hasDerivWithinAt_right` give 1D derivatives in `t` on open
    neighbourhoods and 1D derivatives in `x`, respectively, but do not directly give joint
    `HasFDerivWithinAt` or `ContDiffOn ℝ 1` on a closed rectangle `[a, b] × [c, d]` up to corners
    and edges without extending `g` outside `R`. Using uniform continuity on the compact rectangle
    `R` (`IsCompact.uniformContinuousOn_of_continuous`) together with the 1D mean value theorem
    (`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`) proves joint `HasFDerivWithinAt` on `R`
    uniformly at all interior, edge, and corner points.
  - `Convex.is_const_of_fderivWithin_eq_zero` gives constancy once vanishing of the partial
    derivatives is extended from `Ioo a b ×ˢ Ioo c d` to `Icc a b ×ˢ Icc c d` by continuity.
  - `contDiffOn_succ_iff_fderivWithin` gives the inductive characterization of `ContDiffOn ℝ 1`
    and `ContDiffOn ℝ 2` on `UniqueDiffOn` sets.
- **TauCeti (not imported, per layering rules):**
  - `TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn` requires an open set `U` containing the
    integration segment `{x₀} ×ˢ uIcc a b`, so it does not apply to `ContDiffOn` on a closed
    rectangle at boundary points without constructing a `C¹` extension first.
- **Library (`lean/`):**
  - `lean/AnalysisBase/Sobolev/BoxTrace.lean`, `BoxPoincare.lean`, and
    `lean/AnalysisBase/Domains/BoxIntegrationByParts.lean`, `BoxGreen.lean` work with functions on
    `Fin (n + 1) → ℝ` satisfying `∀ x ∈ Icc a b, ContDiffAt ℝ k u x` (i.e. `C^k` on an open
    neighbourhood of the closed box, with ambient `fderiv`), rather than `ContDiffOn` and
    `fderivWithin` on the closed rectangle.
  - `lean/PDEBase/Hyperbolic/WaveEnergy.lean` and `WaveDuhamel.lean` contain `private` helpers for
    slice derivatives, mixed-partial symmetry on `Icc a b ×ˢ Icc 0 T`, and joint differentiability
    on `univ ×ˢ Ici 0`, which are in `PDEBase` (inaccessible from `AnalysisBase` by layering) and
    module-private.

## 3. What Is Left Out

Nothing from `TASK.md` was left out; all six items (including both coordinate directions for slice
FTC and parametric slice integrals) are proved in full.

## 4. New Public Definitions

None. Every signature in `lean/AnalysisBase/Domains/RectangleCalculus.lean` uses standard Mathlib
types and operations (`Set.Icc`, `Set.Ioo`, `ContDiffOn`, `ContinuousOn`, `UniqueDiffOn`,
`fderivWithin`, `fderiv`, `HasDerivWithinAt`, `HasDerivAt`, `derivWithin`, `deriv`,
`IntervalIntegrable`, and `intervalIntegral`), matching the paper's `partialT` and `partialX`
directly upon unfolding.

## 5. Places Where the Paper's Argument Needed More Than It Says

1. **`C²(Ω̄)` regularity of the reconstructed value function `u` without `C²` integrands (Lemma 2.4,
   lines 502–506 and 535–551):** Because `φ ∈ C²(Ω̄)`, the integrand
   `g(t, y) = F_j(y, -φ_t(t, y), φ_x(t, y))` in `u(t, x) = -∫_0^x g(t, y) dy - ∫_0^t … ds` is
   only `C¹(Ω̄)`, not `C²(Ω̄)`, so differentiating twice under the integral sign directly is not
   available. Instead, `Φ(t, x) = ∫_0^x g(t, y) dy` is first shown to be `C¹(Ω̄)` with `Φ_x = g`
   and `Φ_t(t, x) = ∫_0^x g_t(t, y) dy` (`rect_c1_integral_snd`), then the associated PDE rewrites
   `∫_0^x g_t(t, y) dy` as a `C¹(Ω̄)` function, and finally `rect_c2_integral_snd` (via the converse
   `C²` criterion `rect_contDiffOn_two_of_partials`) upgrades `Φ` to `C²(Ω̄)`.
2. **Mixed-partial symmetry and gradient vanishing up to `∂Ω` (Lemma 2.4, line 530; Theorem 1.2,
   lines 650–659):** Interior symmetry `(φ_x)_t = (φ_t)_x` and interior gradient vanishing
   `∇(φ¹ - φ²) = 0` on `Ω = (0, T) × (0, 1)` require density of `(a, b) × (c, d)` in
   `[a, b] × [c, d]` (which uses `a < b` and `c < d`) together with continuity of the
   within-rectangle partial derivatives up to the boundary so that boundary values on `∂Ω` control
   values on `Ω̄`.
3. **Differentiating and integrating along boundary edges (Lemma 2.4, lines 555–572 and 598–625):**
   Deducing `φ_x(0, x) = m_0(x)` from `φ(0, x) = ∫_0^x m_0(y) dy`, `φ_t(t, 0) = φ_t(t, 1) = 0` from
   constant lateral traces, and `u(t, 0) = -∫_0^t F_m(0, -φ_t(s, 0), φ_x(s, 0)) ds` uses one-sided /
   within-rectangle slice differentiation (`rect_hasDerivWithinAt_slices`) and slice FTC
   (`rect_ftc_slice_fst`, `rect_ftc_slice_snd`) along the boundary segments `t ∈ {0, T}` and
   `x ∈ {0, 1}`, not merely in the open rectangle `Ω`.

## 6. Uncertainties

- **Granularity of proposed vault notes:** The six items in `TASK.md` are split into 14 atomic
  theorems in `docs/proposals/ABGU-RECTANGLE-SLICES.md` (separating horizontal and vertical slice
  FTC and horizontal and vertical `C¹`/`C²` parametric integrals so each signature is directly
  applicable without coordinate-swapping boilerplate). When promoted to vault notes, symmetric
  pairs could alternatively be grouped if fewer notes are preferred.

## 7. Verification

- `lake build AnalysisBase.Domains.RectangleCalculus check_axioms`: passed with zero warnings on
  `RectangleCalculus.lean`.
- `lake exe check_axioms AnalysisBase.Domains.RectangleCalculus`: `check_axioms: OK (30 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK`, `check_axioms: OK`, `coherence: 453 notes, 0 problems`).
