# Report: `WAVE-1D-COMPLEMENTS`

## Summary of What Was Stated and Proved

All target results from L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), were stated
in `docs/proposals/WAVE-1D-COMPLEMENTS.md` and proved in full without `sorry` or extra axioms,
following the conventions of `lean/PDEBase/Hyperbolic/DAlembert.lean`:

1. **Half-line reflection method (`lean/PDEBase/Hyperbolic/WaveHalfLine.lean`, namespace `PDEBase.Hyperbolic`):**
   - `waveHalfLine`: Evans §2.4.1, "A reflection method", formula (10) (printed p. 69), written with
     `if t ≤ x` so that it extends continuously across the characteristic `x = t` and up to
     `{x = 0}` and `{t = 0}` while evaluating `g` and `h` only on `[0, ∞)` whenever `x, t ≥ 0`.
   - `waveHalfLine_intervalIntegrable`: explicit `IntervalIntegrable` proof for `h` on `[x - t, x + t]`
     (`t ≤ x`) and `[t - x, x + t]` (`x < t`) whenever `ContinuousOn h (Ici 0)` and `x, t ≥ 0`,
     certifying that the integrals in `waveHalfLine` are never vacuous.
   - `waveHalfLine_contDiffOn`: under `ContDiffOn ℝ 2 g (Ici 0)`, `ContDiffOn ℝ 1 h (Ici 0)`, and
     the boundary compatibility conditions `g 0 = 0`, `h 0 = 0`, and
     `derivWithin (derivWithin g (Ici 0)) (Ici 0) 0 = 0`, the odd reflections of `g` and `h` belong
     to `C²(ℝ)` and `C¹(ℝ)`, `waveHalfLine g h` agrees on `[0, ∞) × [0, ∞)` with `dAlembert` applied
     to the odd reflections, and `waveHalfLine g h ∈ C²([0, ∞) × [0, ∞))`.
   - `waveHalfLine_wave`: solves `u_tt = u_xx` on the open quadrant `0 < x`, `0 < t` (expressed via
     iterated two-sided `deriv`, matching `dAlembert_wave`).
   - `waveHalfLine_boundary`: for every `0 ≤ t₀`, `waveHalfLine g h 0 t₀ = 0` and `u(x, t) → 0` as
     `(x, t) → (0, t₀)` within `(0, ∞) × (0, ∞)`.
   - `waveHalfLine_tendsto` and `waveHalfLine_tendsto_deriv`: for every `0 ≤ x₀`,
     `waveHalfLine g h x₀ 0 = g x₀`, `HasDerivWithinAt (fun r => waveHalfLine g h x₀ r) (h x₀) (Ici 0) 0`,
     and `u(x, t) → g(x₀)` and `u_t(x, t) → h(x₀)` as `(x, t) → (x₀, 0)` within `(0, ∞) × (0, ∞)`.

2. **One-dimensional Duhamel's formula (`lean/PDEBase/Hyperbolic/WaveDuhamel.lean`, namespace `PDEBase.Hyperbolic`):**
   - `waveDuhamel`: Evans §2.4.2, formula (41) specialized to `n = 1` as in Example (i) (printed
     p. 81):
     `u(x, t) = (∫ s in (0 : ℝ)..t, ∫ y in (x - (t - s))..(x + (t - s)), f y s) / 2`.
     All docstrings note explicitly that Evans states Theorem 4 in `n` space dimensions.
   - `waveDuhamel_intervalIntegrable`: explicit `IntervalIntegrable` proofs for both the inner
     spatial integral (for every `s ∈ Icc 0 t`) and the outer time integral on `0..t` whenever
     `ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0)` and `0 ≤ t`, certifying that neither
     `∫` is vacuous.
   - `waveDuhamel_contDiffOn`: under `ContDiffOn ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0)`
     (matching `⌊n/2⌋ + 1 = 1` for `n = 1`), `waveDuhamel f ∈ C²(ℝ × [0, ∞))`.
   - `waveDuhamel_wave`: solves `u_tt - u_xx = f` on `ℝ × (0, ∞)` (`x : ℝ`, `0 < t`).
   - `waveDuhamel_tendsto` and `waveDuhamel_tendsto_deriv`: for every `x₀ : ℝ`,
     `waveDuhamel f x₀ 0 = 0`, `HasDerivWithinAt (fun r => waveDuhamel f x₀ r) 0 (Ici 0) 0`, and
     `u(x, t) → 0` and `u_t(x, t) → 0` as `(x, t) → (x₀, 0)` within `{p | 0 < p.2}`.

## What Mathlib and the Library Already Had

- `lean/PDEBase/Hyperbolic/DAlembert.lean` already formalized whole-line d'Alembert's formula
  (`dAlembert`, `dAlembert_contDiff`, `hasDerivAt_dAlembert_x`, `hasDerivAt_dAlembert_t`,
  `dAlembert_wave`, `dAlembert_tendsto`, `dAlembert_tendsto_deriv`), which `WaveHalfLine.lean`
  reuses directly after establishing `C²(ℝ)` / `C¹(ℝ)` regularity of the odd reflections.
- `lean/AnalysisBase/Sobolev/BoxReflection.lean` has `C¹` reflection lemmas across faces of bounded
  boxes (`box_even_reflection`, `box_odd_reflection_c1`, `box_higher_order_reflection_c1`), but
  neither `lean/` nor Mathlib had `C²` odd reflection on `[0, ∞)`, the half-line wave formula, or
  Duhamel's wave formula.
- Mathlib's `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`,
  `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`, and `contDiffOn_succ_iff_fderivWithin` /
  `contDiffOn_succ_iff_derivWithin` were used to build the parametric integral and smoothness proofs.

## What Is Left Out

Nothing is left out: both modules and all proposed declarations are completely proved.

## New Public Definitions Needing Owner Approval

Both new public definitions live in `lean/PDEBase/Hyperbolic/` (none under `Spec/`):
1. `PDEBase.Hyperbolic.waveHalfLine` (`lean/PDEBase/Hyperbolic/WaveHalfLine.lean`)
2. `PDEBase.Hyperbolic.waveDuhamel` (`lean/PDEBase/Hyperbolic/WaveDuhamel.lean`)

All auxiliary definitions (`oddExtend`, `spatialPrim`, `duhamelUx`, `duhamelUt`) are `private`.

## Source Notes and Points to Check

- **Section label on p. 69:** `TASK.md` refers to the half-line reflection method as
  "Section 2.4.1(b) (p. 69)". In Evans (2nd ed.), printed p. 69 is the subheading *"A reflection
  method"* at the end of §2.4.1a, while §2.4.1b on p. 70 is *"Spherical means"*. Docstrings and
  `docs/proposals/WAVE-1D-COMPLEMENTS.md` cite `§2.4.1, "A reflection method", formulas (9)–(10), p. 69`.
- **Dimension in Theorem 4 (p. 81):** Evans writes `n ≥ 2` in the header of §2.4.2 Theorem 4 because
  Step 1 of its proof cites Theorem 2 (odd `n ≥ 3`) and Theorem 3 (even `n ≥ 2`), and then
  immediately derives the `n = 1` formula from Theorem 1 (d'Alembert) in Example (i) on p. 81. For
  `n = 1`, `⌊n/2⌋ + 1 = 1` (`f ∈ C¹(ℝ × [0, ∞))`), which suffices for all three conclusions (i)–(iii)
  because differentiating the characteristic integrals `∫₀ᵗ f(x ± (t - s), s) ds` requires only `f`
  and `f_x`.
- **Pre-existing inventory note (untouched):** In `paper_registry/inventory/Evans2010-classified.csv`,
  the §2.4 wave equation entries are currently labeled under chapter `Parabolic`; our proposal
  places them under `PDEBase/Hyperbolic`, matching `DAlembert.lean` and `book/structure.toml`.
