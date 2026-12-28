# FP-ENTROPY Report

## Summary

Completed `FP-ENTROPY`, formalizing and proving Proposition 4.4 (general entropy dissipation
identities), Proposition 4.5 (inverse, logarithmic, and Shannon entropy dissipation inequalities),
and Corollary 4.6 (integrated `L²` bound on `D log m`) from Gomes, Pimentel, and Voskanyan,
*Regularity Theory for Mean-Field Game Systems* (Springer, 2016, `GPV`, Chapter 4, §4.2, printed
pp. 36–37), on the library's hybrid torus model (`AnalysisBase.Domains`):

- **`lean/PDEBase/FokkerPlanck/EntropyDissipation.lean`** (namespace `PDEBase.FokkerPlanck`):
  - `fokker_planck_entropy_dissipation`: proves `ContDiffOn ℝ 1` on `[0, T]` of
    `t ↦ ∫_{euclideanCell d} φ(m(x, t)) dx` together with both entropy dissipation identities
    (4.5) and (4.6) at every `t ∈ [0, T]` for `φ ∈ C²((0, ∞))` and positive `C^{2,1}` spatially
    periodic solutions `m > 0` of `m_t + div_x (b m) = Δ_x m`.
  - `fokker_planck_log_entropy_dissipation`: proves universal existence of constants `C > 0` and
    `c > 0` (witnessed by `C = 1`, `c = 1 / 2`) together with `ContDiffOn ℝ 1` regularity and all
    three differential inequalities (4.7) (`φ(z) = 1 / z`), (4.8) (`φ(z) = log z`), and (4.9)
    (`φ(z) = z log z`).
  - `fokker_planck_grad_log_l2_bound`: proves that for every `γ > 0` there exist `C > 0` and
    `Cγ > 0` (depending only on `γ`) such that any positive `C^{2,1}` spatially periodic solution
    with unit-mass initial datum `m₀ > γ` satisfies inequality (4.10).
- **`docs/proposals/FP-ENTROPY.md`**: proposed vault note names
  (`Fokker-Planck-Entropy-Dissipation`, `Fokker-Planck-Log-Entropy-Dissipation`,
  `Fokker-Planck-Grad-Log-L2-Bound`), readable statements, exact Lean signatures matching
  `EntropyDissipation.lean` character for character, and fidelity notes.

## Mathematical & Design Notes

- Following `TASK.md`, no `structure` for classical solutions and no new public definitions were
  introduced; every PDE and regularity hypothesis is stated explicitly using Mathlib and
  `AnalysisBase.Domains`.
- Proposition 4.4 weakens `GPV`'s `φ ∈ C²(ℝ)` to `ContDiffOn ℝ 2 φ (Set.Ioi 0)` along `m > 0`.
  This subsumes `ContDiff ℝ 2 φ` while allowing Proposition 4.5 to instantiate Proposition 4.4
  directly with `1 / z`, `log z`, and `z log z` (none of which is `C²` at `0`).
- Differentiation under the spatial cell integral is proved cleanly via 1D FTC, Fubini on
  `euclideanCell d ×ˢ Ioc 0 t`, and clamping to `[0, T]` (`contDiffOn_and_hasDerivWithinAt_cell_integral`),
  delivering both `ContDiffOn ℝ 1` on `[0, T]` and `HasDerivWithinAt` at every `t ∈ [0, T]`
  (including the endpoints `0` and `T`).
- Corollary 4.6 deduces `∫_{euclideanCell d} m(x, T) dx = 1` by specializing Proposition 4.4 to
  `φ(z) = z` (`φ'' = 0`), bounds `∫ log m(x, T) dx ≤ 0` via the elementary concavity bound
  `Real.log_le_sub_one_of_pos`, and bounds `∫ log m(x, 0) dx ≥ log γ` from `m₀ > γ > 0`.

## Verification

- `lake build PDEBase.FokkerPlanck.EntropyDissipation check_axioms`
- `lake exe check_axioms PDEBase.FokkerPlanck.EntropyDissipation` (only `propext`, `Classical.choice`,
  `Quot.sound`; kernel replay passed)
- `python3 tools/mfg.py check`
