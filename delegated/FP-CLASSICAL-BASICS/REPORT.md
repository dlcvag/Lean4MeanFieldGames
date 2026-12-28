# FP-CLASSICAL-BASICS Report

## Summary

Completed `FP-CLASSICAL-BASICS`, formalizing and proving Proposition 4.1 (conservation of mass) and
Proposition 4.3 (positivity/nonnegativity preservation) from Gomes, Pimentel, and Voskanyan,
*Regularity Theory for Mean-Field Game Systems* (Springer, 2016, `GPV`, Chapter 4, §4.1, printed
pp. 35–36), on the library's hybrid torus model (`AnalysisBase.Domains`):

- **`lean/PDEBase/FokkerPlanck/ClassicalBasics.lean`** (namespace `PDEBase.FokkerPlanck`):
  - `transport_mass_conservation`: conservation of mass over `euclideanCell d` for classical $C^1$
    spatially periodic solutions of $m_t + \operatorname{div}_x(b m) = 0$ on $\mathbb{R}^d \times [0, T]$
    ($0 < T$).
  - `fokker_planck_mass_conservation`: conservation of mass over `euclideanCell d` for classical
    $C^{2,1}$ spatially periodic solutions of $m_t + \operatorname{div}_x(b m) = \Delta_x m$ on
    $\mathbb{R}^d \times [0, T]$ ($0 < T$).
  - `transport_nonneg`: nonnegativity preservation ($m_0 \ge 0 \implies m \ge 0$) for classical
    $C^1$ spatially periodic solutions of $m_t + \operatorname{div}_x(b m) = 0$.
  - `fokker_planck_nonneg`: nonnegativity preservation ($m_0 \ge 0 \implies m \ge 0$) for classical
    $C^{2,1}$ spatially periodic solutions of $m_t + \operatorname{div}_x(b m) = \Delta_x m$.
- **`docs/proposals/FP-CLASSICAL-BASICS.md`**: proposed vault note names
  (`Transport-Mass-Conservation`, `Fokker-Planck-Mass-Conservation`,
  `Transport-Positivity-Preservation`, `Fokker-Planck-Positivity-Preservation`), readable statements,
  exact Lean signatures matching `ClassicalBasics.lean` character for character, and fidelity notes.

## Mathematical & Design Notes

- Following `TASK.md`, no `structure` for classical solutions and no new public definitions were
  introduced; every PDE and regularity hypothesis is stated explicitly using Mathlib and
  `AnalysisBase.Domains`.
- Mass conservation is proved via a private `C¹` periodic zero-integral lemma
  (`integral_partialDeriv_eq_zero_of_contDiff_one`, proved from `AnalysisBase.Domains.box_gauss_green`)
  combined with 1D FTC (`intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`) and Fubini
  (`integral_prod` / `integral_prod_symm`). It is stated without unit-mass normalization as
  `(∫ x in euclideanCell d, m (x, t)) = ∫ x in euclideanCell d, m₀ x`, which specializes immediately
  to `1` when `∫ x in euclideanCell d, m₀ x = 1`.
- Positivity preservation (`GPV` Proposition 4.3) is proved directly for both the first-order
  transport equation and the second-order Fokker–Planck equation by an elementary exponential-shift
  minimum principle on the compact period cell (`w(x, t) = exp(-λ t) m(x, t)` with
  `λ > sup |div_x b|`), avoiding any auxiliary PDE existence assumption for backward adjoint
  equations.

## Verification

- `lake build PDEBase.FokkerPlanck.ClassicalBasics check_axioms`
- `lake exe check_axioms PDEBase.FokkerPlanck.ClassicalBasics` (only `propext`, `Classical.choice`,
  `Quot.sound`; kernel replay passed)
- `python3 tools/mfg.py check`
