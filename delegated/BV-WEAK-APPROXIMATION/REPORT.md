# BV-WEAK-APPROXIMATION Report

- **Task ID**: `BV-WEAK-APPROXIMATION`
- **Branch**: `work/BV-WEAK-APPROXIMATION`
- **Clone**: `~/WorkLocal/lean4mfg/delegated/BV-WEAK-APPROXIMATION`
- **Agent**: `antigravity`

## Summary of Work

1. **Proved weak derivative convergence under strict BV convergence (`BV-Strict-Convergence-Weak-Derivatives`)**:
   - Implemented `strict_convergence_weak_derivatives` in
     `lean/AnalysisBase/BoundedVariation/WeakApproximation.lean`.
   - Adapted the proof of Theorem 5.4 in Evans and Gariepy, *Measure Theory and Fine Properties
     of Functions*, revised edition (`evansgariepy2015`, §5.2.2, printed pp. 202–203, PDF
     pp. 218–219) to arbitrary sequences $u_k \in BV(\Omega)$ with BV derivative vector measures
     $Du_k$ converging strictly to $v \in BV(\Omega)$ with BV derivative vector measure $Dv$
     ($u_k \to v$ in $L^1(\Omega)$ and $\mathrm{variation}\,\Omega\,(u_k) \to \mathrm{variation}\,\Omega\,v$).
   - Key steps proved in `WeakApproximation.lean`:
     - Self-contained private copy of the finite BV Riesz representation and uniqueness
       infrastructure (`gradient_mass_eq_variation`, `hasBVGradient_restrict_subset`,
       `gradient_variation_open_eq`) so the module builds directly on top of
       `AnalysisBase.Spec.BoundedVariation.Basic` while `BV-B0` is still unmerged on `main`.
     - `eventually_variation_sdiff_lt`: uses the lower-semicontinuity test-field supremum on open
       subsets $U \subseteq \Omega$ together with total-variation convergence on $\Omega$ and
       finite additivity of `variation` to bound the tail mass $((Du_k).\mathrm{variation}\,(\Omega \setminus U)).\mathrm{toReal}$
       eventually by $(Dv.\mathrm{variation}\,(\Omega \setminus U)).\mathrm{toReal} + \delta$.
     - `tendsto_weak_deriv_of_contDiff`: splits any $C^1_c(\mathbb{R}^d; \mathbb{R}^d)$ vector field
       $\psi$ via an interior smooth cutoff $\zeta \in C^1_c(\Omega)$ with $0 \le \zeta \le 1$ and
       $\zeta = 1$ on $U \subseteq \Omega$ chosen so that $Dv.\mathrm{variation}\,(\Omega \setminus U) \le \delta$,
       handles $\zeta \psi$ by integration by parts (`integral_field_pairing_of_contDiff`) and
       $L^1(\Omega)$ convergence (`tendsto_div_pairing`), and bounds the boundary remainder
       $(1 - \zeta)\psi$ using `eventually_variation_sdiff_lt`.
     - `exists_contDiff_hasCompactSupport_dist_le`: uniformly approximates any continuous
       compactly supported vector field $\varphi \in C_c(\mathbb{R}^d; \mathbb{R}^d)$ by a smooth
       compactly supported vector field $\psi \in C^1_c(\mathbb{R}^d; \mathbb{R}^d)$ via bump
       convolution.
     - `strict_convergence_weak_derivatives`: combines uniform approximation in $C_c(\mathbb{R}^d; \mathbb{R}^d)$
       with the uniform bound on $(Du_k).\mathrm{variation}\,\mathrm{univ} = \mathrm{variation}\,\Omega\,(u_k)$
       to conclude $\int^{\mathrm{v}} x, \varphi(x) \, \partial[\mathrm{innerSL}\,\mathbb{R}; Du_k] \to \int^{\mathrm{v}} x, \varphi(x) \, \partial[\mathrm{innerSL}\,\mathbb{R}; Dv]$.

2. **Proposal for Theorem 5.4 (`BV-Smooth-Weak-Derivative-Approximation`)**:
   - Documented both `strict_convergence_weak_derivatives` (`status: proved`) and
     `smooth_weak_derivative_approximation` (`status: proposed`) in
     `docs/proposals/BV-WEAK-APPROXIMATION.md`.
   - Theorem 5.4 (`smooth_weak_derivative_approximation`) combines `strict_convergence_weak_derivatives`
     with the existence of a smooth strict approximation sequence (`smooth_strict_approximation`,
     Theorem 5.3) and the smooth variation identity (`variation_eq_lintegral_fderiv`), both of
     which are unproved proposed contracts in `BV-B1`. Once those two `BV-B1` results are proved,
     `smooth_weak_derivative_approximation` follows immediately from
     `strict_convergence_weak_derivatives`.

## Verification

- `lake build AnalysisBase.BoundedVariation.WeakApproximation`: succeeded with zero errors or
  linter warnings.
- `lake exe check_axioms AnalysisBase.BoundedVariation.WeakApproximation`: `OK (131 declarations)`.
- `python3 tools/mfg.py check`: passed all repository gates.
