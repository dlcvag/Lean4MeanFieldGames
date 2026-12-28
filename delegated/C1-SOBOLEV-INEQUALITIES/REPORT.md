# Task Report: `C1-SOBOLEV-INEQUALITIES`

## Summary of Work

1. **Implemented and proved all four $C^1$ Euclidean Sobolev and Poincaré inequalities** in `lean/AnalysisBase/Sobolev/SobolevInequalitiesC1.lean` (`namespace AnalysisBase.Sobolev`):
   - `gagliardo_nirenberg_sobolev_c1` (`Gagliardo-Nirenberg-Sobolev-C1`): proves $\|u\|_{L^{p^*}(\mathbb{R}^n)} \le C \|Du\|_{L^p(\mathbb{R}^n)}$ for $1 \le p < n$, $p^* = np / (n - p)$, and $u \in C_c^1(\mathbb{R}^n)$ by bridging from `ℝ≥0∞` exponents to Mathlib's `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq` on `EuclideanSpace ℝ (Fin n)`.
   - `sobolev_bounded_support_c1` (`Sobolev-Bounded-Support-C1`): proves $\|u\|_{L^q(U)} \le C \|Du\|_{L^p(U)}$ for bounded open $U \subset \mathbb{R}^n$, $1 \le p < n$, $q \in [1, p^*]$, and $u \in C_c^1(U)$ (`ContDiff ℝ 1 u`, `HasCompactSupport u`, `tsupport u ⊆ U`) by combining `gagliardo_nirenberg_sobolev_c1` with finite-measure $L^p$ monotonicity (`eLpNorm_le_eLpNorm_mul_rpow_measure_univ`) and support restriction lemmas (`eLpNorm_restrict_eq_of_support_subset`, `fderiv_of_notMem_tsupport`).
   - `sobolev_interpolated_c1` (`Sobolev-Interpolated-C1`): proves $\|u\|_{L^q(\mathbb{R}^n)} \le C (\|u\|_{L^p(\mathbb{R}^n)} + \|Du\|_{L^p(\mathbb{R}^n)})$ for $1 \le p < n$, $q \in [p, p^*]$, and $u \in C_c^1(\mathbb{R}^n)$ by combining `gagliardo_nirenberg_sobolev_c1`, the project's Lyapunov interpolation inequality `AnalysisBase.Lp.eLpNorm_lyapunov`, and Young's bound $A^{1-\theta} B^\theta \le A + B$.
   - `poincare_bounded_support_c1` (`Poincare-Bounded-Support-C1`): proves $\|u\|_{L^p(U)} \le C \|Du\|_{L^p(U)}$ for $0 < n$, bounded open $U \subset \mathbb{R}^n$, $1 \le p < \infty$, and $u \in C_c^1(U)$ by 1D slice integration (`HasCompactSupport.enorm_le_lintegral_Ici_deriv`), 1D Hölder's inequality on $[x_0(i_0) - \operatorname{diam}(U), x_0(i_0) + \operatorname{diam}(U)]$, and marginal integration over `Fin n → ℝ` (`lintegral_le_of_lmarginal_le`, `PiLp.volume_preserving_toLp`).

2. **Wrote the statement proposal** in `docs/proposals/C1-SOBOLEV-INEQUALITIES.md` with note names, readable mathematical statements, literature citations (`evansPartialDifferentialEquations2010` and `brezisFunctionalAnalysisSobolev2010` with book numbering and printed pages), design notes, and exact Lean signatures matching `lean/AnalysisBase/Sobolev/SobolevInequalitiesC1.lean` character for character.

## Findings and Uncertainties

- **Necessity of `0 < n` (`hn : 0 < n`) in `Poincare-Bounded-Support-C1`:**
  In `Gagliardo-Nirenberg-Sobolev-C1`, `Sobolev-Bounded-Support-C1`, and `Sobolev-Interpolated-C1`, the hypotheses `1 ≤ p` and `p < n` force $n \ge 2$ (hence $0 < n$). In `Poincare-Bounded-Support-C1`, the exponent assumption is only `1 ≤ p` and `p ≠ ⊤`. Both Brezis (Chapter 9, p. 263) and Evans (Chapter 5, p. 253) assume $n \ge 1$ as a standing convention. In Lean, when `n = 0`, `EuclideanSpace ℝ (Fin 0)` is a singleton `{0}` with `volume univ = 1`, `U = univ` is bounded and open, and the constant function `u = fun _ => 1` is $C^\infty$ with compact support `tsupport u = univ ⊆ U`; it satisfies `eLpNorm u p (volume.restrict U) = 1` while `fderiv ℝ u = 0` (`eLpNorm (fderiv ℝ u) p (volume.restrict U) = 0`), violating the inequality for every `C : ℝ`. Therefore `0 < n` is included as an explicit hypothesis in `poincare_bounded_support_c1`.

## Verification

- `lake build AnalysisBase.Sobolev.SobolevInequalitiesC1 check_axioms` succeeded with zero warnings/errors on `SobolevInequalitiesC1.lean`.
- `lake exe check_axioms AnalysisBase.Sobolev.SobolevInequalitiesC1` and `python3 tools/mfg.py check` verified.
