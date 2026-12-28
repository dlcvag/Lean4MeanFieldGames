# Task Report: `SOBOLEV-LINES`

## Summary of Work

We stated and proved both characterization theorems from Section 4.9 of Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (`evansgariepy2015`):

1. **`AnalysisBase.Sobolev.sobolev_one_variable_absolutelyContinuous`** (Theorem 4.20, printed p. 188, note `Sobolev-One-Variable-Absolutely-Continuous`):
   For $1 \le p < \infty$, a locally $L^p$ function $u : \mathbb{R} \to \mathbb{R}$ has locally $L^p$ weak derivative $g : \mathbb{R} \to \mathbb{R}$ if and only if $u$ agrees almost everywhere with a function $v : \mathbb{R} \to \mathbb{R}$ that is absolutely continuous on every compact interval $[a, b]$ ($a \le b$) and satisfies `HasDerivAt v (g t) t` for Lebesgue-almost every $t \in \mathbb{R}$.
2. **`AnalysisBase.Sobolev.sobolev_restricted_to_lines`** (Theorem 4.21, printed p. 189, note `Sobolev-Restricted-To-Lines`):
   For $1 \le p < \infty$ and $i : \mathrm{Fin}\ n$, a locally $L^p$ function $u : \mathbb{R}^n \to \mathbb{R}$ has locally $L^p$ weak $i$-th partial derivative $g : \mathbb{R}^n \to \mathbb{R}$ if and only if $u$ agrees almost everywhere with a function $v : \mathbb{R}^n \to \mathbb{R}$ such that for almost every $x \in \mathbb{R}^n$, the line restriction $t \mapsto v(x + t e_i)$ is absolutely continuous on every compact interval $[a, b]$ ($a \le b$) and has classical derivative $g(x + t e_i)$ at almost every $t \in \mathbb{R}$.

## Mathematical Approach and Key Infrastructure

- **One-dimensional primitive and distributional constancy (`sobolev_one_variable_absolutelyContinuous`):**
  - From `MemLp` on compact sets and `1 ≤ p`, we deduce `LocallyIntegrable u volume` and `LocallyIntegrable g volume` (`locallyIntegrable_of_forall_isCompact_memLp`).
  - The indefinite integral `primitive1D g t := ∫ s in (0 : ℝ)..t, g s` is shown to be `AbsolutelyContinuousOnInterval` on every $[a, b]$ (`absolutelyContinuousOnInterval_primitive1D`, via `IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral`), continuous (`continuous_primitive1D`), and differentiable with derivative `g t` for a.e. $t \in \mathbb{R}$ (`ae_hasDerivAt_primitive1D`, via `LocallyIntegrable.ae_hasDerivAt_integral`).
  - Using one-dimensional integration by parts for absolutely continuous functions (`integral_mul_deriv_eq_neg_of_ac`, via `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`), `w := u - primitive1D g` has vanishing integral against `deriv φ` for all $\varphi \in C_c^1(\mathbb{R})$.
  - Fixing a normalized smooth bump `normBump1D` (`ContDiffBump.normed`) and decomposing any $\eta \in C_c^\infty(\mathbb{R})$ as $\eta_0 + (\int \eta)\,\mathrm{normBump1D}$ where $\eta_0 = H'$ for $H \in C_c^\infty(\mathbb{R})$ (`exists_contDiff_hasCompactSupport_deriv_eq`), we deduce via Mathlib's `ae_eq_zero_of_integral_contDiff_smul_eq_zero` that $w$ agrees a.e. with a constant $c$ (`ae_eq_const_of_integral_mul_deriv_eq_zero`).

- **Coordinate-line chart and multi-dimensional line characterization (`sobolev_restricted_to_lines`):**
  - For $n = m + 1$, we construct the smooth measure-preserving homeomorphism `lineChart i : ℝ × (Fin m → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1))` using `MeasurableEquiv.piFinSuccAbove` and `MeasurableEquiv.toLp 2`, which maps $(t + s, y)$ to $\mathrm{lineChart}\ i\ (t, y) + s e_i$ (`lineChart_add_smul_single`, `lineChart_symm_add_smul_single`, `measurePreserving_lineChart`).
  - Pulling $u$ and $g$ back to $\mathbb{R} \times (\mathrm{Fin}\ m \to \mathbb{R})$, we prove that `s ↦ g̃ (s, y)` is locally integrable for a.e. $y$ (`ae_locallyIntegrable_fiber`), that the fiberwise primitive `prodPrimitive g̃ (t, y) := ∫ s in 0..t, g̃ (s, y)` is jointly locally integrable on $\mathbb{R} \times (\mathrm{Fin}\ m \to \mathbb{R})$ (`locallyIntegrable_prodPrimitive`), and that `prodPrimitive g̃` satisfies integration by parts against separated test functions $\eta'(t)\psi(y)$ (`integral_prodPrimitive_mul_deriv`).
  - By Fubini and `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` on bounded open boxes `Ioo (-R) R ×ˢ ball 0 R` (`ae_eq_zero_of_integral_separated_contDiff`), `w̃ := ũ - prodPrimitive g̃` agrees a.e. on $\mathbb{R} \times (\mathrm{Fin}\ m \to \mathbb{R})$ with its fiberwise bump average `fiberAvg w̃ z.2` (`ae_eq_fiberAvg_of_integral_deriv_mul_eq_zero`).
  - Transporting the canonical representative `z ↦ fiberAvg w̃ z.2 + prodPrimitive g̃ z` back to $\mathbb{R}^{m+1}$ via `(lineChart i).symm` gives $v =_{\mathrm{a.e.}} u$ whose restriction to $t \mapsto x + t e_i$ is $v(x) + \int_0^t g(x + s e_i)\,ds$ on almost every line; the converse follows by Fubini (`integral_prod_symm`, `Measure.ae_ae_of_ae_prod`), one-dimensional integration by parts along a good line in each fiber, and translation invariance (`integral_add_left_eq_self`).

## Files Created

- `lean/AnalysisBase/Sobolev/SobolevLines.lean`
- `docs/proposals/SOBOLEV-LINES.md`
- `delegated/SOBOLEV-LINES/REPORT.md`

## Verification

- `lake build AnalysisBase.Sobolev.SobolevLines check_axioms`: passed with 0 errors and 0 warnings.
- `lake exe check_axioms AnalysisBase.Sobolev.SobolevLines`: verified only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `python3 tools/mfg.py check`: passed all repository gates.
