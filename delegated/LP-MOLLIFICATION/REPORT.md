# Report for `LP-MOLLIFICATION`

## Summary of Work

1. **Implemented `lean/AnalysisBase/Lp/Mollification.lean` (606 lines, all lines $\le 100$ columns)**
   in namespace `AnalysisBase.Lp`, proving all four target results from Brezis, *Functional Analysis,
   Sobolev Spaces and Partial Differential Equations* (`brezisFunctionalAnalysisSobolev2010`,
   Chapter 4, Section 4.4, printed pp. 106–110):
   - `convolution_support_subset` (`Convolution-Support-Subset`, Proposition 4.18, printed p. 106):
     combines `MeasureTheory.support_convolution_subset`, closure monotonicity for `tsupport`,
     `IsClosed.add_left_of_isCompact` when $f$ has compact support, and
     `HasCompactSupport.convolution` when both $f$ and $g$ have compact support.
   - `convolution_uniform_convergence_on_compacts`
     (`Convolution-Uniform-Convergence-On-Compacts`, Proposition 4.21, printed p. 108): for any
     sequence of smooth nonnegative normalized mollifiers $(\rho_n)$ on $\mathbb{R}^d$ with
     $\operatorname{tsupport}(\rho_n) \subseteq \overline{B(0, 1/(n+1))}$ and any continuous
     $f : \mathbb{R}^d \to \mathbb{R}$, proves $\rho_n \star f \in C^\infty(\mathbb{R}^d)$ via
     `HasCompactSupport.contDiff_convolution_left` and uniform convergence on compact sets
     $K \subseteq \mathbb{R}^d$ (both `TendstoUniformlyOn` and the $\varepsilon$-$N$ norm bound)
     via Heine–Cantor (`IsCompact.uniformContinuousOn_of_continuous`) on
     $K + \overline{B(0, 2)}$ and `MeasureTheory.dist_convolution_le`.
   - `mollifier_tendsto_lp` (`Mollifier-Tendsto-Lp`, Theorem 4.22, printed p. 109): for
     $1 \le p < \infty$, any sequence of smooth nonnegative normalized mollifiers $(\rho_n)$ with
     $\operatorname{tsupport}(\rho_n) \subseteq \overline{B(0, 1/(n+1))}$, and any
     $f \in L^p(\mathbb{R}^d)$, proves $\rho_n \star f \in C^\infty(\mathbb{R}^d) \cap L^p(\mathbb{R}^d)$,
     $\|\rho_n \star f\|_{L^p(\mathbb{R}^d)} \le \|f\|_{L^p(\mathbb{R}^d)}$, and
     $\|\rho_n \star f - f\|_{L^p(\mathbb{R}^d)} \to 0$ as $n \to \infty$, combining
     `AnalysisBase.Lp.lintegral_Lp_lintegral_le` (Minkowski's integral inequality from
     `AnalysisBase.Lp.MinkowskiIntegral`) with continuity of translations in $L^p(\mathbb{R}^d)$
     (`Continuous.compMeasurePreservingLp`).
   - `smooth_compact_support_dense_lp` (`Smooth-Compact-Support-Dense-Lp`, Corollary 4.23, printed
     p. 109): for any open set $\Omega \subseteq \mathbb{R}^d$ and $1 \le p < \infty$, proves that
     every $f \in L^p(\Omega)$ can be approximated within any $\varepsilon > 0$ in $L^p(\Omega)$
     by $g \in C_c^\infty(\mathbb{R}^d)$ with $\operatorname{tsupport} g \subseteq \Omega$. The
     proof combines `MemLp.induction_dense` on `volume.restrict Ω`, inner regularity of Lebesgue
     measure (`MeasurableSet.exists_isCompact_isClosed_sdiff_lt`) to approximate indicators of
     finite-measure subsets of $\Omega$ by compactly supported indicators $1_K c$ ($K \subseteq \Omega$
     compact), separation of compact and open sets (`compact_open_separated_add_right`), and
     convolution with the canonical `ContDiffBump` mollifier sequence via `mollifier_tendsto_lp` and
     `convolution_support_subset`.
2. **Wrote `docs/proposals/LP-MOLLIFICATION.md`** with the exact note names, readable mathematical
   statements, citations to `brezisFunctionalAnalysisSobolev2010` with numbering and printed page
   numbers, and character-for-character matching Lean theorem signatures.

## Verification

- `lake build AnalysisBase.Lp.Mollification check_axioms`: passed with 0 errors and 0 linter
  warnings.
- `lake exe check_axioms AnalysisBase.Lp.Mollification`: `check_axioms: OK (28 declarations)`.
- `python3 tools/mfg.py check`: all repository checks pass.

## Notes and Observations

- In Proposition 4.21 and Theorem 4.22, stating the mollifier hypotheses directly on a general
  sequence $\rho : \mathbb{N} \to \mathbb{R}^d \to \mathbb{R}$ (`ContDiff ℝ ⊤`,
  `tsupport (ρ n) ⊆ closedBall 0 (1 / (n + 1))`, `∫ ρ n = 1`, `0 ≤ ρ n`) avoids any restriction
  to radial `ContDiffBump` functions and requires no new definitions.
- In Mathlib `v4.35.0`, `MemLp f p μ` is defined directly as `eLpNorm f p μ < ∞` (since
  `eLpNorm` evaluates to `∞` when `¬ AEStronglyMeasurable f μ`), and `eLpNorm_add_le` takes only
  `hp : 1 ≤ p`.
