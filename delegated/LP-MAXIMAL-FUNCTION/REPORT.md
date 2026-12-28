# LP-MAXIMAL-FUNCTION Report

## Summary of Work

1. **Implemented `lean/AnalysisBase/Lp/MaximalFunction.lean`** (997 lines, all lines $\le 100$
   columns, 0 `sorry`s, standard axioms only) in namespace `AnalysisBase.Lp`:
   - `AnalysisBase.Lp.hardy_littlewood_weak_type` (note `Hardy-Littlewood-Weak-Type`):
     proves that for $f \in L^1(\mathbb{R}^d)$, the centered closed-ball Hardy–Littlewood maximal
     function is a.e. strongly measurable and satisfies the weak-type $(1, 1)$ inequality with
     constant $5^d$, using Mathlib's Vitali 5-covering lemma
     (`Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall`) and Haar ball-scaling
     (`Measure.addHaar_closedBall_mul`).
   - `AnalysisBase.Lp.hardy_littlewood_strong_type` (note `Hardy-Littlewood-Strong-Type`):
     proves that for $1 < p \le \infty$ (`hp : 1 < p` in `ℝ≥0∞`), there exists $C > 0$ such that
     the Hardy–Littlewood maximal operator maps $L^p(\mathbb{R}^d)$ boundedly into $L^p(\mathbb{R}^d)$
     (with $C = 1$ at $p = \infty$ and $C = (2^p p \, 5^d / (p - 1))^{1/p}$ for $1 < p < \infty$),
     proved via Marcinkiewicz level-set splitting between $L^1$ and $L^\infty$ and layer-cake
     integration (`MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul`).
   - `AnalysisBase.Lp.lebesgue_differentiation_theorem` (note `Lebesgue-Differentiation-Theorem`):
     proves that for any locally integrable $f : \mathbb{R}^d \to \mathbb{R}$, at almost every
     $x \in \mathbb{R}^d$, the closed-ball averages $\fint_{\overline{B}(x, r)} f(y) \, dy$
     converge to $f(x)$ as $r \to 0^+$ and $x$ is a Lebesgue point
     ($\fint_{\overline{B}(x, r)} \|f(y) - f(x)\| \, dy \to 0$ as $r \to 0^+$), by specializing
     Mathlib's `IsUnifLocDoublingMeasure.ae_tendsto_average` and
     `IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub`.
2. **Wrote `docs/proposals/LP-MAXIMAL-FUNCTION.md`** recording the note names, readable
   statements, sources (`@FollandRealAnalysis`, `@evansgariepy2015`), and exact Lean signatures
   matching `lean/AnalysisBase/Lp/MaximalFunction.lean` character for character.

## Verification

- `lake build AnalysisBase.Lp.MaximalFunction check_axioms` succeeded cleanly.
- `lake exe check_axioms AnalysisBase.Lp.MaximalFunction` reported `OK (38 declarations)`.
- `python3 tools/mfg.py check` passed all gates.

## Notes and Observations

- At the pinned Mathlib commit (`v4.35.0`, `56a005855ea1`), `MeasureTheory.maximalFunction` is not
  present in Mathlib (it comes from the Carleson project), whereas `Vitali` and
  `IsUnifLocDoublingMeasure.ae_tendsto_average` / `ae_tendsto_average_norm_sub` are in Mathlib.
- Expressing the maximal operator in `ℝ≥0∞` directly in both `hardy_littlewood_weak_type` and
  `hardy_littlewood_strong_type` avoids `.toReal` truncation of $\infty$ to $0$, so `MemLp` in
  `hardy_littlewood_strong_type` genuinely certifies a.e. finiteness as well as $L^p$-boundedness.
