# Report: `C1-MORREY-POINCARE-BALL`

## Summary of Work

Completed all three Stage 2 target theorems for $C^1$ Morrey and Poincaré estimates on Euclidean balls in `lean/AnalysisBase/Sobolev/MorreyC1.lean`, along with the literature proposal in `docs/proposals/C1-MORREY-POINCARE-BALL.md`:

1. **`AnalysisBase.Sobolev.ball_average_potential_estimate_c1`** (`Ball-Average-Potential-Estimate-C1`):
   - Cites Evans, *Partial Differential Equations*, 2nd ed. (`evansPartialDifferentialEquations2010`), §5.6.2, Step 1 of the proof of Theorem 4, p. 281.
   - Proves that for every dimension $n \in \mathbb{N}$ there exists $C > 0$ such that for every ball $B(x, r) \subset \mathbb{R}^n$ ($r > 0$) and every $u : \mathbb{R}^n \to \mathbb{R}$ satisfying `∀ y ∈ Metric.closedBall x r, ContDiffAt ℝ 1 u y`,
     $$\operatorname{⨍}_{y \in B(x, r)} |u(y) - u(x)| \le C \int_{y \in B(x, r)} \|\mathrm{fderiv}\;\mathbb{R}\;u\;y\| \, \|y - x\|^{1 - n}.$$

2. **`AnalysisBase.Sobolev.morrey_inequality_c1`** (`Morrey-Inequality-C1`):
   - Cites Evans (`evansPartialDifferentialEquations2010`), §5.6.2, Theorem 4, p. 280, and Evans–Gariepy (`evansgariepy2015`), §4.5.3, Theorem 4.10, p. 167.
   - Proves that for $(n : \mathbb{R}_{\ge 0\infty}) < p < \infty$ with $\gamma = 1 - n / p.\mathrm{toReal}$, there exists $C > 0$ such that every $u \in C^1(\mathbb{R}^n)$ (`ContDiff ℝ 1 u`) satisfies both the global $\gamma$-Hölder seminorm bound
     $$\|u(x) - u(y)\|_e \le \mathrm{ENNReal.ofReal}\;C \cdot \|x - y\|_e^\gamma \cdot \mathrm{eLpNorm}\;(\mathrm{fderiv}\;\mathbb{R}\;u)\;p\;\mathrm{volume}$$
     and the global $L^\infty$ bound
     $$\sup_{x \in \mathbb{R}^n} \|u(x)\|_e \le \mathrm{ENNReal.ofReal}\;C \cdot \bigl(\mathrm{eLpNorm}\;u\;p\;\mathrm{volume} + \mathrm{eLpNorm}\;(\mathrm{fderiv}\;\mathbb{R}\;u)\;p\;\mathrm{volume}\bigr).$$

3. **`AnalysisBase.Sobolev.ball_poincare_c1`** (`Ball-Poincare-C1`):
   - Cites Evans (`evansPartialDifferentialEquations2010`), §5.8.1, Theorem 2, p. 291, and Evans–Gariepy (`evansgariepy2015`), §4.5.2, Theorem 4.9, p. 165.
   - Proves that for $1 \le p < \infty$, there exists $C > 0$ such that for every ball $B(x, r) \subset \mathbb{R}^n$ ($r > 0$) and every $u$ satisfying `∀ y ∈ Metric.closedBall x r, ContDiffAt ℝ 1 u y`,
     $$\mathrm{eLpNorm}\;\bigl(\lambda y,\, u(y) - \operatorname{⨍}_{z \in B(x, r)} u(z)\bigr)\;p\;(\mathrm{volume.restrict}\;(B(x, r))) \le \mathrm{ENNReal.ofReal}\;C \cdot \mathrm{ENNReal.ofReal}\;r \cdot \mathrm{eLpNorm}\;(\mathrm{fderiv}\;\mathbb{R}\;u)\;p\;(\mathrm{volume.restrict}\;(B(x, r))).$$

## Attribution

Adapted and modified from `EllipticPdes/Embedding/RayIntegral.lean` and `EllipticPdes/Embedding/Morrey.lean` in `EllipticPDE` (commit `0ccb4cf910ea8f14c63247869d2f640203e03a4f`, Apache 2.0, Alejandro Soto Franco) and from `DeGiorgi/Poincare.lean` (Apache 2.0, Diogo Gomes).

## Verification

- `lake build AnalysisBase.Sobolev.MorreyC1 check_axioms`
- `lake exe check_axioms AnalysisBase.Sobolev.MorreyC1`
- `python3 tools/mfg.py check`
