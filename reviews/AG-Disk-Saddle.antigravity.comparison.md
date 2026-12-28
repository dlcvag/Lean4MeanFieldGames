Verdict: PASS

Note: `AG-Disk-Saddle` (`vault/Papers/AshrafyanGomes2026/AG-Disk-Saddle.md`)
Source: `ashrafyanQuantifyingMinimizingCollision2026` — Ashrafyan and Gomes (2026), *Quantifying and minimizing collision intensity in stationary crowd flow* (`literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`), Section 6.4 (`sec:disk_saddle`, lines 2507–2647).
Challenge: `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean` (`CrowdCollision.hasDerivAt_saddle_trace`, `CrowdCollision.TD2_diskFamily`, `CrowdCollision.denseEnergy_diskFamily`, `CrowdCollision.denseEnergy_diskFamily_zero`, `CrowdCollision.denseEnergy_diskFamily_tc`, `CrowdCollision.intensity_diskFamily_tc`, `CrowdCollision.integral_diskFamily_mul_diskKernel`, `CrowdCollision.diskFamily_mem_classA`, `CrowdCollision.diskSaddle_not_minimizer`).

## Source premises

Ashrafyan and Gomes (2026), Section 6.4 (lines 2507–2647):
- Domain: $\Omega = \{(x, y) \in \mathbb{R}^2 : x^2 + y^2 < R^2\}$ (`disk R`) with $R > 0$.
- Prescribed trace / lifting: $\bar{\jmath} = \psi_b = \kappa x y$ with $\kappa > 0$; signed boundary flux $j = \partial_\tau \bar{\jmath} = \kappa R \cos(2\theta)$.
- Family of competitors ($t \ge 0$ in paper; $t \in \mathbb{R}$ in algebraic identities): $\psi_t(x, y) = \kappa xy + t xy (R^2 - x^2 - y^2)$ (`diskFamily κ R t`).
- Conclusions:
  - tangential derivative along circle $r = R$: $\frac{d}{d\theta}(\kappa (R\cos\theta)(R\sin\theta)) = R \cdot \kappa R \cos(2\theta)$ (`hasDerivAt_saddle_trace`);
  - $TD^2 \psi_t = (2\kappa + 2t(R^2 - 3x^2 - 3y^2), 0)$ (`TD2_diskFamily`), $J[\psi_t] = 4 \int_0^R \lvert \kappa + tR^2 - 3t r^2 \rvert r \, dr$ (`denseEnergy_diskFamily`), $J[\psi_0] = 2\kappa R^2$ (`denseEnergy_diskFamily_zero`);
  - at $t_c = 3\kappa/(4R^2)$: $J[\psi_{t_c}] = \frac{53}{36} \kappa R^2 = \frac{53}{72} J[\psi_0]$ (`denseEnergy_diskFamily_tc`), $\mathcal{C}_{t_c} = \frac{\kappa}{2\pi} \lvert 7 - 9(x^2 + y^2)/R^2 \rvert$ on `disk R` with supremum $\frac{7\kappa}{2\pi}$ (`IsLUB` over `disk R`), while $\mathcal{C}_0 \equiv \frac{2\kappa}{\pi}$ (`intensity_diskFamily_tc`);
  - $\int_{\Omega} \psi_t q_0 = 0$ (`integral_diskFamily_mul_diskKernel`);
  - $\psi_t \in \mathcal{A}$ for lifting $\kappa xy$ and `energyA (disk R) (diskFamily κ R t) = denseEnergy (disk R) (diskFamily κ R t)` (`diskFamily_mem_classA`);
  - $J[\psi_{t_c}] < J[\psi_0]$, so $\psi_0$ minimizes neither $J$ on $\mathcal{A}$ nor $\mathcal{J}$ on $\mathcal{B}$, and $\inf_{\psi \in \mathcal{B}} \mathcal{J}[\psi] \le \frac{53}{36}\kappa R^2$ (`diskSaddle_not_minimizer`).

Note: `paper_registry/misprints/AshrafyanGomes2026.md` lists no misprints.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{κ R t : ℝ}` (and `θ : ℝ`, `p : ℝ × ℝ`) | source | Trace strength $\kappa$, disk radius $R$, perturbation parameter $t$, polar angle $\theta$, and point $p$ from Section 6.4 (`t : ℝ` is slightly more general than $t \ge 0$ and the polynomial identities hold for all $t \in \mathbb{R}$) |
| `(hκ : 0 < κ)` (in `denseEnergy_diskFamily_zero`, `denseEnergy_diskFamily_tc`, `intensity_diskFamily_tc`, `diskSaddle_not_minimizer`) | source | Matches $\kappa > 0$ in Section 6.4 |
| `(hR : 0 < R)` | source | Matches $R > 0$ in Section 6.4 (ensures `disk R` is nonempty and avoids division by `R = 0` in `t_c`) |

## Conclusion, junk values, and vacuity

- **Conclusion:** Together the nine Lean theorems capture every computation and conclusion of Section 6.4, including admissibility of $\psi_t$ in $\mathcal{A}$ (`diskFamily_mem_classA`) and failure of $\psi_0$ to minimize on either $\mathcal{A}$ or $\mathcal{B}$, plus the upper bound $\inf_{\mathcal{B}} \mathcal{J} \le \frac{53}{36}\kappa R^2$ (`diskSaddle_not_minimizer`).
- **Junk values:** `diskFamily κ R t` is a polynomial (`ContDiff ℝ ∞`) on $\mathbb{R}^2$ and `disk R` is bounded and open for `R > 0`, so `TD2`, `intensity`, `denseEnergy`, `energyA`, and Lebesgue/interval integrals are genuine with no junk values; `R > 0` makes `3 * κ / (4 * R ^ 2)` non-junk.
- **Vacuity / satisfiability:** Satisfiable and nontrivial (e.g. $R = 1, \kappa = 1$, $t_c = 3/4$ gives $J[\psi_0] = 2$ and $J[\psi_{3/4}] = 53/36 < 2$).
