Verdict: PASS

## Source reconstruction (`project-lemma`)

`Power-Stepsize-Conditions` (`vault/AnalysisBase/FunctionalAnalysis/Power-Stepsize-Conditions.md`) carries `sources: []` and the tag `project-lemma`. Its `## Fidelity` section states plainly that it is a project lemma whose Lean proof was adapted from a private formalization, with no printed source (`plan.md` section 7, 22 November 2026 ruling).

## Proof sketch

Since $\kappa > 1$ (`hκ`), we have $0 < \frac{1}{\kappa} < 1$, so $0 < 1 - \frac{1}{\kappa} < q \le 1$ (`hq`, `hq1`). For every $n \in \mathbb{N}$, the base $(n + 1 : \mathbb{R}) \ge 1$ is strictly positive.
1. **Divergence (`¬ Summable fun n : ℕ => ((n : ℝ) + 1) ^ (-q)`):** Because $q \le 1$ and $n + 1 \ge 1$, we have $-1 \le -q$, hence $((n : \mathbb{R}) + 1)^{-1} \le ((n : \mathbb{R}) + 1)^{-q}$. Because the shifted harmonic series $\sum_{n=0}^\infty (n + 1)^{-1}$ diverges (`Real.summable_nat_rpow_inv` at $p = 1$, shifted by $1$), direct comparison yields `¬ Summable fun n : ℕ => ((n : ℝ) + 1) ^ (-q)`.
2. **Summability (`Summable fun n : ℕ => (((n : ℝ) + 1) ^ (-q)) ^ (κ / (κ - 1))`):** Since $n + 1 > 0$, the power law $(a^u)^v = a^{u v}$ simplifies each term to $((n : \mathbb{R}) + 1)^{-q \kappa / (\kappa - 1)}$. Since $\kappa - 1 > 0$ and $q > 1 - \frac{1}{\kappa} = \frac{\kappa - 1}{\kappa}$, we obtain
$$\frac{q \kappa}{\kappa - 1} > 1,$$
so the shifted $p$-series converges by `Real.summable_nat_rpow_inv` with exponent $p = \frac{q \kappa}{\kappa - 1} > 1$.

## Statement comparison (note vs. Lean challenge)

- **Note (`vault/AnalysisBase/FunctionalAnalysis/Power-Stepsize-Conditions.md`):** States that for $\kappa > 1$ and $1 - 1/\kappa < q \le 1$, $\sum_n (n+1)^{-q} = \infty$ while $\sum_n ((n+1)^{-q})^{\kappa/(\kappa-1)} < \infty$.
- **Challenge (`Challenges/AnalysisBase/FunctionalAnalysis/QuasiFejer.lean:35-37`):** Declares `AnalysisBase.FunctionalAnalysis.stepsize_example {κ q : ℝ} (hκ : 1 < κ) (hq : 1 - 1 / κ < q) (hq1 : q ≤ 1) : (¬ Summable fun n : ℕ => ((n : ℝ) + 1) ^ (-q)) ∧ Summable fun n : ℕ => (((n : ℝ) + 1) ^ (-q)) ^ (κ / (κ - 1))`.
- **Match:** Exact match between note and challenge statement.

## Vacuity, junk values, and coherence

- **Non-vacuity:** Witness $\kappa = 2$, $q = 1$: $\sum_n (n+1)^{-1}$ diverges while $\sum_n (n+1)^{-2} < \infty$ (also any $\kappa = 2, q = 3/4$ gives $1/2 < 3/4 \le 1$ and $\kappa / (\kappa - 1) = 2$, exponent $3/2 > 1$).
- **Junk values:** `1 < κ` prevents $\kappa = 0$ and $\kappa - 1 = 0$ (no division-by-zero junk), and the index shift `n + 1` ensures base $\ge 1 > 0$ (avoiding `0 ^ (-q)`).
- **Coherence:** No coherence warnings reported.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{κ q : ℝ}` | ruled (plan.md section 7) | Integrability/conjugacy parameter `κ` and decay exponent `q` in the `project-lemma`. |
| `(hκ : 1 < κ)` | ruled (plan.md section 7) | Ensures `κ ≠ 0`, `κ - 1 > 0`, and non-empty interval $(1 - 1/\kappa, 1]$. |
| `(hq : 1 - 1 / κ < q)` | ruled (plan.md section 7) | Ensures the transformed $p$-series exponent $q \kappa / (\kappa - 1) > 1$. |
| `(hq1 : q ≤ 1)` | ruled (plan.md section 7) | Ensures $-q \ge -1$ so $\sum (n+1)^{-q}$ diverges. |
