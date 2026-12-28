Verdict: PASS

Rechecked on 16 December 2026; the Lean statement is unchanged and the note prose now matches Lean's signed summable errors.

## Source reconstruction (`project-lemma`)

`Quasi-Fejer-Summability` (`vault/AnalysisBase/FunctionalAnalysis/Quasi-Fejer-Summability.md`) carries `sources: []` and the tag `project-lemma`. Its `## Fidelity` section states plainly that no printed source is cited (`plan.md` section 7) and that the Lean proof was adapted from a private formalization (`plan.md` section 7, 22 November 2026 ruling).

## Proof sketch

Let $S_n = \sum_{i=0}^{n-1} e_i$. Because `hsum : Summable e` (note that `0 ≤ e n` is not needed), the sequence $(S_n)$ converges to $S = \sum_{i=0}^\infty e_i$, so it is bounded above by some $C \in \mathbb{R}$. Set $M_n = E_n - S_n$. From `h` we have
$$M_{n+1} + a_n + \lambda_n b_n \le M_n.$$
Since $a_n \ge 0$, $\lambda_n > 0$, and $b_n \ge 0$, $M_{n+1} \le M_n$ for all $n$, and $M_n = E_n - S_n \ge -C$ for all $n$ (`hE`). Being nonincreasing and bounded below, $(M_n)$ converges to some $M_\infty \in \mathbb{R}$, so $E_n = M_n + S_n$ converges to $L = M_\infty + S$.

Next, telescoping $0 \le a_i + \lambda_i b_i \le M_i - M_{i+1}$ over $0 \le i < N$ gives
$$\sum_{i=0}^{N-1} a_i + \sum_{i=0}^{N-1} \lambda_i b_i \le M_0 - M_N = E_0 - E_N + S_N \le E_0 + C,$$
so the partial sums of both nonnegative series $\sum a_i$ and $\sum \lambda_i b_i$ are bounded above, yielding `Summable a` and `Summable (fun n => lam n * b n)`. Finally, if `¬ Summable lam` and $\delta > 0$, suppose for contradiction that $\neg (\exists^\infty n,\, b_n < \delta)$, i.e., $\delta \le b_n$ for all sufficiently large $n$. Because $\lambda_n > 0$, eventually $0 \le \delta \lambda_n \le \lambda_n b_n$, which by comparison with `Summable (fun n => lam n * b n)` forces `Summable (fun n => δ * lam n)` and hence `Summable lam` (since $\delta > 0$), a contradiction.

## Statement comparison (note vs. Lean challenge)

- **Note (`vault/AnalysisBase/FunctionalAnalysis/Quasi-Fejer-Summability.md`):** States that for $E_n, a_n, b_n \ge 0$, $\lambda_n > 0$, and $e_n \in \mathbb{R}$ with $E_{n+1} + a_n + \lambda_n b_n \le E_n + e_n$ for all $n$ and $\sum_n |e_n| < \infty$, one has $E_n$ convergent, $\sum a_n < \infty$, $\sum \lambda_n b_n < \infty$, and—if moreover $\sum \lambda_n = \infty$—for every $\delta > 0$ one has $b_n < \delta$ for infinitely many $n$. On `ℝ`, Lean's `Summable e` is unconditional summability and is equivalent to `Summable (fun n => |e n|)` (`summable_abs_iff`).
- **Challenge (`Challenges/AnalysisBase/FunctionalAnalysis/QuasiFejer.lean:18-22`):** Declares `AnalysisBase.FunctionalAnalysis.quasi_fejer_frequently`.
- **Witnesses:** The existential limit `L` is uniquely determined by `(E, a, b, e, lam)` as $\lim_{n \to \infty} E_n$.
- **Match:** Exact match between the updated note prose and the Lean challenge statement.

## Vacuity, junk values, and coherence

- **Non-vacuity:** Witness $E_n = 1$, $a_n = 0$, $b_n = 0$, $e_n = 0$, $\lambda_n = 1$; also allows signed summable errors such as $e_n = (-1)^n / (n+1)^2$.
- **Junk values:** No limits on empty domains, divisions, or arbitrary representatives appear.
- **Coherence:** No coherence warnings reported.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E a b e lam : ℕ → ℝ}` | ruled (plan.md section 7) | Sequence variables for energy, dissipation, step weights, and perturbation in the `project-lemma`. |
| `(hE : ∀ n, 0 ≤ E n)` | ruled (plan.md section 7) | Nonnegativity of energy sequence `E`. |
| `(ha : ∀ n, 0 ≤ a n)` | ruled (plan.md section 7) | Nonnegativity of dissipation sequence `a`. |
| `(hb : ∀ n, 0 ≤ b n)` | ruled (plan.md section 7) | Nonnegativity of residual sequence `b`. |
| `(hlam : ∀ n, 0 < lam n)` | ruled (plan.md section 7) | Positivity of weights `lam`. |
| `(h : ∀ n, E (n + 1) + a n + lam n * b n ≤ E n + e n)` | ruled (plan.md section 7) | Quasi-Fejér descent inequality at step `n`. |
| `(hsum : Summable e)` | ruled (plan.md section 7) | Summability of perturbation sequence `e`. |
