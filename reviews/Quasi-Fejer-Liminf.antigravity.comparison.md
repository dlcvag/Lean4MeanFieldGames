Verdict: PASS

Rechecked on 16 December 2026; the Lean statement is unchanged and the note prose now matches Lean's signed summable errors.

## Source reconstruction (`project-lemma`)

`Quasi-Fejer-Liminf` (`vault/AnalysisBase/FunctionalAnalysis/Quasi-Fejer-Liminf.md`) carries `sources: []` and the tag `project-lemma`. Its `## Fidelity` section states plainly that it is a project lemma whose Lean proof was adapted from a private formalization, with no printed source (`plan.md` section 7, 22 November 2026 ruling).

## Proof sketch

Let $S_n = \sum_{i=0}^{n-1} e_i$ (`Finset.sum (Finset.range n) e`). Since `hsum : Summable e`, $(S_n)$ converges to $S = \sum_{i=0}^\infty e_i$ and in particular is bounded above by some constant $C \in \mathbb{R}$ (without requiring $e_n \ge 0$). Defining $M_n = E_n - S_n$, the recurrence `h` rearranges to
$$M_{n+1} + a_n + \lambda_n b_n \le M_n.$$
Since $a_n \ge 0$, $\lambda_n > 0$, and $b_n \ge 0$, $(M_n)$ is nonincreasing and bounded below by $-C$ (as $E_n \ge 0$), so $M_n$ converges to some limit $M_\infty$, whence $E_n = M_n + S_n$ converges to $L = M_\infty + S$. Summing $a_i + \lambda_i b_i \le M_i - M_{i+1}$ from $0$ to $N - 1$ gives
$$\sum_{i=0}^{N-1} a_i + \sum_{i=0}^{N-1} \lambda_i b_i \le M_0 - M_N = E_0 - E_N + S_N \le E_0 + C,$$
which proves `Summable a` and `Summable (fun n => lam n * b n)` since all summands are nonnegative.

Suppose `¬ Summable lam`. If for some $\delta > 0$ we did not have $\exists^\infty n,\, b_n < \delta$, then $\delta \le b_n$ eventually, hence eventually $\delta \lambda_n \le \lambda_n b_n$ (`hlam`), contradicting divergence of $\sum \lambda_n$ since $\sum \lambda_n b_n$ converges. Thus $\forall \delta > 0, \exists^\infty n,\, b_n < \delta$. Finally, on `ℝ`, `Filter.liminf b atTop = sSup {c : ℝ | ∀ᶠ n in atTop, c ≤ b n}` (notice `0 ≤ b n` places $0$ in this set, while $\forall \delta > 0, \exists^\infty n,\, b_n < \delta$ shows no $c > 0$ belongs to it, so the set is `Set.Iic 0`, bounded above with supremum `0`, even if `b` is unbounded above). Hence `Filter.liminf b atTop = 0`.

## Statement comparison (note vs. Lean challenge)

- **Note (`vault/AnalysisBase/FunctionalAnalysis/Quasi-Fejer-Liminf.md`):** States that under the hypotheses of `[[Quasi-Fejer-Summability]]` ($E_n, a_n, b_n \ge 0$, $\lambda_n > 0$, real errors $e_n$ with $\sum_n |e_n| < \infty$), if $\sum \lambda_n = \infty$ then $\liminf_n b_n = 0$. On `ℝ`, Lean's `Summable e` is unconditional summability and is equivalent to `Summable (fun n => |e n|)` (`summable_abs_iff`).
- **Challenge (`Challenges/AnalysisBase/FunctionalAnalysis/QuasiFejer.lean:26-30`):** Declares `AnalysisBase.FunctionalAnalysis.quasi_fejer`.
- **Conclusion and witnesses:** The Lean conclusion includes the three `[[Quasi-Fejer-Summability]]` conclusions together with `(¬Summable lam → Filter.liminf b Filter.atTop = 0)`, so it strictly implies the note's statement. The existential limit `L` is uniquely determined by `(E, a, b, e, lam)` as $\lim_{n \to \infty} E_n$.
- **Match:** Exact match between the updated note prose and the Lean challenge statement.

## Vacuity, junk values, and coherence

- **Non-vacuity:** Witness $E_n = 1$, $a_n = b_n = e_n = 0$, $\lambda_n = 1$ (non-summable weights, giving $L = 1$, $\liminf b_n = 0$); also works with $b_n = 0$ on evens and $b_n = n$ on odds (`b` unbounded above, `liminf b = 0`).
- **Junk values:** `0 ≤ b n` ensures `{c | ∀ᶠ n, c ≤ b n}` is nonempty and bounded above by `0`, so `sSup` in `Filter.liminf` does not return a `ConditionallyCompleteLattice` junk value `0` by accident.
- **Coherence:** No coherence warnings reported.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E a b e lam : ℕ → ℝ}` | ruled (plan.md section 7) | Sequence variables for energy, dissipation, step weights, and perturbation in the `project-lemma`. |
| `(hE : ∀ n, 0 ≤ E n)` | ruled (plan.md section 7) | Nonnegativity of energy sequence `E`. |
| `(ha : ∀ n, 0 ≤ a n)` | ruled (plan.md section 7) | Nonnegativity of dissipation sequence `a`. |
| `(hb : ∀ n, 0 ≤ b n)` | ruled (plan.md section 7) | Nonnegativity of residual sequence `b`, making `liminf b ≥ 0`. |
| `(hlam : ∀ n, 0 < lam n)` | ruled (plan.md section 7) | Positivity of weights `lam`. |
| `(h : ∀ n, E (n + 1) + a n + lam n * b n ≤ E n + e n)` | ruled (plan.md section 7) | Quasi-Fejér descent inequality at step `n`. |
| `(hsum : Summable e)` | ruled (plan.md section 7) | Summability of perturbation sequence `e`. |
