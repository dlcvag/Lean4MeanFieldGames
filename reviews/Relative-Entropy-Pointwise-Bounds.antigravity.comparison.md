Verdict: PASS

# Fidelity Audit: `Relative-Entropy-Pointwise-Bounds`

- **Note:** `vault/PDEBase/FokkerPlanck/Relative-Entropy-Pointwise-Bounds.md`
- **Lean declarations:** `PDEBase.FokkerPlanck.abs_mul_diff_le_relEnt_right`, `PDEBase.FokkerPlanck.abs_mul_diff_le_relEnt_left`
- **Challenge:** `Challenges/PDEBase/FokkerPlanck/RelativeEntropyPointwise.lean`
- **Source:** None (tagged `project-lemma`; no printed source is cited).

## Premises first

No printed source is cited. From the note's statement:

Write $h(r \mid m) = r \log(r / m) - r + m$. Let $r, m, s, \mu, M > 0$ with $m \le M$ and $\mu \le M$.

- If $s \le M$, then $\lvert r - m \rvert \lvert s - \mu \rvert \le 4 M (h(r \mid m) + h(s \mid \mu))$ (`abs_mul_diff_le_relEnt_right`).
- If $r \le M$, then $\lvert r - m \rvert \lvert s - \mu \rvert \le 4 M (h(r \mid m) + h(s \mid \mu))$ (`abs_mul_diff_le_relEnt_left`).

## Binder and hypothesis table

Covers both `abs_mul_diff_le_relEnt_right` and `abs_mul_diff_le_relEnt_left`.

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{r m s μ M : ℝ}` | source | Density values and upper bound $M$ (both theorems). |
| `(hr : 0 < r)` | source | Positivity $r > 0$ (both). |
| `(hm : 0 < m)` | source | Positivity $m > 0$ (both; avoids division by zero in `r / m`). |
| `(hs : 0 < s)` | source | Positivity $s > 0$ (both). |
| `(hμ : 0 < μ)` | source | Positivity $\mu > 0$ (both; avoids division by zero in `s / μ`). |
| `(hM : 0 < M)` | source | Positivity $M > 0$ (both). |
| `(hmM : m ≤ M)` | source | Upper bound $m \le M$ (both). |
| `(hμM : μ ≤ M)` | source | Upper bound $\mu \le M$ (both). |
| `(hsM : s ≤ M)` | source | Upper bound $s \le M$ (`abs_mul_diff_le_relEnt_right` only). |
| `(hrM : r ≤ M)` | source | Upper bound $r \le M$ (`abs_mul_diff_le_relEnt_left` only). |

## Proof sketch (project lemma, `plan.md` §7)

For `abs_mul_diff_le_relEnt_right` ($m, \mu, s \le M$):

- **Case $r \le 4M$:** Factor $\lvert r - m \rvert = (\sqrt{r} + \sqrt{m})\lvert \sqrt{r} - \sqrt{m} \rvert \le 3\sqrt{M}\lvert \sqrt{r} - \sqrt{m} \rvert$ and $\lvert s - \mu \rvert = (\sqrt{s} + \sqrt{\mu})\lvert \sqrt{s} - \sqrt{\mu} \rvert \le 2\sqrt{M}\lvert \sqrt{s} - \sqrt{\mu} \rvert$. Multiply and apply AM–GM:
  $$\lvert r - m \rvert \lvert s - \mu \rvert \le 6 M \lvert \sqrt{r} - \sqrt{m} \rvert \lvert \sqrt{s} - \sqrt{\mu} \rvert \le 3 M \bigl((\sqrt{r} - \sqrt{m})^2 + (\sqrt{s} - \sqrt{\mu})^2\bigr) \le 4 M \bigl(h(r \mid m) + h(s \mid \mu)\bigr)$$
  using `sq_sqrt_sub_le_relEnt` and nonnegativity of $h$.
- **Case $r > 4M$:** Since $m \le M$, we have $r > 4m > 0$, so $\lvert r - m \rvert = r - m \le r$ and $\lvert s - \mu \rvert \le \max(s, \mu) \le M$ (since $0 < s, \mu \le M$). By `quarter_le_relEnt_of_gt_four_mul` and `relEnt_nonneg`,
  $$\lvert r - m \rvert \lvert s - \mu \rvert \le r M = 4 M \cdot \frac{r}{4} \le 4 M\,h(r \mid m) \le 4 M \bigl(h(r \mid m) + h(s \mid \mu)\bigr).$$

`abs_mul_diff_le_relEnt_left` follows immediately by swapping $(r, m)$ and $(s, \mu)$.

## Detailed comparison

1. **Quantifiers and types:** Exact match between note and Lean for both theorems.
2. **Edge cases and junk values:** All five variables are strictly positive, so `r / m > 0`, `s / μ > 0`, and neither division nor `Real.log` hits a singularity or junk value.
3. **Constants and witnesses:** Explicit constant `4 * M` depending only on `M`.
4. **Vacuity and fidelity:** Non-vacuous (e.g., all variables equal to `1`). The note's `## Fidelity` section plainly states that it is a project lemma with no printed source.
