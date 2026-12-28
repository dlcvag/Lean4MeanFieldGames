Verdict: PASS

# Fidelity Audit: `Relative-Entropy-Pointwise-Basic-Bounds`

- **Note:** `vault/PDEBase/FokkerPlanck/Relative-Entropy-Pointwise-Basic-Bounds.md`
- **Lean declarations:** `PDEBase.FokkerPlanck.relEnt_nonneg`, `PDEBase.FokkerPlanck.sq_sqrt_sub_le_relEnt`, `PDEBase.FokkerPlanck.quarter_le_relEnt_of_gt_four_mul`
- **Challenge:** `Challenges/PDEBase/FokkerPlanck/RelativeEntropyPointwise.lean`
- **Source:** None (tagged `project-lemma`; no printed source is cited).

## Premises first

No printed source is cited. From the note's statement:

Write $h(r \mid m) = r \log(r / m) - r + m$. For all $r, m > 0$:

1. $h(r \mid m) \ge 0$;
2. $(\sqrt{r} - \sqrt{m})^2 \le h(r \mid m)$;
3. if moreover $r > 4m$, then $\tfrac{1}{4} r \le h(r \mid m)$ (and hence $m/4 \le h(r \mid m)$).

## Binder and hypothesis table

Covers all three theorems: (1) `relEnt_nonneg`, (2) `sq_sqrt_sub_le_relEnt`, and (3) `quarter_le_relEnt_of_gt_four_mul`.

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{r m : ℝ}` | source | Arguments of $h(r \mid m)$ (all three). |
| `(hr : 0 < r)` | source | Positivity $r > 0$ ((1)–(2); implied by `hm` and `hgt` in (3)). |
| `(hm : 0 < m)` | source | Positivity $m > 0$ (all three; also avoids division by zero in `r / m`). |
| `(hgt : 4 * m < r)` | source | Threshold $r > 4m$ ((3) only). |

## Proof sketch (project lemma, `plan.md` §7)

Put $u = r / m > 0$, so $h(r \mid m) = m (u \log u - u + 1)$.

1. **Nonnegativity:** Using $\log(1/u) \le 1/u - 1$, multiply by $u > 0$ to get $-\log u \le 1 - u$, i.e., $u \log u - u + 1 \ge 0$. Multiply by $m > 0$.
2. **Hellinger bound:** Put $t = \sqrt{u} > 0$, so $u = t^2$ and $\log u = 2 \log t$. Then
   $$h(r \mid m) - (\sqrt{r} - \sqrt{m})^2 = m\bigl((t^2 \cdot 2\log t - t^2 + 1) - (t - 1)^2\bigr) = 2 m (t^2 \log t - t^2 + t) = 2 m t (t \log t - t + 1) \ge 0$$
   by (1) applied to $(t, 1)$.
3. **Linear lower bound:** From $m > 0$ and $r > 4m$, we have $u = r/m > 4 > 0$, hence $\log u > \log 4$. Since $e < 2.8$, we check $e^5 < (2.8)^5 = 172.10368 < 256 = 4^4$, so $\log 4 > 5/4$. Therefore
   $$h(r \mid m) = r \Bigl(\log u - 1 + \frac{1}{u}\Bigr) > r \Bigl(\frac{5}{4} - 1 + 0\Bigr) = \frac{1}{4} r.$$

## Detailed comparison

1. **Quantifiers and types:** Exact match between note and Lean for all three theorems. Note that in (3), `r > 0` follows automatically from `hm : 0 < m` and `hgt : 4 * m < r`.
2. **Edge cases and junk values:** `m > 0` and `r > 0` ensure `r / m > 0`, so neither `r / m`, `Real.log (r / m)`, nor `Real.sqrt` hits a singularity or junk value.
3. **Constants and witnesses:** Explicit constant `1 / 4` in (3).
4. **Vacuity and fidelity:** Non-vacuous (e.g., $r = m = 1$ for (1)–(2); $r = 5, m = 1$ for (3)). The note's `## Fidelity` section plainly states that it is a project lemma with no printed source.
