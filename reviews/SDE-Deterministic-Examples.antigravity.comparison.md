Verdict: PASS

## Source premises first

From Øksendal, *Stochastic Differential Equations* (6th ed., 6th corrected printing 2013, `MR2001996`), Remarks a) and b) after Theorem 5.2.1 (printed pp. 70–71), (5.2.6) and (5.2.7):

- a) Explosion (5.2.6): $dX_t/dt = X_t^2$, $X_0 = 1$ ($\sigma = 0$, $b(x) = x^2$ fails (5.2.1)) has the unique solution $X_t = \frac{1}{1 - t}$ for $0 \le t < 1$, so no global solution exists.
- b) Non-uniqueness (5.2.7): $dX_t/dt = 3 X_t^{2/3}$, $X_0 = 0$ ($\sigma = 0$, $b(x) = 3 x^{2/3}$ fails (5.2.2) at $x = 0$) has infinitely many solutions: for each $a > 0$, $X_t = 0$ for $t \le a$ and $X_t = (t - a)^3$ for $t > a$.

## Comparison of note and Lean against source

- **Note:** `vault/AnalysisBase/Stochastic/SDE-Deterministic-Examples.md`
- **Challenge:** `Challenges/AnalysisBase/Stochastic/SDEDeterministicExamples.lean`
- **All six target theorems:**
  1. `not_exists_abs_sq_le_mul_one_add_abs`: `¬ ∃ C : ℝ, ∀ x : ℝ, |x ^ 2| ≤ C * (1 + |x|)`.
  2. `hasDerivAt_one_div_one_sub`: `1 / (1 - 0) = 1` and `HasDerivAt (fun s ↦ 1 / (1 - s)) ((1 / (1 - t)) ^ 2) t` for all `t < 1`.
  3. `lt_one_and_eq_one_div_one_sub`: any continuous `X` on `[0, T]` with right derivative `X t ^ 2` on `[0, T)` and `X 0 = 1` satisfies `T < 1` and `X t = 1 / (1 - t)` on `[0, T]`. (Right derivative is the weakest usual reading, so uniqueness is stronger than for `C¹` or integral solutions; for `T < 0` both conclusions are trivially true.)
  4. `not_exists_abs_rpow_two_thirds_sub_le`: `¬ ∃ D : ℝ, ∀ x : ℝ, |3 * |x| ^ (2 / 3 : ℝ) - 3 * |0| ^ (2 / 3 : ℝ)| ≤ D * |x - 0|`.
  5. `hasDerivAt_ite_sub_pow_three`: for every `a > 0`, `X^a 0 = 0` and `HasDerivAt X^a (3 * |X^a t| ^ (2 / 3 : ℝ)) t` for all `t : ℝ`.
  6. `injOn_ite_sub_pow_three`: `InjOn (fun a ↦ X^a) (Ioi 0)` (distinct `a > 0` yield distinct solution functions).
- **No junk values:** Using `|x| ^ (2 / 3 : ℝ)` matches the square of the real cube root for all real `x` (avoiding Lean's `Real.rpow` branch on negative bases), and `X^a t ≥ 0` for all `t ≥ 0`. Using `HasDerivAt` / `HasDerivWithinAt` avoids `deriv` junk values completely.
- **Witnesses and dependencies:** No existential witnesses in conclusions. Note the generated `## Formal status` block displays only the first theorem; the frontmatter `lean:` list and challenge file contain all six.

## Table of binders and hypotheses

Applies per theorem as noted in the Reason column:

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| (no binders) | source | Items 1, 2, 4, 6: closed statements of (5.2.6) and (5.2.7). |
| `{X : ℝ → ℝ}` | source | Item 3: candidate solution of (5.2.6). |
| `{T : ℝ}` | source | Item 3: right endpoint of the interval $[0, T]$. |
| `(hc : ContinuousOn X (Icc 0 T))` | source | Item 3: continuity of the solution on $[0, T]$. |
| `(hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt X (X t ^ 2) (Ici t) t)` | source | Item 3: right derivative equals $X_t^2$ on $[0, T)$ (weakest usual reading of (5.2.6)). |
| `(h0 : X 0 = 1)` | source | Item 3: initial condition $X_0 = 1$. |
| `{a : ℝ}` | source | Item 5: branching time parameter $a$. |
| `(ha : 0 < a)` | source | Item 5: $a > 0$ as stated in (5.2.7). |

## Mechanical warnings

None reported by `mfg.py coherence` for this note.
