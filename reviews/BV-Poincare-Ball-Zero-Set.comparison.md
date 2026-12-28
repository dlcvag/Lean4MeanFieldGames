# Audit comparison: `BV-Poincare-Ball-Zero-Set`

Verdict: PASS

Rechecked on 9 December 2026; the statement is unchanged.

## Source reconstruction

- **Source:** L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), §5.6.1, Theorem 5.10(iii) (printed pp. 216–217).
- **Premises in source:**
  - Dimension $d \in \mathbb{N}$ with $d \ge 2$ (for the finite Sobolev conjugate $p = d/(d-1)$).
  - A real number $\alpha$ with $0 < \alpha \le 1$.
  - A function $f \in BV_{\mathrm{loc}}(\mathbb{R}^d)$, a center $x \in \mathbb{R}^d$, and a radius $r > 0$ such that
    $$\frac{\mathcal{L}^d(B(x,r) \cap \{f = 0\})}{\mathcal{L}^d(B(x,r))} \ge \alpha.$$
- **Conclusion in source:** There exists a constant $C_3 > 0$ depending only on $d$ and $\alpha$ (independent of $x, r, f$) such that
  $$\left(\int_{B(x,r)} |f|^{d/(d-1)}\,dy\right)^{(d-1)/d} \le C_3 \|Df\|(B^0(x,r)).$$

## Binder table

Target declaration: `AnalysisBase.BoundedVariation.bv_poincare_ball_zero_set` in `Challenges.AnalysisBase.BoundedVariation.SobolevInequalities`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Ambient Euclidean dimension $d$ of $\mathbb{R}^d$. |
| `(hd : 2 ≤ d)` | source | Dimension restriction $d \ge 2$ for the finite Sobolev conjugate $d/(d-1)$ in Evans–Gariepy §5.6.1 Theorem 5.10(iii). |
| `{α : ℝ}` | source | Zero-set volume fraction $\alpha$ in Theorem 5.10(iii). |
| `(hα_pos : 0 < α)` | source | Lower bound $0 < \alpha$ in Theorem 5.10(iii). |
| `(hα_le : α ≤ 1)` | source | Upper bound $\alpha \le 1$ in Theorem 5.10(iii). |
| `(x : E d)` (inside conclusion) | source | Center of the ball $B(x, r)$ in Theorem 5.10(iii). |
| `{r : ℝ}`, `0 < r` (inside conclusion) | source | Positive radius $r > 0$ of the ball $B(x, r)$ in Theorem 5.10(iii). |
| `{f : E d → ℝ}` (inside conclusion) | source | Ambient real-valued function $f$ in Theorem 5.10(iii). |
| `LocallyIntegrableOn f (ball x r) volume` (inside conclusion) | ruled | Weakens the source's global $f \in BV_{\mathrm{loc}}(\mathbb{R}^d)$ hypothesis to local integrability on the single ball `ball x r`, as permitted by plan.md section 14; see generalization proof sketch below. |
| `variation (ball x r) f < ⊤` (inside conclusion) | ruled | Weakens the source's global $f \in BV_{\mathrm{loc}}(\mathbb{R}^d)$ hypothesis to finite variation on the single ball `ball x r`, as permitted by plan.md section 14; see generalization proof sketch below. |
| `ENNReal.ofReal α * volume (ball x r) ≤ volume (ball x r ∩ {y with f y = 0})` (inside conclusion) | source | Zero-set volume fraction condition from Theorem 5.10(iii), with the positive finite ball volume cleared from the denominator. |

## Generalization proof sketch

Any $f \in BV_{\mathrm{loc}}(\mathbb{R}^d)$ is locally integrable on $\mathbb{R}^d$ (hence `LocallyIntegrableOn f (ball x r) volume`) and has finite variation on the bounded open ball `ball x r` (`variation (ball x r) f < ⊤`). Thus `bv_poincare_ball_zero_set` directly implies Evans–Gariepy Theorem 5.10(iii) (since $\partial B(x,r)$ is Lebesgue-null, norms and volumes on the open and closed balls agree). Conversely, the generalized statement is true because the pairwise oscillation estimate $\int_{B(x,r)} \|f - f(z)\|_{L^p(B(x,r))}\,dz \le C(d)\,\mathcal{L}^d(B(x,r))\,V_{B(x,r)}(f)$ holds purely from local integrability and finite variation on `ball x r`; restricting the $z$-integral to $Z = B(x,r) \cap \{f = 0\}$ gives $\mathcal{L}^d(Z)\|f\|_{L^p(B(x,r))} \le C(d)\,\mathcal{L}^d(B(x,r))\,V_{B(x,r)}(f)$, and dividing by $\alpha\,\mathcal{L}^d(B(x,r))$ yields the result with $C_3 = C(d)/\alpha$.

## Theorem structure, witnesses, and vacuity check

- **Constant dependence:** `∃ C₃ : ℝ, 0 < C₃ ∧ ∀ x r f, ...` places `C₃` outside `x`, `r`, and `f`, so `C₃` depends only on `d` and `α`, matching Evans–Gariepy Theorem 5.10(iii).
- **No junk values or vacuity:**
  - Since `2 ≤ d`, `(d : ℝ≥0∞) / ((d : ℝ≥0∞) - 1)` is the exact `ℝ≥0∞` representation of $d/(d-1)$.
  - `eLpNorm` is `ℝ≥0∞`-valued (no junk `0` on non-integrable functions).
  - `LocallyIntegrableOn f (ball x r) volume` ensures honest divergence integrals in `variation (ball x r) f` and a.e. measurability of `{y | f y = 0}` inside `ball x r`.
- **Note vs. Lean:** The note's Statement and Fidelity section match `bv_poincare_ball_zero_set` faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `BV-Poincare-Ball-Zero-Set`.
