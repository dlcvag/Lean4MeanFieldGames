# Audit comparison: `BV-Poincare-Ball`

Verdict: PASS

Rechecked on 9 December 2026; the statement is unchanged.

## Source reconstruction

- **Source:** L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), §5.6.1, Theorem 5.10(ii) (printed pp. 216–217).
- **Premises in source:**
  - Dimension $d \in \mathbb{N}$ with $d \ge 2$ (inherited from the $W^{1,1}$ Sobolev inequality Theorem 4.8 so that $p = d/(d-1) < \infty$).
  - A function $f \in BV_{\mathrm{loc}}(\mathbb{R}^d)$, a center $x \in \mathbb{R}^d$, and a radius $r > 0$.
- **Conclusion in source:** There exists a constant $C_2 > 0$ depending only on the dimension $d$ (independent of $x, r, f$) such that
  $$\left(\int_{B(x,r)} |f - (f)_{x,r}|^{d/(d-1)}\,dy\right)^{(d-1)/d} \le C_2 \|Df\|(B^0(x,r)),$$
  where $(f)_{x,r} = \frac{1}{\mathcal{L}^d(B(x,r))} \int_{B(x,r)} f\,dz$ and $B^0(x,r)$ is the open ball of center $x$ and radius $r$.

## Binder table

Target declaration: `AnalysisBase.BoundedVariation.bv_poincare_ball` in `Challenges.AnalysisBase.BoundedVariation.SobolevInequalities`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Ambient Euclidean dimension $d$ of $\mathbb{R}^d$. |
| `(hd : 2 ≤ d)` | source | Dimension restriction $d \ge 2$ for the finite Sobolev conjugate $d/(d-1)$ in Evans–Gariepy §5.6.1 Theorem 5.10(ii). |
| `(x : E d)` (inside conclusion) | source | Center of the ball $B(x, r)$ in Theorem 5.10(ii). |
| `{r : ℝ}`, `0 < r` (inside conclusion) | source | Positive radius $r > 0$ of the ball $B(x, r)$ in Theorem 5.10(ii). |
| `{f : E d → ℝ}` (inside conclusion) | source | Ambient real-valued function $f$ in Theorem 5.10(ii). |
| `LocallyIntegrableOn f (ball x r) volume` (inside conclusion) | ruled | Weakens the source's global $f \in BV_{\mathrm{loc}}(\mathbb{R}^d)$ hypothesis to local integrability on the single ball `ball x r`, as permitted by plan.md section 14; see generalization proof sketch below. |
| `variation (ball x r) f < ⊤` (inside conclusion) | ruled | Weakens the source's global $f \in BV_{\mathrm{loc}}(\mathbb{R}^d)$ hypothesis to finite variation on the single ball `ball x r`, as permitted by plan.md section 14; see generalization proof sketch below. |

## Generalization proof sketch

Any $f \in BV_{\mathrm{loc}}(\mathbb{R}^d)$ is locally integrable on $\mathbb{R}^d$ (hence `LocallyIntegrableOn f (ball x r) volume`) and has finite variation on the bounded open set `ball x r` (since `closedBall x r` is compact in $\mathbb{R}^d$, so `variation (ball x r) f < ⊤`). Thus `bv_poincare_ball` immediately implies Evans–Gariepy Theorem 5.10(ii) (noting that the sphere $\partial B(x,r)$ has Lebesgue measure zero, so the $L^{d/(d-1)}$ norm and average on `ball x r` agree with those on `closedBall x r`). Conversely, the generalized statement is true because the proof works purely inside `ball x r` by mollifying on concentric smaller balls `ball x ρ` ($\rho < r$) and passing to the limit as $\rho \uparrow r$.

## Theorem structure, witnesses, and vacuity check

- **Constant dependence:** `∃ C₂ : ℝ, 0 < C₂ ∧ ∀ x r f, ...` places `C₂` outside the quantifiers for `x`, `r`, and `f`, so `C₂` depends only on `d`, matching the scale-invariant dimensional constant of Evans–Gariepy Theorem 5.10(ii).
- **No junk values or vacuity:**
  - Since `2 ≤ d`, `(d : ℝ≥0∞) - 1` is finite and nonzero, so `(d : ℝ≥0∞) / ((d : ℝ≥0∞) - 1)` is the exact `ℝ≥0∞` value of $d/(d-1)$.
  - `IntegrableOn f (ball x r) volume` is explicitly concluded, and `0 < r` ensures `0 < volume (ball x r) < ⊤`, so the set average `⨍ z in ball x r, f z` is the genuine normalized integral and not a junk `0`.
  - `LocallyIntegrableOn f (ball x r) volume` ensures `f * div φ.val` is integrable on `ball x r` for every compactly supported `φ : UnitField d (ball x r)`, so `variation (ball x r) f` has no junk integrals.
- **Note vs. Lean:** The note's Statement and Fidelity section match `bv_poincare_ball` faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `BV-Poincare-Ball`.
