# Audit comparison: `Box-Gauss-Green`

Verdict: PASS

## Source reconstruction

- **Source:** L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Appendix C.2, Theorem 1(ii), equation (2) (printed p. 712), adapted to a closed coordinate box $B = \prod_{j=1}^{n+1} [a_j, b_j] \subseteq \mathbb{R}^{n+1}$.
- **Premises in source:**
  - Dimension $n + 1 \ge 1$ and closed coordinate box $B = \prod_{j=1}^{n+1} [a_j, b_j]$ with $a_j \le b_j$ (replacing Evans's bounded open $C^1$ domain $U$ with its box analogue).
  - A $C^1$ vector field $F$ on $\bar{U}$ (in Evans Appendix A, p. 702: $C^1$ on $U$ with continuous extension of $F$ and $DF$ to $\bar{U}$).
- **Conclusion in source:** $\int_B \operatorname{div} F(x)\,dx = \sum_{i=1}^{n+1} \bigl(\int_{\widehat B_i} F_i(\iota_i^{b_i}(x'))\,dx' - \int_{\widehat B_i} F_i(\iota_i^{a_i}(x'))\,dx'\bigr)$.

## Binder table

Target declaration: `AnalysisBase.Domains.box_gauss_green` in `Challenges.AnalysisBase.Domains.BoxIntegrationByParts`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n + 1 \ge 1$ of $\mathbb{R}^{n+1}$. |
| `{a b : Fin (n + 1) → ℝ}`, `(hle : a ≤ b)` | source | Lower and upper coordinate endpoints defining the closed box $B = \prod_{j} [a_j, b_j]$ (allowing collapsed sides $a_j = b_j$). |
| `{F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}` | source | Ambient vector field $F$. |
| `(hF : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 F x)` | ruled | Ambient $C^1$ regularity on an open neighborhood of the closed box `Icc a b`, slightly restricting Evans's $C^1(\bar{U})$ continuous-extension definition; satisfies the restricted-statement rule decided 22 November 2026 in plan.md section 7 (explicitly stated in Statement, true as written, and Fidelity compares it against Evans's $C^1(\bar{U})$). |

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** No existential witnesses or constants are introduced.
- **No junk values or vacuity:** `hF` guarantees `F` is differentiable at every point of `Icc a b` with continuous Fréchet derivative, so `fderiv ℝ F x` is genuine and both the volume integrand and every face integrand are continuous on compact sets and therefore genuinely integrable.
- **Note vs. Lean:** The note's Statement and Fidelity section match `box_gauss_green` faithfully, including the explicit box-analogue framing and the distinction between Evans's $C^1(\bar{U})$ and ambient `ContDiffAt ℝ 1` on `Icc a b`.

## Coherence warnings

None reported by `mfg.py coherence` for `Box-Gauss-Green`.
