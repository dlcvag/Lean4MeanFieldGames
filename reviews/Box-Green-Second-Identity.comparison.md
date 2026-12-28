# Audit comparison: `Box-Green-Second-Identity`

Verdict: PASS

## Source reconstruction

- **Source:** L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Appendix C.2, Theorem 3(iii) (Green's second identity, printed p. 712), adapted to a closed coordinate box $Q = \prod_{i=1}^{n+1} [a_i, b_i] \subseteq \mathbb{R}^{n+1}$.
- **Premises in source:**
  - Dimension $n + 1 \ge 1$ and closed box $Q = \prod_{i=1}^{n+1} [a_i, b_i]$ with $a_i \le b_i$ (box analogue of Evans's bounded open $C^1$ domain $U$).
  - Functions $u, v \in C^2(\bar{U})$.
- **Conclusion in source:** $\int_Q (u \Delta v - v \Delta u)\,dx = \sum_{i=1}^{n+1} \bigl(\int_{Q_i} (u \partial_i v - v \partial_i u)|_{x_i = b_i}\,dz - \int_{Q_i} (u \partial_i v - v \partial_i u)|_{x_i = a_i}\,dz\bigr)$.

## Binder table

Target declaration: `AnalysisBase.Domains.box_green_second_identity` in `Challenges.AnalysisBase.Domains.BoxGreen`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n + 1 \ge 1$ of $\mathbb{R}^{n+1}$. |
| `{a b : Fin (n + 1) → ℝ}`, `(hle : a ≤ b)` | source | Lower and upper coordinate endpoints defining the closed box $Q = \prod_i [a_i, b_i]$ (allowing collapsed sides $a_i = b_i$). |
| `{u v : (Fin (n + 1) → ℝ) → ℝ}` | source | Ambient scalar functions $u, v$. |
| `(hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 u x)` | ruled | Ambient $C^2$ regularity on a neighborhood of `Icc a b`, restricting Evans's boundary-extension $C^2(\bar{U})$; satisfies the restricted-statement rule decided 22 November 2026 in plan.md section 7 (named in Statement, true as written, explained in Fidelity). |
| `(hv : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 v x)` | ruled | Ambient $C^2$ regularity on a neighborhood of `Icc a b`, restricting Evans's boundary-extension $C^2(\bar{U})$; satisfies the restricted-statement rule decided 22 November 2026 in plan.md section 7 (named in Statement, true as written, explained in Fidelity). |

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** No existential witnesses or constants are introduced.
- **No junk values or vacuity:** `hu` and `hv` ensure genuine first and second derivatives at every point of `Icc a b` and continuous integrands on compact boxes, so no fallback derivative or integral defaults occur.
- **Note vs. Lean:** The note's Statement and Fidelity section match `box_green_second_identity` faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `Box-Green-Second-Identity`.
