# Audit comparison: `Box-Green-First-Identity`

Verdict: PASS

## Source reconstruction

- **Source:** L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Appendix C.2, Theorem 3(ii) (Green's first identity, printed p. 712), adapted to a closed coordinate box $Q = \prod_{i=1}^{n+1} [a_i, b_i] \subseteq \mathbb{R}^{n+1}$.
- **Premises in source:**
  - Dimension $n + 1 \ge 1$ and closed box $Q = \prod_{i=1}^{n+1} [a_i, b_i]$ with $a_i \le b_i$ (box analogue of Evans's bounded open $C^1$ domain $U$).
  - Functions $u, v \in C^2(\bar{U})$ in Evans's shared Theorem 3 header (with only $C^1$ needed for $u$ in part (ii)).
- **Conclusion in source:** $\int_Q \nabla v \cdot \nabla u \, dx = -\int_Q u \Delta v \, dx + \sum_{i=1}^{n+1} \bigl(\int_{Q_i} u\,\partial_i v|_{x_i = b_i}\,dz - \int_{Q_i} u\,\partial_i v|_{x_i = a_i}\,dz\bigr)$.

## Binder table

Target declaration: `AnalysisBase.Domains.box_green_first_identity` in `Challenges.AnalysisBase.Domains.BoxGreen`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n + 1 \ge 1$ of $\mathbb{R}^{n+1}$. |
| `{a b : Fin (n + 1) → ℝ}`, `(hle : a ≤ b)` | source | Lower and upper coordinate endpoints defining the closed box $Q = \prod_i [a_i, b_i]$ (allowing collapsed sides $a_i = b_i$). |
| `{u v : (Fin (n + 1) → ℝ) → ℝ}` | source | Ambient scalar functions $u, v$. |
| `(hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x)` | ruled | Ambient $C^1$ regularity on a neighborhood of `Icc a b`: weakens Evans's $C^2$ header on $u$ to $C^1$ (plan.md section 14; proof sketch below) while using ambient `ContDiffAt` instead of boundary-extension $C^1(\bar{U})$ (satisfies the restricted-statement rule decided 22 November 2026 in plan.md section 7: named in Statement, true as written, explained in Fidelity). |
| `(hv : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 v x)` | ruled | Ambient $C^2$ regularity on a neighborhood of `Icc a b`, restricting Evans's boundary-extension $C^2(\bar{U})$; satisfies the restricted-statement rule decided 22 November 2026 in plan.md section 7 (named in Statement, true as written, explained in Fidelity). |

## Generalization proof sketch

For $u$ of class $C^1$ and $v$ of class $C^2$ on an open neighborhood of `Icc a b`, each partial derivative $\partial_i v$ is of class $C^1$ on that neighborhood. Applying coordinatewise integration by parts on the box to $u$ and $\partial_i v$ yields $\int_Q \partial_i v \, \partial_i u \, dx = -\int_Q u \, \partial_i(\partial_i v) \, dx + \int_{Q_i} u \partial_i v|_{x_i = b_i} - \int_{Q_i} u \partial_i v|_{x_i = a_i}$, and summing over $i$ gives Green's first identity using only $C^1$ regularity of $u$.

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** No existential witnesses or constants are introduced.
- **No junk values or vacuity:** `hu` and `hv` ensure all first derivatives of `u` and first/second derivatives of `v` exist genuinely at every point of `Icc a b` and are continuous on compact boxes, so no fallback derivative or integral defaults occur.
- **Note vs. Lean:** The note's Statement and Fidelity section match `box_green_first_identity` faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `Box-Green-First-Identity`.
