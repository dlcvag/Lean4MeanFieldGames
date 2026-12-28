# Audit comparison: `Box-Integration-By-Parts-Zero-Boundary`

Verdict: PASS

## Source reconstruction

- **Source:** Zero-boundary corollary of L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Appendix C.2, Theorem 2, equation (3) (printed p. 712), adapted to a closed coordinate box $B = \prod_{j=1}^{n+1} [a_j, b_j] \subseteq \mathbb{R}^{n+1}$.
- **Premises in source:**
  - Dimension $n + 1 \ge 1$, closed box $B = \prod_{j=1}^{n+1} [a_j, b_j]$ with $a_j \le b_j$, coordinate index $i \in \{1, \dots, n+1\}$.
  - Functions $u, v \in C^1(\bar{U})$, with $u = 0$ on the boundary $\partial B$.
- **Conclusion in source:** $\int_B u \partial_i v \, dx = -\int_B v \partial_i u \, dx$.

## Binder table

Target declaration: `AnalysisBase.Domains.box_integration_by_parts_zero_boundary` in `Challenges.AnalysisBase.Domains.BoxIntegrationByParts`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n + 1 \ge 1$ of $\mathbb{R}^{n+1}$. |
| `{a b : Fin (n + 1) → ℝ}`, `(hle : a ≤ b)` | source | Lower and upper coordinate endpoints defining the closed box $B = \prod_j [a_j, b_j]$ (allowing collapsed sides $a_j = b_j$). |
| `{u v : (Fin (n + 1) → ℝ) → ℝ}` | source | Ambient scalar functions $u, v$. |
| `(hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x)` | ruled | Ambient $C^1$ regularity on a neighborhood of `Icc a b`, restricting Evans's boundary-extension $C^1(\bar{U})$; satisfies the restricted-statement rule decided 22 November 2026 in plan.md section 7 (named in Statement, true as written, explained in Fidelity). |
| `(hv : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 v x)` | ruled | Ambient $C^1$ regularity on a neighborhood of `Icc a b`, restricting Evans's boundary-extension $C^1(\bar{U})$; satisfies the restricted-statement rule decided 22 November 2026 in plan.md section 7 (named in Statement, true as written, explained in Fidelity). |
| `(hu_bdry : ∀ x ∈ frontier (Set.Icc a b), u x = 0)` | source | Zero boundary condition $u = 0$ on $\partial B = \operatorname{frontier}(B)$ eliminating the boundary flux terms. |
| `(i : Fin (n + 1))` | source | Coordinate index $i$ in Evans Theorem 2. |

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** No existential witnesses or constants are introduced.
- **No junk values or vacuity:** `hu` and `hv` ensure genuine first derivatives and continuous integrands on the compact box `Icc a b`, so no fallback derivative or integral defaults occur. Only `u` is required to vanish on `frontier (Set.Icc a b)`.
- **Note vs. Lean:** The note's Statement and Fidelity section match `box_integration_by_parts_zero_boundary` faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `Box-Integration-By-Parts-Zero-Boundary`.
