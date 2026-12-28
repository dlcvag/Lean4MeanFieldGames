# Audit comparison: `Lipschitz-Domain-Gauss-Green`

Verdict: PASS

## Source reconstruction (before reading note and Lean)

- **Source:** L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition (2015), §5.8, Theorem 5.16 and Remark (p. 236), and §4.3, Theorem 4.6 (p. 156); L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Appendix C.2, Theorem 1 (pp. 711–712).
- **Premises in source:**
  - Bounded open set $\Omega \subseteq \mathbb{R}^{n+1}$ ($n \ge 0$) with Lipschitz boundary $\partial\Omega$ (or $C^1$ boundary in Evans Appendix C.2).
  - Outward unit normal $\nu$ defined $\mathcal{H}^n$-a.e. on $\partial\Omega$.
  - Function $\varphi \in C^1(\mathbb{R}^{n+1})$ (Evans–Gariepy §4.3; compact support is not needed since $\Omega$ is bounded).
- **Conclusion in source:**
  - For every coordinate $i \in \{1, \ldots, n+1\}$ (or every direction $v \in \mathbb{R}^{n+1}$), $\int_\Omega \partial_i \varphi \, dx = \int_{\partial\Omega} \varphi \nu_i \, d\mathcal{H}^n$ (resp. $\int_\Omega D\varphi(x) v \, dx = \int_{\partial\Omega} \varphi(x) \langle \nu(x), v \rangle \, d\mathcal{H}^n(x)$).

## Binder table

Target declarations in `Challenges.AnalysisBase.Domains.LipschitzGaussGreen`:
1. `AnalysisBase.Domains.integral_fderiv_eq_integral_boundaryMeasure`
2. `AnalysisBase.Domains.integral_fderiv_apply_eq_integral_boundaryMeasure`

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | `source` | Ambient dimension $m = n + 1 \ge 1$ of $\mathbb{R}^{n+1}$ with $n$-dimensional boundary. |
| `{Ω : Opens (Ambient (n + 1))}` | `source` | Open set $\Omega \subseteq \mathbb{R}^{n+1}$. |
| `(hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))` | `source` | Boundedness of $\Omega$ (eliminates compact support on $\varphi$). |
| `(hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))` | `source` | Lipschitz boundary $\partial\Omega$ (Evans–Gariepy §5.8 Theorem 5.16 & Remark, §4.3 Theorem 4.6). |
| `{ν : Ambient (n + 1) → Ambient (n + 1)}` | `source` | Outward unit normal vector field $\nu$. |
| `(hν : IsOutwardNormal (Ω : Set (Ambient (n + 1))) ν)` | `source` | Characterization of $\nu$ as the outward unit normal of $\Omega$ (guaranteed to exist by `exists_isOutwardNormal`). |
| `{φ : Ambient (n + 1) → ℝ}`, `(hφ : ContDiff ℝ 1 φ)` | `source` | Test function $\varphi \in C^1(\mathbb{R}^{n+1})$ (Evans–Gariepy §4.3 Theorem 4.6). |
| `(i : Fin (n + 1))` (target 1) / `(v : Ambient (n + 1))` (target 2) | `source` | Coordinate index $i$ / direction vector $v \in \mathbb{R}^{n+1}$. |

## Theorem verdicts (constants and witnesses)

- No existential constants or witnesses in either conclusion; both are exact integral identities (with explicit `IntegrableOn` and `Integrable` clauses in target 1).

## Source vs. note vs. Lean

- **Source against note:** Faithfully cites Evans Appendix C.2 Theorem 1 and Evans–Gariepy §5.8 Theorem 5.16 / §4.3 Theorem 4.6, noting boundedness of $\Omega$ and componentwise/directional form.
- **Note against Lean:** Both `integral_fderiv_eq_integral_boundaryMeasure` and `integral_fderiv_apply_eq_integral_boundaryMeasure` match the note's Statement and `Challenges.AnalysisBase.Domains.LipschitzGaussGreen` verbatim.
- **Vacuity and junk values:** Non-vacuous (e.g., unit ball in $\mathbb{R}^{n+1}$, $\varphi \equiv 1$). `fderiv ℝ φ x` is genuine because `ContDiff ℝ 1 φ`. Integrability of both sides is proved explicitly in target 1 (and by linearity holds for every `v` in target 2), so no Bochner integral falls back to junk `0`.

## Mechanical warnings

`mfg.py coherence` reports `1069 notes, 0 problems` and no warnings for `Lipschitz-Domain-Gauss-Green`.
