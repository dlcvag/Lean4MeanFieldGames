# Audit comparison: `Cylinder-Poincare-Wirtinger`

Verdict: PASS

Rechecked on 15 December 2026; the statement is unchanged.

## Source reconstruction

- **Source:** Periodic space-time cylinder analogue of L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), §5.8.1, Theorem 1 (p. 290) and H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Comments on Chapter 9, 3(A) (pp. 312–313).
- **Premises in source:**
  - Connected bounded domain (here the space-time cylinder $(0, T) \times \mathbb{T}^d$ with $T > 0$, $d \in \mathbb{N}$).
  - Exponent $1 \le p \le \infty$ (both Evans p. 290 and Brezis pp. 312–313 include $p = \infty$).
  - Sobolev function $u \in W^{1,p}$ (here `u : SobolevGraph d T p`).
- **Conclusion in source:** $\|u - \bar{u}\|_{L^p} \le C(\|u_t\|_{L^p} + \sum_i \|\partial_i u\|_{L^p})$ for all $1 \le p \le \infty$.

## Binder table

Target declaration: `AnalysisBase.Sobolev.cylinder_poincare_wirtinger` in `Challenges.AnalysisBase.Sobolev.CylinderPoincare`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled | Spatial torus dimension $d$ of $\mathbb{T}^d$ in the periodic cylinder setting (`plan.md` section 14; includes $d = 0$). |
| `{T : ℝ}` | ruled | Time horizon $T$ of $(0, T) \times \mathbb{T}^d$ (`plan.md` section 14). |
| `(hT : 0 < T)` | source | Positivity of the time horizon $T > 0$ (ensures $T^{-1}$ in the cylinder mean is nondegenerate). |
| `{p : ℝ≥0∞}` | source | Integrability exponent $p \in [1, \infty]$ of Poincaré–Wirtinger. |
| `[Fact (1 ≤ p)]` | source | Lower bound $1 \le p \le \infty$ of Poincaré–Wirtinger (and typeclass witness required by `SobolevGraph d T p`). |
| `(u : SobolevGraph d T p)` | source | First-order cylinder Sobolev function $u \in W^{1,p}((0, T) \times \mathbb{T}^d)$. |

## Comparison and resolution of earlier objection

- **Resolution of earlier objection:** The previous excess hypothesis `(hp_top : p ≠ ⊤)` has been removed from both `Challenges/AnalysisBase/Sobolev/CylinderPoincare.lean` and `lean/AnalysisBase/Sobolev/CylinderPoincare.lean`. The theorem now covers the full range $1 \le p \le \infty$, matching Evans §5.8.1 Theorem 1 and Brezis Ch. 9 including the $p = \infty$ endpoint.
- **Note vs. Lean/Challenge:** The Lean signature, challenge signature, and note's generated signature match verbatim. The explicit constants `(d + 1)` and `T` are independent of `p` and `u`, and `hT : 0 < T` ensures nondegenerate division by `T`.
- **Coherence warnings:** None reported by `mfg.py coherence` for `Cylinder-Poincare-Wirtinger`.

## Verdict

Theorem verdict: **PASS**. With `(hp_top : p ≠ ⊤)` removed, the statement covers the full sharp range $1 \le p \le \infty$ with no excess hypotheses and faithfully formalizes the space-time Poincaré–Wirtinger inequality on the periodic cylinder.
