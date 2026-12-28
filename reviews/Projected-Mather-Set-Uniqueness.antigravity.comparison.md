# Fidelity audit: `Projected-Mather-Set-Uniqueness`

- **Note:** `vault/PDEBase/Control/Projected-Mather-Set-Uniqueness.md` (`Projected-Mather-Set-Uniqueness`)
- **Lean declaration:** `PDEBase.Control.eq_of_eqOn_projectedMatherSet` in `Challenges/PDEBase/Control/MatherMeasures.lean:119-127`
- **Challenge:** `Challenges.PDEBase.Control.MatherMeasures`
- **Fingerprint:** `06f36b10da51394db324a60bfe3592263d3178d15969cef5174bfccb38440a98`
- **Source:** `literature/books/Tran2021/chapter-weakkam.tex`, Theorem 7.14 (`thm: Mather set as uniqueness set`, lines 475–480; proof lines 483–510), under Chapter 7 standing assumptions `eq: H weak KAM` / `eq: L weak KAM` (lines 17–30)
- **Rulings:** `docs/proposals/TRAN-CH7-STATEMENTS.md` (owner decisions 1 and 2 of 13 December 2026, lines 883–884)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Date:** `2026-12-13`

## Premises first (from source)

1. **Chapter 7 standing assumptions (`eq: H weak KAM` / `eq: L weak KAM`, `chapter-weakkam.tex:17-30`):** $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{pp} H \le \theta^{-1} I_n$ for some $\theta > 0$ (equivalently $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{vv} L \le \theta^{-1} I_n$).
2. **Cell-problem solutions (`chapter-weakkam.tex:477`):** $u_1, u_2 \in \mathrm{Lip}(\mathbb{T}^n)$ solve `eq: cell weak KAM` for $P = 0$.
3. **Agreement on the projected Mather set (`chapter-weakkam.tex:478`):** $u_1 = u_2$ on $\mathcal{M}_0$.
4. **Conclusion (`chapter-weakkam.tex:479`):** $u_1 = u_2$.

## Exact Lean signature

```lean
theorem eq_of_eqOn_projectedMatherSet {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁_cont : Continuous u₁) (hu₁_per : IsPeriodic u₁)
    (hu₁ : IsCellSolution (hamOfTonelli L) 0 c u₁)
    (hu₂_cont : Continuous u₂) (hu₂_per : IsPeriodic u₂)
    (hu₂ : IsCellSolution (hamOfTonelli L) 0 c u₂)
    (heq : Set.EqOn u₁ u₂ (projectedMatherSet L)) : u₁ = u₂
```

## Binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n$ of $\mathbb{T}^n$. |
| `{θ : ℝ}` | `standing` | Uniform convexity / Hessian bound constant $\theta$ in `eq: L weak KAM` (`chapter-weakkam.tex:27-28`). |
| `{L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `standing` | Periodic Tonelli Lagrangian $L(y, v)$ in `eq: L weak KAM` (`chapter-weakkam.tex:24-30`). |
| `hL.theta_pos : 0 < θ` | `standing` | Field of `IsPeriodicTonelli L θ`: $\theta > 0$ (`chapter-weakkam.tex:27`). |
| `hL.periodic : ∀ v, IsPeriodic (fun y => L y v)` | `standing` | Field of `IsPeriodicTonelli L θ`: $\mathbb{Z}^n$-periodicity in position (`chapter-weakkam.tex:27`). |
| `hL.contDiff : ContDiff ℝ 2 (Function.uncurry L)` | `standing` | Field of `IsPeriodicTonelli L θ`: $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ (`chapter-weakkam.tex:27`). |
| `hL.hess_lower : ∀ y v w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (L y)) v w w` | `standing` | Field of `IsPeriodicTonelli L θ`: $\theta I_n \le D^2_{vv} L(y, v)$ (`chapter-weakkam.tex:28`). |
| `hL.hess_upper : ∀ y v w, fderiv ℝ (fderiv ℝ (L y)) v w w ≤ θ⁻¹ * ‖w‖ ^ 2` | `standing` | Field of `IsPeriodicTonelli L θ`: $D^2_{vv} L(y, v) \le \theta^{-1} I_n$ (`chapter-weakkam.tex:28`). |
| `{c : ℝ}` | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2)` | Effective Hamiltonian constant $c = \overline{H}(0)$, uniquely forced by the given cell solutions. |
| `{u₁ : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | First cell-problem solution $u_1$ (`chapter-weakkam.tex:477`). |
| `{u₂ : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Second cell-problem solution $u_2$ (`chapter-weakkam.tex:477`). |
| `(hu₁_cont : Continuous u₁)` | `source` | Continuity of $u_1$; equivalent to $u_1 \in \mathrm{Lip}(\mathbb{T}^n)$ under `IsPeriodicTonelli L θ` (and strictly weaker as a hypothesis). |
| `(hu₁_per : IsPeriodic u₁)` | `source` | $\mathbb{Z}^n$-periodicity of $u_1$. |
| `(hu₁ : IsCellSolution (hamOfTonelli L) 0 c u₁)` | `source` | $u_1$ solves $H(x, Du_1) = c$ (`chapter-weakkam.tex:477`), forcing $c = \overline{H}(0)$. |
| `(hu₂_cont : Continuous u₂)` | `source` | Continuity of $u_2$; equivalent to $u_2 \in \mathrm{Lip}(\mathbb{T}^n)$ under `IsPeriodicTonelli L θ`. |
| `(hu₂_per : IsPeriodic u₂)` | `source` | $\mathbb{Z}^n$-periodicity of $u_2$. |
| `(hu₂ : IsCellSolution (hamOfTonelli L) 0 c u₂)` | `source` | $u_2$ solves $H(x, Du_2) = c$ (`chapter-weakkam.tex:477`). |
| `(heq : Set.EqOn u₁ u₂ (projectedMatherSet L))` | `source` | $u_1 = u_2$ on $\mathcal{M}_0$ (`chapter-weakkam.tex:478`; lifted per owner decision 1). |

## Evaluation

1. **Constants and witnesses:** None; direct equality `u₁ = u₂`.
2. **Mathematical truth & junk values:** Mathematically true (Theorem 7.14: backward-characteristic calibration + Mather-measure limit gives $u_2 \le u_1$ and symmetrically $u_1 \le u_2$; holds trivially for $n = 0$). No derivative or integral expressions in the conclusion, so no junk-value traps.
3. **Vacuity:** Non-vacuous and non-trivial: for $L(x, v) = \frac12 \lVert v \rVert^2 + V(x)$ with periodic $V \ge 0$ vanishing precisely on $\mathbb{Z}^n$, `projectedMatherSet L` is $\mathbb{Z}^n$, so agreement at lattice points uniquely determines the solution everywhere.
4. **Note and coherence checks:** `vault/PDEBase/Control/Projected-Mather-Set-Uniqueness.md` matches the Lean declaration and rulings accurately. `python3 tools/mfg.py coherence` reports `1544 notes, 0 problems` and zero warnings.

Verdict: PASS
