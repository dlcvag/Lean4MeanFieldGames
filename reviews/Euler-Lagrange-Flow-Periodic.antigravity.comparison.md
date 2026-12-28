# Fidelity audit: `Euler-Lagrange-Flow-Periodic`

- **Note:** `vault/PDEBase/Control/Euler-Lagrange-Flow-Periodic.md` (`Euler-Lagrange-Flow-Periodic`)
- **Lean declaration:** `PDEBase.Control.eulerLagrangeFlow_periodic` in `Challenges/PDEBase/Control/EulerLagrangeFlow.lean:70-77`
- **Challenge:** `Challenges.PDEBase.Control.EulerLagrangeFlow`
- **Fingerprint:** `fc0d2bb96b4aa2998a9c141639fe4c5dfe6bb1e262fbe2c961258363af88c06e`
- **Source:** `literature/books/Tran2021/chapter-weakkam.tex`, Euler–Lagrange flow $\Phi_t$ on $\mathbb{T}^n \times \mathbb{R}^n$ (lines 313–324) under Chapter 7 standing assumptions `eq: H weak KAM` / `eq: L weak KAM` (lines 17–30); project lemma listed in `docs/proposals/TRAN-CH7-STATEMENTS.md` (line 869)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Date:** `2026-12-13`

## Premises first (from source)

1. **Chapter 7 standing assumptions (`eq: H weak KAM` / `eq: L weak KAM`, `chapter-weakkam.tex:17-30`):** $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{vv} L(y, v) \le \theta^{-1} I_n$ for some $\theta > 0$.
2. **Euler–Lagrange flow (`chapter-weakkam.tex:314-324`):** Lifted to $\mathbb{R}^n \times \mathbb{R}^n$, $\Phi_t$ commutes with integer lattice translations in position so that the flow descends well-definedly to $\mathbb{T}^n \times \mathbb{R}^n$.

## Exact Lean signature

```lean
theorem eulerLagrangeFlow_periodic {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (k : Fin n → ℤ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    eulerLagrangeFlow L t (z.1 + WithLp.toLp 2 (fun i => (k i : ℝ)), z.2) =
      ((eulerLagrangeFlow L t z).1 + WithLp.toLp 2 (fun i => (k i : ℝ)),
        (eulerLagrangeFlow L t z).2)
```

## Binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n$ of $\mathbb{T}^n \times \mathbb{R}^n$. |
| `{θ : ℝ}` | `standing` | Uniform convexity / Hessian bound constant $\theta$ in `eq: L weak KAM` (`chapter-weakkam.tex:27-28`). |
| `{L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `standing` | Periodic Tonelli Lagrangian $L(y, v)$ in `eq: L weak KAM` (`chapter-weakkam.tex:24-30`). |
| `hL.theta_pos : 0 < θ` | `standing` | Field of `IsPeriodicTonelli L θ`: $\theta > 0$ (`chapter-weakkam.tex:27`). |
| `hL.periodic : ∀ v, IsPeriodic (fun y => L y v)` | `standing` | Field of `IsPeriodicTonelli L θ`: $\mathbb{Z}^n$-periodicity in position (`chapter-weakkam.tex:27`). |
| `hL.contDiff : ContDiff ℝ 2 (Function.uncurry L)` | `standing` | Field of `IsPeriodicTonelli L θ`: $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ (`chapter-weakkam.tex:27`). |
| `hL.hess_lower : ∀ y v w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (L y)) v w w` | `standing` | Field of `IsPeriodicTonelli L θ`: $\theta I_n \le D^2_{vv} L(y, v)$ (`chapter-weakkam.tex:28`). |
| `hL.hess_upper : ∀ y v w, fderiv ℝ (fderiv ℝ (L y)) v w w ≤ θ⁻¹ * ‖w‖ ^ 2` | `standing` | Field of `IsPeriodicTonelli L θ`: $D^2_{vv} L(y, v) \le \theta^{-1} I_n$ (`chapter-weakkam.tex:28`). |
| `(k : Fin n → ℤ)` | `source` | Integer lattice translation $k \in \mathbb{Z}^n$. |
| `(t : ℝ)` | `source` | Flow time $t \in \mathbb{R}$. |
| `(z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))` | `source` | Phase-space point $(x, v) \in \mathbb{R}^n \times \mathbb{R}^n$. |

## Evaluation

1. **Constants and witnesses:** None; direct equivariance identity.
2. **Mathematical truth check:** By `hL.periodic`, $D_x L$ and $D_v L$ are $\mathbb{Z}^n$-periodic in position. If $\gamma$ is the unique global Euler–Lagrange curve through $(x, v)$ (`existsUnique_eulerLagrangeCurve`), then $\tilde\gamma(s) = \gamma(s) + k$ is an Euler–Lagrange curve through $(x + k, v)$ with $\tilde\gamma'(s) = \gamma'(s)$, so uniqueness gives $\Phi_t(x + k, v) = (\gamma(t) + k, \gamma'(t))$. Holds trivially for $n = 0$.
3. **Junk values & vacuity:** Under `IsPeriodicTonelli L θ`, `existsUnique_eulerLagrangeCurve` prevents `eulerLagrangeFlow` from hitting its `else z` fallback. Non-vacuous: for $L(x, v) = \frac12 \lVert v \rVert^2$ ($\theta = 1$), $\Phi_t(x, v) = (x + tv, v)$ is non-trivial and satisfies $\Phi_t(x + k, v) = (x + tv + k, v)$.
4. **Note and coherence checks:** `vault/PDEBase/Control/Euler-Lagrange-Flow-Periodic.md` matches the Lean declaration accurately. `python3 tools/mfg.py coherence` reports `1544 notes, 0 problems` and zero warnings.

Verdict: PASS
