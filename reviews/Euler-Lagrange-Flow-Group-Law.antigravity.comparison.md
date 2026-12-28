# Fidelity audit: `Euler-Lagrange-Flow-Group-Law`

- **Note:** `vault/PDEBase/Control/Euler-Lagrange-Flow-Group-Law.md` (`Euler-Lagrange-Flow-Group-Law`)
- **Lean declaration:** `PDEBase.Control.eulerLagrangeFlow_add` in `Challenges/PDEBase/Control/EulerLagrangeFlow.lean:48-53`
- **Challenge:** `Challenges.PDEBase.Control.EulerLagrangeFlow`
- **Fingerprint:** `0827439df6ee7530e556186cba0d4e5e00091718fac094742bb1188eed03af10`
- **Source:** `literature/books/Tran2021/chapter-weakkam.tex`, Euler–Lagrange flow $\Phi_t$ (lines 320–324) and its group-law use in Theorem 7.9 (lines 389–397), under Chapter 7 standing assumptions `eq: H weak KAM` / `eq: L weak KAM` (lines 17–30); project lemma listed in `docs/proposals/TRAN-CH7-STATEMENTS.md` (line 869)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Date:** `2026-12-13`

## Premises first (from source)

1. **Chapter 7 standing assumptions (`eq: H weak KAM` / `eq: L weak KAM`, `chapter-weakkam.tex:17-30`):** $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{vv} L(y, v) \le \theta^{-1} I_n$ for some $\theta > 0$.
2. **Euler–Lagrange flow (`chapter-weakkam.tex:314-324, 389-397`):** $\Phi_t(x, v) = (x(t), x'(t))$ solves `eq: EL initial value` and satisfies the group law $\Phi_{s + t}(x, v) = \Phi_s(\Phi_t(x, v))$ for all $s, t \in \mathbb{R}$ and $(x, v)$.

## Exact Lean signature

```lean
theorem eulerLagrangeFlow_add {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (s t : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    eulerLagrangeFlow L (s + t) z = eulerLagrangeFlow L s (eulerLagrangeFlow L t z)
```

## Binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n$ of the flow space (`chapter-weakkam.tex:314-324`). |
| `{θ : ℝ}` | `standing` | Uniform convexity / Hessian bound constant $\theta$ in `eq: L weak KAM` (`chapter-weakkam.tex:27-28`). |
| `{L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `standing` | Periodic Tonelli Lagrangian $L(y, v)$ in `eq: L weak KAM` (`chapter-weakkam.tex:24-30`). |
| `hL.theta_pos : 0 < θ` | `standing` | Field of `IsPeriodicTonelli L θ`: $\theta > 0$ (`chapter-weakkam.tex:27`). |
| `hL.periodic : ∀ v, IsPeriodic (fun y => L y v)` | `standing` | Field of `IsPeriodicTonelli L θ`: $\mathbb{Z}^n$-periodicity in position (`chapter-weakkam.tex:27`). |
| `hL.contDiff : ContDiff ℝ 2 (Function.uncurry L)` | `standing` | Field of `IsPeriodicTonelli L θ`: $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ (`chapter-weakkam.tex:27`). |
| `hL.hess_lower : ∀ y v w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (L y)) v w w` | `standing` | Field of `IsPeriodicTonelli L θ`: $\theta I_n \le D^2_{vv} L(y, v)$ (`chapter-weakkam.tex:28`). |
| `hL.hess_upper : ∀ y v w, fderiv ℝ (fderiv ℝ (L y)) v w w ≤ θ⁻¹ * ‖w‖ ^ 2` | `standing` | Field of `IsPeriodicTonelli L θ`: $D^2_{vv} L(y, v) \le \theta^{-1} I_n$ (`chapter-weakkam.tex:28`). |
| `(s : ℝ)` | `source` | Flow time $s \in \mathbb{R}$. |
| `(t : ℝ)` | `source` | Flow time $t \in \mathbb{R}$. |
| `(z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))` | `source` | Phase-space point $(x, v) \in \mathbb{R}^n \times \mathbb{R}^n$. |

## Evaluation

1. **Constants and witnesses:** None; direct identity `eulerLagrangeFlow L (s + t) z = eulerLagrangeFlow L s (eulerLagrangeFlow L t z)`.
2. **Mathematical truth check:** Under `IsPeriodicTonelli L θ`, `existsUnique_eulerLagrangeCurve` provides a unique global Euler–Lagrange curve $\gamma$ with $\gamma(0) = z.1$ and $\gamma'(0) = z.2$. By time-translation invariance of the autonomous Euler–Lagrange equation, $r \mapsto \gamma(r + t)$ is the unique Euler–Lagrange curve through $(\gamma(t), \gamma'(t)) = \Phi_t(z)$, giving $\Phi_s(\Phi_t(z)) = (\gamma(s + t), \gamma'(s + t)) = \Phi_{s + t}(z)$. Holds trivially for $n = 0$.
3. **Junk values & vacuity:** Under `IsPeriodicTonelli L θ`, `existsUnique_eulerLagrangeCurve` ensures `eulerLagrangeFlow` uses the unique global Euler–Lagrange curve rather than its `else z` fallback. Non-vacuous: for $L(x, v) = \frac12 \lVert v \rVert^2$ ($\theta = 1$), $\Phi_t(x, v) = (x + tv, v)$ is non-trivial and satisfies $\Phi_s(\Phi_t(x, v)) = (x + (s + t)v, v) = \Phi_{s + t}(x, v)$.
4. **Note and coherence checks:** `vault/PDEBase/Control/Euler-Lagrange-Flow-Group-Law.md` matches the Lean declaration accurately. `python3 tools/mfg.py coherence` reports `1544 notes, 0 problems` and zero warnings.

Verdict: PASS
