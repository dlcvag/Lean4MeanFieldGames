# Fidelity audit: `Euler-Lagrange-Flow-Continuous`

- **Note:** `vault/PDEBase/Control/Euler-Lagrange-Flow-Continuous.md` (`Euler-Lagrange-Flow-Continuous`)
- **Lean declaration:** `PDEBase.Control.continuous_eulerLagrangeFlow` in `Challenges/PDEBase/Control/EulerLagrangeFlow.lean:58-63`
- **Challenge:** `Challenges.PDEBase.Control.EulerLagrangeFlow`
- **Fingerprint:** `64ae8a172aa746912f1e7a7c1a6e9cbfa5704e4022125a9a6b22415e1ec61300`
- **Source:** `literature/books/Tran2021/chapter-weakkam.tex`, Euler–Lagrange flow $\Phi_t$ (lines 313–324) under Chapter 7 standing assumptions `eq: H weak KAM` / `eq: L weak KAM` (lines 17–30); project lemma listed in `docs/proposals/TRAN-CH7-STATEMENTS.md` (line 869)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Date:** `2026-12-13`

## Premises first (from source)

1. **Chapter 7 standing assumptions (`eq: H weak KAM` / `eq: L weak KAM`, `chapter-weakkam.tex:17-30`):** $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{vv} L(y, v) \le \theta^{-1} I_n$ for some $\theta > 0$.
2. **Euler–Lagrange flow (`chapter-weakkam.tex:314-324`):** $\Phi_t(x, v) = (x(t), x'(t))$ solves `eq: EL initial value`. This project lemma asserts joint continuity of $(t, x, v) \mapsto \Phi_t(x, v)$ on $\mathbb{R} \times (\mathbb{R}^n \times \mathbb{R}^n)$.

## Exact Lean signature

```lean
theorem continuous_eulerLagrangeFlow {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) :
    Continuous (fun p : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
      eulerLagrangeFlow L p.1 p.2)
```

## Binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n$ of the flow space $\mathbb{R}^n \times \mathbb{R}^n$ (`chapter-weakkam.tex:314-324`). |
| `{θ : ℝ}` | `standing` | Uniform convexity / Hessian bound constant $\theta$ in `eq: L weak KAM` (`chapter-weakkam.tex:27-28`). |
| `{L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `standing` | Periodic Tonelli Lagrangian $L(y, v)$ in `eq: L weak KAM` (`chapter-weakkam.tex:24-30`). |
| `hL.theta_pos : 0 < θ` | `standing` | Field of `IsPeriodicTonelli L θ`: $\theta > 0$ (`chapter-weakkam.tex:27`). |
| `hL.periodic : ∀ v, IsPeriodic (fun y => L y v)` | `standing` | Field of `IsPeriodicTonelli L θ`: $\mathbb{Z}^n$-periodicity in position (`chapter-weakkam.tex:27`). |
| `hL.contDiff : ContDiff ℝ 2 (Function.uncurry L)` | `standing` | Field of `IsPeriodicTonelli L θ`: $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ (`chapter-weakkam.tex:27`). |
| `hL.hess_lower : ∀ y v w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (L y)) v w w` | `standing` | Field of `IsPeriodicTonelli L θ`: $\theta I_n \le D^2_{vv} L(y, v)$ (`chapter-weakkam.tex:28`). |
| `hL.hess_upper : ∀ y v w, fderiv ℝ (fderiv ℝ (L y)) v w w ≤ θ⁻¹ * ‖w‖ ^ 2` | `standing` | Field of `IsPeriodicTonelli L θ`: $D^2_{vv} L(y, v) \le \theta^{-1} I_n$ (`chapter-weakkam.tex:28`). |

## Evaluation

1. **Constants and witnesses:** None; universal joint continuity statement on `ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))`.
2. **Mathematical truth check:** Under `IsPeriodicTonelli L θ`, $(x, v) \mapsto (x, D_v L(x, v))$ is a global $C^1$ diffeomorphism, the Hamiltonian vector field is $C^1$ (locally Lipschitz), and solutions exist globally on $\mathbb{R}$ (`existsUnique_eulerLagrangeCurve`). Grönwall's inequality gives joint continuity of the Hamiltonian flow, and conjugating by the $C^1$ Legendre homeomorphism gives joint continuity of $(t, x, v) \mapsto \Phi_t(x, v)$. Holds trivially for $n = 0$.
3. **Junk values & vacuity:** Under `IsPeriodicTonelli L θ`, `existsUnique_eulerLagrangeCurve` ensures `eulerLagrangeFlow` uses the unique global Euler–Lagrange curve rather than its `else z` fallback. Non-vacuous: for $L(x, v) = \frac12 \lVert v \rVert^2$ ($\theta = 1$), $\Phi_t(x, v) = (x + t v, v)$ is jointly continuous and non-trivial.
4. **Note and coherence checks:** `vault/PDEBase/Control/Euler-Lagrange-Flow-Continuous.md` matches the Lean declaration accurately. `python3 tools/mfg.py coherence` reports `1544 notes, 0 problems` and zero warnings.

Verdict: PASS
