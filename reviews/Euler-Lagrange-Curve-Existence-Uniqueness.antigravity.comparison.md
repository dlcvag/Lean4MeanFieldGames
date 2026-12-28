# Fidelity audit: `Euler-Lagrange-Curve-Existence-Uniqueness`

- **Note:** `vault/PDEBase/Control/Euler-Lagrange-Curve-Existence-Uniqueness.md` (`Euler-Lagrange-Curve-Existence-Uniqueness`)
- **Lean declaration:** `PDEBase.Control.existsUnique_eulerLagrangeCurve` in `Challenges/PDEBase/Control/EulerLagrangeFlow.lean:38-43`
- **Challenge:** `Challenges.PDEBase.Control.EulerLagrangeFlow`
- **Fingerprint:** `963c7c8b14965d7150f519a9b93667d7962905608b6eaaedb5d21d1b5655a5f0`
- **Source:** `literature/books/Tran2021/chapter-weakkam.tex`, Euler–Lagrange initial-value problem `eq: EL initial value` and flow $\Phi_t$ (lines 313–324) under Chapter 7 standing assumptions `eq: H weak KAM` / `eq: L weak KAM` (lines 17–30); project lemma placed first in batch C by `docs/proposals/TRAN-CH7-STATEMENTS.md` (lines 869, 876–877, 893)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Date:** `2026-12-13`

## Premises first (from source)

1. **Chapter 7 standing assumptions (`eq: H weak KAM` / `eq: L weak KAM`, `chapter-weakkam.tex:17-30`):** $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{vv} L(y, v) \le \theta^{-1} I_n$ for some $\theta > 0$.
2. **Initial-value problem `eq: EL initial value` (`chapter-weakkam.tex:314-324`):**
   $$\begin{cases} \frac{d}{dt}\left(D_v L(x(t), x'(t))\right) = D_x L(x(t), x'(t)), \\ x(0) = x, \quad x'(0) = v. \end{cases}$$
   Tran defines the global flow map $\Phi_t(x, v) = (x(t), v(t))$ for all $t \in \mathbb{R}$ and $(x, v)$, implicitly assuming global existence and uniqueness of solutions to `eq: EL initial value`.

## Exact Lean signature

```lean
theorem existsUnique_eulerLagrangeCurve {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    ∃! γ : ℝ → EuclideanSpace ℝ (Fin n),
      IsEulerLagrangeCurve L γ ∧ γ 0 = z.1 ∧ deriv γ 0 = z.2
```

## Binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n$ of `eq: EL initial value` (`chapter-weakkam.tex:314-324`). |
| `{θ : ℝ}` | `standing` | Uniform convexity / Hessian bound constant $\theta$ in `eq: L weak KAM` (`chapter-weakkam.tex:27-28`). |
| `{L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `standing` | Periodic Tonelli Lagrangian $L(y, v)$ in `eq: L weak KAM` (`chapter-weakkam.tex:24-30`). |
| `hL.theta_pos : 0 < θ` | `standing` | Field of `IsPeriodicTonelli L θ`: $\theta > 0$ (`chapter-weakkam.tex:27`). |
| `hL.periodic : ∀ v, IsPeriodic (fun y => L y v)` | `standing` | Field of `IsPeriodicTonelli L θ`: $\mathbb{Z}^n$-periodicity in position (`chapter-weakkam.tex:27`). |
| `hL.contDiff : ContDiff ℝ 2 (Function.uncurry L)` | `standing` | Field of `IsPeriodicTonelli L θ`: $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ (`chapter-weakkam.tex:27`). |
| `hL.hess_lower : ∀ y v w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (L y)) v w w` | `standing` | Field of `IsPeriodicTonelli L θ`: $\theta I_n \le D^2_{vv} L(y, v)$ (`chapter-weakkam.tex:28`). |
| `hL.hess_upper : ∀ y v w, fderiv ℝ (fderiv ℝ (L y)) v w w ≤ θ⁻¹ * ‖w‖ ^ 2` | `standing` | Field of `IsPeriodicTonelli L θ`: $D^2_{vv} L(y, v) \le \theta^{-1} I_n$ (`chapter-weakkam.tex:28`). |
| `(z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))` | `source` | Initial condition $(x, v) = (\gamma(0), \gamma'(0))$ of `eq: EL initial value` (`chapter-weakkam.tex:317`). |

## Evaluation

1. **Constants and witnesses:** The unique witness `γ : ℝ → EuclideanSpace ℝ (Fin n)` depends on `L` and `z = (x, v)`, matching `eq: EL initial value`.
2. **Mathematical truth check (including $C^2$ sufficiency):** Under `IsPeriodicTonelli L θ`, $(x, v) \mapsto (x, D_v L(x, v))$ is a global $C^1$ diffeomorphism (its Jacobian has invertible lower-right block $D^2_{vv} L \ge \theta I_n$), so its inverse $(x, p) \mapsto (x, \mathrm{velOfMom}(L, x, p))$ is $C^1$; hence the Hamiltonian vector field $(x, p) \mapsto (\mathrm{velOfMom}(L, x, p), D_x L(x, \mathrm{velOfMom}(L, x, p)))$ is $C^1$ (locally Lipschitz) even when $L$ is only $C^2$. A $C^1$ curve satisfies `IsEulerLagrangeCurve L γ` if and only if $(\gamma, D_v L(\gamma, \gamma'))$ solves this Hamiltonian ODE. Conservation of energy $H(\gamma(t), p(t)) = H(x, D_v L(x, v))$ together with uniform quadratic growth of $H$ bounds $\lVert p(t) \rVert$ and $\lVert \gamma'(t) \rVert$ globally, ruling out finite-time blowup and yielding global existence and uniqueness on $\mathbb{R}$. Holds trivially for $n = 0$.
3. **Junk values & vacuity:** `ContDiff ℝ 1 γ` guarantees `deriv γ` is genuine everywhere, and `ContDiff ℝ 2 (Function.uncurry L)` guarantees `DvL L` and `DxL L` are genuine everywhere. Non-vacuous: for $L(x, v) = \frac12 \lVert v \rVert^2$ ($\theta = 1$), $\gamma(t) = x + t v$ is the unique global solution.
4. **Note and coherence checks:** `vault/PDEBase/Control/Euler-Lagrange-Curve-Existence-Uniqueness.md` matches the Lean declaration and documents its role as a project lemma for `eq: EL initial value`. `python3 tools/mfg.py coherence` reports `1544 notes, 0 problems` and zero warnings.

Verdict: PASS
