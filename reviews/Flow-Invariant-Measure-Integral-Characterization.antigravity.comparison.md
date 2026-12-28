# Fidelity audit: `Flow-Invariant-Measure-Integral-Characterization`

- **Note:** `vault/PDEBase/Control/Flow-Invariant-Measure-Integral-Characterization.md` (`Flow-Invariant-Measure-Integral-Characterization`)
- **Lean declaration:** `PDEBase.Control.isFlowInvariant_iff_integral` in `Challenges/PDEBase/Control/MatherMeasures.lean:51-57`
- **Challenge:** `Challenges.PDEBase.Control.MatherMeasures`
- **Fingerprint:** `b6ad5dfd1f5abe79b4269b93777199dd89f7739399154821e7d92dbbe403449b`
- **Source:** `literature/books/Tran2021/chapter-weakkam.tex`, Definition 7.8 (`def: flow invariant`, lines 327–333) under Chapter 7 standing assumptions `eq: H weak KAM` / `eq: L weak KAM` (lines 17–30); project lemma listed in `docs/proposals/TRAN-CH7-STATEMENTS.md` (line 869)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Date:** `2026-12-13`

## Premises first (from source)

1. **Chapter 7 standing assumptions (`eq: H weak KAM` / `eq: L weak KAM`, `chapter-weakkam.tex:17-30`):** $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{vv} L(y, v) \le \theta^{-1} I_n$ for some $\theta > 0$.
2. **Definition 7.8 (`chapter-weakkam.tex:327-333`):** A Radon probability measure $\mu \in \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$ is flow invariant if $\int_{\mathbb{T}^n \times \mathbb{R}^n} \psi(\Phi_t(x, v)) \, d\mu(x, v) = \int_{\mathbb{T}^n \times \mathbb{R}^n} \psi(x, v) \, d\mu(x, v)$ for every bounded continuous $\psi$ (and every $t \in \mathbb{R}$).
3. This project lemma links `IsFlowInvariant L μ` (every time-$t$ map `torusEulerLagrangeFlow L t` is `MeasurePreserving`) with Tran's integral test, generalized from probability measures to finite Borel measures (`IsFiniteMeasure μ`).

## Exact Lean signature

```lean
theorem isFlowInvariant_iff_integral {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (μ : MeasureTheory.Measure (TorusPhase n))
    [MeasureTheory.IsFiniteMeasure μ] :
    IsFlowInvariant L μ ↔ ∀ (t : ℝ) (ψ : TorusPhase n →ᵇ ℝ),
      ∫ q, ψ (torusEulerLagrangeFlow L t q) ∂μ = ∫ q, ψ q ∂μ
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
| `(μ : MeasureTheory.Measure (TorusPhase n))` | `source` | Borel measure on $\mathbb{T}^n \times \mathbb{R}^n$ (`TorusPhase n` per owner decision 1, `docs/proposals/TRAN-CH7-STATEMENTS.md:883`). |
| `[MeasureTheory.IsFiniteMeasure μ]` | `ruled (plan.md, section 14)` | Strict generalization of Tran's probability measure in Definition 7.8 to any finite Borel measure on `TorusPhase n`, verified by the proof sketch below. |

## Evaluation

1. **Constants and witnesses:** None; iff equivalence.
2. **Proof sketch verifying generalization to finite Borel measures:** Under `IsPeriodicTonelli L θ`, `torusEulerLagrangeFlow L t` is continuous (hence Borel measurable) on the metric space `TorusPhase n` by `continuous_eulerLagrangeFlow` and `eulerLagrangeFlow_periodic`. ($\Rightarrow$) If `MeasurePreserving (torusEulerLagrangeFlow L t) μ μ`, change of variables gives `∫ q, ψ (torusEulerLagrangeFlow L t q) ∂μ = ∫ q, ψ q ∂μ` for every bounded continuous $\psi$. ($\Leftarrow$) For each $t \in \mathbb{R}$, the pushforward $\nu_t := \mu.\mathrm{map}(\Phi_t)$ is a finite Borel measure on `TorusPhase n` satisfying $\int \psi \, d\nu_t = \int \psi \circ \Phi_t \, d\mu = \int \psi \, d\mu$ for all bounded continuous $\psi$. Approximating the indicator of any closed set $F$ monotonically from above by bounded continuous functions $\max(0, 1 - k \, d(\cdot, F))$ yields $\nu_t(F) = \mu(F)$ for all closed sets $F$, hence $\nu_t = \mu$ on Borel sets by $\pi$-$\lambda$, giving `MeasurePreserving (torusEulerLagrangeFlow L t) μ μ`. Holds trivially for $n = 0$.
3. **Junk values & vacuity:** Since $\psi$ is bounded continuous, $\Phi_t$ is continuous, and $\mu$ is finite, both integrals are genuine Bochner integrals everywhere (never falling back to `0`). Non-vacuous and non-trivial: for $L(x, v) = \frac12 \lVert v \rVert^2$, $\delta_{([0], 0)}$ satisfies both sides, whereas for $n \ge 1$, $\delta_{([0], e_1)}$ fails both sides.
4. **Note and coherence checks:** `vault/PDEBase/Control/Flow-Invariant-Measure-Integral-Characterization.md` matches the Lean declaration accurately. `python3 tools/mfg.py coherence` reports `1544 notes, 0 problems` and zero warnings.

Verdict: PASS
