# Fidelity audit: `Flow-Invariant-Measure-Closed`

- **Note:** `vault/PDEBase/Control/Flow-Invariant-Measure-Closed.md` (`Flow-Invariant-Measure-Closed`)
- **Lean declaration:** `PDEBase.Control.isClosedMeasure_of_isFlowInvariant` in `Challenges/PDEBase/Control/MatherMeasures.lean:64-71`
- **Challenge:** `Challenges.PDEBase.Control.MatherMeasures`
- **Fingerprint:** `88cf6a03ae0397647a4aaa21de93cc7fbb18cc9c1176bf90e723c7cfe3144d72`
- **Source:** `literature/books/Tran2021/chapter-weakkam.tex`, Lemma 7.17 (lines 665–668; proof lines 671–688), under Chapter 7 standing assumptions `eq: H weak KAM` / `eq: L weak KAM` (lines 17–30)
- **Rulings / findings:** `docs/proposals/TRAN-CH7-STATEMENTS.md` (owner decisions 1 and 3 of 13 December 2026, lines 883, 885) and `paper_registry/Tran2021.toml` (`TRAN-LEM-7-17-INTEGRABILITY`, lines 111–118)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Date:** `2026-12-13`

## Premises first (from source)

1. **Chapter 7 standing assumptions (`eq: H weak KAM` / `eq: L weak KAM`, `chapter-weakkam.tex:17-30`):** $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{vv} L(y, v) \le \theta^{-1} I_n$ for some $\theta > 0$.
2. **Flow-invariant probability measure (`chapter-weakkam.tex:327-333, 667`):** $\mu \in \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$ is flow invariant (`IsFlowInvariant L ↑μ`).
3. **Speed integrability (`TRAN-LEM-7-17-INTEGRABILITY`, owner decision 3):** $\int \lVert v \rVert \, d\mu < \infty$, added because an invariant probability measure need not have finite first velocity moment (e.g., $L(x, v) = \frac12 v^2$, $\mu = \mathrm{Leb}_{\mathbb{T}^1} \otimes \frac{dv}{\pi(1 + v^2)}$), yet integrability is needed both for the holonomic constraint integral to exist and for differentiation under the integral sign.
4. **Conclusion (`chapter-weakkam.tex:667`):** $\mu \in \mathcal{F}$ (`IsClosedMeasure ↑μ`).

## Exact Lean signature

```lean
theorem isClosedMeasure_of_isFlowInvariant {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {μ : MeasureTheory.ProbabilityMeasure (TorusPhase n)}
    (hμ : IsFlowInvariant L (μ : MeasureTheory.Measure (TorusPhase n)))
    (hv : MeasureTheory.Integrable (fun q : TorusPhase n => ‖q.2‖)
      (μ : MeasureTheory.Measure (TorusPhase n))) :
    IsClosedMeasure (μ : MeasureTheory.Measure (TorusPhase n))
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
| `{μ : MeasureTheory.ProbabilityMeasure (TorusPhase n)}` | `source` | Probability measure $\mu \in \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$ (`chapter-weakkam.tex:667`; `TorusPhase n` per owner decision 1, `docs/proposals/TRAN-CH7-STATEMENTS.md:883`). |
| `(hμ : IsFlowInvariant L ↑μ)` | `source` | Flow invariance of $\mu$ (`∀ t : ℝ, MeasurePreserving (torusEulerLagrangeFlow L t) ↑μ ↑μ`, `chapter-weakkam.tex:327-333, 667`). |
| `(hv : MeasureTheory.Integrable (fun q : TorusPhase n => ‖q.2‖) ↑μ)` | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 3; paper_registry/Tran2021.toml, TRAN-LEM-7-17-INTEGRABILITY)` | Speed integrability $\int \lVert v \rVert \, d\mu < \infty$, added by owner decision 3. |

## Evaluation

1. **Constants and witnesses:** None; conclusion is `IsClosedMeasure ↑μ`.
2. **Mathematical truth check:** For any $C^1$ $\mathbb{Z}^n$-periodic $\varphi$, flow invariance makes $t \mapsto \int \varphi(\pi \Phi_t(x, v)) \, d\mu$ constant in $t$, hence derivative $0$ at $t = 0$. Under `IsPeriodicTonelli L θ`, energy conservation gives $\lVert x'(s) \rVert \le \theta^{-1} \lVert v \rVert + C_1$ uniformly in $s \in \mathbb{R}$, so difference quotients are dominated by $\lVert D\varphi \rVert_\infty (\theta^{-1} \lVert v \rVert + C_1) \in L^1(\mu)$ via `hv`. Dominated convergence differentiates under the integral at $t = 0$, giving $\int \langle v, \nabla \varphi(x) \rangle \, d\mu = 0$; combined with `hv`, this yields `IsClosedMeasure ↑μ`. Holds trivially for $n = 0$.
3. **Junk values & vacuity:** Under `IsPeriodicTonelli L θ`, `eulerLagrangeFlow` avoids its fallback and commutes with $\mathbb{Z}^n$-shifts; `hv` guarantees all integrals in `IsClosedMeasure` are genuine. Non-vacuous: for $L(x, v) = \frac12 \lVert v - V \rVert^2$, $\mu = \mathrm{Leb}_{\mathbb{T}^n} \otimes \delta_V$ satisfies all hypotheses and yields $\int_{\mathbb{T}^n} V \cdot D\varphi = 0$.
4. **Note and coherence checks:** `vault/PDEBase/Control/Flow-Invariant-Measure-Closed.md` matches the Lean declaration and documents owner decision 3 and `TRAN-LEM-7-17-INTEGRABILITY`. `python3 tools/mfg.py coherence` reports `1544 notes, 0 problems` and zero warnings.

Verdict: PASS
