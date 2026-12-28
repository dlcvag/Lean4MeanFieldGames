# Fidelity audit: `Mather-Minimization-Closed-Measures`

- **Note:** `vault/PDEBase/Control/Mather-Minimization-Closed-Measures.md` (`Mather-Minimization-Closed-Measures`)
- **Lean declaration:** `PDEBase.Control.isLeast_integral_closedMeasure` in `Challenges/PDEBase/Control/MatherMeasures.lean:164-171`
- **Challenge:** `Challenges.PDEBase.Control.MatherMeasures`
- **Fingerprint:** `5710aa0f76bb4d4923542660447f971f5fd1c41b4741c7a37053644c4fd764ca`
- **Source:** `literature/books/Tran2021/chapter-weakkam.tex`, Theorem 7.18 (`thm: relaxed problem for H bar at 0`, lines 692–698; proof lines 703–756), under Chapter 7 standing assumptions `eq: H weak KAM` / `eq: L weak KAM` (lines 17–30) and holonomic class $\mathcal{F}$ (lines 656–661)
- **Rulings:** `docs/proposals/TRAN-CH7-STATEMENTS.md` (owner decisions 1, 2, 3, and 4 of 13 December 2026, lines 883–886)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Date:** `2026-12-13`

## Premises first (from source)

1. **Chapter 7 standing assumptions (`eq: H weak KAM` / `eq: L weak KAM`, `chapter-weakkam.tex:17-30`):** $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{pp} H \le \theta^{-1} I_n$ for some $\theta > 0$ (equivalently $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{vv} L \le \theta^{-1} I_n$).
2. **Conclusion (`eq: H bar at 0 Mather m`, `chapter-weakkam.tex:696`):**
   $$\overline{H}(0) = -\min_{\nu \in \mathcal{F}} \int_{\mathbb{T}^n \times \mathbb{R}^n} L(x, v) \, d\nu(x, v),$$
   asserting both that $-\overline{H}(0)$ is a lower bound over holonomic probability measures $\nu \in \mathcal{F}$ and that the minimum is attained.

## Exact Lean signature

```lean
theorem isLeast_integral_closedMeasure {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} (hc : IsCellConstant (hamOfTonelli L) 0 c) :
    IsLeast {r : ℝ | ∃ ν : MeasureTheory.ProbabilityMeasure (TorusPhase n),
      IsClosedMeasure (ν : MeasureTheory.Measure (TorusPhase n)) ∧
        MeasureTheory.Integrable (torusLagrangian L) (ν : MeasureTheory.Measure (TorusPhase n)) ∧
        r = ∫ q, torusLagrangian L q ∂(ν : MeasureTheory.Measure (TorusPhase n))} (-c)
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
| `{c : ℝ}` | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2)` | Effective Hamiltonian constant $c = \overline{H}(0)$ introduced via `IsCellConstant` rather than `effectiveHamiltonian`. |
| `(hc : IsCellConstant (hamOfTonelli L) 0 c)` | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2)` | Existence of a continuous $\mathbb{Z}^n$-periodic cell solution at $c$, which uniquely forces $c = \overline{H}(0)$. |

## Evaluation

1. **Constants and witnesses:** Inside `IsLeast`, the minimizing closed probability measure $\nu$ attaining $-c$ depends on `L` (and `n`), matching $\min_{\nu \in \mathcal{F}}$.
2. **Fidelity and owner rulings:** Uses `IsLeast` per owner decision 4 (capturing both attainment and the lower bound), `TorusPhase n` per owner decision 1, `IsCellConstant` per owner decision 2, and `IsClosedMeasure` (with speed integrability) per owner decision 3. Requiring `Integrable (torusLagrangian L) ↑ν` inside the set excludes infinite-action measures whose Bochner integral would otherwise return Lean's fallback `0` (while under `IsPeriodicTonelli L θ`, $L$ is bounded below with quadratic growth, so finite action implies speed integrability and infinite-action measures cannot lower the infimum).
3. **Mathematical truth & vacuity:** Mathematically true (Theorem 7.18; holds trivially for $n = 0$). Non-vacuous: for $L(x, v) = \frac12 \lVert v \rVert^2$, $c = 0$ and the least value $0$ is attained at $\delta_{([0], 0)}$; non-trivial since closedness prevents point masses with nonzero velocity from attaining strictly lower values of $L(x, v) = \frac12 \lVert v \rVert^2 - Df(x) \cdot v$.
4. **Note and coherence checks:** `vault/PDEBase/Control/Mather-Minimization-Closed-Measures.md` matches the Lean declaration and rulings accurately. `python3 tools/mfg.py coherence` reports `1544 notes, 0 problems` and zero warnings.

Verdict: PASS
