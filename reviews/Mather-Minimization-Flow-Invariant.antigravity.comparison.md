# Fidelity audit: `Mather-Minimization-Flow-Invariant`

- **Note:** `vault/PDEBase/Control/Mather-Minimization-Flow-Invariant.md` (`Mather-Minimization-Flow-Invariant`)
- **Lean declaration:** `PDEBase.Control.isLeast_integral_flowInvariant` in `Challenges/PDEBase/Control/MatherMeasures.lean:78-85`
- **Challenge:** `Challenges.PDEBase.Control.MatherMeasures`
- **Fingerprint:** `2f3946816f667c7dcb021423ece1d8a75c3741bd7617b4f79cda4deeac184419`
- **Source:** `literature/books/Tran2021/chapter-weakkam.tex`, Theorem 7.9 (`thm: another char of H bar at 0`, lines 337–343; proof lines 348–398), under Chapter 7 standing assumptions `eq: H weak KAM` / `eq: L weak KAM` (lines 17–30)
- **Rulings:** `docs/proposals/TRAN-CH7-STATEMENTS.md` (owner decisions 1, 2, and 4 of 13 December 2026, lines 883–886)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Date:** `2026-12-13`

## Premises first (from source)

1. **Chapter 7 standing assumptions (`eq: H weak KAM` / `eq: L weak KAM`, `chapter-weakkam.tex:17-30`):** $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{pp} H \le \theta^{-1} I_n$ for some $\theta > 0$ (equivalently $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{vv} L \le \theta^{-1} I_n$).
2. **Conclusion (`eq: H bar at 0 Mather`, `chapter-weakkam.tex:341`):**
   $$\overline{H}(0) = -\inf\left\{ \int_{\mathbb{T}^n \times \mathbb{R}^n} L(x, v) \, d\mu(x, v) : \mu \in \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n) \text{ flow invariant}\right\},$$
   with attainment proved at lines 368–398 and used in Definition 7.11.

## Exact Lean signature

```lean
theorem isLeast_integral_flowInvariant {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} (hc : IsCellConstant (hamOfTonelli L) 0 c) :
    IsLeast {r : ℝ | ∃ μ : MeasureTheory.ProbabilityMeasure (TorusPhase n),
      IsFlowInvariant L (μ : MeasureTheory.Measure (TorusPhase n)) ∧
        MeasureTheory.Integrable (torusLagrangian L) (μ : MeasureTheory.Measure (TorusPhase n)) ∧
        r = ∫ q, torusLagrangian L q ∂(μ : MeasureTheory.Measure (TorusPhase n))} (-c)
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

1. **Constants and witnesses:** Inside `IsLeast`, the minimizing flow-invariant probability measure $\mu$ attaining $-c$ depends on `L` (and `n`), matching the attainment constructed in Tran's proof (lines 368–398) and Definition 7.11.
2. **Fidelity and owner rulings:** Uses `IsLeast` per owner decision 4 (strengthening `inf` to attained minimum and avoiding `sInf` fallback values), `TorusPhase n` per owner decision 1, and `IsCellConstant` per owner decision 2. Requiring `Integrable (torusLagrangian L) ↑μ` inside the set excludes infinite-action measures whose Bochner integral would otherwise return Lean's fallback `0` (while under `IsPeriodicTonelli L θ`, $L$ is bounded below so infinite-action measures cannot lower the infimum).
3. **Mathematical truth & vacuity:** Mathematically true (Theorem 7.9; holds trivially for $n = 0$). Non-vacuous: for $L(x, v) = \frac12 \lVert v \rVert^2$, $c = 0$ is attained at $\delta_{([0], 0)}$; non-trivial since for $L(x, v) = \frac12 \lVert v \rVert^2 - Df(x) \cdot v$ ($f$ smooth periodic nonconstant), $\overline{H}(0) = 0$ while $\min_{x, v} L(x, v) = -\frac12 \max_x \lVert Df(x) \rVert^2 < 0$, showing flow invariance is genuinely required.
4. **Note and coherence checks:** `vault/PDEBase/Control/Mather-Minimization-Flow-Invariant.md` matches the Lean declaration and rulings accurately (minor non-blocking note: cites proof lines 355–397 vs actual 348–398). `python3 tools/mfg.py coherence` reports `1544 notes, 0 problems` and zero warnings.

Verdict: PASS
