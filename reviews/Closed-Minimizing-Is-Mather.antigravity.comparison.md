# Fidelity audit: `Closed-Minimizing-Is-Mather`

- **Note:** `vault/PDEBase/Control/Closed-Minimizing-Is-Mather.md` (`Closed-Minimizing-Is-Mather`)
- **Lean declaration:** `PDEBase.Control.isMatherMeasure_of_closed_minimizing` in `Challenges/PDEBase/Control/MatherMeasures.lean:215-224`
- **Challenge:** `Challenges.PDEBase.Control.MatherMeasures`
- **Fingerprint:** `18c114cdbf2f6aa154dbdc864c5ca2b86aac0463b1af4467ed47ed28cfe103fe`
- **Source:** `literature/books/Tran2021/chapter-weakkam.tex`, Theorem 7.19 (`thm: weak invariance implies strong one`, lines 760–767), with Chapter 7 standing assumptions `eq: H weak KAM` / `eq: L weak KAM` (lines 17–30) and holonomic class $\mathcal{F}$ (lines 656–661)
- **Rulings / findings:** `docs/proposals/TRAN-CH7-STATEMENTS.md` (owner decisions 1, 2, 3, and 5 of 13 December 2026, lines 883–887) and `paper_registry/Tran2021.toml` (`TRAN-LEM-7-20-CONSTANT`, `TRAN-LEM-7-17-INTEGRABILITY`)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Date:** `2026-12-13`

## Premises first (from source)

1. **Chapter 7 standing assumptions (`eq: H weak KAM` / `eq: L weak KAM`, `chapter-weakkam.tex:17-30`):** $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ satisfies $\theta I_n \le D^2_{pp} H \le \theta^{-1} I_n$ for some $\theta > 0$ on $\mathbb{T}^n \times \mathbb{R}^n$; equivalently, the Legendre Lagrangian $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ satisfies $\theta I_n \le D^2_{vv} L \le \theta^{-1} I_n$.
2. **Holonomic probability measure (`chapter-weakkam.tex:658, 762`):** $\nu \in \mathcal{F} \subset \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$ (on `TorusPhase n` per owner decision 1, with $\int \lVert v \rVert \, d\nu < \infty$ required under owner decision 3 / `TRAN-LEM-7-17-INTEGRABILITY`).
3. **Minimizing identity (`chapter-weakkam.tex:764`):** $\overline{H}(0) = -\int_{\mathbb{T}^n \times \mathbb{R}^n} L(x, v) \, d\nu(x, v)$, which implicitly entails $L \in L^1(\nu)$ since $L$ is bounded below and the integral equals the finite real number $-\overline{H}(0)$.
4. **Conclusion (`chapter-weakkam.tex:766`):** $\nu$ is a Mather measure. (Tran's printed proof outline passes through Lemma 7.20, which is false as printed; owner decision 5 retains Theorem 7.19 as printed and permits an alternative valid proof route.)

## Exact Lean signature

```lean
theorem isMatherMeasure_of_closed_minimizing {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} (hc : IsCellConstant (hamOfTonelli L) 0 c)
    {ν : MeasureTheory.ProbabilityMeasure (TorusPhase n)}
    (hν : IsClosedMeasure (ν : MeasureTheory.Measure (TorusPhase n)))
    (hνL : MeasureTheory.Integrable (torusLagrangian L)
      (ν : MeasureTheory.Measure (TorusPhase n)))
    (hmin : ∫ q, torusLagrangian L q ∂(ν : MeasureTheory.Measure (TorusPhase n)) = -c) :
    IsMatherMeasure L ν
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
| `{c : ℝ}` | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2)` | Effective Hamiltonian level $c = \overline{H}(0)$ introduced via `IsCellConstant` instead of `effectiveHamiltonian`. |
| `(hc : IsCellConstant (hamOfTonelli L) 0 c)` | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2)` | Existence of a continuous $\mathbb{Z}^n$-periodic viscosity solution of $H(x, Dv) = c$, which uniquely forces $c = \overline{H}(0)$. |
| `{ν : MeasureTheory.ProbabilityMeasure (TorusPhase n)}` | `source` | Probability measure $\nu \in \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$ (`chapter-weakkam.tex:762`; `TorusPhase n` per owner decision 1, `docs/proposals/TRAN-CH7-STATEMENTS.md:883`). |
| `hν.1 : MeasureTheory.Integrable (fun q : TorusPhase n => ‖q.2‖) ↑ν` | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 3; paper_registry/Tran2021.toml, TRAN-LEM-7-17-INTEGRABILITY)` | First conjunct of `IsClosedMeasure`: speed integrability $\int \lVert v \rVert \, d\nu < \infty$. |
| `hν.2 : ∀ φ, ContDiff ℝ 1 φ → IsPeriodic φ → ∫ q, inner ℝ q.2 (gradient φ (torusSection n q.1)) ∂↑ν = 0` | `source` | Second conjunct of `IsClosedMeasure`: holonomic constraint $\int v \cdot D\varphi(x) \, d\nu = 0$ for all $\varphi \in C^1(\mathbb{T}^n)$ (`chapter-weakkam.tex:658`). |
| `(hνL : MeasureTheory.Integrable (torusLagrangian L) ↑ν)` | `source` | Faithful encoding of the finite integral $-\int L \, d\nu = \overline{H}(0) \in \mathbb{R}$ (`chapter-weakkam.tex:764`); necessary in Lean because Bochner integrals of non-integrable functions return `0`, which would otherwise make `hmin` hold vacuously when $c = 0$ for closed measures with finite first moment and infinite second moment (e.g., $L(x, v) = \frac12 v^2$, $\nu = \mathrm{Leb}_{\mathbb{T}^1} \otimes \rho(v)\,dv$ with $\rho(v) \propto (1 + \lvert v \rvert)^{-5/2}$). |
| `(hmin : ∫ q, torusLagrangian L q ∂↑ν = -c)` | `source` | Minimizing action identity $\overline{H}(0) = -\int_{\mathbb{T}^n \times \mathbb{R}^n} L(x, v) \, d\nu(x, v)$ (`chapter-weakkam.tex:764`). |

## Evaluation

1. **Constants and witnesses:** None; the conclusion is `IsMatherMeasure L ν`.
2. **Fidelity, mathematical truth, and owner rulings:** Matches Theorem 7.19 faithfully under owner decisions 1, 2, 3, and 5 (`docs/proposals/TRAN-CH7-STATEMENTS.md:883-887`). Mathematically true (Mañé / Bernard / Fathi–Siconolfi; also holds trivially when $n = 0$), and owner decision 5 authorizes proving it without Tran's faulty Lemma 7.20 route.
3. **Junk values & representability:** `hνL` and `hν.1` prevent Bochner-integral `0` fallbacks. Under `IsPeriodicTonelli L θ`, `velOfMom`, `hamOfTonelli`, and `eulerLagrangeFlow` avoid their fallback branches and respect $\mathbb{Z}^n$-translations.
4. **Vacuity:** Non-vacuous: for $L(x, v) = \frac12 \lVert v \rVert^2$, $c = 0$, and $\nu = \delta_{([0], 0)}$, all hypotheses hold and $\nu$ is a Mather measure. Non-trivial: closed measures with $\int L \, d\nu > -c$ fail `hmin` and are not Mather measures.
5. **Note and coherence checks:** `vault/PDEBase/Control/Closed-Minimizing-Is-Mather.md` matches the Lean declaration and documents the rulings accurately. `python3 tools/mfg.py coherence` reports `1544 notes, 0 problems` and zero warnings.

Verdict: PASS
