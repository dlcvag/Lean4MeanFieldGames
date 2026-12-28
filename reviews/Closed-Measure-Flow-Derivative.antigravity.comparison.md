# Fidelity audit: `Closed-Measure-Flow-Derivative`

- **Note:** `vault/PDEBase/Control/Closed-Measure-Flow-Derivative.md` (`Closed-Measure-Flow-Derivative`)
- **Lean declaration:** `PDEBase.Control.hasDerivAt_integral_flow_closedMeasure` in `Challenges/PDEBase/Control/MatherMeasures.lean:179-186`
- **Challenge:** `Challenges.PDEBase.Control.MatherMeasures`
- **Fingerprint:** `937f85389df108cbcb91e93a950bafe5d8bb884decd1990c4dfbfcf94ffc3648`
- **Source:** `literature/books/Tran2021/chapter-weakkam.tex`, Lemma 7.20 (`lem: f invariant`, lines 773–789), with Chapter 7 standing assumptions `eq: H weak KAM` / `eq: L weak KAM` (lines 17–30), Euler–Lagrange flow `eq: EL initial value` (lines 313–324), and holonomic class $\mathcal{F}$ (lines 656–661)
- **Rulings / findings:** `docs/proposals/TRAN-CH7-STATEMENTS.md` (owner decisions 1, 3, and 5 of 13 December 2026, lines 883, 885, 887) and `paper_registry/Tran2021.toml` (`TRAN-LEM-7-20-CONSTANT`, lines 102–109; `TRAN-LEM-7-17-INTEGRABILITY`, lines 111–118)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Date:** `2026-12-13`

## Premises first (from source)

1. **Chapter 7 standing assumptions (`eq: H weak KAM` / `eq: L weak KAM`, `chapter-weakkam.tex:17-30`):** $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ satisfies $\theta I_n \le D^2_{pp} H(y, p) \le \theta^{-1} I_n$ for some $\theta > 0$ on $\mathbb{T}^n \times \mathbb{R}^n$; equivalently, the corresponding Legendre Lagrangian $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ satisfies $\theta I_n \le D^2_{vv} L(y, v) \le \theta^{-1} I_n$ for some $\theta > 0$.
2. **Euler–Lagrange flow (`eq: EL initial value`, `chapter-weakkam.tex:314-324`):** $\Phi_t(x, v) = (x(t), x'(t))$ for $t \in \mathbb{R}$, where $x$ solves $\frac{d}{dt} (D_v L(x(t), x'(t))) = D_x L(x(t), x'(t))$ with $x(0) = x$, $x'(0) = v$, and $\pi(x, v) = x$.
3. **Holonomic (closed) measure (`chapter-weakkam.tex:658, 775`):** $\nu \in \mathcal{F} \subset \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$, meaning $\nu$ is a Radon probability measure on $\mathbb{T}^n \times \mathbb{R}^n$ satisfying $\int_{\mathbb{T}^n \times \mathbb{R}^n} v \cdot D\varphi(x) \, d\nu(x, v) = 0$ for every $\varphi \in C^1(\mathbb{T}^n)$ (with $\int \lVert v \rVert \, d\nu < \infty$ required under owner decision 3 / `TRAN-LEM-7-17-INTEGRABILITY`).
4. **Test function (`chapter-weakkam.tex:776`):** $f \in C^1(\mathbb{T}^n)$.
5. **Source conclusion vs. corrected conclusion (`TRAN-LEM-7-20-CONSTANT`, owner decision 5):** Tran prints that $t \mapsto \int_{\mathbb{T}^n \times \mathbb{R}^n} f(\pi(\Phi_t(x, v))) \, d\nu(x, v)$ is constant, which is false as stated (for $n = 1$, $L(x, v) = \frac12 v^2 + \cos(2\pi x)$, $\nu = \delta_{([1/4], 0)}$, $f(x) = \cos(2\pi x)$, we have $F'(0) = 0$ and $F''(0) = 4\pi^2 \ne 0$). Tran's proof computes only the derivative at $t = 0$, and owner decision 5 rules that Lemma 7.20 is stated as vanishing of the derivative at $t = 0$.

## Exact Lean signature

```lean
theorem hasDerivAt_integral_flow_closedMeasure {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {ν : MeasureTheory.ProbabilityMeasure (TorusPhase n)}
    (hν : IsClosedMeasure (ν : MeasureTheory.Measure (TorusPhase n)))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) (hf_per : IsPeriodic f) :
    HasDerivAt (fun t : ℝ => ∫ q, f (eulerLagrangeFlow L t (torusPhaseLift n q)).1
      ∂(ν : MeasureTheory.Measure (TorusPhase n))) 0 0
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
| `{ν : MeasureTheory.ProbabilityMeasure (TorusPhase n)}` | `source` | Probability measure $\nu \in \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$ (`chapter-weakkam.tex:775`; `TorusPhase n` per owner decision 1, `docs/proposals/TRAN-CH7-STATEMENTS.md:883`). |
| `hν.1 : MeasureTheory.Integrable (fun q : TorusPhase n => ‖q.2‖) ↑ν` | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 3; paper_registry/Tran2021.toml, TRAN-LEM-7-17-INTEGRABILITY)` | First conjunct of `IsClosedMeasure`: speed integrability $\int \lVert v \rVert \, d\nu < \infty$, ensuring genuine Bochner integrals in the closedness constraint and dominated differentiation under the integral sign. |
| `hν.2 : ∀ φ, ContDiff ℝ 1 φ → IsPeriodic φ → ∫ q, inner ℝ q.2 (gradient φ (torusSection n q.1)) ∂↑ν = 0` | `source` | Second conjunct of `IsClosedMeasure`: holonomic constraint $\int_{\mathbb{T}^n \times \mathbb{R}^n} v \cdot D\varphi(x) \, d\nu = 0$ for all $\varphi \in C^1(\mathbb{T}^n)$ (`chapter-weakkam.tex:658`). |
| `{f : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Test function $f$ (`chapter-weakkam.tex:776`). |
| `(hf : ContDiff ℝ 1 f)` | `source` | $f \in C^1(\mathbb{T}^n)$ (`chapter-weakkam.tex:776`). |
| `(hf_per : IsPeriodic f)` | `source` | $\mathbb{Z}^n$-periodicity representing a function on $\mathbb{T}^n$ (`chapter-weakkam.tex:776`). |

## Evaluation

1. **Constants and witnesses:** None; the conclusion is an unquantified derivative identity `HasDerivAt F 0 0`.
2. **Fidelity to source and owner rulings:** The statement formalizes the derivative-at-$0$ conclusion settled by owner decision 5 (`docs/proposals/TRAN-CH7-STATEMENTS.md:887`) and `TRAN-LEM-7-20-CONSTANT` (`paper_registry/Tran2021.toml:102-109`), rather than Tran's false constancy claim. Using `IsPeriodicTonelli` matches the library's standing assumption convention.
3. **Mathematical truth check:** Under `IsPeriodicTonelli L θ`, energy $E(x, v) = v \cdot D_v L(x, v) - L(x, v)$ is conserved along Euler–Lagrange curves and satisfies $\frac{\theta}{2} \lVert v \rVert^2 - C_0 \le E(x, v) \le \frac{\theta^{-1}}{2} \lVert v \rVert^2 + C_0$ uniformly in $x$, giving $\lVert x'(s) \rVert \le \theta^{-1} \lVert v \rVert + C_1$ for all $s \in \mathbb{R}$. Since $f$ is $C^1$ and periodic, $\lVert Df \rVert_\infty < \infty$, so difference quotients are dominated by $\lVert Df \rVert_\infty (\theta^{-1} \lVert v \rVert + C_1) \in L^1(\nu)$ via `hν.1`. Dominated convergence differentiates under the integral at $t = 0$, giving $\int \langle v, \nabla f(x) \rangle \, d\nu = 0$ by `hν.2` (since $\nabla f$ is $\mathbb{Z}^n$-periodic, evaluation at `torusSection n q.1` matches `(torusPhaseLift n q).1`). Also holds trivially for $n = 0$.
4. **Junk values & representability:** Under `IsPeriodicTonelli L θ`, Euler–Lagrange curves exist globally and are unique (`existsUnique_eulerLagrangeCurve`), so `eulerLagrangeFlow` never hits its `else z` fallback and commutes with $\mathbb{Z}^n$-translations; hence `f (eulerLagrangeFlow L t (torusPhaseLift n q)).1` is independent of the representative chosen by `torusSection`, continuous, bounded, and $\nu$-integrable for all $t \in \mathbb{R}$. `gradient f` is genuine everywhere by `ContDiff ℝ 1 f`.
5. **Vacuity:** Non-vacuous; $n = 1$, $L(x, v) = \frac12 v^2 + \cos(2\pi x)$, $\nu = \delta_{([1/4], 0)}$, $f(x) = \cos(2\pi x)$ satisfies all hypotheses with $F'(0) = 0$ (while $F''(0) = 4\pi^2 \ne 0$).
6. **Note check:** `vault/PDEBase/Control/Closed-Measure-Flow-Derivative.md` accurately matches the Lean signature and documents `TRAN-LEM-7-20-CONSTANT`, owner decision 5, and row 78 of `paper_registry/misprints/Tran2021.md`.
7. **Mechanical warnings (`mfg.py coherence`):** `coherence: 1544 notes, 0 problems`, zero warnings for `Closed-Measure-Flow-Derivative`.

Verdict: PASS
