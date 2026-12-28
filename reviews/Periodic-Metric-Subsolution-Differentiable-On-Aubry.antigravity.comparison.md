# Fidelity audit: `Periodic-Metric-Subsolution-Differentiable-On-Aubry`

- **Note:** `vault/PDEBase/Control/Periodic-Metric-Subsolution-Differentiable-On-Aubry.md`
- **Lean declaration:** `PDEBase.Control.differentiableAt_periodicMetricSubsolution`
- **Challenge module:** `Challenges/PDEBase/Control/AubryLagrangian.lean` (lines 100–105)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Proposition 7.46 (`prop: differentiability in Aubry`, `literature/books/Tran2021/chapter-weakkam.tex`, lines 2009–2012; proof lines 2015–2066), standing Tonelli assumption `eq: L weak KAM` (lines 18–30), and owner decisions 1 and 2 in `docs/proposals/TRAN-CH7-STATEMENTS.md` (lines 883–884).

## Source statement

Under Chapter 7's standing assumption `eq: H weak KAM` / `eq: L weak KAM` (`chapter-weakkam.tex`, lines 17–30), Proposition 7.46 assumes $y \in \mathcal{A}$ (the projected Aubry set) and concludes that $x \mapsto S(x, y)$ is differentiable at $y$.

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n \ge 0$ of $\mathbb{T}^n$ (modeled on $\mathbb{R}^n$). |
| `{θ : ℝ}` | `standing` | Uniform convexity/boundedness constant $\theta$ in `eq: L weak KAM` (`chapter-weakkam.tex`, lines 24–30). |
| `{L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `standing` | Lagrangian $L(y, v)$ corresponding to $H$ (`chapter-weakkam.tex`, lines 18–30). |
| `hL.theta_pos : 0 < θ` | `standing` | $\theta > 0$ (`chapter-weakkam.tex`, line 27). |
| `hL.periodic : ∀ v, IsPeriodic (fun y => L y v)` | `standing` | $\mathbb{Z}^n$-periodicity expressing $L$ on $\mathbb{T}^n \times \mathbb{R}^n$ (`chapter-weakkam.tex`, line 27). |
| `hL.contDiff : ContDiff ℝ 2 (Function.uncurry L)` | `standing` | $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ (`chapter-weakkam.tex`, line 27). |
| `hL.hess_lower : ∀ y v w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (L y)) v w w` | `standing` | Uniform strong convexity $\theta I_n \le D^2_{vv} L(y, v)$ (`chapter-weakkam.tex`, line 28). |
| `hL.hess_upper : ∀ y v w, fderiv ℝ (fderiv ℝ (L y)) v w w ≤ θ⁻¹ * ‖w‖ ^ 2` | `standing` | Uniform Hessian upper bound $D^2_{vv} L(y, v) \le \theta^{-1} I_n$ (`chapter-weakkam.tex`, line 28). |
| `{c : ℝ}` | `source` | Critical level $\overline{H}(0)$. |
| `hc : IsCellConstant (hamOfTonelli L) 0 c` (`∃ v, Continuous v ∧ IsPeriodic v ∧ IsCellSolution (hamOfTonelli L) 0 c v`) | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2, line 884)` | Uniquely characterizes $c = \overline{H}(0)$ without naming `effectiveHamiltonian` in a challenge; `hamOfTonelli L` is the Legendre transform of $L$. |
| `{y : EuclideanSpace ℝ (Fin n)}` | `source` | Point $y \in \mathbb{T}^n$ lifted to $\mathbb{R}^n$ (`chapter-weakkam.tex`, line 2010). |
| `hy : y ∈ projectedAubrySet (hamOfTonelli L) c` | `source` | $y \in \mathcal{A}$ (`chapter-weakkam.tex`, line 2010). |

## Conclusion audit

- **Lean conclusion:**
  $$\mathrm{DifferentiableAt}\ \mathbb{R}\ (\lambda x \mapsto \mathrm{periodicMetricSubsolution}\ (\mathrm{hamOfTonelli}\ L)\ c\ x\ y)\ y.$$
- Matches "$x \mapsto S(x, y)$ is differentiable at $y$" identically: `x` is the first slot (`S(x, y)`), vertex `y` is fixed in the second slot, and differentiability is tested at $x = y$.
- No existential constants appear in the conclusion.

## Mathematical truth, edge cases, and vacuity

- **Mathematical verification:** Under `hL`, `hc`, and `hy`, Theorem 7.42 gives loops $\gamma_k$ based at $y$ with durations $t_k \to \infty$, actions tending to $0$, and uniform speed bounds (after minimizing and using Tonelli regularity). Extracting $C^1$-convergent subsequences on $[0, \infty)$ and $(-\infty, 0]$ and applying Theorem 7.41 plus the triangle inequality for $S$ yields a $C^1$ calibrated curve $\gamma : \mathbb{R} \to \mathbb{R}^n$ with $\gamma(0) = y$ calibrated by $S(\cdot, y)$. Since $y \in \mathcal{A}$, $S(\cdot, y)$ is a continuous periodic cell solution (`IsCellSolution`), so applying `differentiableAt_backwardCharacteristic` (to $t \mapsto \gamma(t + 1)$ at $-1$) proves $S(\cdot, y)$ is differentiable at $\gamma(0) = y$.
- **Edge cases ($n = 0$):** $\mathbb{R}^0 = \{0\}$, $y = 0$, $S(\cdot, 0) \equiv 0$, which is differentiable at $0$.
- **Non-vacuity:** Witnessed trivially by $L(x, v) = \frac{1}{2}\|v\|^2$ ($\theta = 1$, $c = 0$, $S \equiv 0$, $\mathcal{A} = \mathbb{R}^n$), and non-trivially in $n = 1$ by $L(x, v) = \frac{1}{2}v^2 + (1 - \cos(2\pi x))$ ($\overline{H}(0) = 0$, $\mathcal{A} = \mathbb{Z}$, where $S(\cdot, 0)$ has a corner at $\frac{1}{2}$ and is smooth at $0$).
- **Note consistency & misprints:** `vault/PDEBase/Control/Periodic-Metric-Subsolution-Differentiable-On-Aubry.md` accurately reflects the Lean signature and Proposition 7.46, including logging row 75 of `paper_registry/misprints/Tran2021.md` (`chapter-weakkam.tex`, line 2034, in the proof).

Verdict: PASS
