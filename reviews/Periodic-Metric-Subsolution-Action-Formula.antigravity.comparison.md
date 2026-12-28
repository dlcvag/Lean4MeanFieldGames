# Fidelity audit: `Periodic-Metric-Subsolution-Action-Formula`

- **Note:** `vault/PDEBase/Control/Periodic-Metric-Subsolution-Action-Formula.md`
- **Lean declaration:** `PDEBase.Control.isGLB_freeTimeAction`
- **Challenge module:** `Challenges/PDEBase/Control/AubryLagrangian.lean` (lines 77–82)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Theorem 7.41 (`thm: representation of S(x,y)`, `literature/books/Tran2021/chapter-weakkam.tex`, lines 1787–1794), standing Tonelli assumption `eq: L weak KAM` (`chapter-weakkam.tex`, lines 18–30, 1784), and owner decisions 1, 2, and 4 in `docs/proposals/TRAN-CH7-STATEMENTS.md` (lines 883–884, 886).

## Source statement

Under Chapter 7's standing assumption `eq: H weak KAM` / `eq: L weak KAM` (`chapter-weakkam.tex`, lines 17–30), let $L$ be the Lagrangian corresponding to $H$ (`chapter-weakkam.tex`, line 1784). Theorem 7.41 states that for all $x, y \in \mathbb{T}^n$,
$$S(x, y) = \inf \Bigl\{ \int_0^t \bigl(L(\gamma(s), \gamma'(s)) + \overline{H}(0)\bigr)\,ds : \gamma \in \mathrm{AC}([0, t], \mathbb{T}^n) \text{ for } t > 0,\; \gamma(0) = y,\; \gamma(t) = x \Bigr\}.$$

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n \ge 0$ of $\mathbb{T}^n$ (modeled on $\mathbb{R}^n$). |
| `{θ : ℝ}` | `standing` | Uniform convexity/boundedness constant $\theta$ in `eq: L weak KAM` (`chapter-weakkam.tex`, lines 24–30). |
| `{L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `standing` | Lagrangian $L(y, v)$ corresponding to $H$ (`chapter-weakkam.tex`, lines 18–30, 1784). |
| `hL.theta_pos : 0 < θ` | `standing` | $\theta > 0$ (`chapter-weakkam.tex`, line 27). |
| `hL.periodic : ∀ v, IsPeriodic (fun y => L y v)` | `standing` | $\mathbb{Z}^n$-periodicity expressing $L$ on $\mathbb{T}^n \times \mathbb{R}^n$ (`chapter-weakkam.tex`, line 27). |
| `hL.contDiff : ContDiff ℝ 2 (Function.uncurry L)` | `standing` | $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ (`chapter-weakkam.tex`, line 27). |
| `hL.hess_lower : ∀ y v w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (L y)) v w w` | `standing` | Uniform strong convexity $\theta I_n \le D^2_{vv} L(y, v)$ (`chapter-weakkam.tex`, line 28). |
| `hL.hess_upper : ∀ y v w, fderiv ℝ (fderiv ℝ (L y)) v w w ≤ θ⁻¹ * ‖w‖ ^ 2` | `standing` | Uniform Hessian upper bound $D^2_{vv} L(y, v) \le \theta^{-1} I_n$ (`chapter-weakkam.tex`, line 28). |
| `{c : ℝ}` | `source` | Critical level $\overline{H}(0)$. |
| `hc : IsCellConstant (hamOfTonelli L) 0 c` (`∃ v, Continuous v ∧ IsPeriodic v ∧ IsCellSolution (hamOfTonelli L) 0 c v`) | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2, line 884)` | Uniquely characterizes $c = \overline{H}(0)$ without naming `effectiveHamiltonian` in a challenge; `hamOfTonelli L` is the Legendre transform of $L$. |
| `(x y : EuclideanSpace ℝ (Fin n))` | `source` | Endpoints $x, y \in \mathbb{T}^n$ lifted to $\mathbb{R}^n$ (`chapter-weakkam.tex`, line 1789). |

## Conclusion audit

- **Lean conclusion:** `IsGLB (freeTimeActionValues L c x y) (periodicMetricSubsolution (hamOfTonelli L) c x y)`.
- Unfolding `freeTimeActionValues`:
  $$\{ r : \exists t > 0,\; \exists \omega,\; \mathrm{CauchyAdmissible}\ L\ x\ t\ \omega \land (\exists k \in \mathbb{Z}^n,\; \mathrm{path}\ x\ t\ \omega\ 0 = y + k) \land r = \int_0^t (L(\mathrm{path}\ x\ t\ \omega\ s, \omega(s)) + c)\,ds \}.$$
- **Endpoint and velocity orientation:** `path x t ω s = x + ∫ σ in t..s, ω σ` evaluates at $s = t$ to $x$ and at $s = 0$ to $y + k$ ($k \in \mathbb{Z}^n$ varying over all translates of $y$), with derivative $+\omega$ almost everywhere on $[0, t]$. Thus the projection to $\mathbb{T}^n$ is an absolutely continuous curve from $[y]$ at time $0$ to $[x]$ at time $t$ with action $\int_0^t (L(\gamma(s), \gamma'(s)) + c)\,ds$, matching `chapter-weakkam.tex`, lines 1791–1792.
- **No junk values:** `CauchyAdmissible L x t ω` requires `IntervalIntegrable ω volume 0 t` (so $\gamma = \mathrm{path}\ x\ t\ \omega$ is genuinely absolutely continuous on $[0, t]$, equivalence in `IsActionMinimizer` under quadratic lower bound from `hL`) and `IntervalIntegrable (fun s => L (path x t ω s) (ω s)) volume 0 t` (excluding only $+\infty$-action trajectories that would otherwise take Lean's `0` integral fallback). `IsGLB` asserts both lower-bound and greatest-lower-bound properties without relying on `Real.sInf` fallback values (owner decision 4, `docs/proposals/TRAN-CH7-STATEMENTS.md`, line 886).
- No existential numerical constants appear in the conclusion.

## Mathematical truth, edge cases, and vacuity

- **Mathematical verification:** For every $v \in \mathrm{periodicLipschitzSubsolutions}\ (\mathrm{hamOfTonelli}\ L)\ c$ and every admissible lifted path $\gamma$ from $y + k$ to $x$ in time $t > 0$, mollification + Fenchel–Young + $\mathbb{Z}^n$-periodicity give $v(x) - v(y) = v(\gamma(t)) - v(\gamma(0)) \le \int_0^t (L(\gamma(s), \omega(s)) + c)\,ds$, so $S(x, y)$ is a lower bound of `freeTimeActionValues L c x y`. Conversely, the infimum function $w(x) = \inf (\mathrm{freeTimeActionValues}\ L\ c\ x\ y)$ is finite (nonempty by straight segments, bounded below by subsolutions), uniformly Lipschitz and $\mathbb{Z}^n$-periodic, satisfies $w(y) \le 0$ (sending $t \to 0^+$ along the constant curve $y$) hence $w(y) = 0$, and is a viscosity subsolution of $H(x, Dw) \le c$ on $\mathbb{R}^n$ via dynamic programming with $C^1$ curves; hence $w \in \mathrm{periodicLipschitzSubsolutions}\ (\mathrm{hamOfTonelli}\ L)\ c$ and $w(x) = w(x) - w(y) \le S(x, y)$.
- **Edge cases ($n = 0$):** $x = y = 0$, $c = -L(0, 0)$, every admissible path has $\gamma \equiv 0$, $\omega = 0$, and integral $0$, so `freeTimeActionValues L c 0 0 = {0}`, `S 0 0 = 0`, and `IsGLB {0} 0` holds.
- **Non-vacuity:** Witnessed by $L(x, v) = \frac{1}{2}\|v\|^2$ ($\theta = 1$, $c = 0$, $S \equiv 0$, constant/straight paths give arbitrarily small positive actions), and non-trivially in $n = 1$ by $L(x, v) = \frac{1}{2}(v - 1)^2 + f'(x) v$ with $f(x) = \sin(2\pi x)$ ($\theta = 1$, $c = 0$, $S(x, y) = f(x) - f(y)$).
- **Note consistency:** `vault/PDEBase/Control/Periodic-Metric-Subsolution-Action-Formula.md` prose, metadata, and `## Fidelity` accurately reflect the Lean statement and Theorem 7.41.

Verdict: PASS
