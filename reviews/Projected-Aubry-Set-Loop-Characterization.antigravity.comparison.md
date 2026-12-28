# Fidelity audit: `Projected-Aubry-Set-Loop-Characterization`

- **Note:** `vault/PDEBase/Control/Projected-Aubry-Set-Loop-Characterization.md`
- **Lean declaration:** `PDEBase.Control.mem_projectedAubrySet_iff_loops`
- **Challenge module:** `Challenges/PDEBase/Control/AubryLagrangian.lean` (lines 89–94)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Theorem 7.42 (`thm: equivalent characterization of Aubry set`, `literature/books/Tran2021/chapter-weakkam.tex`, lines 1800–1808; proof lines 1811–1936), Remark 7.43 (lines 1938–1948), and Definition 7.44 (lines 1952–1959), standing Tonelli assumption `eq: L weak KAM` (lines 18–30), and owner decisions 1, 2, and 4 in `docs/proposals/TRAN-CH7-STATEMENTS.md` (lines 883–884, 886).

## Source statement

Under Chapter 7's standing assumption `eq: H weak KAM` / `eq: L weak KAM` (`chapter-weakkam.tex`, lines 17–30), Theorem 7.42 states that for any fixed $\delta > 0$, $y \in \mathbb{T}^n$ lies in $\mathcal{A}$ if and only if
$$\inf \Bigl\{ \int_0^t \bigl(L(\gamma(s), \gamma'(s)) + \overline{H}(0)\bigr)\,ds : \gamma \in \mathrm{AC}([0, t], \mathbb{T}^n) \text{ for } t > \delta,\; \gamma(0) = \gamma(t) = y \Bigr\} = 0.$$
Remark 7.43 (`chapter-weakkam.tex`, lines 1938–1948) confirms that this condition holds for all $\delta > 0$ if and only if it holds for some $\delta > 0$, leading to Definition 7.44 (`chapter-weakkam.tex`, lines 1952–1959).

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
| `hc : IsCellConstant (hamOfTonelli L) 0 c` (`∃ v, Continuous v ∧ IsPeriodic v ∧ IsCellSolution (hamOfTonelli L) 0 c v`) | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2, line 884)` | Uniquely pins $c = \overline{H}(0)$ without naming `effectiveHamiltonian` in a challenge. |
| `{δ : ℝ}` | `source` | Minimum loop duration parameter $\delta$ (`chapter-weakkam.tex`, lines 1807, 1947). |
| `hδ : 0 < δ` | `source` | $\delta > 0$ (`chapter-weakkam.tex`, lines 1807, 1947). |

## Conclusion audit

- **Lean conclusion:** `projectedAubrySetByLoops L c δ = projectedAubrySet (hamOfTonelli L) c`.
- Quantifying universally over all `δ > 0` matches both Theorem 7.42 ("for any fixed $\delta > 0$") and Remark 7.43 (that the loop set is independent of $\delta > 0$).
- Unfolding `projectedAubrySetByLoops L c δ = {y | IsGLB (loopActionValues L c δ y) 0}`:
  - `loopActionValues L c δ y` runs over `t > δ`, `CauchyAdmissible L y t ω` (requiring both $\omega \in L^1(0, t)$ and interval integrability of $s \mapsto L(\mathrm{path}\ y\ t\ \omega\ s, \omega(s))$), and arbitrary integer shifts `k : Fin n → ℤ` in `path y t ω 0 = y + k` with `path y t ω t = y`, capturing all absolutely continuous loops based at $[y] \in \mathbb{T}^n$ in all homotopy classes.
  - Both `projectedAubrySetByLoops L c δ` and `projectedAubrySet (hamOfTonelli L) c` are $\mathbb{Z}^n$-invariant subsets of $\mathbb{R}^n$, so set equality in the lift coincides with set equality in $\mathbb{T}^n$.
  - Using `IsGLB ... 0` avoids `Real.sInf` empty-set/unboundedness junk values (owner decision 4, `docs/proposals/TRAN-CH7-STATEMENTS.md`, line 886).
- No existential numerical constants appear in the conclusion.

## Mathematical truth, edge cases, and vacuity

- **Mathematical verification:**
  1. Notice every loop $\gamma$ based at $[y]$ has action $\int_0^t (L(\gamma, \gamma') + c)\,ds \ge S(y, y) = 0$ by `isGLB_freeTimeAction`. Thus $0$ is always a lower bound of `loopActionValues L c δ y`, and `IsGLB (loopActionValues L c δ y) 0` holds iff the infimum equals $0$.
  2. If the infimum is $0$ for some $\delta > 0$ while $y \notin \mathcal{A}$, Remark 7.43 (repeating a loop $k$ times gives `k * inf(σ) ≥ inf(k * σ)`) implies the infimum is $0$ for all $\delta' > 0$ (in particular $\delta' = 1$); minimizing over $[0, T]$ with $T > 1$ yields a $C^2$ Euler–Lagrange loop of uniform speed $\le C$ spending time $\ge r_y / C$ inside the strict-subsolution ball $B(y, r_y)$ of Proposition 7.33, forcing action $\ge \varepsilon_y r_y / C > 0$, a contradiction.
  3. Conversely, if the infimum at $\delta$ is $a > 0$, scaling by $k$ shows the infimum at smaller durations $\sigma$ is still bounded below positively, and splitting curves from $[y]$ to $x$ near $y$ into short curves and long curves closed into loops yields a subdifferential $q \in D^- S(\cdot, y)(y)$ with $H(y, q) < c$, hence $y \notin \mathcal{A}$.
- **Edge cases ($n = 0$):** $\mathbb{R}^0 = \{0\}$, `c = -L 0 0`, `loopActionValues L c δ 0 = {0}`, and both sets equal $\{0\}$.
- **Non-vacuity:** Witnessed by $L(x, v) = \frac{1}{2}\|v\|^2$ ($\theta = 1$, $c = 0$, both sets equal $\mathbb{R}^n$), by $L(x, v) = \frac{1}{2}\|v\|^2 + (1 - \cos(2\pi x))$ in $n = 1$ ($c = 0$, both sets equal $\mathbb{Z}$), and by $L(x, v) = \frac{1}{2}(v - 1)^2$ in $n = 1$ ($c = 0$, where non-contractible unit-winding loops $\gamma(s) = y + s$ with $k = -1$ realize action $0$).
- **Note consistency & misprints:** `vault/PDEBase/Control/Projected-Aubry-Set-Loop-Characterization.md` accurately reflects the Lean statement, Theorem 7.42, Remark 7.43, and Definition 7.44, including logging row 74 of `paper_registry/misprints/Tran2021.md` (`t > δ` vs `T ≥ δ`).

Verdict: PASS
