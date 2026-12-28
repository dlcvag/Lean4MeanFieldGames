# Fidelity audit: `Maximal-Subsolution-On-Set-Action-Formula`

- **Note:** `vault/PDEBase/HamiltonJacobi/Maximal-Subsolution-On-Set-Action-Formula.md`
- **Lean / Challenge declaration:** `PDEBase.HamiltonJacobi.maximalSubsolutionOn_isGLB_pathActionSet` (`Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.lean:105–115`, config `Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter2-HJ.tex`, Theorem 2.53 (`thm: representation of m-mu K`, lines 1960–1969), under `con:H-maximal-sub-superlinear` (lines 1709–1715) and Definition 2.51 / `eq:max sub K` (lines 1913–1946)
- **Misprints / findings checked:** `paper_registry/misprints/Tran2021.md` (row 40) and `paper_registry/Tran2021.toml` (`TRAN-THM-2-53-PATHS`)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `08c9f3674e6d632d412a7175879d0b6251c575e77fcd1c9940b5e1cce143986e`
- **Date:** 2026-12-13

Verdict: PASS

## Source premises (reconstructed before reading Lean)

In `literature/books/Tran2021/chapter2-HJ.tex`, Section 2.7 (lines 1709–1715, 1913–1969):
- Ambient space: $\mathbb{R}^n$ with Euclidean norm $\lvert \cdot \rvert$.
- Assumption `\eqref{con:H-maximal-sub-superlinear}`: $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for all $R > 0$, $p \mapsto H(x, p)$ convex, and uniform superlinearity $\lim_{\lvert p \rvert \to \infty} \inf_x H(x, p)/\lvert p \rvert = +\infty$, with Legendre transform $L(x, v) = \sup_p (p \cdot v - H(x, p))$.
- Closed constraint set $K \subset \mathbb{R}^n$ (line 1913; implicitly nonempty).
- Printed premise in Theorem 2.53 (line 1962): $\mu \ge \mu_*(K)$ and $x \in \mathbb{R}^n \setminus K$, asserting
  $$m_\mu(x, K) = \inf \left\{ \int_0^t \bigl(L(\gamma(s), \gamma'(s)) + \mu\bigr)\,ds : \gamma \in \mathrm{AC}([0, t], \mathbb{R}^n) \text{ for } t > 0,\ \gamma(0) \in K,\ \gamma(t) = x \right\}.$$
- **Source error (`TRAN-THM-2-53-PATHS`, row 40 of `paper_registry/misprints/Tran2021.md`):** The printed theorem is false under $\mu \ge \mu_*(K)$ alone because admissible paths may pass through $K$, where subsolutions satisfy no PDE, and negative values of $L + \mu$ on $K$ lower the path action below $m_\mu(x, K)$ (verified independently on both counterexamples in `paper_registry/Tran2021.toml`: $H(p) = (p - 1)^2$, $K = [0, 2]$, $\mu = 0 = \mu_*(K) = \mu_*$, $x = -1$ gives $m_0(-1, K) = -1$ vs infimum $\le -3$; and $H(x, p) = p^2 + 2\max(0, 1 - \lvert x \rvert)$, $K = [-1, 1]$, $\mu = 0 = \mu_*(K)$, $x = 2$ gives $m_0(2, K) \ge 0$ vs infimum $-\infty$).

## Binder and hypothesis table

Every binder and hypothesis of `PDEBase.HamiltonJacobi.maximalSubsolutionOn_isGLB_pathActionSet` (`Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.lean:105–115`; no project-defined structures appear in the hypotheses):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`; for $n = 0$, $K$ nonempty forces $K = \mathrm{univ}$ so $x \notin K$ is empty and the implication holds). |
| `H` | `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Hamiltonian $H(x, p)$ on $\mathbb{R}^n \times \mathbb{R}^n$ (lines 1709–1715). |
| `hH_bdd` | `(hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → abs (H x q) ≤ M)` (written with single absolute-value bars in Lean) | source | Boundedness part of $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ (line 1711). |
| `hH_uc` | `(hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R))` | source | Uniform continuity part of $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ (line 1711). |
| `hH_conv` | `(hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))` | source | Convexity of $p \mapsto H(x, p)$ (line 1712). |
| `hH_sup` | `(hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x q, R ≤ ‖q‖ → K * ‖q‖ ≤ H x q)` | source | Uniform superlinearity (`con:H-maximal-sub-superlinear`, line 1713). |
| `K` | `{K : Set (EuclideanSpace ℝ (Fin n))}` | source | Constraint set $K \subset \mathbb{R}^n$ (line 1913). |
| `hK` | `(hK : IsClosed K)` | source | Closedness of $K$ (line 1913). |
| `hK_ne` | `(hK_ne : K.Nonempty)` | standing | Implicit standing assumption of Section 2.7.3: paths start in $K$ ($\gamma(0) \in K$), and if $K = \emptyset$ then `pathActionSet` is empty while constants are unbounded in `constrainedSubsolutions`. |
| `μ` | `{μ : ℝ}` | source | Energy level $\mu \in \mathbb{R}$ (line 1962). |
| `hμ` | `(hμ : ∀ y, H y 0 ≤ μ)` | ruled (plan.md section 7, restricted statements; paper_registry/Tran2021.toml, TRAN-THM-2-53-PATHS) | Strictly stronger than the book's $\mu \ge \mu_*(K)$ (under which Theorem 2.53 is false); equivalent to $L + \mu \ge 0$ everywhere. Statement displays the restriction explicitly, Fidelity documents the book's statement, counterexamples, and why this note proves less, and `TRAN-THM-2-53-PATHS` / misprint row 40 record the source error. |
| `x` | `{x : EuclideanSpace ℝ (Fin n)}` | source | Evaluation point $x \in \mathbb{R}^n$ (line 1962). |
| `hx` | `(hx : x ∉ K)` | source | Domain restriction $x \in \mathbb{R}^n \setminus K$ (line 1962). |

No `excess` hypotheses appear.

## Proof sketch and mathematical verification of the restricted statement

Under `hH_bdd`, `hH_uc`, `hH_conv`, `hH_sup`, `hK`, `hK_ne`, and `hμ : ∀ y, H y 0 ≤ μ`:
1. **Nonnegativity of $L + \mu$:** For all $y, v \in \mathbb{R}^n$, $L(y, v) = \sup_p (\langle v, p \rangle - H(y, p)) \ge -H(y, 0) \ge -\mu$, so $L(y, v) + \mu \ge 0$. Also $u \equiv 0 \in \mathrm{constrainedSubsolutions}\ H\ \mu\ K$, so $\mu \ge \mu_*$ and $\mu \ge \mu_*(K)$, and straight-line paths from any $y \in K$ to $x$ show `pathActionSet` is nonempty and bounded below by $0$.
2. **Upper bound $m_\mu(x, K) \le \inf \mathrm{pathActionSet}$:** Let $u \in \mathrm{constrainedSubsolutions}\ H\ \mu\ K$ and let $\gamma \in \mathrm{AC}([0, t], \mathbb{R}^n)$ with $\gamma(0) \in K$, $\gamma(t) = x \notin K$, and integrable action. Let $\tau = \sup\{s \in [0, t] : \gamma(s) \in K\}$. By closedness of $K$ and continuity of $\gamma$, $0 \le \tau < t$, $\gamma(\tau) \in K$, and $\gamma((\tau, t]) \subseteq K^c$. For any $\delta \in (0, t - \tau)$, $\gamma([\tau + \delta, t])$ is a compact subset of the open set $K^c$, where $u$ is locally Lipschitz and satisfies $H(y, Du) \le \mu$. Mollifying $u$ on a small neighborhood of $\gamma([\tau + \delta, t]) \subset K^c$ gives $u(x) - u(\gamma(\tau + \delta)) \le \int_{\tau+\delta}^t (L(\gamma, \gamma') + \mu)\,ds \le \int_0^t (L(\gamma, \gamma') + \mu)\,ds$ (using $L + \mu \ge 0$ on $[0, \tau + \delta]$). Letting $\delta \to 0^+$ via continuity of $u$ at $\gamma(\tau)$ and using $u(\gamma(\tau)) \le 0$ yields $u(x) \le \int_0^t (L(\gamma, \gamma') + \mu)\,ds$.
3. **Lower bound $\inf \mathrm{pathActionSet} \le m_\mu(x, K)$:** Define $w(z) = \inf \mathrm{pathActionSet}(L, \mu, K, z)$ for $z \notin K$ and $w(z) = 0$ for $z \in K$. Under `hH_bdd` and `hH_sup`, $C := \sup_{y, \lVert v \rVert \le 1} (L(y, v) + \mu) < \infty$. Concatenating with unit-speed straight segments (and using $w \ge 0$ when an endpoint is in $K$) shows $w$ is globally $C$-Lipschitz on $\mathbb{R}^n$ (hence `Continuous w` and `LocallyLipschitzOn Kᶜ w`), $w = 0 \le 0$ on $K$, and on the open set $K^c$ the dynamic programming principle along $s \mapsto z - te + se$ for small $t > 0$ gives $H(z, Dw(z)) \le \mu$ in the viscosity sense. Thus $w \in \mathrm{constrainedSubsolutions}\ H\ \mu\ K$, so $w(x) \le m_\mu(x, K)$.

## Source against note, vacuity, and junk values

- **Stepping-stone / source-error compliance (`plan.md` §7 and §10):** `vault/PDEBase/HamiltonJacobi/Maximal-Subsolution-On-Set-Action-Formula.md` displays $H(y, 0) \le \mu$ explicitly in `## Statement` and summary, documents Tran's weaker premise $\mu \ge \mu_*(K)$ and both counterexamples in `## Fidelity`, records `TRAN-THM-2-53-PATHS` (`paper_registry/Tran2021.toml`) with `convention_check`, and adds row 40 to `paper_registry/misprints/Tran2021.md`.
- **Witness / constant dependence:** No existential constants or witnesses appear in the conclusion.
- **Vacuity and junk values:** Non-vacuous for every $n \ge 1$ (e.g., $H(x, p) = \lVert p \rVert^2$, $\mu = 1$, $K$ closed nonempty: both sides equal $\mathrm{dist}(x, K)$). Because `L + μ ≥ 0` and `hH_sup` ensures `lagrangianOfHamiltonian H` is finite, neither `lagrangianOfHamiltonian`, `pathActionSet`, `maximalSubsolutionOn`, nor `IsGLB` encounters junk values.
- **Challenge config:** `Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.json` registers `PDEBase.HamiltonJacobi.maximalSubsolutionOn_isGLB_pathActionSet` with standard permitted axioms.

## Mechanical warnings from `mfg.py coherence`

- `python3 tools/mfg.py coherence` reports `coherence: 1400 notes, 0 problems` with zero mechanical warnings on `Maximal-Subsolution-On-Set-Action-Formula` (no zero-argument `Prop` in its statement closure).
