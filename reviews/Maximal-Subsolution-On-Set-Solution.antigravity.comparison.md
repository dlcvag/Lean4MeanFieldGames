# Fidelity audit: `Maximal-Subsolution-On-Set-Solution`

Rechecked on 13 December 2026 against fingerprint `3be7d706a9edf017b98c83809e21c81e691dbf866c6a48886100e858bc548d5c` (replacing the earlier FAIL at `7de2578f` / `bb6d2873c2fac37445f291258deda7104fa308ee803ce3e04434df7027558f84`). Commit `de41855ec` resolved the objection by adding `(constrainedSubsolutions H μ K).Nonempty` (logging the source error in `docs/SPEC_CHANGES.md`, 13 December 2026; `paper_registry/Tran2021.toml`, finding `TRAN-THM-2-52-ATTAINED`; and `paper_registry/misprints/Tran2021.md`, row 47) and by strengthening the first conclusion to a uniform local Lipschitz constant off `K` (logged in `docs/SPEC_CHANGES.md` and `paper_registry/misprints/Tran2021.md`, row 46).

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Maximal-Subsolution-On-Set-Solution.md`
- **Challenge declaration:** `PDEBase.HamiltonJacobi.maximalSubsolutionOn_isStaticViscositySolution` (`Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.lean:95-104`, config `Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter2-HJ.tex`, Theorem 2.52 (`thm: maximal subsolution m-mu K`, lines 1950–1953), under `con:H-maximal-sub-coercive` (lines 1465–1471) and Definition 2.51 / `eq:max sub K` (lines 1913–1946)
- **Misprints and findings checked:** `paper_registry/misprints/Tran2021.md` rows 46 and 47; `paper_registry/Tran2021.toml` finding `TRAN-THM-2-52-ATTAINED`; `docs/SPEC_CHANGES.md` entry of 13 December 2026
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `3be7d706a9edf017b98c83809e21c81e691dbf866c6a48886100e858bc548d5c`

## Premises from the source (before reading Lean)

In `literature/books/Tran2021/chapter2-HJ.tex`, Section 2.7 (lines 1465–1471, 1504–1522, 1913–1956):
- Assumption `\eqref{con:H-maximal-sub-coercive}`: $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for all $R > 0$, $p \mapsto H(x, p)$ is convex for all $x \in \mathbb{R}^n$, and $\lim_{\lvert p \rvert \to \infty} \inf_{x \in \mathbb{R}^n} H(x, p) = +\infty$.
- Closed set $K \subset \mathbb{R}^n$ (line 1913; implicitly nonempty so constants are bounded above in the constrained subsolution class).
- Critical level $\mu_*(K) = \inf \{ \mu \in \mathbb{R} : \text{there is a subsolution } u \in \mathrm{Lip}(\mathbb{R}^n) \text{ to } \eqref{eq:max sub K} \}$ (line 1930).
- Definition 2.51 (lines 1934–1941): $m_\mu(x, K) = \sup \{ u(x) : u \in C(\mathbb{R}^n) \cap C^{0,1}(\mathbb{R}^n \setminus K) \text{ is a viscosity subsolution to } \eqref{eq:max sub K} \}$, where $H(x, Du) = \mu$ in $\mathbb{R}^n \setminus K$ and $u \le 0$ on $K$.
- Theorem 2.52 (lines 1950–1953) states that for $\mu \ge \mu_*(K)$, $m_\mu(\cdot, K) \in C^{0,1}(\mathbb{R}^n \setminus K)$ and $m_\mu(\cdot, K)$ is a viscosity solution to `\eqref{eq:max sub K}`, noting on line 1956 that the proof "follows exactly that of Theorem 2.39".
- Documented readings and repairs:
  1. `C^{0,1}(\mathbb{R}^n \setminus K)` is read as locally Lipschitz near each point of $\mathbb{R}^n \setminus K$ with one constant (`TRAN` misprint row 46; `docs/SPEC_CHANGES.md`, 13 December 2026), since $m_\mu(\cdot, \{0\}) = \mu\lvert x \rvert$ is unbounded and Theorem 2.39's proof bounds $\lVert Dm_\mu \rVert_{L^\infty} \le C_\mu$ on $\mathbb{R}^n \setminus K$.
  2. The Perron-method proof of Theorem 2.39 requires a subsolution in the class; when $K$ is unbounded, $\mu_*(K)$ need not be attained and the class can be empty at $\mu = \mu_*(K)$, so the formal statement adds `(constrainedSubsolutions H μ K).Nonempty` (`TRAN-THM-2-52-ATTAINED`, misprint row 47, `docs/SPEC_CHANGES.md`, 13 December 2026).

## Binder and hypothesis table

Every binder and hypothesis of `PDEBase.HamiltonJacobi.maximalSubsolutionOn_isStaticViscositySolution` (`Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.lean:95-104`), including every field of `IsCoerciveStaticHamiltonian` (`lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:111-120`):

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `n : ℕ` | `source` | Spatial dimension $n$ of $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). |
| `H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ` | `source` | Static Hamiltonian $H(x, p)$ (`con:H-maximal-sub-coercive`). |
| `hH : IsCoerciveStaticHamiltonian H` — field `bdd_ball : ∀ R > 0, Bornology.IsBounded (Function.uncurry H '' (Set.univ ×ˢ Metric.ball 0 R))` | `source` | Boundedness part of $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ (line 1467). |
| `hH : IsCoerciveStaticHamiltonian H` — field `uc_ball : ∀ R > 0, UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R)` | `source` | Uniform continuity part of $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ (line 1467). |
| `hH : IsCoerciveStaticHamiltonian H` — field `coercive : Tendsto (fun p => ⨅ x, H x p) (Bornology.cobounded _) atTop` | `source` | Uniform coercivity $\lim_{\lVert p \rVert \to \infty} \inf_x H(x, p) = +\infty$ (line 1469). |
| `hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x)` | `source` | Convexity of $p \mapsto H(x, p)$ for every $x$ (line 1468). |
| `K : Set (EuclideanSpace ℝ (Fin n))` | `source` | Constraint set $K \subset \mathbb{R}^n$ (line 1913). |
| `hK : IsClosed K` | `source` | Closedness of $K$ (line 1913). |
| `hK_ne : K.Nonempty` | `standing` | Implicit standing assumption of Section 2.7.3 (otherwise constants are unbounded above in `constrainedSubsolutions`). |
| `μ : ℝ` | `source` | Energy level $\mu \in \mathbb{R}$ (line 1952). |
| `hμ : criticalSubsolutionLevelOn H K ≤ μ` | `source` | Condition $\mu \ge \mu_*(K)$ (line 1952). |
| `hne : (constrainedSubsolutions H μ K).Nonempty` | `ruled (docs/SPEC_CHANGES.md, 13 December 2026; finding TRAN-THM-2-52-ATTAINED)` | Ensures the admissible class is nonempty when $\mu = \mu_*(K)$ and $K$ is unbounded; logged in `docs/SPEC_CHANGES.md` (13 December 2026), `paper_registry/Tran2021.toml` (`TRAN-THM-2-52-ATTAINED`), and `paper_registry/misprints/Tran2021.md` (row 47). |

## Constants and witness dependencies

- In the first conclusion `(∃ C : ℝ≥0, ∀ x ∈ Kᶜ, ∃ t ∈ 𝓝 x, LipschitzOnWith C (maximalSubsolutionOn H μ K) t)`, the Lipschitz constant `C` is quantified outside `∀ x ∈ Kᶜ`, so one uniform constant depends only on `H` and `μ` (via coercivity), while the neighborhood `t ∈ 𝓝 x` may depend on `x` (which can be taken to be an open ball around `x` inside `Kᶜ`), matching the proof of Theorem 2.39 and misprint row 46.
- No witnesses with spurious dependencies exist in the remaining conclusions.

## Soundness and proof sketch (for the revised statement)

Under `hH`, `hH_conv`, `hK`, `hK_ne`, `hμ`, and `hne` (including unbounded or disconnected `K`, `n = 0`, and `K = Set.univ`):
1. Coercivity (`hH.coercive`) gives $C_\mu \ge 0$ such that $H(x, p) > \mu$ whenever $\lVert p \rVert > C_\mu$. For any $u \in \mathrm{constrainedSubsolutions}\ H\ \mu\ K$, viscosity subsolutions on an open ball $B \subseteq K^c$ have superdifferentials (and hence Clarke/almost-everywhere gradients via convexity/local Lipschitzness) bounded by $C_\mu$, making $u$ $C_\mu$-Lipschitz on every convex ball $B \subseteq K^c$.
2. Because $K$ is closed and nonempty in finite-dimensional `EuclideanSpace ℝ (Fin n)`, every $x \in K^c$ has a nearest point $y \in K$ with $\lVert x - y \rVert = \operatorname{dist}(x, K) > 0$, and the half-open segment $(y, x]$ lies in $K^c$. Applying the local $C_\mu$-Lipschitz bound along $[y, x]$ and continuity at $y \in K$ with $u(y) \le 0$ gives $u(x) \le C_\mu \operatorname{dist}(x, K) < \infty$. Together with `hne`, the set $\{ u(x) : u \in \mathrm{constrainedSubsolutions}\ H\ \mu\ K \}$ is nonempty and bounded above at every $x \in \mathbb{R}^n$, so `maximalSubsolutionOn H μ K` is a genuine pointwise supremum (no `sSup ∅ = 0` or unbounded `sSup` junk values).
3. On each convex open ball $B \subseteq K^c$, $m_\mu(\cdot, K)$ is the pointwise supremum of a nonempty bounded-above family of $C_\mu$-Lipschitz functions, hence is $C_\mu$-Lipschitz on $B$. This establishes the first conclusion with uniform constant $C_\mu$ (`K = Set.univ` makes `Kᶜ = ∅` trivial). On $K$, every member satisfies $u(x) \le 0$, so `sSup` satisfies $m_\mu(x, K) \le 0$ (`∀ x ∈ K, maximalSubsolutionOn H μ K x ≤ 0`).
4. By stability of static viscosity subsolutions under pointwise suprema of locally equicontinuous (uniformly $C_\mu$-Lipschitz) subsolutions on the open set $K^c$, `m_μ(·, K)` is a viscosity subsolution on $K^c$. If the supersolution condition failed at some $x_0 \in K^c$ (note $n = 0$ makes $K^c = \emptyset$ since $K$ is nonempty in a singleton space, so $n \ge 1$ whenever $K^c$ is nonempty), a standard Perron bump supported in a small ball $B(x_0, r) \subseteq K^c$ glued onto a finite maximum of members covering the compact sphere $\partial B(x_0, r)$ would produce a member strictly exceeding $m_\mu(x_0, K)$ at $x_0$, contradiction.

## Comparison checks

- **Source against note:** Faithful with documented readings/repairs. The note explicitly records `K.Nonempty` (standing assumption), `(constrainedSubsolutions H μ K).Nonempty` (finding `TRAN-THM-2-52-ATTAINED`, misprint row 47, `docs/SPEC_CHANGES.md`), and the uniform local Lipschitz reading of $C^{0,1}(\mathbb{R}^n \setminus K)$ (misprint row 46, `docs/SPEC_CHANGES.md`).
- **Note against Lean:** Exact match between `## Statement` and `Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.lean:95-104` across all binders, hypotheses, and the three conclusions.
- **Vacuity and junk values:** Non-vacuous (e.g., $n = 1$, $H(x, p) = \lVert p \rVert$, $K = \{0\}$, $\mu = 1$, where $0 \in \mathrm{constrainedSubsolutions}\ H\ 1\ \{0\}$ and $m_1(x, \{0\}) = \lvert x \rvert$). `hne` eliminates empty `sSup` junk; finite-dimensional nearest point in closed nonempty `K` ensures upper boundedness; when $K = \mathbb{R}^n$, $K^c = \emptyset$ so conclusions 1–2 hold vacuously and conclusion 3 holds since $u \le 0$ on $K$.
- **Readability and weak targets:** Clear, faithful statement of Theorem 2.52 under the documented nonemptiness hypothesis.
- **Challenge configuration:** `PDEBase.HamiltonJacobi.maximalSubsolutionOn_isStaticViscositySolution` is listed in `Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.json` with standard `permitted_axioms` (`propext`, `Quot.sound`, `Classical.choice`).
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `coherence: 1517 notes, 0 problems` with no warnings for `Maximal-Subsolution-On-Set-Solution`.
