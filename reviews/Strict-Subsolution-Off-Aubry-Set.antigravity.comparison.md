# Fidelity audit: `Strict-Subsolution-Off-Aubry-Set`

- **Note:** `vault/PDEBase/HamiltonJacobi/Strict-Subsolution-Off-Aubry-Set.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.exists_strict_subsolution_off_aubry`
- **Challenge module:** `Challenges/PDEBase/HamiltonJacobi/AubrySet.lean` (lines 117–124)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Proposition 7.38 (`prop: strict subsolution outside Aubry`, `literature/books/Tran2021/chapter-weakkam.tex`, lines 1662–1669; proof lines 1671–1690), generalized via Remark 7.34 (`chapter-weakkam.tex`, lines 1576–1584) and owner decisions 1, 2, and 9 in `docs/proposals/TRAN-CH7-STATEMENTS.md` (lines 883–884, 891).

## Source statement

Proposition 7.38 (`prop: strict subsolution outside Aubry`) states, under `eq: H weak KAM`: there exists a subsolution $w \in \mathrm{Lip}(\mathbb{T}^n)$ to $H(x, Du) = \overline{H}(0)$ in $\mathbb{T}^n$ that is strict in $\mathbb{T}^n \setminus \mathcal{A}$; more precisely, for each open set $U \subset\subset \mathbb{T}^n \setminus \mathcal{A}$, there exists $\varepsilon_U > 0$ such that
$$H(x, Dw(x)) \le \overline{H}(0) - \varepsilon_U \qquad \text{in } U.$$

By Remark 7.34 (`chapter-weakkam.tex`, lines 1576–1584) and owner decision 9 (`docs/proposals/TRAN-CH7-STATEMENTS.md`, line 891), `eq: H weak KAM` is relaxed to $H \in C(\mathbb{T}^n \times \mathbb{R}^n)$ convex in $p$ and coercive uniformly in $x$.

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n \ge 0$ of $\mathbb{T}^n$ (modeled on $\mathbb{R}^n$). |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Hamiltonian $H(x, p)$. |
| `hH.continuous : Continuous (Function.uncurry H)` | `standing` | Continuity of $H$, from Remark 7.34 (`chapter-weakkam.tex`, lines 1576–1584), strictly weaker than `eq: H weak KAM`. |
| `hH.periodic : ∀ (k : Fin n → ℤ) y p, H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p` | `standing` | $\mathbb{Z}^n$-periodicity of $H(\cdot, p)$, expressing $H$ on $\mathbb{T}^n \times \mathbb{R}^n$ (`chapter-weakkam.tex`, lines 17–21, 1576–1584). |
| `hH.coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p, R ≤ ‖p‖ → M ≤ H y p` | `standing` | Uniform coercivity in $p$ (`chapter-weakkam.tex`, lines 1576–1584). |
| `hconv : ∀ x, ConvexOn ℝ Set.univ (H x)` | `standing` | Convexity of $p \mapsto H(x, p)$ (`chapter-weakkam.tex`, lines 1576–1584). |
| `{c : ℝ}` | `source` | Critical level $\overline{H}(0)$. |
| `hc : IsCellConstant H 0 c` (`∃ v, Continuous v ∧ IsPeriodic v ∧ IsCellSolution H 0 c v`) | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2, line 884)` | Uniquely characterizes $c = \overline{H}(0)$ without naming `effectiveHamiltonian` in a challenge. |

## Conclusion audit

- **Lean conclusion:**
  $$\exists w \in \mathrm{periodicLipschitzSubsolutions}\ H\ c,\; \forall U,\; \mathrm{IsOpen}\ U \to \mathrm{Bornology.IsBounded}\ U \to \mathrm{Disjoint}\ (\mathrm{closure}\ U)\ (\mathrm{projectedAubrySet}\ H\ c) \to \exists \varepsilon_U > 0,\; \mathrm{IsStaticViscositySubsolution}\ U\ (\lambda x\, \_ \, p \mapsto H\ x\ p - (c - \varepsilon_U))\ w.$$
- **Quantifier order and witness dependence:** $w$ sits outside $\forall U$, so a single $w$ (depending only on $H, c$) works simultaneously for every $U$; $\varepsilon_U > 0$ sits inside $\forall U$, so it may depend on $U$ (and $w, H, c$). Both match Proposition 7.38 verbatim.
- **Lifted compact containment:** Requiring `IsOpen U`, `Bornology.IsBounded U`, and `Disjoint (closure U) (projectedAubrySet H c)` in $\mathbb{R}^n$ is the exact lift of $U \subset\subset \mathbb{T}^n \setminus \mathcal{A}$: `closure U` is closed and bounded in finite-dimensional $\mathbb{R}^n$, hence compact, so its image in $\mathbb{T}^n$ is compact inside $\mathbb{T}^n \setminus \pi(\mathcal{A})$; conversely, any open subset compactly contained in $\mathbb{T}^n \setminus \pi(\mathcal{A})$ is finitely covered by quotient images of such $U$, and the subsolution condition is local and $\mathbb{Z}^n$-periodic.
- **`IsStaticViscositySubsolution U (fun x _ p => H x p - (c - εU)) w`:** For open $U$, `frechetSuperdiffWithin U` equals `frechetSuperdiff`, encoding $H(x, Dw) \le c - \varepsilon_U$ in $U$ in the viscosity sense.

## Mathematical truth, Remark 7.34 proof sketch, edge cases, and vacuity

- **Generalization validity (Remark 7.34):**
  1. If `projectedAubrySet H c = Set.univ` (in particular when $n = 0$), any continuous periodic cell solution `v` from `hc` is Lipschitz by `hH.coercive` and satisfies the conclusion trivially because the only bounded open $U$ disjoint from `Set.univ` is $U = \emptyset$ (taking e.g. $\varepsilon_\emptyset = 1$).
  2. Otherwise $\mathbb{R}^n \setminus \mathcal{A}$ is open and nonempty (since $\mathcal{A}$ is closed by `projectedAubrySet_nonempty_compact`). For each $y \notin \mathcal{A}$, the local Perron bump $\psi_y \in \mathrm{periodicLipschitzSubsolutions}\ H\ c$ from Proposition 7.33 (normalized by $\psi_y(0) = 0$) satisfies $|\psi_y(x)| \le R\sqrt{n}$ and $\mathrm{Lip}(\psi_y) \le R$ uniformly in $y$, with $H(x, D\psi_y) \le c - \varepsilon_y$ on $B(y, r_y) + \mathbb{Z}^n$ for some $r_y \in (0, \frac{1}{2})$ and $\varepsilon_y > 0$ such that $\overline{B(y, r_y)} \cap \mathcal{A} = \emptyset$.
  3. By second-countability (Lindelöf property) of $\mathbb{R}^n$, pick a countable subcover $\{B(y_i, r_{y_i})\}_{i \ge 1}$ of $\mathbb{R}^n \setminus \mathcal{A}$ (repeating if finite) and set $w(x) = \sum_{i=1}^\infty 2^{-i} \psi_{y_i}(x)$. The partial convex combinations $w_N = \sum_{i=1}^N 2^{-i} \psi_{y_i} + 2^{-N} \psi_{y_1}$ are $R$-Lipschitz $\mathbb{Z}^n$-periodic subsolutions of $H(x, Dw_N) \le c$ on $\mathbb{R}^n$ (by `hconv`, Rademacher, mollification, and uniform continuity of periodic $H$ on $\mathbb{R}^n \times \overline{B}(0, R)$). For any open bounded $U$ with $\overline{U} \cap \mathcal{A} = \emptyset$, $\overline{U}$ is compact, hence covered by finitely many balls $B(y_1, r_{y_1}), \dots, B(y_{N_0}, r_{y_{N_0}})$. On $U$, every $w_N$ ($N \ge N_0$) is a strict subsolution with margin at least $\varepsilon_U = \min_{1 \le i \le N_0} 2^{-i} \varepsilon_{y_i} > 0$, and passing $N \to \infty$ by uniform convergence stability yields `IsStaticViscositySubsolution U (fun x _ p => H x p - (c - ε_U)) w`.
- **Edge cases ($n = 0$):** $\mathcal{A} = \{0\}$, only $U = \emptyset$ satisfies `Disjoint (closure U) {0}`, and `w = 0`, $\varepsilon_U = 1$ work.
- **Non-vacuity:** Witnessed trivially by $H(x, p) = \|p\|^2$, $c = 0$ ($\mathcal{A} = \mathbb{R}^n$), and non-trivially in $n = 1$ by $H(x, p) = \|p\| - (1 - \cos(2\pi x))$, $c = 0$ ($\mathcal{A} = \mathbb{Z}$, where $w \equiv 0$ is strict on every open bounded $U$ with $\overline{U} \cap \mathbb{Z} = \emptyset$).
- **Note consistency:** `vault/PDEBase/HamiltonJacobi/Strict-Subsolution-Off-Aubry-Set.md` prose, metadata, and `## Fidelity` match the Lean signature and source accurately.

Verdict: PASS
