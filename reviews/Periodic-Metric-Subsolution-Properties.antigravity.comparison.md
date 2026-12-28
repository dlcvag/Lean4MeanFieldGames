# Fidelity audit: `Periodic-Metric-Subsolution-Properties`

- **Note:** `vault/PDEBase/HamiltonJacobi/Periodic-Metric-Subsolution-Properties.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.periodicMetricSubsolution_properties`
- **Challenge module:** `Challenges/PDEBase/HamiltonJacobi/AubrySet.lean` (lines 43–62)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Theorem 7.31 (`thm: properties of metric problem in T^n`, `literature/books/Tran2021/chapter-weakkam.tex`, lines 1487–1505; recalling Theorem 2.45 in `literature/books/Tran2021/chapter2-HJ.tex`, lines 1638–1656), generalized via Remark 7.34 (`chapter-weakkam.tex`, lines 1576–1584) and owner decisions 1, 2, and 9 in `docs/proposals/TRAN-CH7-STATEMENTS.md` (lines 883–884, 891).

## Source statement

Theorem 7.31 (`thm: properties of metric problem in T^n`) states, under `eq: H weak KAM`:
- **(i)** For each $y \in \mathbb{T}^n$, $x \mapsto S(x, y)$ is Lipschitz and is the maximal solution to
  $$H(x, Du(x)) = \overline{H}(0) \quad \text{in } \mathbb{T}^n \setminus \{y\}, \qquad u(y) = 0.$$
  In particular, $S(y, y) = 0$.
- **(ii)** For $x, y, z \in \mathbb{T}^n$, $S(x, y) + S(y, z) \ge S(x, z)$.

By Remark 7.34 (`chapter-weakkam.tex`, lines 1576–1584) and owner decision 9 (`docs/proposals/TRAN-CH7-STATEMENTS.md`, line 891), `eq: H weak KAM` is relaxed to $H \in C(\mathbb{T}^n \times \mathbb{R}^n)$ convex in $p$ and coercive uniformly in $x$.

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n \ge 0$ of $\mathbb{T}^n$ (modeled on $\mathbb{R}^n$). |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Hamiltonian $H(x, p)$. |
| `hH.continuous : Continuous (Function.uncurry H)` | `standing` | Continuity of $H$, from Remark 7.34 (`chapter-weakkam.tex`, lines 1576–1584), strictly weaker than `eq: H weak KAM`. |
| `hH.periodic : ∀ (k : Fin n → ℤ) y p, H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p` | `standing` | $\mathbb{Z}^n$-periodicity of $H(\cdot, p)$, expressing $H$ on $\mathbb{T}^n \times \mathbb{R}^n$ (`chapter-weakkam.tex`, lines 17–21, 1576–1584). |
| `hH.coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p, R ≤ ‖p‖ → M ≤ H y p` | `standing` | Uniform coercivity in $p$ (`chapter-weakkam.tex`, lines 1576–1584). |
| `hconv : ∀ x, ConvexOn ℝ Set.univ (H x)` | `standing` | Convexity of $p \mapsto H(x, p)$ (`chapter-weakkam.tex`, lines 1576–1584), used both in Remark 7.34 and in removable-singularity maximality. |
| `{c : ℝ}` | `source` | Critical level $\overline{H}(0)$. |
| `hc : IsCellConstant H 0 c` (`∃ v, Continuous v ∧ IsPeriodic v ∧ IsCellSolution H 0 c v`) | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2, line 884)` | Uniquely characterizes $c = \overline{H}(0)$ without naming `effectiveHamiltonian` in a challenge. |

## Conclusion audit

- **Part (i)** quantifies universally over `y : EuclideanSpace ℝ (Fin n)` and asserts the conjunction:
  1. `(∃ K : NNReal, LipschitzWith K (fun x => S x y)) ∧ IsPeriodic (fun x => S x y)`: captures "$x \mapsto S(x, y)$ is Lipschitz on $\mathbb{T}^n$". The Lipschitz constant `K` may depend on `y` (here `R` from coercivity works even uniformly in `y`).
  2. `S y y = 0`: captures $S(y, y) = 0$.
  3. `IsStaticViscositySolution Ω_y (fun x _ p => H x p - c) (fun x => S x y)`, where $\Omega_y = \{x : \forall k \in \mathbb{Z}^n,\; x \ne y + k\}$ is the open $\mathbb{Z}^n$-invariant lift of $\mathbb{T}^n \setminus \{y\}$ (owner decision 1, `docs/proposals/TRAN-CH7-STATEMENTS.md`, line 883). Note the critical detail that all translates $y + k$ are excluded, not only $y$ itself.
  4. Maximality: for every `w` with `∃ K, LipschitzWith K w`, `IsPeriodic w`, `IsStaticViscositySubsolution Ω_y (fun x _ p => H x p - c) w`, and `w y = 0`, we have `∀ x, w x ≤ S x y`. Reading "maximal solution" as maximal among Lipschitz periodic subsolutions on $\mathbb{T}^n \setminus \{y\}$ vanishing at $y$ matches Corollary 2.41's reading of Theorem 2.45 in Chapter 2, is stronger than maximality among solutions, and implies it together with (3).
- **Part (ii)** asserts `∀ x y z, S x z ≤ S x y + S y z`, matching $S(x, y) + S(y, z) \ge S(x, z)$ on $\mathbb{T}^n$.
- No existential constants in the conclusion have improper quantifier scope (`K` in (i.1) sits inside `∀ y`, matching "For each $y \in \mathbb{T}^n$, $x \mapsto S(x, y)$ is Lipschitz").

## Mathematical truth, Remark 7.34 proof sketch, edge cases, and vacuity

- **Generalization validity (Remark 7.34):**
  1. `hc` supplies a continuous periodic cell solution `v₀`, which is `R`-Lipschitz by `hH.coercive` (where `R` satisfies `∀ y p, R ≤ ‖p‖ → c + 1 ≤ H y p`), so `periodicLipschitzSubsolutions H c` is nonempty (`v₀` belongs to it) and every member `v` is `R`-Lipschitz on $\mathbb{R}^n$.
  2. By $\mathbb{Z}^n$-periodicity of `v`, shifting `x - y` by `k ∈ ℤⁿ` into `[0, 1]ⁿ` gives `v x - v y ≤ R √n` uniformly in `v`, so the `sSup` defining `S x y` is over a nonempty bounded-above set (genuine supremum, no junk value), `S(y, y) = 0`, and `x ↦ S(x, y)` is `R`-Lipschitz and $\mathbb{Z}^n$-periodic.
  3. As a pointwise supremum of equi-Lipschitz viscosity subsolutions of `H(x, Dv) - c ≤ 0` on $\mathbb{R}^n$, `S(·, y)` is a viscosity subsolution on $\mathbb{R}^n$ and hence on $\Omega_y$.
  4. For the supersolution property on $\Omega_y$, suppose $\varphi \in C^1(\Omega_y)$ touches `S(·, y)` strictly from below at $x_0 \in \Omega_y$ with $H(x_0, D\varphi(x_0)) < c$; lifting $\varphi + \delta$ restricted to a small open ball $B(x_0, r)$ with $\overline{B(x_0, r)} \subseteq \Omega_y$ (and its disjoint $\mathbb{Z}^n$-translates, possible since $x_0 \notin y + \mathbb{Z}^n$ and $r < \frac{1}{2}$) yields a larger Lipschitz periodic subsolution passing strictly above `S(x_0, y)` while leaving `v(y) = 0` unchanged, contradiction (standard Perron argument, needing only continuity of $H$).
  5. For maximality of `w` Lipschitz, $\mathbb{Z}^n$-periodic, subsolution on $\Omega_y$ with `w y = 0`: when $n \ge 1$, the discrete lattice $y + \mathbb{Z}^n$ has Lebesgue measure zero, so by Rademacher's theorem $H(x, Dw(x)) \le c$ a.e. on $\mathbb{R}^n$. Standard mollification `w_ε = ρ_ε * w` together with uniform continuity of periodic continuous $H$ on $\mathbb{R}^n \times \overline{B}(0, K)$ and convexity `hconv` (Jensen's inequality) proves `w_ε` is a subsolution of $H(x, Dw_\varepsilon) \le c + o(1)$ on $\mathbb{R}^n$, and passing $\varepsilon \to 0$ shows `w` is a viscosity subsolution on all of $\mathbb{R}^n$, hence `w ∈ periodicLipschitzSubsolutions H c` and `w x = w x - w y ≤ S x y`. (When $n = 0$, $\mathbb{R}^0 = \{0\}$, `w` and `S(·, 0)` both vanish at $0$, so `w 0 = 0 ≤ 0 = S 0 0` directly.)
  6. Triangle inequality: for any `v ∈ periodicLipschitzSubsolutions H c`, $v(x) - v(z) = (v(x) - v(y)) + (v(y) - v(z)) \le S(x, y) + S(y, z)$, so taking `sSup` over `v` gives $S(x, z) \le S(x, y) + S(y, z)$.
- **Edge cases ($n = 0$):** $\Omega_y = \emptyset$, so `IsStaticViscositySolution ∅` holds vacuously, `S 0 0 = 0`, `w 0 = 0 ≤ 0`, and all parts hold.
- **Non-vacuity:** Witnessed by $H(x, p) = \|p\|^2$, $c = 0$, $v_0 = 0$, and in $n = 1$ by $H(x, p) = \|p\| - (1 - \cos(2\pi x))$, $c = 0$.
- **Note consistency:** `vault/PDEBase/HamiltonJacobi/Periodic-Metric-Subsolution-Properties.md` prose, metadata, and `## Fidelity` accurately reflect the Lean statement and source (minor non-blocking line-number offset: `## Fidelity` line 34 writes `lines 1474–1477` for the definition of $S$, which is at lines `1476–1479`).

Verdict: PASS
