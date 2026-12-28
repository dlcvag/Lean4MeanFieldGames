# Fidelity audit: `Aubry-Set-Representation-Formula`

- **Note:** `vault/PDEBase/HamiltonJacobi/Aubry-Set-Representation-Formula.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.isLeast_aubry_representation`
- **Challenge module:** `Challenges/PDEBase/HamiltonJacobi/AubrySet.lean` (lines 146–153)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Theorem 7.40 (`thm: rep formula based on Aubry set`, `literature/books/Tran2021/chapter-weakkam.tex`, lines 1737–1743; proof lines 1746–1766), generalized via Remark 7.34 (`chapter-weakkam.tex`, lines 1576–1584) and owner decisions 2, 4, and 9 in `docs/proposals/TRAN-CH7-STATEMENTS.md` (lines 884, 886, 891).

## Source statement

Theorem 7.40 (`thm: rep formula based on Aubry set`) states: let $u \in \mathrm{Lip}(\mathbb{T}^n)$ be a solution to $H(x, Du) = \overline{H}(0)$ in $\mathbb{T}^n$. Then for every $x \in \mathbb{T}^n$,
$$u(x) = \min_{y \in \mathcal{A}} \bigl( u(y) + S(x, y) \bigr).$$

While Chapter 7's standing assumption `eq: H weak KAM` (`chapter-weakkam.tex`, lines 17–21) assumes $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ uniformly convex in $p$, Remark 7.34 (`chapter-weakkam.tex`, lines 1576–1584) explicitly states that the PDE-side Aubry set results extend to $H \in C(\mathbb{T}^n \times \mathbb{R}^n)$ that are convex in $p$ and coercive uniformly in $x$, adopted by owner decision 9 (`docs/proposals/TRAN-CH7-STATEMENTS.md`, line 891).

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n \ge 0$ of $\mathbb{T}^n$ (modeled via $\mathbb{Z}^n$-periodic functions on $\mathbb{R}^n$). |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Hamiltonian $H(x, p)$. |
| `hH.continuous : Continuous (Function.uncurry H)` | `standing` | Continuity of $H$, from Remark 7.34 (`chapter-weakkam.tex`, lines 1576–1584), strictly weaker than `eq: H weak KAM`. |
| `hH.periodic : ∀ (k : Fin n → ℤ) y p, H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p` | `standing` | $\mathbb{Z}^n$-periodicity of $H(\cdot, p)$, expressing $H$ on $\mathbb{T}^n \times \mathbb{R}^n$ (`chapter-weakkam.tex`, lines 17–21, 1576–1584). |
| `hH.coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p, R ≤ ‖p‖ → M ≤ H y p` | `standing` | Uniform coercivity in $p$ (`chapter-weakkam.tex`, lines 1576–1584). |
| `hconv : ∀ x, ConvexOn ℝ Set.univ (H x)` | `standing` | Convexity of $p \mapsto H(x, p)$ for every $x$ (`chapter-weakkam.tex`, lines 1576–1584). |
| `{c : ℝ}` | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2, line 884)` | The given cell solution `hu` guarantees `IsCellConstant H 0 c`, uniquely fixing $c = \overline{H}(0)$ without naming `effectiveHamiltonian` in a challenge. |
| `{u : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Solution $u$ lifted from $\mathbb{T}^n$ to $\mathbb{R}^n$. |
| `hu` conjunct 1 (`Continuous u`) | `source` | Strictly weaker than $u \in \mathrm{Lip}(\mathbb{T}^n)$ in Theorem 7.40, and equivalent under `hH.coercive` because any continuous periodic cell solution is Lipschitz. |
| `hu` conjunct 2 (`IsPeriodic u`) | `source` | $\mathbb{Z}^n$-periodicity expressing $u$ on $\mathbb{T}^n$. |
| `hu` conjunct 3 (`IsCellSolution H 0 c u`) | `source` | Viscosity sub- and supersolution of $H(y, 0 + q) - c = 0$ on `Set.univ` (`frechetSuperdiffWithin Set.univ` and `frechetSubdiffWithin Set.univ` equal ambient Fréchet differentials). |
| `(x : EuclideanSpace ℝ (Fin n))` | `source` | "For every $x \in \mathbb{T}^n$". |

## Conclusion audit

- **Lean conclusion:** `IsLeast ((fun y => u y + periodicMetricSubsolution H c x y) '' projectedAubrySet H c) (u x)`.
- `IsLeast S a` asserts both `a ∈ S` (attained at some `y ∈ projectedAubrySet H c`: `∃ y ∈ 𝒜, u y + S(x, y) = u x`) and `∀ b ∈ S, a ≤ b` (`∀ y ∈ 𝒜, u x ≤ u y + S(x, y)`), accurately capturing $u(x) = \min_{y \in \mathcal{A}} (u(y) + S(x, y))$ without `sInf` empty-set or unboundedness junk values (owner decision 4, `docs/proposals/TRAN-CH7-STATEMENTS.md`, line 886).
- **Constant/witness dependence:** The witness $y \in \mathcal{A}$ attaining the minimum legitimately depends on $(x, u, H, c)$, matching the book.

## Mathematical truth, Remark 7.34 proof sketch, edge cases, and vacuity

- **Generalization validity (Remark 7.34):** The theorem remains true under `IsPeriodicCoerciveHamiltonian H` and `∀ x, ConvexOn ℝ Set.univ (H x)`:
  1. First, `hu` (`Continuous u ∧ IsPeriodic u ∧ IsCellSolution H 0 c u`) implies $u$ is globally Lipschitz because `hH.coercive` yields $R > 0$ with $H(y, p) > c$ for $\|p\| > R$, so every $p \in D^+ u(y)$ has $\|p\| \le R$, which makes continuous $u$ $R$-Lipschitz. Hence `u ∈ periodicLipschitzSubsolutions H c`.
  2. By `hu` (`IsCellConstant H 0 c`), Theorem 7.35 implies `projectedAubrySet H c` is nonempty, $\mathbb{Z}^n$-periodic, and closed (hence $\mathcal{A} \cap [0, 1]^n$ is compact). For fixed $x$, `y ↦ S(x, y)` is continuous and $\mathbb{Z}^n$-periodic, and `u` is continuous and $\mathbb{Z}^n$-periodic, so $y \mapsto u(y) + S(x, y)$ attains its minimum over $\mathcal{A}$ on the compact set $\mathcal{A} \cap [0, 1]^n$; define $v(x) = \min_{y \in \mathcal{A}} (u(y) + S(x, y))$.
  3. Since $u \in \mathrm{periodicLipschitzSubsolutions}(H, c)$, $u(x) - u(y) \le S(x, y)$ for all $x, y$, giving $u(x) \le v(x)$. Moreover, for $x \in \mathcal{A}$, $S(x, x) = 0$ gives $v(x) \le u(x) + S(x, x) = u(x)$, so $u = v$ on $\mathcal{A}$.
  4. Each $x \mapsto u(y) + S(x, y)$ ($y \in \mathcal{A}$) is a Lipschitz periodic cell solution with uniform Lipschitz constant $R$ independent of $y$. Therefore their infimum $v$ is uniformly $R$-Lipschitz, $\mathbb{Z}^n$-periodic, a viscosity supersolution (via attainment $v(x) = u(y_x) + S(x, y_x)$ directly from a test function touching below $v$ and hence below $u(y_x) + S(\cdot, y_x)$), and a viscosity subsolution (at every differentiability point of $v$, any supporting cone from below or mollification / Clarke gradient shows $Dv(x) \in \overline{\mathrm{conv}} \{p : H(x, p) \le c\} = \{p : H(x, p) \le c\}$ by convexity of $H(x, \cdot)$, hence a viscosity subsolution via Theorem 1.24 / Jensen + uniform continuity). Applying `le_of_le_on_projectedAubrySet` (Theorem 7.39) with $u_1 = v$ and $u_2 = u$ yields $v \le u$ everywhere, hence $u = v$ and `IsLeast`.
- **Edge cases ($n = 0$):** When $n = 0$, $\mathbb{R}^0 = \{0\}$, `projectedAubrySet H c = {0}`, `S(0, 0) = 0`, so the image set is `{u 0}` and `IsLeast {u 0} (u 0)` holds trivially.
- **Non-vacuity:** Witnessed by $H(x, p) = \|p\|^2$, $c = 0$, $u = 0$ ($\mathcal{A} = \mathbb{R}^n$, $S \equiv 0$), and in $n = 1$ by $H(x, p) = \|p\| - (1 - \cos(2\pi x))$, $c = 0$, $u(x) = S(x, 0)$ ($\mathcal{A} = \mathbb{Z}$, where the formula holds non-trivially).
- **Note consistency:** `vault/PDEBase/HamiltonJacobi/Aubry-Set-Representation-Formula.md` matches the Lean signature and sources (minor non-blocking citation note: `## Fidelity` line 31 writes proof lines `1746–1778`, whereas the `\end{proof}` ends at line `1766`).

Verdict: PASS
