# Fidelity audit: `Aubry-Set-Comparison`

- **Note:** `vault/PDEBase/HamiltonJacobi/Aubry-Set-Comparison.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.le_of_le_on_projectedAubrySet`
- **Challenge module:** `Challenges/PDEBase/HamiltonJacobi/AubrySet.lean` (lines 130–139)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Theorem 7.39 (`thm: CP with Aubry set`, `literature/books/Tran2021/chapter-weakkam.tex`, lines 1697–1702; proof lines 1705–1729), generalized via Remark 7.34 (`chapter-weakkam.tex`, lines 1576–1584) and owner decisions 2 and 9 in `docs/proposals/TRAN-CH7-STATEMENTS.md` (lines 884, 891).

## Source statement

Theorem 7.39 (`thm: CP with Aubry set`) states: let $u_1, u_2 \in \mathrm{Lip}(\mathbb{T}^n)$ be a viscosity subsolution and a viscosity supersolution, respectively, of
$$H(x, Du) = \overline{H}(0) \quad \text{in } \mathbb{T}^n.$$
If $u_1 \le u_2$ on $\mathcal{A}$ (the projected Aubry set), then $u_1 \le u_2$ in $\mathbb{T}^n$.

While Chapter 7's standing assumption `eq: H weak KAM` (`chapter-weakkam.tex`, lines 17–21) assumes $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ uniformly convex in $p$, Remark 7.34 (`chapter-weakkam.tex`, lines 1576–1584) explicitly notes that the PDE-side Aubry set theory extends verbatim to continuous periodic Hamiltonians $H \in C(\mathbb{T}^n \times \mathbb{R}^n)$ that are convex in $p$ and coercive uniformly in $x$. Owner decision 9 (`docs/proposals/TRAN-CH7-STATEMENTS.md`, line 891) adopts Remark 7.34's generality for Theorems 7.31–7.40.

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n \ge 0$ of $\mathbb{T}^n$ (modeled via $\mathbb{Z}^n$-periodic functions on $\mathbb{R}^n$). |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Hamiltonian $H(x, p)$. |
| `hH.continuous : Continuous (Function.uncurry H)` | `standing` | Continuity of $H$, from Remark 7.34 (`chapter-weakkam.tex`, lines 1576–1584), strictly weaker than `eq: H weak KAM`. |
| `hH.periodic : ∀ (k : Fin n → ℤ) y p, H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p` | `standing` | $\mathbb{Z}^n$-periodicity of $H(\cdot, p)$, expressing $H$ on $\mathbb{T}^n \times \mathbb{R}^n$ (`chapter-weakkam.tex`, lines 17–21, 1576–1584). |
| `hH.coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p, R ≤ ‖p‖ → M ≤ H y p` | `standing` | Uniform coercivity in $p$ (`chapter-weakkam.tex`, lines 1576–1584). |
| `hconv : ∀ x, ConvexOn ℝ Set.univ (H x)` | `standing` | Convexity of $p \mapsto H(x, p)$ for every $x$ (`chapter-weakkam.tex`, lines 1576–1584). |
| `{c : ℝ}` | `source` | Critical energy level $\overline{H}(0)$. |
| `hc : IsCellConstant H 0 c` (`∃ v, Continuous v ∧ IsPeriodic v ∧ IsCellSolution H 0 c v`) | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2, line 884)` | Encodes $c = \overline{H}(0)$ uniquely via existence of a continuous periodic cell solution without invoking `effectiveHamiltonian` inside a challenge. |
| `{u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Candidate subsolution and supersolution lifted from $\mathbb{T}^n$ to $\mathbb{R}^n$. |
| `h₁` conjunct 1 (`∃ K : NNReal, LipschitzWith K u₁`) | `source` | $u_1$ is Lipschitz on $\mathbb{R}^n$ ($u_1 \in \mathrm{Lip}(\mathbb{T}^n)$). |
| `h₁` conjunct 2 (`IsPeriodic u₁`) | `source` | $u_1$ is $\mathbb{Z}^n$-periodic ($u_1 \in \mathrm{Lip}(\mathbb{T}^n)$). |
| `h₁` conjunct 3 (`IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - c) u₁`) | `source` | Viscosity subsolution of $H(x, Du_1) - c = 0$ on $\mathbb{R}^n$ (`Set.univ` is open, so `frechetSuperdiffWithin Set.univ` equals `frechetSuperdiff`). |
| `h₂` conjunct 1 (`∃ K : NNReal, LipschitzWith K u₂`) | `source` | $u_2$ is Lipschitz on $\mathbb{R}^n$ ($u_2 \in \mathrm{Lip}(\mathbb{T}^n)$). |
| `h₂` conjunct 2 (`IsPeriodic u₂`) | `source` | $u_2$ is $\mathbb{Z}^n$-periodic ($u_2 \in \mathrm{Lip}(\mathbb{T}^n)$). |
| `h₂` conjunct 3 (`IsStaticViscositySupersolution Set.univ (fun x _ p => H x p - c) u₂`) | `source` | Viscosity supersolution of $H(x, Du_2) - c = 0$ on $\mathbb{R}^n$. |
| `hle : ∀ y ∈ projectedAubrySet H c, u₁ y ≤ u₂ y` | `source` | $u_1 \le u_2$ on the projected Aubry set $\mathcal{A}$ (lifted to $\mathbb{R}^n$, equivalent to $\mathcal{A} \subseteq \mathbb{T}^n$ by periodicity). |

## Conclusion audit

- **Lean conclusion:** `∀ x, u₁ x ≤ u₂ x`.
- Matches "$u_1 \le u_2$ in $\mathbb{T}^n$" identically since $u_1, u_2$ are $\mathbb{Z}^n$-periodic functions on $\mathbb{R}^n$.
- No existential constants are quantified in the conclusion, so there are no quantifier-scope or constant-dependence issues.

## Mathematical truth, generalization check, edge cases, and vacuity

- **Generalization validity (Remark 7.34):** The theorem holds under `IsPeriodicCoerciveHamiltonian H` and `∀ x, ConvexOn ℝ Set.univ (H x)` without $C^2$ regularity or Lipschitz continuity of $H$ in $x$:
  1. For any $\delta > 0$, setting $\bar u_2 = u_2 + \delta$, periodicity and continuity give an open bounded set $U$ with $\overline{U} \cap \mathcal{A} = \emptyset$ (in fact covering a fundamental cell minus a neighborhood of $\mathcal{A}$, lifted periodically if working globally or via periodic compactness on $\mathbb{T}^n$) such that $u_1 \le \bar u_2 - 3\delta/4$ on $\mathbb{R}^n \setminus (U + \mathbb{Z}^n)$.
  2. Taking $w \in \mathrm{periodicLipschitzSubsolutions}(H, c)$ strict on $U$ ($H(x, Dw) \le c - \varepsilon_U$ in $U$, Proposition 7.38) and $\bar u_1 = s u_1 + (1 - s) w$ with $s \in (0, 1)$ close to $1$, convex combinations of Lipschitz viscosity subsolutions are viscosity subsolutions under only continuity and convexity in $p$ (via Rademacher's theorem almost everywhere, uniform continuity of $H$ on compact $\mathbb{T}^n \times \overline{B}(0, K)$, and standard mollification plus Jensen's inequality). Thus $\bar u_1$ satisfies $H(x, D\bar u_1) \le c - (1 - s)\varepsilon_U$ on $U + \mathbb{Z}^n$.
  3. Because $\bar u_1$ and $\bar u_2$ are Lipschitz (say $K$-Lipschitz), standard variable doubling on $\bar u_1(x) - \bar u_2(y) - \frac{1}{2\alpha} \|x - y\|^2$ for the discounted equation $\lambda \bar u_i + H(x, D\bar u_i) = \dots$ bounds $\|p_\alpha\| = \|x_\alpha - y_\alpha\| / \alpha \le 2K$ and $\|x_\alpha - y_\alpha\| \le 2K\alpha \to 0$, so uniform continuity of periodic continuous $H$ on $\mathbb{R}^n \times \overline{B}(0, 2K)$ gives $H(y_\alpha, p_\alpha) - H(x_\alpha, p_\alpha) \to 0$ without needing any Lipschitz modulus of $H$ in $x$. Taking $\lambda > 0$ small, then $s \to 1$, then $\delta \to 0$ yields $u_1 \le u_2$.
- **Edge cases ($n = 0$):** When $n = 0$, $\mathbb{R}^0$ is a single point $\{0\}$, $S(0, 0) = 0$ solves the cell problem at $c = H(0, 0)$, so `projectedAubrySet H c = {0}`, and `hle` directly gives `u₁ 0 ≤ u₂ 0`.
- **Non-vacuity:** Witnessed by $H(x, p) = \|p\|^2$ with $c = 0$ (solution $v = 0$, $\mathcal{A} = \mathbb{R}^n$), and in $n = 1$ by $H(x, p) = \|p\| - (1 - \cos(2\pi x))$ with $c = 0$ (where $\mathcal{A} = \mathbb{Z}$ is a proper subset).
- **Note consistency:** `vault/PDEBase/HamiltonJacobi/Aubry-Set-Comparison.md` prose, metadata (`type: "theorem"`, `authored_by: ["claude"]`, links), and `## Fidelity` accurately match the Lean signature and source.

Verdict: PASS
