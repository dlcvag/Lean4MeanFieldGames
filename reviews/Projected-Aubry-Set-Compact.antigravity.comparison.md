# Fidelity audit: `Projected-Aubry-Set-Compact`

- **Note:** `vault/PDEBase/HamiltonJacobi/Projected-Aubry-Set-Compact.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.projectedAubrySet_nonempty_compact`
- **Challenge module:** `Challenges/PDEBase/HamiltonJacobi/AubrySet.lean` (lines 78–85)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Theorem 7.35 (`thm: Aubry set compact`, `literature/books/Tran2021/chapter-weakkam.tex`, lines 1587–1590; proof lines 1592–1614), generalized via Remark 7.34 (`chapter-weakkam.tex`, lines 1576–1584) and owner decisions 1, 2, and 9 in `docs/proposals/TRAN-CH7-STATEMENTS.md` (lines 883–884, 891).

## Source statement

Theorem 7.35 (`thm: Aubry set compact`) states, under `eq: H weak KAM`: $\mathcal{A}$ is a nonempty, compact subset of $\mathbb{T}^n$.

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

The Lean conclusion is a three-part conjunction:
1. `(projectedAubrySet H c).Nonempty`: matches "nonempty".
2. `torusQuotient n ⁻¹' (torusQuotient n '' projectedAubrySet H c) = projectedAubrySet H c`: states that `projectedAubrySet H c` is saturated ($\mathbb{Z}^n$-invariant) under the quotient map $\mathbb{R}^n \to \mathbb{T}^n$, ensuring that the lifted set faithfully represents a subset of $\mathbb{T}^n$ (owner decision 1, `docs/proposals/TRAN-CH7-STATEMENTS.md`, line 883).
3. `IsCompact (torusQuotient n '' projectedAubrySet H c)`: matches "compact subset of $\mathbb{T}^n$" directly in `UnitAddTorus (Fin n)` (and implies closedness of `projectedAubrySet H c` in $\mathbb{R}^n$ since `UnitAddTorus (Fin n)` is Hausdorff and `torusQuotient n` is continuous).

No existential constants or witnesses appear in the conclusion.

## Mathematical truth, Remark 7.34 proof sketch, edge cases, and vacuity

- **Generalization validity (Remark 7.34):**
  1. **Nonemptiness** follows from Proposition 7.33 (`projectedAubrySet_nonempty`) under Remark 7.34's hypotheses.
  2. **Saturation ($\mathbb{Z}^n$-invariance):** Every `v ∈ periodicLipschitzSubsolutions H c` satisfies `v(y + k) = v(y)`, so `S(x, y + k) = S(x, y)` identically for all `k ∈ ℤⁿ`. Thus $y \in \mathcal{A} \iff y + k \in \mathcal{A}$, giving $\pi^{-1}(\pi(\mathcal{A})) = \mathcal{A}$.
  3. **Closedness and torus compactness:** Let $y_j \in \mathcal{A}$ converge to $y \in \mathbb{R}^n$ (or consider $\pi(y_j) \to \pi(y)$ in compact $\mathbb{T}^n$). By uniform coercivity `hH.coercive`, the family $x \mapsto S(x, y_j)$ is uniformly $R$-Lipschitz, $\mathbb{Z}^n$-periodic, and vanishes at $y_j$, hence uniformly bounded. By Arzelà–Ascoli, passing to a subsequence, $S(\cdot, y_j) \to w$ uniformly on $\mathbb{R}^n$ to a Lipschitz periodic function with $w(y) = 0$. By stability of viscosity solutions under uniform convergence (requiring only continuity of $H$), $w$ is a cell solution (`IsCellSolution H 0 c w`). By the triangle inequality $S(x, y_j) \ge S(x, y) - S(y_j, y)$ and continuity of $S(\cdot, y)$, $w(x) \ge S(x, y)$; by maximality of $S(\cdot, y)$ (`periodicMetricSubsolution_properties`), $w(x) \le S(x, y)$. Hence $S(\cdot, y) = w$ is a cell solution, so $y \in \mathcal{A}$. Therefore $\mathcal{A}$ is closed in $\mathbb{R}^n$, so $\mathcal{A} \cap [0, 1]^n$ is compact and its continuous image $\pi(\mathcal{A}) = \pi(\mathcal{A} \cap [0, 1]^n)$ is compact in $\mathbb{T}^n$.
- **Edge cases ($n = 0$):** $\mathbb{R}^0 = \{0\}$, `UnitAddTorus (Fin 0)` is a singleton, and $\mathcal{A} = \{0\}$ is nonempty, saturated, and has compact image.
- **Non-vacuity:** Witnessed by $H(x, p) = \|p\|^2$, $c = 0$ ($\mathcal{A} = \mathbb{R}^n$, $\pi(\mathcal{A}) = \mathbb{T}^n$), and in $n = 1$ by $H(x, p) = \|p\| - (1 - \cos(2\pi x))$, $c = 0$ ($\mathcal{A} = \mathbb{Z}$, $\pi(\mathcal{A}) = \{0\}$).
- **Note consistency:** `vault/PDEBase/HamiltonJacobi/Projected-Aubry-Set-Compact.md` prose, metadata, and `## Fidelity` accurately match the Lean signature and source.

Verdict: PASS
