# Fidelity audit: `Projected-Aubry-Set-Nonempty`

- **Note:** `vault/PDEBase/HamiltonJacobi/Projected-Aubry-Set-Nonempty.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.projectedAubrySet_nonempty`
- **Challenge module:** `Challenges/PDEBase/HamiltonJacobi/AubrySet.lean` (lines 67–72)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Proposition 7.33 (`prop: Aubry set not empty`, `literature/books/Tran2021/chapter-weakkam.tex`, lines 1522–1525; proof lines 1530–1574) and Remark 7.34 (`chapter-weakkam.tex`, lines 1576–1584), with owner decisions 1, 2, and 9 in `docs/proposals/TRAN-CH7-STATEMENTS.md` (lines 883–884, 891).

## Source statement

Proposition 7.33 (`prop: Aubry set not empty`) states under `eq: H weak KAM`: $\mathcal{A} \ne \emptyset$. Remark 7.34 immediately following (`chapter-weakkam.tex`, lines 1582–1584) explicitly states that `eq: H weak KAM` is not needed in full: one only needs $H \in C(\mathbb{T}^n \times \mathbb{R}^n)$ convex in $p$ and coercive uniformly in $x \in \mathbb{T}^n$. Owner decision 9 (`docs/proposals/TRAN-CH7-STATEMENTS.md`, line 891) adopts Remark 7.34's generality.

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

- **Lean conclusion:** `(projectedAubrySet H c).Nonempty`.
- Matches $\mathcal{A} \ne \emptyset$ (a lifted set is nonempty if and only if its quotient image in $\mathbb{T}^n$ is nonempty).
- No existential numerical constants appear in the conclusion.

## Mathematical truth, Remark 7.34 proof sketch, edge cases, and vacuity

- **Generalization validity (Remark 7.34):** If $\mathcal{A} = \emptyset$, then for each $y \in \mathbb{R}^n$, $S(\cdot, y)$ fails the supersolution test at $y$, yielding a $C^1$ test function $\phi$ with $\phi(y) = 0 \le S(x, y) - \phi(x)$ strictly near $y$ and $H(y, D\phi(y)) < c$. For small $r \in (0, \frac{1}{2})$ and $\varepsilon_y > 0$, setting $\psi_y(x) = \max\{S(x, y), \phi(x) + \varepsilon_y\}$ on $\bigcup_{k \in \mathbb{Z}^n} B(y + k, r)$ and $S(x, y)$ elsewhere defines a Lipschitz $\mathbb{Z}^n$-periodic subsolution of $H(x, D\psi_y) \le c$ on $\mathbb{R}^n$ that also satisfies $H(x, D\psi_y) \le c - \varepsilon_y$ on $B(y + k, r_y)$. Compactness of $[0, 1]^n$ yields finitely many $y_1, \dots, y_m$ whose $\mathbb{Z}^n$-translated balls cover $\mathbb{R}^n$; setting $\psi = \frac{1}{m} \sum_{i=1}^m \psi_{y_i}$ and using convexity `hconv`, uniform Lipschitz bound, and uniform continuity of periodic $H$ on $\mathbb{R}^n \times \overline{B}(0, R)$, mollifying $\psi$ gives a smooth periodic $\psi_\delta$ with $H(x, D\psi_\delta(x)) \le c - \varepsilon/2$ everywhere on $\mathbb{R}^n$. Testing a continuous periodic cell solution $v$ from `hc` at a minimum point of $v - \psi_\delta$ gives $H(x_0, D\psi_\delta(x_0)) \ge c$, a contradiction.
- **Edge cases ($n = 0$):** $\mathbb{R}^0 = \{0\}$, $S(0, 0) = 0$, and $H(0, 0) = c$ from `hc`, so $0 \in \mathrm{projectedAubrySet}\ H\ c$.
- **Non-vacuity:** Witnessed by $H(x, p) = \|p\|^2$, $c = 0$, $v = 0$ ($\mathcal{A} = \mathbb{R}^n$), and in $n = 1$ by $H(x, p) = \|p\| - (1 - \cos(2\pi x))$, $c = 0$ ($\mathcal{A} = \mathbb{Z}$).
- **Note consistency:** `vault/PDEBase/HamiltonJacobi/Projected-Aubry-Set-Nonempty.md` matches the Lean signature and source accurately (minor non-blocking note: `## Proof idea` line 24 cites Theorem 4.12 for the inf-sup formula `General representation for effective H`, which sits in Section 4.3).

Verdict: PASS
