# Fidelity audit: `Cell-Constant-Uniqueness`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Cell-Constant-Uniqueness.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.isCellConstant_unique` (`Challenges/PDEBase/HamiltonJacobi/CellProblem.lean:27-30`, proved in `lean/PDEBase/HamiltonJacobi/CellProblem.lean:395-398`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.CellProblem` (`Challenges/PDEBase/HamiltonJacobi/CellProblem.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-periodic.tex`, Theorem 4.3 (`Cell problem theorem`, lines 249–253; uniqueness proof lines 329–344; basic assumptions lines 32, 72–78)
- **Fingerprint:** `d4e5824c4a64cb7ce10529ec2e6ad5977adb89a966b333a730a9abad13e6085a`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 4 (`chapter-periodic.tex`):
- **Standing assumptions (lines 32, 72–78):** $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ is continuous (line 32), $\mathbb{Z}^n$-periodic in $y$ (`\eqref{H periodic}`, lines 72–74), and coercive uniformly in $y$ (`\eqref{H coercive}`, lines 76–78: $\lim_{\lvert p \rvert \to \infty} H(y, p) = +\infty$ uniformly for $y \in \mathbb{R}^n$).
- **Theorem 4.3 (`Cell problem theorem`, uniqueness part, lines 249–253 and proof lines 329–344):** Fix $p \in \mathbb{R}^n$. There exists at most one constant $c \in \mathbb{R}$ such that the cell problem $H(y, p + Dv(y)) = c$ in $\mathbb{T}^n$ (`\eqref{Lec31-Cell}`, line 229) admits a viscosity solution $v \in \mathrm{Lip}(\mathbb{T}^n)$ (in fact, Tran's uniqueness proof lines 330–344 starts from two solutions $(v_1, c_1), (v_2, c_2) \in C(\mathbb{T}^n) \times \mathbb{R}$ and deduces $v_1, v_2 \in \mathrm{Lip}(\mathbb{T}^n)$ by coercivity, then $c_1 = c_2$).

## Binder and hypothesis table

Every binder, hypothesis, and every field of `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `standing` | Dimension $n$ of $\mathbb{R}^n$ and $\mathbb{T}^n = \mathbb{R}^n / \mathbb{Z}^n$ (lines 32, 229, 251); the theorem also holds trivially when $n = 0$. |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Hamiltonian $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ (line 32). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `continuous : Continuous (Function.uncurry H)` | `standing` | Continuity of $H$ (Chapter 4 introduction, line 32). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `periodic : ∀ (k : Fin n → ℤ) (y p : EuclideanSpace ℝ (Fin n)), H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p` | `source` | $\mathbb{Z}^n$-periodicity of $y \mapsto H(y, p)$ (`H periodic`, lines 72–74; Theorem 4.3, line 250). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ → M ≤ H y p` | `source` | Uniform coercivity in $p$ (`H coercive`, lines 76–78; Theorem 4.3, line 250). |
| `p : EuclideanSpace ℝ (Fin n)` | `source` | Fixed macroscopic gradient $p \in \mathbb{R}^n$ (Theorem 4.3, line 251). |
| `{c₁ c₂ : ℝ}` | `source` | Two candidate cell constants $c_1, c_2 \in \mathbb{R}$ (Theorem 4.3, line 252; uniqueness proof, line 330). |
| `h₁ : IsCellConstant H p c₁` | `source` | Existence of a continuous $\mathbb{Z}^n$-periodic viscosity solution $v_1$ of $H(y, p + Dv_1) = c_1$ on $\mathbb{R}^n$ (lines 252, 330). |
| `h₂ : IsCellConstant H p c₂` | `source` | Existence of a continuous $\mathbb{Z}^n$-periodic viscosity solution $v_2$ of $H(y, p + Dv_2) = c_2$ on $\mathbb{R}^n$ (lines 252, 330). |

## Constants and witness dependencies

- The conclusion `c₁ = c₂` is an equality of real numbers with no existential witnesses or derived constants.

## Comparison checks

- **Source against note:** Faithful. Tran's Theorem 4.3 combines existence and uniqueness; `Cell-Constant-Uniqueness` states the uniqueness half. Requiring $(v_i, c_i)$ with $v_i \in C(\mathbb{R}^n)$ $\mathbb{Z}^n$-periodic is equivalent to $v_i \in \mathrm{Lip}(\mathbb{T}^n)$ under `IsPeriodicCoerciveHamiltonian` (and strictly stronger as a uniqueness hypothesis), matching line 330 of Tran's proof (`(v₁, c₁), (v₂, c₂) ∈ C(𝕋ⁿ) × ℝ`). Note metadata detail: YAML front matter has `sources: []`, while the note's Fidelity section explicitly cites Tran (2021), Theorem 4.3.
- **Note against Lean:** Exact match between `vault/PDEBase/HamiltonJacobi/Cell-Constant-Uniqueness.md`, `Challenges/PDEBase/HamiltonJacobi/CellProblem.lean:27-30`, and `lean/PDEBase/HamiltonJacobi/CellProblem.lean:395-398`. Under `IsCellConstant` and `IsCellSolution`, `IsStaticViscositySolution Set.univ (fun y _ q => H y (p + q) - c) v` tests against ambient Fréchet super- and subdifferentials (`frechetSuperdiffWithin Set.univ` and `frechetSubdiffWithin Set.univ` equal ambient `frechetSuperdiff` and `frechetSubdiff` on open `Set.univ`).
- **Vacuity and junk values:** Non-vacuous: take $n = 1$, $H(y, q) = \|q\|^2$, $p = 0$, $c_1 = c_2 = 0$, and $v_1 = v_2 = 0$. The definitions use Fréchet super-/subdifferentials and avoid junk derivatives, integrals, infima, suprema, or divisions.
- **Readability and weak targets:** Clear, standalone uniqueness statement matching the book.
- **Challenge configuration:** `PDEBase.HamiltonJacobi.isCellConstant_unique` is listed in `Challenges/PDEBase/HamiltonJacobi/CellProblem.json` with standard `permitted_axioms` (`propext`, `Quot.sound`, `Classical.choice`).
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `1204 notes, 8 problems`, all 8 being missing `Smooth-Periodic-Function` dependency links on other Chapter 4 notes; it reports zero warnings or problems for `Cell-Constant-Uniqueness` (and no zero-argument `Prop` definitions in its closure).
