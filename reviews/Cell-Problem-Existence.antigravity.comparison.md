# Fidelity audit: `Cell-Problem-Existence`

Rechecked on 11 December 2026; the statement is unchanged. (Updated fingerprint `263387dd51be9c6fccd571ffe5a5a1e95523abf25964def60b9ee5b24617215a`; `git diff 1c38cc3d HEAD` confirms that only the missing wikilink `[[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]]` was added to line 17 of `vault/PDEBase/HamiltonJacobi/Cell-Problem-Existence.md`, leaving the mathematical statement, challenge, and Lean declarations unchanged.)

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Cell-Problem-Existence.md`
- **Lean declarations:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_lipschitz_cell_solution` and `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.existsUnique_isCellConstant` (`Challenges/PDEBase/HamiltonJacobi/CellProblemExistence.lean:68-83`, proved in `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:385-390, 485-490`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.CellProblemExistence` (`Challenges/PDEBase/HamiltonJacobi/CellProblemExistence.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-periodic.tex`, Theorem 4.3 (`Cell problem theorem`, lines 249–253; existence proof lines 267–325; uniqueness proof lines 329–344; basic assumptions lines 32, 72–78)
- **Fingerprint:** `e22c501c55e619afbcdf04cb3525388c5d76fda48fb1b633562e17896640032f`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 4 (`chapter-periodic.tex`):
- **Standing assumptions (lines 32, 72–78):** $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ is continuous (line 32), $\mathbb{Z}^n$-periodic in $y$ (`\eqref{H periodic}`, lines 72–74), and coercive uniformly in $y$ (`\eqref{H coercive}`, lines 76–78: $\lim_{\lvert p \rvert \to \infty} H(y, p) = +\infty$ uniformly for $y \in \mathbb{R}^n$).
- **Theorem 4.3 (`Cell problem theorem`, lines 249–253):** Fix $p \in \mathbb{R}^n$. There exists a unique constant $c \in \mathbb{R}$ such that the cell problem $H(y, p + Dv(y)) = c$ in $\mathbb{T}^n$ (`\eqref{Lec31-Cell}`, line 229) has a viscosity solution $v \in \mathrm{Lip}(\mathbb{T}^n)$. In the existence proof (lines 299–325), the normalized limit $v$ solves the cell problem, is $K$-Lipschitz and $\mathbb{Z}^n$-periodic, and satisfies $v(0) = 0$ (row 28 of `paper_registry/misprints/Tran2021.md` documents that lines 301 and 316 misprint $\min_{\mathbb{T}^n} v = 0$ where the construction $w^\lambda = v^\lambda - v^\lambda(0)$ actually yields $v(0) = 0$).

## Binder and hypothesis table

Every binder, hypothesis, and every field of `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian` (identical across `exists_lipschitz_cell_solution` and `existsUnique_isCellConstant`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `standing` | Ambient dimension $n$ of $\mathbb{R}^n$ and $\mathbb{T}^n = \mathbb{R}^n / \mathbb{Z}^n$ (lines 32, 229, 251); both statements also hold when $n = 0$. |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Hamiltonian $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ (line 32). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `continuous : Continuous (Function.uncurry H)` | `standing` | Continuity of $H$ (Chapter 4 introduction, line 32). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `periodic : ∀ (k : Fin n → ℤ) (y p : EuclideanSpace ℝ (Fin n)), H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p` | `source` | $\mathbb{Z}^n$-periodicity of $y \mapsto H(y, p)$ (`H periodic`, lines 72–74; Theorem 4.3, line 250). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ → M ≤ H y p` | `source` | Uniform coercivity in $p$ (`H coercive`, lines 76–78; Theorem 4.3, line 250). |
| `p : EuclideanSpace ℝ (Fin n)` | `source` | Fixed vector $p \in \mathbb{R}^n$ (Theorem 4.3, line 251). |

## Constants and witness dependencies

- In `exists_lipschitz_cell_solution`: the cell constant `c : ℝ`, periodic solution `v : EuclideanSpace ℝ (Fin n) → ℝ`, and Lipschitz constant `K : ℝ≥0` depend on `n`, `H`, and `p`, matching Theorem 4.3 and its proof.
- In `existsUnique_isCellConstant`: the uniquely existing constant `c : ℝ` depends on `n`, `H`, and `p`, matching Theorem 4.3.

## Comparison checks

- **Source against note:** Faithful. Tran's Theorem 4.3 combines existence of $v \in \mathrm{Lip}(\mathbb{T}^n)$ with existence and uniqueness of $c \in \mathbb{R}$; `Cell-Problem-Existence` captures the explicit Lipschitz periodic solution (`exists_lipschitz_cell_solution`, including the harmless additive normalization $v(0) = 0$ matching `w^λ = v^λ - v^λ(0)` and row 28 of `paper_registry/misprints/Tran2021.md`) and unique existence of a cell constant (`existsUnique_isCellConstant`, using continuous $\mathbb{Z}^n$-periodic solutions, which equals Lipschitz solutions under coercivity). Minor metadata note: YAML front matter has `sources: []`, while the Fidelity section cites Tran (2021), Theorem 4.3.
- **Note against Lean:** Exact match between `vault/PDEBase/HamiltonJacobi/Cell-Problem-Existence.md`, `Challenges/PDEBase/HamiltonJacobi/CellProblemExistence.lean:68-83`, and `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:385-390, 485-490`.
- **Vacuity and junk values:** Non-vacuous: take $n = 1$, $H(y, q) = \|q\|^2$, $p = 0$, $c = 0$, $v = 0$, and $K = 0$ (also valid at $n = 0$). No junk derivatives, integrals, infima, suprema, or divisions appear (`IsCellSolution` uses Fréchet super-/subdifferentials via `IsStaticViscositySolution Set.univ`).
- **Readability and weak targets:** Clear, faithful statement of the full Theorem 4.3.
- **Challenge configuration:** Both `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_lipschitz_cell_solution` and `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.existsUnique_isCellConstant` are listed in `Challenges/PDEBase/HamiltonJacobi/CellProblemExistence.json` with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` now reports `1204 notes, 0 problems` (the missing wikilink to `Smooth-Periodic-Function` was added in this revision). There are no zero-argument `Prop` definitions in the statement's closure.
