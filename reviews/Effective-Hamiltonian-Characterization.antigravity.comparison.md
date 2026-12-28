# Fidelity audit: `Effective-Hamiltonian-Characterization`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Characterization.md`
- **Lean declarations:** `PDEBase.HamiltonJacobi.isCellConstant_effectiveHamiltonian` and `PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_of_isCellConstant` (`Challenges/PDEBase/HamiltonJacobi/CellProblemExistence.lean:86-97`, proved in `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:493-504`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.CellProblemExistence` (`Challenges/PDEBase/HamiltonJacobi/CellProblemExistence.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-periodic.tex`, Definition 4.4 (lines 255–260) and Theorem 4.3 (`Cell problem theorem`, lines 249–253; basic assumptions lines 32, 72–78)
- **Fingerprint:** `c534f622dedb406f0d7dcb26250d8280a59d0379493577a0c1751d796d1d1e37`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 4 (`chapter-periodic.tex`):
- **Standing assumptions (lines 32, 72–78):** $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ is continuous (line 32), $\mathbb{Z}^n$-periodic in $y$ (`\eqref{H periodic}`, lines 72–74), and coercive uniformly in $y$ (`\eqref{H coercive}`, lines 76–78).
- **Definition 4.4 (lines 255–260):** For each $p \in \mathbb{R}^n$, Theorem 4.3 gives a unique constant $c \in \mathbb{R}$ for which $H(y, p + Dv) = c$ on $\mathbb{T}^n$ has a viscosity solution $v \in \mathrm{Lip}(\mathbb{T}^n)$, and $\overline{H}(p) := c$ defines the effective Hamiltonian $\overline{H} : \mathbb{R}^n \to \mathbb{R}$.

## Binder and hypothesis table

Every binder, hypothesis, and every field of `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian` across `isCellConstant_effectiveHamiltonian` and `effectiveHamiltonian_eq_of_isCellConstant`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `standing` | Ambient dimension $n$ of $\mathbb{R}^n$ and $\mathbb{T}^n$ (lines 32, 251, 257); also valid at $n = 0$. |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Hamiltonian $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ (line 32). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `continuous : Continuous (Function.uncurry H)` | `standing` | Continuity of $H$ (Chapter 4 introduction, line 32). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `periodic : ∀ (k : Fin n → ℤ) (y p : EuclideanSpace ℝ (Fin n)), H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p` | `source` | $\mathbb{Z}^n$-periodicity (`H periodic`, lines 72–74, 256). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ → M ≤ H y p` | `source` | Uniform coercivity (`H coercive`, lines 76–78, 256). |
| `p : EuclideanSpace ℝ (Fin n)` | `source` | Fixed parameter $p \in \mathbb{R}^n$ (Definition 4.4, line 257). |
| `effectiveHamiltonian_eq_of_isCellConstant`: `{c : ℝ}` | `source` | Candidate constant $c \in \mathbb{R}$ (Definition 4.4, lines 257–258). |
| `effectiveHamiltonian_eq_of_isCellConstant`: `(hc : IsCellConstant H p c)` | `source` | $c$ admits a continuous $\mathbb{Z}^n$-periodic viscosity solution of the cell problem at $p$ (lines 257–258). |

## Constants and witness dependencies

- In `isCellConstant_effectiveHamiltonian`: the existential continuous periodic cell solution `v` guaranteed by `IsCellConstant H p (effectiveHamiltonian hH p)` depends on `n`, `H`, and `p`, matching Theorem 4.3 / Definition 4.4.
- In `effectiveHamiltonian_eq_of_isCellConstant`: the conclusion `effectiveHamiltonian hH p = c` is an equality of reals with no existential witnesses.

## Comparison checks

- **Source against note:** Faithful. Tran defines $\overline{H}(p)$ directly as the unique constant from Theorem 4.3, whereas Lean defines `effectiveHamiltonian hH p` via `Classical.epsilon (IsCellConstant H p)` so no theorem enters the definition; these two theorems establish that `effectiveHamiltonian hH p` is indeed a genuine cell constant and equals every cell constant of $H$ at $p$ (so continuous periodic solutions coincide with Lipschitz torus solutions under `hH`). Minor metadata note: YAML front matter has `sources: []`, while Fidelity cites Tran (2021), Definition 4.4.
- **Note against Lean:** Exact match between `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Characterization.md`, `Challenges/PDEBase/HamiltonJacobi/CellProblemExistence.lean:86-97`, and `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:493-504`.
- **Vacuity and junk values:** Non-vacuous: take $n = 1$, $H(y, q) = \|q\|^2$, $p = 0$, $c = 0$, and $v \equiv 0$ (also holds at $n = 0$). Together these two results guarantee that no junk value of `Classical.epsilon` survives under `hH`.
- **Readability and weak targets:** Clear, faithful bridge characterizing the `Classical.epsilon` definition of `effectiveHamiltonian`.
- **Challenge configuration:** Both `PDEBase.HamiltonJacobi.isCellConstant_effectiveHamiltonian` and `PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_of_isCellConstant` are listed in `Challenges/PDEBase/HamiltonJacobi/CellProblemExistence.json` with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** Zero warnings or problems for `Effective-Hamiltonian-Characterization`, and no zero-argument `Prop` definitions in its closure.
