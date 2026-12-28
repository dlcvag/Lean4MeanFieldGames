# Fidelity audit: `Discounted-Cell-Problem`

Rechecked on 11 December 2026; the statement is unchanged. (Updated fingerprint `a0834e144ad52a3cc6ad18c6ba75b93681fc9741960420b224c43cc60284cf37`; `git diff bc83b6f9 HEAD` confirms that only the missing wikilink `[[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]]` was added to line 17 of `vault/PDEBase/HamiltonJacobi/Discounted-Cell-Problem.md`, leaving the mathematical statement, challenge, and Lean declarations unchanged.)

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Discounted-Cell-Problem.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_discounted_solution` (`Challenges/PDEBase/HamiltonJacobi/CellProblemExistence.lean:54-60`, proved in `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:315-320`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.CellProblemExistence` (`Challenges/PDEBase/HamiltonJacobi/CellProblemExistence.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-periodic.tex`, lines 267–296 (proof of Theorem 4.3, discounted problem `\eqref{discounted lambda - proof of cell problem}`; basic assumptions lines 32, 72–78)
- **Fingerprint:** `de16e663b7aa21ad455782d5979418ca3a4b096a54b7251da97e10d8a10c6c2a`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 4 (`chapter-periodic.tex`):
- **Standing assumptions (lines 32, 72–78):** $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ is continuous (line 32), $\mathbb{Z}^n$-periodic in $y$ (`\eqref{H periodic}`, lines 72–74), and coercive uniformly in $y$ (`\eqref{H coercive}`, lines 76–78).
- **Discounted problem in the proof of Theorem 4.3 (`\eqref{discounted lambda - proof of cell problem}`, lines 267–296):** Fix $p \in \mathbb{R}^n$. For every $\lambda > 0$, the static discounted problem $\lambda v^\lambda + H(y, p + Dv^\lambda) = 0$ on $\mathbb{R}^n$ admits a (unique) Lipschitz viscosity solution $v^\lambda \in \mathrm{Lip}(\mathbb{R}^n)$ that is $\mathbb{Z}^n$-periodic (hence $v^\lambda \in \mathrm{Lip}(\mathbb{T}^n)$), and satisfies the $\lambda$-independent bounds $\sup_{y \in \mathbb{T}^n} \lvert \lambda v^\lambda(y) \rvert \le C_0$ (with $C_0 = \max_{y \in \mathbb{T}^n} \lvert H(y, p) \rvert$) and $\|Dv^\lambda\|_{L^\infty(\mathbb{T}^n)} \le C_1$.

## Binder and hypothesis table

Every binder, hypothesis, and every field of `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `standing` | Ambient dimension $n$ of $\mathbb{R}^n$ and $\mathbb{T}^n$ (lines 32, 270–281); also valid at $n = 0$. |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Hamiltonian $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ (line 32). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `continuous : Continuous (Function.uncurry H)` | `standing` | Continuity of $H$ (Chapter 4 introduction, line 32). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `periodic : ∀ (k : Fin n → ℤ) (y p : EuclideanSpace ℝ (Fin n)), H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p` | `source` | $\mathbb{Z}^n$-periodicity (`H periodic`, lines 72–74, 279). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ → M ≤ H y p` | `source` | Uniform coercivity (`H coercive`, lines 76–78, 293). |
| `p : EuclideanSpace ℝ (Fin n)` | `source` | Fixed parameter $p \in \mathbb{R}^n$ (line 267/251). |
| Inner `lam : ℝ` and `0 < lam` | `source` | Discount parameter $\lambda > 0$ quantified inside `C₀` and `K` (lines 268, 293). |

## Constants and witness dependencies

- In `∃ (C₀ : ℝ) (K : ℝ≥0), ∀ lam : ℝ, 0 < lam → ∃ v, ...`, the bounds `C₀` and `K` are quantified before `lam`, so they depend only on `n`, `H`, and `p` (independent of `λ`), matching lines 284–293 of Tran verbatim.
- The solution `v : EuclideanSpace ℝ (Fin n) → ℝ` depends on `n`, `H`, `p`, and `lam`, matching $v^\lambda$.

## Comparison checks

- **Source against note:** Faithful. As documented in Fidelity, this is an unnumbered step from the proof of Theorem 4.3 collecting existence, $\mathbb{Z}^n$-periodicity, uniform $\lvert \lambda v \rvert \le C_0$, and uniform Lipschitz constant $K$ on $\mathbb{R}^n$ (uniqueness of $v^\lambda$ is used in the proof and omitted from the statement). Minor metadata note: YAML front matter has `sources: []`, while Fidelity cites Tran (2021).
- **Note against Lean:** Exact match between `vault/PDEBase/HamiltonJacobi/Discounted-Cell-Problem.md`, `Challenges/PDEBase/HamiltonJacobi/CellProblemExistence.lean:54-60`, and `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:315-320`.
- **Vacuity and junk values:** Non-vacuous: take $n = 1$, $H(y, q) = \|q\|^2$, $p = 0$, $C_0 = 0$, $K = 0$, and $v \equiv 0$ for every $\lambda > 0$ (also holds at $n = 0$). No junk derivatives, integrals, infima, suprema, or divisions appear in the statement.
- **Readability and weak targets:** Clear, faithful statement capturing the discounted approximation and uniform-in-$\lambda$ bounds needed for Arzelà–Ascoli compactness.
- **Challenge configuration:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_discounted_solution` is listed in `Challenges/PDEBase/HamiltonJacobi/CellProblemExistence.json` with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` now reports `1204 notes, 0 problems` (the missing wikilink to `Smooth-Periodic-Function` was added in this revision). There are no zero-argument `Prop` definitions in the statement's closure.
