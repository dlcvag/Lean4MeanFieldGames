# Fidelity audit: `Cell-Constant`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Cell-Constant.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.IsCellConstant` (`lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:63-66`)
- **Challenge:** none (specification definition in `Spec/`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-periodic.tex`, Definition 4.4 (lines 255–260) and Theorem 4.3 (`Cell problem theorem`, lines 249–253; cell problem `\eqref{Lec31-Cell}`, lines 228–230; uniqueness proof lines 330–335)
- **Fingerprint:** `c2ea280e662a4904c128c35b356911c863dcf2194856e1e1f1216a1940888d2f`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 4 (`chapter-periodic.tex`):
- **Cell problem (`\eqref{Lec31-Cell}`, lines 228–230):** For $p \in \mathbb{R}^n$ and $c \in \mathbb{R}$, the cell problem is $H(y, p + Dv(y)) = c$ in $\mathbb{T}^n = \mathbb{R}^n / \mathbb{Z}^n$.
- **Theorem 4.3 (lines 249–253) & Definition 4.4 (lines 255–260):** Under the Chapter 4 standing assumptions ($H \in C(\mathbb{R}^n \times \mathbb{R}^n)$, `\eqref{H periodic}`, `\eqref{H coercive}`), for each $p \in \mathbb{R}^n$ there exists a unique constant $c \in \mathbb{R}$ such that `\eqref{Lec31-Cell}` has a viscosity solution $v \in \mathrm{Lip}(\mathbb{T}^n)$; this constant is denoted $\overline{H}(p)$. In the proof of uniqueness (lines 330–335), Tran observes that under periodic coercivity any continuous periodic solution $v \in C(\mathbb{T}^n)$ is automatically in $\mathrm{Lip}(\mathbb{T}^n)$ by Lemma 1.32.

## Binder and hypothesis table

Every binder and parameter of `PDEBase.HamiltonJacobi.IsCellConstant`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `standing` | Ambient Euclidean dimension $n$ of $\mathbb{R}^n$ and $\mathbb{T}^n = \mathbb{R}^n / \mathbb{Z}^n$ (lines 229, 251); also valid at $n = 0$. |
| `(H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Hamiltonian $H(y, q)$ of the cell problem (line 229); standing assumptions (`IsPeriodicCoerciveHamiltonian H`) are left unbundled as hypotheses of theorems. |
| `(p : EuclideanSpace ℝ (Fin n))` | `source` | Fixed momentum parameter $p \in \mathbb{R}^n$ (lines 251, 257). |
| `(c : ℝ)` | `source` | Candidate real constant $c \in \mathbb{R}$ on the right-hand side of `\eqref{Lec31-Cell}` (lines 229, 252, 257). |

## Five definition verdicts

1. **Body — PASS:** `∃ v : EuclideanSpace ℝ (Fin n) → ℝ, Continuous v ∧ IsPeriodic v ∧ IsCellSolution H p c v`. Unfolding `AnalysisBase.Domains.IsPeriodic` (`lean/AnalysisBase/Spec/Domains/Torus.lean:27-28`) and `IsCellSolution` (`lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:53-56`), this states that there exists a continuous $\mathbb{Z}^n$-periodic function $v : \mathbb{R}^n \to \mathbb{R}$ which is a static viscosity solution of $H(y, p + Dv(y)) - c = 0$ on `Set.univ` (which is open, so relative and ambient Fréchet super-/subdifferentials coincide). Matches Tran's cell problem `\eqref{Lec31-Cell}` faithfully.
2. **Carrier or type — PASS:** `Prop`-valued predicate on `{n : ℕ}`, `H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ`, `p : EuclideanSpace ℝ (Fin n)`, and `c : ℝ`. Follows the explicit Euclidean setting of section 14 of `plan.md`, using $\mathbb{Z}^n$-periodic functions on $\mathbb{R}^n$ to represent functions on $\mathbb{T}^n = \mathbb{R}^n / \mathbb{Z}^n$, and works cleanly at $n = 0$ (where `IsCellConstant H 0 c ↔ c = H 0 0`). Leaving `IsPeriodicCoerciveHamiltonian H` unbundled allows the predicate to be stated cleanly without proof obligations.
3. **Well-definedness independent of representatives — PASS:** All arguments (`H`, `p`, `c`) and the existentially quantified function `v` are pointwise functions/reals rather than quotient or almost-everywhere equivalence classes. Lifting functions on $\mathbb{T}^n = \mathbb{R}^n / \mathbb{Z}^n$ to $\mathbb{Z}^n$-periodic functions on $\mathbb{R}^n$ is canonical, and because $\mathbb{R}^n \to \mathbb{T}^n$ is a local isometry, Fréchet super-/subdifferentials of the periodic lift agree with those on $\mathbb{T}^n$.
4. **Characterization vs mere consistency — PASS:** For every periodic coercive Hamiltonian $H$ of Chapter 4 (`IsPeriodicCoerciveHamiltonian H`), every continuous $\mathbb{Z}^n$-periodic viscosity subsolution of $H(y, p + Dv) \le c$ is automatically Lipschitz (`IsPeriodicCoerciveHamiltonian.exists_lipschitz_of_subsolution`, matching Tran `chapter-periodic.tex:335`), so `IsCellConstant H p c` characterizes exactly the cell constant of Theorem 4.3 and Definition 4.4 (`IsCellConstant H p c ↔ c = \overline{H}(p)`). For non-coercive $H$ outside Chapter 4's assumptions, both the docstring and the note's Behaviour and Fidelity sections explicitly disclose that continuous periodic solutions may admit more constants than Lipschitz ones (and that zero or multiple constants may exist).
5. **Dependence on arbitrary choice — PASS:** Pure existential `Prop` with no `Classical.choose`, `Classical.epsilon`, `sInf`, `sSup`, integral, `fderiv`, or division. No junk values enter anywhere.

## Comparison checks

- **Source against note:** Faithful. Note accurately cites Tran Definition 4.4 (`chapter-periodic.tex`, lines 255–259) and Theorem 4.3 (lines 249–252), transparently documents the continuous-vs-Lipschitz equivalence under periodic coercivity (and possible divergence for non-coercive $H$), and separates the predicate `IsCellConstant` from the effective Hamiltonian value `effectiveHamiltonian`. Minor metadata note: YAML front matter has `sources: []`, while Fidelity cites Tran (2021).
- **Note against Lean:** Exact match between `vault/PDEBase/HamiltonJacobi/Cell-Constant.md` and `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:58-66`.
- **Vacuity and junk values:** Non-vacuous: for $n = 1$, $H(y, q) = \|q\|^2$, $p = 0$, $c = 0$ satisfies `IsCellConstant H 0 0` via $v \equiv 0$, while no $c \neq 0$ satisfies it (`Cell-Constant-Uniqueness`). No junk values appear.
- **Readability:** Clean, idiomatic predicate whose docstring accurately matches its body and qualifies the periodic-coercive equivalence.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports no warnings or failures for `Cell-Constant` and no zero-argument `Prop` definitions in its closure.
