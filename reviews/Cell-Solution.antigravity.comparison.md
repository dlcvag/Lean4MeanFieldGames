# Fidelity audit: `Cell-Solution`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Cell-Solution.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.IsCellSolution` (`lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:53-56`)
- **Challenge:** none (specification definition in `Spec/`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-periodic.tex`, cell problem `\eqref{Lec31-Cell}` (lines 228–232) and Theorem 4.3 (lines 249–253); Fréchet differential formulation in `chapter1-HJ.tex`, Definition 1.9 (lines 475–486)
- **Fingerprint:** `4c088b7869cb7d1267289b7b4559a29eb68f4561f296893e8f31fc9f09d19e41`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 4 (`chapter-periodic.tex`):
- **Cell problem (`\eqref{Lec31-Cell}`, lines 228–232):** For $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, $p \in \mathbb{R}^n$, and $c \in \mathbb{R}$, the cell problem (ergodic/corrector problem) is the static first-order PDE
  $$H(y, p + Dv(y)) = c \qquad \text{in } \mathbb{T}^n = \mathbb{R}^n / \mathbb{Z}^n$$
  understood in the viscosity sense (equivalent for continuous $v$ to Tran's Fréchet super-/subdifferential Definition 1.9: $H(y, p + q) - c \le 0$ for all $q \in D^+ v(y)$ and $H(y, p + q) - c \ge 0$ for all $q \in D^- v(y)$).

## Binder and hypothesis table

Every binder and parameter of `PDEBase.HamiltonJacobi.IsCellSolution`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `standing` | Ambient Euclidean dimension $n$ of $\mathbb{R}^n$ and $\mathbb{T}^n = \mathbb{R}^n / \mathbb{Z}^n$ (lines 229, 251); also valid at $n = 0$. |
| `(H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Hamiltonian $H(y, q)$ appearing in `\eqref{Lec31-Cell}` (line 229). |
| `(p : EuclideanSpace ℝ (Fin n))` | `source` | Fixed momentum parameter $p \in \mathbb{R}^n$ (lines 226, 229, 251). |
| `(c : ℝ)` | `source` | Real constant $c \in \mathbb{R}$ on the right-hand side of `\eqref{Lec31-Cell}` (lines 226, 229, 252). |
| `(v : EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Candidate function $v : \mathbb{R}^n \to \mathbb{R}$ (`u^1` / `v` in lines 229, 252); continuity and periodicity are kept separate per ruling R13 (4 December 2026, `docs/SPEC_CHANGES.md`). |

## Five definition verdicts

1. **Body — PASS:** `IsStaticViscositySolution Set.univ (fun y _ q => H y (p + q) - c) v`. Since `Set.univ` is open, `frechetSuperdiffWithin Set.univ v y` and `frechetSubdiffWithin Set.univ v y` equal the ambient Fréchet super- and subdifferentials $D^+ v(y)$ and $D^- v(y)$ at every $y \in \mathbb{R}^n$, so the body states exactly that $H(y, p + q) \le c$ for every $q \in D^+ v(y)$ and $H(y, p + q) \ge c$ for every $q \in D^- v(y)$ for all $y \in \mathbb{R}^n$. Keeping continuity and periodicity outside the PDE predicate follows ruling R13 part 2 (4 December 2026, `docs/SPEC_CHANGES.md`) and is stated explicitly in both the docstring and the note's Statement.
2. **Carrier or type — PASS:** `Prop`-valued predicate on `{n : ℕ}`, `H`, `p`, `c`, and `v` over `EuclideanSpace ℝ (Fin n)`. Follows the explicit Euclidean setting of section 14 of `plan.md`, works cleanly at $n = 0$ (where `IsCellSolution H 0 c v ↔ H 0 0 = c`), and matches the library's static viscosity conventions (`PDEBase.Spec.HamiltonJacobi.StaticViscosity`).
3. **Well-definedness independent of representatives — PASS:** Every parameter (`H`, `p`, `c`, `v`) is a pointwise function or real number on $\mathbb{R}^n$ (no quotient classes or almost-everywhere representatives). For $\mathbb{Z}^n$-periodic functions, the quotient map $\mathbb{R}^n \to \mathbb{T}^n = \mathbb{R}^n / \mathbb{Z}^n$ is a local isometry, so the Fréchet differentials of the unique periodic lift on $\mathbb{R}^n$ agree identically with those on $\mathbb{T}^n$.
4. **Characterization vs mere consistency — PASS:** For continuous $\mathbb{Z}^n$-periodic functions $v$, `IsCellSolution H p c v` is equivalent (`Static-Viscosity-Test-Function-Equivalence`) to Tran's $C^1$ test-function viscosity solution definition for $H(y, p + Dv(y)) = c$ on $\mathbb{T}^n$, so it characterizes exactly the cell PDE `\eqref{Lec31-Cell}`. Both the docstring and Statement line 20 plainly state that continuity and periodicity are separate conditions added where needed (as in `IsCellConstant`).
5. **Dependence on arbitrary choice — PASS:** Pure universal `Prop` quantified over set-defined Fréchet super- and subdifferentials. No `Classical.choose`, `Classical.epsilon`, `fderiv`, `sInf`, `sSup`, integral, or division appears.

## Comparison checks

- **Source against note:** Faithful. Note cites `\eqref{Lec31-Cell}` (`chapter-periodic.tex`, line 228) and Theorem 4.3 (lines 249–252), states plainly that continuity and periodicity are outside the predicate and that Fréchet differentials are used in place of $C^1$ test functions (citing `Static-Viscosity-Test-Function-Equivalence`). Minor metadata note: YAML front matter has `sources: []`, while Fidelity cites Tran (2021).
- **Note against Lean:** Exact match between `vault/PDEBase/HamiltonJacobi/Cell-Solution.md` and `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:50-56`.
- **Vacuity and junk values:** Non-vacuous and non-trivial: for $H(y, q) = \|q\|^2$, $p = 0$, $v \equiv 0$ satisfies `IsCellSolution H 0 0 v` and does not satisfy `IsCellSolution H 0 1 v`. No junk values occur.
- **Readability:** Clear, concise, and faithful specification whose docstring accurately states what is and is not bundled.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports no warnings or failures for `Cell-Solution` and no zero-argument `Prop` definitions in its closure.
