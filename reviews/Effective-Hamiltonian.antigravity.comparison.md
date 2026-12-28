# Fidelity audit: `Effective-Hamiltonian`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.effectiveHamiltonian` (`lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:74-77`)
- **Challenge:** none (specification definition in `Spec/`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-periodic.tex`, Definition 4.4 (lines 255–260) and Theorem 4.3 (`Cell problem theorem`, lines 249–253; standing assumptions lines 32, 72–78)
- **Fingerprint:** `2ca94929dae5a402941a7935679306fbf648c1caae2bb9aed6a69182c0501f7d`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 4 (`chapter-periodic.tex`):
- **Standing assumptions (lines 32, 72–78):** $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ is continuous (line 32), $\mathbb{Z}^n$-periodic in $y$ (`\eqref{H periodic}`, lines 72–74), and uniformly coercive in $p$ (`\eqref{H coercive}`, lines 76–78).
- **Definition 4.4 (lines 255–260):** Assume $H$ satisfies `\eqref{H periodic}` and `\eqref{H coercive}`. For each $p \in \mathbb{R}^n$, Theorem 4.3 gives a unique constant $c \in \mathbb{R}$ such that the cell problem `\eqref{Lec31-Cell}` has a viscosity solution $v \in \mathrm{Lip}(\mathbb{T}^n)$. Denote $\overline{H}(p) = c$; the function $\overline{H} : \mathbb{R}^n \to \mathbb{R}$ is called the *effective Hamiltonian*.

## Binder and hypothesis table

Every binder, parameter, and field of `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian` used by `PDEBase.HamiltonJacobi.effectiveHamiltonian`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `standing` | Ambient Euclidean dimension $n$ of $\mathbb{R}^n$ and $\mathbb{T}^n$ (lines 32, 257–259); also valid at $n = 0$. |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Hamiltonian $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ (lines 32, 256). |
| `_hH : IsPeriodicCoerciveHamiltonian H` — field `continuous : Continuous (Function.uncurry H)` | `standing` | Continuity of $H$ (Chapter 4 introduction, line 32). |
| `_hH : IsPeriodicCoerciveHamiltonian H` — field `periodic : ∀ (k : Fin n → ℤ) (y p : EuclideanSpace ℝ (Fin n)), H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p` | `source` | $\mathbb{Z}^n$-periodicity (`H periodic`, lines 72–74, Definition 4.4 line 256). |
| `_hH : IsPeriodicCoerciveHamiltonian H` — field `coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ → M ≤ H y p` | `source` | Uniform coercivity (`H coercive`, lines 76–78, Definition 4.4 line 256). |
| `(p : EuclideanSpace ℝ (Fin n))` | `source` | Momentum variable $p \in \mathbb{R}^n$ at which $\overline{H}(p)$ is evaluated (lines 257–259). |

## Five definition verdicts

1. **Body — PASS:** `Classical.epsilon (IsCellConstant H p)`. Because the required argument `_hH : IsPeriodicCoerciveHamiltonian H` restricts every invocation to periodic coercive Hamiltonians, Theorem 4.3 (`IsPeriodicCoerciveHamiltonian.existsUnique_isCellConstant`) guarantees `∃! c : ℝ, IsCellConstant H p c`, so `Classical.epsilon (IsCellConstant H p)` evaluates to that unique constant `c` matching Tran Definition 4.4 (logged in `docs/SPEC_CHANGES.md`, 11 December 2026).
2. **Carrier or type — PASS:** Maps `p : EuclideanSpace ℝ (Fin n)` to `ℝ` given `{n : ℕ}`, `{H}`, and `(_hH : IsPeriodicCoerciveHamiltonian H)`. Follows the explicit Euclidean setting of section 14 of `plan.md`, matches $\overline{H} : \mathbb{R}^n \to \mathbb{R}$ of Definition 4.4, and works cleanly at $n = 0$ (where `effectiveHamiltonian hH 0 = H 0 0`). Requiring `_hH` prevents evaluating `effectiveHamiltonian` on Hamiltonians for which existence/uniqueness of the cell constant fails.
3. **Well-definedness independent of representatives — PASS:** Inputs `H` and `p` are pointwise functions/vectors on $\mathbb{R}^n$; `_hH` is a `Prop` (so proof-irrelevant and unused in the body); and the value is independent of which periodic cell solution $v$ witnesses `IsCellConstant H p c` since `c` is unique under `_hH`.
4. **Characterization vs mere consistency — PASS:** Under `_hH`, `IsCellConstant H p` has a unique inhabitant (`existsUnique_isCellConstant`), and continuous periodic solutions coincide with Lipschitz periodic solutions (`exists_lipschitz_of_subsolution`). Hence `effectiveHamiltonian hH p` is uniquely characterized by `isCellConstant_effectiveHamiltonian` and `effectiveHamiltonian_eq_of_isCellConstant` (`Effective-Hamiltonian-Characterization`), matching Tran Definition 4.4 exactly.
5. **Dependence on arbitrary choice — PASS:** Although the body uses `Classical.epsilon`, it does **not** depend on an arbitrary choice or fallback junk value: because `_hH : IsPeriodicCoerciveHamiltonian H` is an explicit required parameter, every well-typed call applies `Classical.epsilon` to a predicate `IsCellConstant H p` that is provably a singleton (`∃! c, IsCellConstant H p c`), so the empty-set fallback of `Classical.epsilon` is unreachable and the returned real number is uniquely determined. Using `Classical.epsilon` rather than `Classical.choose` on Theorem 4.3 allows the definition to sit in `Spec/` without embedding the proof of Theorem 4.3 (`docs/SPEC_CHANGES.md`, 11 December 2026).

## Comparison checks

- **Source against note:** Faithful. Note accurately cites Tran Definition 4.4 (`chapter-periodic.tex`, lines 255–259), explicitly documents the `Classical.epsilon` body, the role of `_hH`, the 11 December 2026 `Spec/` move in `docs/SPEC_CHANGES.md`, and the continuous-vs-Lipschitz equivalence under periodic coercivity. Minor metadata note: YAML front matter has `sources: []`, while Fidelity cites Tran (2021).
- **Note against Lean:** Exact match between `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian.md` and `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:68-77`.
- **Vacuity and junk values:** Non-vacuous (e.g. $H(y, p) = \|p\| - V(y)$ with $V$ continuous $1$-periodic and $\min V = 0$ gives $\overline{H}(p) = \max(0, \|p\| - \int_0^1 V)$ in 1D; $H(y, p) = \|p\|^2$ gives $\overline{H}(0) = 0$). No unreachable fallback or junk value can be reached by any well-typed call.
- **Readability:** Clean, idiomatic `Spec/` definition with accurate docstring.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports no warnings or failures for `Effective-Hamiltonian` and no zero-argument `Prop` definitions in its closure.
