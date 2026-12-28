# Fidelity audit: `One-Dimensional-Potential-Hamiltonians`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/One-Dimensional-Potential-Hamiltonians.md`
- **Lean declarations:** `PDEBase.HamiltonJacobi.quadraticPotentialHamiltonian`, `PDEBase.HamiltonJacobi.normPotentialHamiltonian` (`lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:82-90`)
- **Challenge:** none (specification definitions in `Spec/`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-periodic.tex`, Example 4.17 (lines 1058–1074) and Proposition 4.44 (lines 2875–2891)
- **Fingerprint:** `844af9493cc63cb51c7bfa247a4907e6717f66fabea7d5882f057c87b97ed00f`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 4 (`chapter-periodic.tex`):
- **Example 4.17 (lines 1058–1074):** In dimension $n = 1$, $H(y, p) = \lvert p \rvert^2 - V(y)$ for $(y, p) \in \mathbb{T} \times \mathbb{R}$, where $V \in C(\mathbb{T})$ with $\min_{\mathbb{T}} V = 0$ (line 1059).
- **Proposition 4.44 (lines 2875–2891):** In dimension $n = 1$, $H(y, p) = \lvert p \rvert - V(y)$ for $(y, p) \in \mathbb{T} \times \mathbb{R}$, where $V \in C(\mathbb{T})$ with $\min_{\mathbb{T}} V = 0$ (lines 2878–2880).

## Binder and hypothesis table

Every binder and parameter of `PDEBase.HamiltonJacobi.quadraticPotentialHamiltonian` and `PDEBase.HamiltonJacobi.normPotentialHamiltonian`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(V : ℝ → ℝ)` (both) | `source` | Potential function $V$ on $\mathbb{R}$ (lines 1059, 2878); continuity, $1$-periodicity, and $\min V = 0$ are kept as theorem hypotheses rather than bundled into the formula. |
| `y : EuclideanSpace ℝ (Fin 1)` (both, lambda argument) | `source` | One-dimensional spatial coordinate $y \in \mathbb{R}^1$ (lines 1059, 2878), read as `y 0 : ℝ`. |
| `p : EuclideanSpace ℝ (Fin 1)` (both, lambda argument) | `source` | One-dimensional momentum $p \in \mathbb{R}^1$ (lines 1059, 2878), with Euclidean norm `‖p‖ = abs (p 0)`. |

## Five definition verdicts

1. **Body — PASS:**
   - `quadraticPotentialHamiltonian V = fun y p => ‖p‖ ^ 2 - V (y 0)`: since `‖p‖ = abs (p 0)` on `EuclideanSpace ℝ (Fin 1)`, `‖p‖ ^ 2 - V (y 0) = (p 0)^2 - V (y 0)`, matching Example 4.17 line 1059 verbatim.
   - `normPotentialHamiltonian V = fun y p => ‖p‖ - V (y 0)`: since `‖p‖ = abs (p 0)` on `EuclideanSpace ℝ (Fin 1)`, `‖p‖ - V (y 0) = abs (p 0) - V (y 0)`, matching Proposition 4.44 line 2878 verbatim.
2. **Carrier or type — PASS:** `(V : ℝ → ℝ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ`. Placing `(y, p)` in `EuclideanSpace ℝ (Fin 1)` follows the explicit Euclidean setting of section 14 of `plan.md` and lets the general $n$-dimensional Chapter 4 machinery (`IsPeriodicCoerciveHamiltonian`, `effectiveHamiltonian`, etc.) apply directly at $n = 1$, while accepting an unbundled potential `V : ℝ → ℝ`.
3. **Well-definedness independent of representatives — PASS:** Pure pointwise functions of `V`, `y`, and `p`; no quotient classes or almost-everywhere representatives appear.
4. **Characterization vs mere consistency — PASS:** Both declarations define the exact explicit Hamiltonians of Tran Example 4.17 and Proposition 4.44.
5. **Dependence on arbitrary choice — PASS:** Pure closed-form expressions using `‖p‖`, squaring, subtraction, and coordinate lookup `y 0`. No `Classical.choose`, `Classical.epsilon`, derivative, integral, infimum, supremum, or division occurs; there are no junk values.

## Comparison checks

- **Source against note:** Faithful. Note accurately cites Tran Example 4.17 (`chapter-periodic.tex`, lines 1058–1074) and Proposition 4.44 (lines 2875–2891), explains the `EuclideanSpace ℝ (Fin 1)` representation cleanly, and notes that regularity/periodicity/$\min V = 0$ are theorem hypotheses. Minor metadata note: YAML front matter has `sources: []`, while Fidelity cites Tran (2021).
- **Note against Lean:** Exact match between `vault/PDEBase/HamiltonJacobi/One-Dimensional-Potential-Hamiltonians.md` and `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:79-91`.
- **Vacuity and junk values:** Explicit total formulas; completely free of vacuity or junk values.
- **Readability:** Clear, minimal, and exact.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports no warnings or failures for `One-Dimensional-Potential-Hamiltonians` and no zero-argument `Prop` definitions in its closure.
