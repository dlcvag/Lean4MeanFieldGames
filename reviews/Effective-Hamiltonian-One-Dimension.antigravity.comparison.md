# Fidelity audit: `Effective-Hamiltonian-One-Dimension`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-One-Dimension.md`
- **Lean declarations:** `PDEBase.HamiltonJacobi.isPeriodicCoerciveHamiltonian_quadratic`, `PDEBase.HamiltonJacobi.isPeriodicCoerciveHamiltonian_norm`, `PDEBase.HamiltonJacobi.existsUnique_lambda_sqrt`, `PDEBase.HamiltonJacobi.effectiveHamiltonian_quadratic_of_le_mean`, `PDEBase.HamiltonJacobi.effectiveHamiltonian_quadratic_of_integral_eq`, `PDEBase.HamiltonJacobi.effectiveHamiltonian_quadratic`, and `PDEBase.HamiltonJacobi.effectiveHamiltonian_norm` (`Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianOneDim.lean:27-92`, proved in `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianOneDim.lean:298-555`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianOneDim` (`Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianOneDim.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-periodic.tex`, Example 4.17 (`eq:formula H bar in 1d`, lines 1058–1137) and Proposition 4.44 formula part (`eq: formula H bar in ex2`, lines 2875–2891; formula proof left as exercise on line 2925)
- **Fingerprint:** `c5bcc64acb0e876fc6bb0d234b2d2ae50deab95a389e446691242c99a43335c3`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 4 (`chapter-periodic.tex`):
- **Example 4.17 (lines 1058–1137):** For $n = 1$ and $H(y, p) = \lvert p \rvert^2 - V(y)$ with $V \in C(\mathbb{T})$ satisfying $\min_{\mathbb{T}} V = 0$ (so $V \ge 0$ and $V$ attains $0$), $\overline{H}(p) = 0$ for $\lvert p \rvert \le \langle \sqrt{V} \rangle$ and $\overline{H}(p) = \lambda$ for $\lvert p \rvert \ge \langle \sqrt{V} \rangle$, where $\lambda \ge 0$ is determined by $\lvert p \rvert = \langle \sqrt{\lambda + V} \rangle$ and $\langle \phi \rangle := \int_0^1 \phi(y)\,dy$.
- **Proposition 4.44, formula part (lines 2875–2891, proof exercise line 2925):** For $n = 1$ and $H(y, p) = \lvert p \rvert - V(y)$ with $V \in C(\mathbb{T})$ satisfying $\min_{\mathbb{T}} V = 0$, $\overline{H}(p) = 0$ for $\lvert p \rvert \le \langle V \rangle$ and $\overline{H}(p) = \lvert p \rvert - \langle V \rangle$ for $\lvert p \rvert \ge \langle V \rangle$ (equivalently $\overline{H}(p) = \max(0, \lvert p \rvert - \langle V \rangle)$).

## Binder and hypothesis table

Every binder and hypothesis across all seven declarations:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{V : ℝ → ℝ}` (all seven declarations) | `source` | 1D potential energy $V$ (Example 4.17 line 1059; Proposition 4.44 line 2880). |
| `(hV_cont : Continuous V)` (all seven declarations) | `source` | Continuity $V \in C(\mathbb{T})$ (lines 1059, 2880). |
| `(hV_per : Function.Periodic V 1)` (all except `existsUnique_lambda_sqrt`) | `source` | $1$-periodicity identifying $C(\mathbb{T})$ on $\mathbb{R}$ (lines 1059, 2880). |
| `(hV_nn : ∀ y, 0 ≤ V y)` (`existsUnique_lambda_sqrt` and the four formula theorems) | `source` | Nonnegativity part of $\min_{\mathbb{T}} V = 0$ (lines 1059, 2880). |
| `(hV_zero : ∃ y, V y = 0)` (`effectiveHamiltonian_quadratic_of_le_mean`, `effectiveHamiltonian_quadratic`, `effectiveHamiltonian_norm`) | `source` | Attainment part of $\min_{\mathbb{T}} V = 0$ (lines 1059, 1096, 2880). |
| `existsUnique_lambda_sqrt`: `{P : ℝ}` and `(hP : (∫ t in (0 : ℝ)..1, Real.sqrt (V t)) ≤ P)` | `source` | Parameter $P \ge \langle \sqrt{V} \rangle$ representing $\lvert p \rvert$ (line 1070). |
| Five effective-Hamiltonian theorems: `(p : EuclideanSpace ℝ (Fin 1))` | `source` | Momentum parameter $p \in \mathbb{R}^1$ (lines 1067, 2884). |
| `effectiveHamiltonian_quadratic_of_le_mean`: `(hp : abs (p 0) ≤ ∫ t in (0 : ℝ)..1, Real.sqrt (V t))` | `source` | Flat-part regime $\lvert p_0 \rvert \le \langle \sqrt{V} \rangle$ (line 1069). |
| `effectiveHamiltonian_quadratic_of_integral_eq`: `{lam : ℝ}`, `(hlam : 0 ≤ lam)`, `(hint : ∫ t in (0 : ℝ)..1, Real.sqrt (lam + V t) = abs (p 0))` | `source` | Positive parameter $\lambda \ge 0$ solving $\langle \sqrt{\lambda + V} \rangle = \lvert p_0 \rvert$ (line 1070; no zero of $V$ is needed for the classical solution when such $\lambda$ exists). |

## Constants and witness dependencies

- In `existsUnique_lambda_sqrt`: the uniquely existing `lam ≥ 0` depends on `V` and `P`.
- In `effectiveHamiltonian_quadratic`: for `⟨√V⟩ ≤ |p 0|`, the uniquely existing `lam` depends on `V` and `p`, matching Tran's $\lambda = \lambda(p)$.
- The remaining five declarations have no existential witnesses.

## Comparison checks

- **Source against note:** Faithful. Tran writes $\min_{\mathbb{T}} V = 0$ and leaves existence/uniqueness of $\lambda$ implicit; Lean splits out `isPeriodicCoerciveHamiltonian_quadratic`/`_norm`, `existsUnique_lambda_sqrt`, the flat-part and sloping-part lemmas, the combined `effectiveHamiltonian_quadratic`, and `effectiveHamiltonian_norm` (using `max 0 (|p 0| - ⟨V⟩)` for Tran's piecewise formula, and noting Proposition 4.44's uniqueness half is in `Norm-Potential-Corrector-Uniqueness`). At the boundary $\lvert p_0 \rvert = \langle \sqrt{V} \rangle$, both clauses of `effectiveHamiltonian_quadratic` agree ($\lambda = 0$). Minor metadata note: YAML front matter has `sources: []`, while Fidelity cites Tran (2021), Example 4.17 and Proposition 4.44.
- **Note against Lean:** Exact match across `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-One-Dimension.md`, `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianOneDim.lean:27-92`, and `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianOneDim.lean:298-555`. In 1D, `quadraticPotentialHamiltonian V y q = ‖q‖^2 - V (y 0) = (q 0)^2 - V (y 0)` and `normPotentialHamiltonian V y q = ‖q‖ - V (y 0) = |q 0| - V (y 0)` match Tran's formulas via `EuclideanSpace ℝ (Fin 1)`.
- **Vacuity and junk values:** Non-vacuous: take $V(y) = 1 - \cos(2\pi y)$ (with $V \ge 0$, $V(0) = 0$, $\langle V \rangle = 1$, $\langle \sqrt{V} \rangle = 2\sqrt{2}/\pi$) and any $p \in \mathbb{R}^1$ or $P \ge 2\sqrt{2}/\pi$. All integrands (`V`, `Real.sqrt (V ·)`, `Real.sqrt (lam + V ·)`) are continuous on $[0, 1]$, so all integrals are genuine Bochner/interval integrals; `V ≥ 0` and `lam ≥ 0` keep square-root arguments nonnegative, avoiding `Real.sqrt`'s negative-input junk value $0$; and `effectiveHamiltonian` is applied only to the proved `IsPeriodicCoerciveHamiltonian` witnesses from parts 1–2.
- **Readability and weak targets:** Clear, faithful explicit formulas matching Example 4.17 and Proposition 4.44.
- **Challenge configuration:** All seven theorem names are listed in `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianOneDim.json` with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** Zero warnings or problems for `Effective-Hamiltonian-One-Dimension`, and no zero-argument `Prop` definitions in its closure.
