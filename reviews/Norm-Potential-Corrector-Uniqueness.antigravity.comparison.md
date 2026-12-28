# Fidelity audit: `Norm-Potential-Corrector-Uniqueness`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Norm-Potential-Corrector-Uniqueness.md`
- **Lean declarations:** `PDEBase.HamiltonJacobi.cell_1d_deriv_eq_of_ge_mean`, `PDEBase.HamiltonJacobi.cell_1d_unique_up_to_const_of_ge_mean`, and `PDEBase.HamiltonJacobi.cell_1d_primitive_isSolution_of_ge_mean` (`Challenges/PDEBase/HamiltonJacobi/CorrectorExamples.lean:107-158`, proved in `lean/PDEBase/HamiltonJacobi/CorrectorExamples/OneDimUniqueness.lean:230-375`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.CorrectorExamples` (`Challenges/PDEBase/HamiltonJacobi/CorrectorExamples.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-periodic.tex`, Proposition 4.44, uniqueness part (statement lines 2875–2891, proof lines 2901–2919)
- **Fingerprint:** `3b2140ef0372cfb1db74f3d94f01ac2993193fcb27b3d476cbd9122d3e521f64`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 4 (`chapter-periodic.tex`):
- **Proposition 4.44 (statement lines 2875–2891, uniqueness proof lines 2901–2919):** Assume $n = 1$ and $H(y, p) = \lvert p \rvert - V(y)$ for $(y, p) \in \mathbb{T} \times \mathbb{R}$, where $V \in C(\mathbb{T})$ satisfies $\min_{\mathbb{T}} V = 0$ and $\langle V \rangle = \int_0^1 V(y)\,dy$. For $\lvert p \rvert \ge \langle V \rangle$, $\overline{H}(p) = \lvert p \rvert - \langle V \rangle$, and the corresponding cell problem $\lvert p + v'(y) \rvert - V(y) = \lvert p \rvert - \langle V \rangle$ in $\mathbb{T}$ has a unique solution $v \in \mathrm{Lip}(\mathbb{T})$ up to additive constants, satisfying $v'(y) = \pm (V(y) - \langle V \rangle)$ everywhere in $\mathbb{T}$ (with the sign of $p$, lines 2914–2918).

## Binder and hypothesis table

Every binder and hypothesis across `cell_1d_deriv_eq_of_ge_mean`, `cell_1d_unique_up_to_const_of_ge_mean`, and `cell_1d_primitive_isSolution_of_ge_mean`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{V : ℝ → ℝ}` (all three theorems) | `source` | 1D potential energy $V$ (Proposition 4.44, line 2880). |
| `(hV_cont : Continuous V)` (all three) | `source` | Continuity $V \in C(\mathbb{T})$ (line 2880). |
| `(hV_per : Function.Periodic V 1)` (all three) | `source` | $1$-periodicity identifying $C(\mathbb{T})$ on $\mathbb{R}$ (line 2880). |
| `(hV_nn : ∀ y, 0 ≤ V y)` (all three) | `source` | Nonnegativity part of $\min_{\mathbb{T}} V = 0$ (line 2880; zero attainment is omitted, making the theorem slightly stronger). |
| `{p : ℝ}` and `(hp : (∫ y in (0 : ℝ)..1, V y) ≤ abs p)` (all three) | `source` | Regime $\lvert p \rvert \ge \langle V \rangle$ (line 2890). |
| `cell_1d_deriv_eq_of_ge_mean`: `{K : NNReal}`, `{v : ℝ → ℝ}`, `(hv_lip : LipschitzWith K v)`, `(hv_per : Function.Periodic v 1)` | `source` | Lipschitz $1$-periodic candidate solution $v \in \mathrm{Lip}(\mathbb{T})$ (lines 252, 2890, 2907). |
| `cell_1d_deriv_eq_of_ge_mean`: `(hv_sol : IsStaticViscositySolution Set.univ (fun y _ q => abs (p + q 0) - V (y 0) - (abs p - ∫ x in (0 : ℝ)..1, V x)) (fun y => v (y 0)))` | `source` | $v$ solves $\lvert p + v'(y) \rvert - V(y) = \lvert p \rvert - \langle V \rangle$ in the viscosity sense on $\mathbb{R}^1$ (lines 2903–2906). |
| `cell_1d_unique_up_to_const_of_ge_mean`: `{K₁ K₂ : NNReal}`, `{v₁ v₂ : ℝ → ℝ}`, `(hv₁_lip : LipschitzWith K₁ v₁)`, `(hv₁_per : Function.Periodic v₁ 1)`, `hv₁_sol`, `(hv₂_lip : LipschitzWith K₂ v₂)`, `(hv₂_per : Function.Periodic v₂ 1)`, `hv₂_sol` | `source` | Two Lipschitz $1$-periodic viscosity solutions $v_1, v_2$ of the same cell equation (lines 2890, 2905). |

## Constants and witness dependencies

- In `cell_1d_unique_up_to_const_of_ge_mean`, the constant `c : ℝ` satisfying `∀ y, v₁ y - v₂ y = c` depends on `v₁` and `v₂` and is independent of `y`, matching uniqueness up to additive constants verbatim.
- `cell_1d_deriv_eq_of_ge_mean` and `cell_1d_primitive_isSolution_of_ge_mean` introduce no existential witnesses.

## Comparison checks

- **Source against note:** Faithful. As documented in Fidelity (and `docs/TRAN2021_PLAN.md`), the explicit level $\lvert p \rvert - \langle V \rangle$ stands in for $\overline{H}(p)$ independently of `effectiveHamiltonian`, the hypothesis $\min_{\mathbb{T}} V = 0$ is relaxed to nonnegativity $V \ge 0$ (which leaves the proof valid), part 1 records the `C¹` derivative formula $v' = \pm(V - \langle V \rangle)$ proved in Tran lines 2914–2916 (unambiguous at $p = 0$ since then $0 \le \langle V \rangle \le 0$ and $V \equiv 0$), and part 3 exhibits the explicit primitive $v_0$ (implicit in Tran). Minor metadata note: YAML front matter has `sources: []`, while Fidelity cites Tran (2021), Proposition 4.44.
- **Note against Lean:** Exact match between `vault/PDEBase/HamiltonJacobi/Norm-Potential-Corrector-Uniqueness.md`, `Challenges/PDEBase/HamiltonJacobi/CorrectorExamples.lean:107-158`, and `lean/PDEBase/HamiltonJacobi/CorrectorExamples/OneDimUniqueness.lean:230-375`.
- **Vacuity and junk values:** Non-vacuous: take $V(y) = 1 - \cos(2\pi y)$, $p = 1$ ($\langle V \rangle = 1$), and $v_1 = v_2 = v_0$ from part 3. In parts 1 and 3, `deriv` is applied only to functions simultaneously proved `ContDiff ℝ 1`, so no non-differentiability junk value occurs; all integrals are interval integrals of continuous periodic functions over compact intervals; and no divisions appear.
- **Readability and weak targets:** Clear, faithful triplet giving derivative characterization, uniqueness up to constants, and explicit classical/viscosity primitive.
- **Challenge configuration:** All three declarations are listed in `Challenges/PDEBase/HamiltonJacobi/CorrectorExamples.json` with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** Zero warnings or problems for `Norm-Potential-Corrector-Uniqueness`, and no zero-argument `Prop` definitions in its closure.
