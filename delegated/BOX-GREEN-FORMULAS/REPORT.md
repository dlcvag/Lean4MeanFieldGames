# BOX-GREEN-FORMULAS Report

Date: 4 November 2026. Branch: `work/BOX-GREEN-FORMULAS`.

## Summary of Work

1. **Statements and Proposals (`docs/proposals/BOX-GREEN-FORMULAS.md`):**
   - Formulated and documented the four requested results in `namespace AnalysisBase.Domains`, citing `evansPartialDifferentialEquations2010` (Appendix C.2, Theorem 3(i)–(iii), printed p. 712 / PDF p. 721; and Chapter 6, §6.1.1–6.1.2, eq. (7), printed pp. 313–314 / PDF pp. 327–328):
     - `Box-Green-Laplacian-Flux` (`box_green_laplacian_flux`)
     - `Box-Green-First-Identity` (`box_green_first_identity`)
     - `Box-Green-Second-Identity` (`box_green_second_identity`)
     - `Box-Poisson-Weak-Formulation` (`box_poisson_weak_formulation`)
   - No new public definitions were introduced or needed; all statements use Mathlib's `Set.Icc`, `Fin.succAbove`, `Fin.insertNth`, `fderiv`, `ContDiffAt`, and `frontier`.

2. **Coordinate Choice and Regularity Encoding:**
   - Because no Euclidean norm enters any of the four statements, we used `Fin (n + 1) → ℝ` coordinates directly, matching `Mathlib/MeasureTheory/Integral/DivergenceTheorem.lean` without requiring a measure-preserving coordinate transfer to `EuclideanSpace ℝ (Fin (n + 1))`.
   - Regularity of class $C^k$ near the closed box `Icc a b` is expressed as `∀ x ∈ Icc a b, ContDiffAt ℝ k u x` (equivalent by `IsOpen.contDiffOn_iff` to $C^k$ regularity on an open neighbourhood of `Icc a b`, without introducing a dummy open-set binder). Compactness of `Icc a b` and of each face `Icc (a ∘ i.succAbove) (b ∘ i.succAbove)` guarantees that all displayed integrands are continuous on their domains of integration and hence Bochner integrable, avoiding vacuous integral or derivative values.
   - The box ordering hypothesis `(hle : a ≤ b)` is included explicitly because when `¬ (a ≤ b)`, the volume domain `Icc a b` is empty while lower-dimensional faces `Icc (a ∘ i.succAbove) (b ∘ i.succAbove)` can still be nonempty.

3. **Proofs and Private Helpers (`lean/AnalysisBase/Domains/BoxGreen.lean`):**
   - Since `BOX-INTEGRATION-BY-PARTS` is proving Theorems 1 and 2 of Evans §C.2 in parallel, we proved private copies in `BoxGreen.lean`:
     - `box_gauss_green_aux`: Theorem 1(ii) of §C.2 (divergence theorem on `Icc a b` for a family of $C^1$ coordinate components), proved from `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'` with `s = ∅`.
     - `box_integral_partialDeriv_aux`: Theorem 1(i) of §C.2 (single-coordinate Gauss–Green on `Icc a b`).
     - `box_integration_by_parts_aux`: Theorem 2 of §C.2 (single-coordinate integration by parts on `Icc a b`), proved by applying `box_integral_partialDeriv_aux` to `u * v` and expanding via `fderiv_fun_mul`.
   - Proved `box_green_laplacian_flux` from `box_gauss_green_aux`, `box_green_first_identity` by summing `box_integration_by_parts_aux` applied to `u` and $\partial_i v$ over `i : Fin (n + 1)`, `box_green_second_identity` by subtracting two applications of `box_green_first_identity`, and `box_poisson_weak_formulation` from `box_green_first_identity` after showing that both faces `i.insertNth (b i)` and `i.insertNth (a i)` map `Icc (a ∘ i.succAbove) (b ∘ i.succAbove)` into `frontier (Icc a b)`.

## Uncertainties and Observations

- **Ambient dimension `n + 1`:** Mathlib's `Fin.succAbove` and `Fin.insertNth` require `Fin (n + 1)`, so all four results are stated in ambient dimension `n + 1` (`Fin (n + 1) → ℝ`), matching `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`.
- **Relaxed regularity in Green's first identity:** Evans states Theorem 3(i)–(iii) under a shared $u, v \in C^2(\bar U)$ header, whereas Theorem 3(ii) only differentiates $u$ once. Following `TASK.md`, `box_green_first_identity` assumes `ContDiffAt ℝ 1 u x` and `ContDiffAt ℝ 2 v x`, which allows `box_poisson_weak_formulation` to test against $C^1$ functions $\varphi$ directly.
