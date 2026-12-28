/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: stability of viscosity solutions under locally uniform convergence

Targets from `PDEBase.HamiltonJacobi.ViscosityStability`,
for Chapter 1 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Filter Topology Metric Set

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Stability of strict local maxima on space-time** (open-set space-time form of Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Lemma 1.12, `chapter1-HJ.tex`,
lines 624–629):

If `I ⊆ ℝ` is open, `u k : ℝ × ℝ^d → ℝ` are continuous on `I ×ˢ Set.univ` and converge locally
uniformly on `I ×ˢ Set.univ` to `v`, `φ` is continuous, and `v - φ` has a strict local maximum at
`(t₀, x₀) ∈ I ×ˢ Set.univ`, then there exist a strictly increasing sequence `σ : ℕ → ℕ` and points
`z m ∈ I ×ˢ Set.univ` converging to `(t₀, x₀)` such that `u (σ m) - φ` has a local maximum at
`z m` for every `m`. -/
theorem exists_isLocalMax_subseq_tendsto_of_strictLocalMax_spacetime {d : ℕ}
    {I : Set ℝ} (hI : IsOpen I)
    {u : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {v φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hu_cont : ∀ k, ContinuousOn (u k) (I ×ˢ Set.univ))
    (hφ_cont : Continuous φ)
    (htend : TendstoLocallyUniformlyOn u v atTop (I ×ˢ Set.univ))
    (hstrict : ∀ᶠ z in 𝓝[≠] (t₀, x₀), v z - φ z < v (t₀, x₀) - φ (t₀, x₀)) :
    ∃ (σ : ℕ → ℕ) (z : ℕ → ℝ × EuclideanSpace ℝ (Fin d)),
      StrictMono σ ∧
      (∀ m, (z m).1 ∈ I) ∧
      (∀ m, IsLocalMax (fun y => u (σ m) y - φ y) (z m)) ∧
      Tendsto z atTop (𝓝 (t₀, x₀)) := by
  sorry

/-- **Stability of viscosity subsolutions** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Theorem 1.17, label `Stability for Cauchy`, `chapter1-HJ.tex`, lines 772–789;
proof lines 791–807):

Let `I ⊆ ℝ` be open. If `H_k → H` locally uniformly in all variables `(t, x, p)` with `H`
continuous, `u_k` are continuous on `I ×ˢ Set.univ` and converge locally uniformly on
`I ×ˢ Set.univ` to `u`, and each `u_k` is a viscosity subsolution for `H_k` on `I ×ˢ Set.univ`,
then `u` is a viscosity subsolution for `H` on `I ×ˢ Set.univ`.

In Lean4MFG, initial conditions and global regularity classes are kept outside the interior PDE
predicate `IsViscositySubsolution`, so no hypothesis on the regularity class of the limit `u` is
needed (continuity of `u` on `I ×ˢ Set.univ` follows from locally uniform convergence of the
continuous functions `u_k`). -/
theorem isViscositySubsolution_of_tendstoLocallyUniformly {d : ℕ}
    {I : Set ℝ} (hI : IsOpen I)
    {Hk : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {uk : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) => H q.1 q.2.1 q.2.2))
    (hH_tend : TendstoLocallyUniformly
      (fun k (q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) =>
        Hk k q.1 q.2.1 q.2.2)
      (fun q => H q.1 q.2.1 q.2.2) atTop)
    (hu_cont : ∀ k, ContinuousOn (uk k) (I ×ˢ Set.univ))
    (hu_tend : TendstoLocallyUniformlyOn uk u atTop (I ×ˢ Set.univ))
    (hsub : ∀ k, IsViscositySubsolution I (Hk k) (uk k)) :
    IsViscositySubsolution I H u := by
  sorry

/-- **Stability of viscosity supersolutions** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Theorem 1.17, label `Stability for Cauchy`, `chapter1-HJ.tex`, lines 772–789;
proof lines 791–807):

Under the same convergence and continuity hypotheses as
`isViscositySubsolution_of_tendstoLocallyUniformly`, if each `u_k` is a viscosity supersolution
for `H_k` on `I ×ˢ Set.univ`, then `u` is a viscosity supersolution for `H` on `I ×ˢ Set.univ`.

Reduced to the subsolution theorem via negation `u ↦ -u`, `H(t, x, p) ↦ -H(t, x, -p)`. -/
theorem isViscositySupersolution_of_tendstoLocallyUniformly {d : ℕ}
    {I : Set ℝ} (hI : IsOpen I)
    {Hk : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {uk : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) => H q.1 q.2.1 q.2.2))
    (hH_tend : TendstoLocallyUniformly
      (fun k (q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) =>
        Hk k q.1 q.2.1 q.2.2)
      (fun q => H q.1 q.2.1 q.2.2) atTop)
    (hu_cont : ∀ k, ContinuousOn (uk k) (I ×ˢ Set.univ))
    (hu_tend : TendstoLocallyUniformlyOn uk u atTop (I ×ˢ Set.univ))
    (hsup : ∀ k, IsViscositySupersolution I (Hk k) (uk k)) :
    IsViscositySupersolution I H u := by
  sorry

/-- **Stability of viscosity solutions** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Theorem 1.17, label `Stability for Cauchy`, `chapter1-HJ.tex`, lines 772–789;
proof lines 791–807):

Let `I ⊆ ℝ` be open. If `H_k → H` locally uniformly in all variables `(t, x, p)` with `H`
continuous, `u_k` are continuous on `I ×ˢ Set.univ` and converge locally uniformly on
`I ×ˢ Set.univ` to `u`, and each `u_k` is a viscosity solution for `H_k` on `I ×ˢ Set.univ`,
then `u` is a viscosity solution for `H` on `I ×ˢ Set.univ`. -/
theorem isViscositySolution_of_tendstoLocallyUniformly {d : ℕ}
    {I : Set ℝ} (hI : IsOpen I)
    {Hk : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {uk : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) => H q.1 q.2.1 q.2.2))
    (hH_tend : TendstoLocallyUniformly
      (fun k (q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) =>
        Hk k q.1 q.2.1 q.2.2)
      (fun q => H q.1 q.2.1 q.2.2) atTop)
    (hu_cont : ∀ k, ContinuousOn (uk k) (I ×ˢ Set.univ))
    (hu_tend : TendstoLocallyUniformlyOn uk u atTop (I ×ˢ Set.univ))
    (hsol : ∀ k, IsViscositySolution I (Hk k) (uk k)) :
    IsViscositySolution I H u := by
  sorry

end PDEBase.HamiltonJacobi

end
