/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.Spec.Definitions
import Papers.AshrafyanGomes2026.RelaxedIdentity
import Papers.AshrafyanGomes2026.Recovery

/-!
# Theorem 5.6: the relaxation identity

`relaxation_identity` and `iInf_energyB_eq_iInf_energyA`, from `relaxation_identity_of_recovery`
(`RelaxedIdentity`) and the strict recovery `strict_recovery` (Theorem 5.5, `Recovery`).
-/

noncomputable section

namespace CrowdCollision

open Filter Topology

/-- Theorem 5.5 gives the recovery sequences used in Theorem 5.6. -/
theorem recoveryHyp {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (ψb : ℝ × ℝ → ℝ) : RecoveryHyp Ω ψb :=
  fun ψ hψ => by
    obtain ⟨ψs, h1, h2, -, -, h5⟩ := strict_recovery hΩ hψ
    exact ⟨ψs, fun k => (h1 k).1, h2, h5⟩

/-- **Theorem 5.6** (`thm:relaxed_dense_relaxation_identity`, line 1692),
equation `eq:relaxation_identity_pointwise`: for every `ψ ∈ W^{1,1}(Ω)`, `J_rel[ψ] = 𝒥̄[ψ]`. -/
theorem relaxation_identity {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψb ψ : ℝ × ℝ → ℝ}
    (hψ : MemW11 Ω ψ) : relaxEnergy Ω ψb ψ = extEnergyB Ω ψb ψ :=
  relaxation_identity_of_recovery hΩ (recoveryHyp hΩ ψb)

/-- **Theorem 5.6**, equation `eq:relaxed_min_equals_unrelaxed_inf`: `inf_ℬ 𝒥 = inf_𝒜 J`. That
the infimum over `ℬ` is attained is Theorem 5.4. -/
theorem iInf_energyB_eq_iInf_energyA {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (ψb : ℝ × ℝ → ℝ) :
    ⨅ ψ ∈ classB Ω ψb, energyB Ω ψ = ⨅ ψ ∈ classA Ω ψb, ENNReal.ofReal (energyA Ω ψ) :=
  iInf_energyB_eq_iInf_energyA_of_recovery hΩ (recoveryHyp hΩ ψb)

end CrowdCollision
