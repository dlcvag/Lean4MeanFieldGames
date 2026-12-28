/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.Spec.Definitions
import Papers.AshrafyanGomes2026.RelaxedEnergy
import Papers.AshrafyanGomes2026.RelaxedClosedness

/-!
# Theorem 5.6: the relaxation identity, up to the strict recovery (Theorem 5.5)

Lines 1661–1783 of `main_lipschitz_final.tex`. The proof has two halves. The lower bound
`𝒥̄[ψ] ≤ J_rel[ψ]` uses Lemma 5.1 only (`relaxed_closedness`) and is proved here in full. The
upper bound `J_rel[ψ] ≤ 𝒥̄[ψ]` and the equality of the infima use the strict recovery of
Theorem 5.5 (`strict_recovery`) and nothing else about it, in the form `RecoveryHyp`. The two
statements are therefore proved from `RecoveryHyp`:

* `relaxation_identity_of_recovery`, and
* `iInf_energyB_eq_iInf_energyA_of_recovery`;

and the targets `relaxation_identity` and `iInf_energyB_eq_iInf_energyA` follow from them and
`strict_recovery` (whose conclusion contains `RecoveryHyp`) once Theorem 5.5 is proved.
-/

noncomputable section

namespace CrowdCollision

open Real Filter Topology

namespace Relaxed

variable {Ω : Set (ℝ × ℝ)}

/-- `TendstoW11` passes to subsequences. -/
theorem TendstoW11.comp {ψs : ℕ → ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℝ} (h : TendstoW11 Ω ψs ψ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : TendstoW11 Ω (fun n => ψs (φ n)) ψ := by
  obtain ⟨g₁, g₂, h₁, h₂, hψ, hn, hlim⟩ := h
  exact ⟨fun n => g₁ (φ n), fun n => g₂ (φ n), h₁, h₂, hψ, fun n => hn (φ n),
    hlim.comp hφ.tendsto_atTop⟩

/-- `𝒜 ⊆ ℬ`: a function of `𝒜` has `|TD²ψ|(Ω) = π J[ψ] < ∞`. -/
theorem classA_subset_classB (hΩ : IsOpen Ω) {ψb ψ : ℝ × ℝ → ℝ} (h : ψ ∈ classA Ω ψb) :
    ψ ∈ classB Ω ψb := by
  refine ⟨h.1, ?_, h.2.2⟩
  by_contra hnot
  rw [not_lt, top_le_iff] at hnot
  have hc0 : ENNReal.ofReal π⁻¹ ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have := energyB_eq_energyA hΩ h
  rw [energyB, hnot, ENNReal.mul_top hc0] at this
  exact ENNReal.ofReal_ne_top this.symm

end Relaxed

/-- **Theorem 5.5 as used in Theorem 5.6**: every `ψ ∈ ℬ` is the `W^{1,1}`-limit of functions of
`𝒜` whose dense energies converge to `𝒥[ψ]`. It is part of the conclusion of `strict_recovery`
(Theorem 5.5), which gives it for every `ψ ∈ ℬ` when `Ω` is open. -/
def RecoveryHyp (Ω : Set (ℝ × ℝ)) (ψb : ℝ × ℝ → ℝ) : Prop :=
  ∀ ψ ∈ classB Ω ψb, ∃ ψs : ℕ → ℝ × ℝ → ℝ, (∀ k, ψs k ∈ classA Ω ψb) ∧ TendstoW11 Ω ψs ψ ∧
    Tendsto (fun k => ENNReal.ofReal (energyA Ω (ψs k))) atTop (𝓝 (energyB Ω ψ))

/-- **Theorem 5.6** (`thm:relaxed_dense_relaxation_identity`, line 1692), equation
`eq:relaxation_identity_pointwise`, from the strict recovery. The lower bound is the paper's
(Lemma 5.1 along a subsequence with `J[ψₖ]` below `L + ε`; the paper takes a subsequence with
`J[ψₖ] → L`, which is the same). -/
theorem relaxation_identity_of_recovery {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψb ψ : ℝ × ℝ → ℝ}
    (hrec : RecoveryHyp Ω ψb) : relaxEnergy Ω ψb ψ = extEnergyB Ω ψb ψ := by
  apply le_antisymm
  · -- the upper bound `J_rel ≤ 𝒥̄`, by the recovery sequence
    unfold extEnergyB
    by_cases hψ : ψ ∈ classB Ω ψb
    · rw [if_pos hψ]
      obtain ⟨ψs, hA, hT, hlim⟩ := hrec ψ hψ
      unfold relaxEnergy
      calc _ ≤ liminf (fun k => ENNReal.ofReal (energyA Ω (ψs k))) atTop :=
            iInf₂_le_of_le ψs hA (iInf_le_of_le hT le_rfl)
        _ = energyB Ω ψ := hlim.liminf_eq
    · rw [if_neg hψ]; exact le_top
  · -- the lower bound `𝒥̄ ≤ J_rel`, by Lemma 5.1
    unfold relaxEnergy
    refine le_iInf fun ψs => le_iInf fun hA => le_iInf fun hT => ?_
    have hAB : ∀ k, ψs k ∈ classB Ω ψb := fun k => Relaxed.classA_subset_classB hΩ (hA k)
    have hE : ∀ k, energyB Ω (ψs k) = ENNReal.ofReal (energyA Ω (ψs k)) := fun k =>
      energyB_eq_energyA hΩ (hA k)
    set a : ℕ → ENNReal := fun k => ENNReal.ofReal (energyA Ω (ψs k)) with ha
    by_cases hL : liminf a atTop = ⊤
    · rw [hL]; exact le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε hLtop => ?_
      have hε' : (ε : ENNReal) ≠ 0 := by exact_mod_cast hε.ne'
      have hfreq : ∃ᶠ k in atTop, a k < liminf a atTop + ε :=
        frequently_lt_of_liminf_lt (by isBoundedDefault) (ENNReal.lt_add_right hL hε')
      obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop hfreq
      have hbd : ∀ n, energyB Ω (ψs (φ n)) ≤ liminf a atTop + ε := fun n => by
        rw [hE]; exact (hφP n).le
      obtain ⟨hcl, -, hineq⟩ := relaxed_closedness hΩ (fun n => hAB (φ n))
        (Relaxed.TendstoW11.comp hT hφ)
        ⟨liminf a atTop + ε, ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hL, ENNReal.coe_lt_top⟩,
          hbd⟩
      unfold extEnergyB
      rw [if_pos hcl]
      exact hineq.trans (liminf_le_of_frequently_le' (Eventually.of_forall hbd).frequently)

/-- **Theorem 5.6**, equation `eq:relaxed_min_equals_unrelaxed_inf`, from the strict recovery:
`inf_ℬ 𝒥 = inf_𝒜 J`. -/
theorem iInf_energyB_eq_iInf_energyA_of_recovery {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {ψb : ℝ × ℝ → ℝ} (hrec : RecoveryHyp Ω ψb) :
    ⨅ ψ ∈ classB Ω ψb, energyB Ω ψ = ⨅ ψ ∈ classA Ω ψb, ENNReal.ofReal (energyA Ω ψ) := by
  apply le_antisymm
  · refine le_iInf₂ fun ψ hψ => ?_
    rw [← energyB_eq_energyA hΩ hψ]
    exact iInf₂_le ψ (Relaxed.classA_subset_classB hΩ hψ)
  · refine le_iInf₂ fun ψ hψ => ?_
    obtain ⟨ψs, hA, -, hlim⟩ := hrec ψ hψ
    exact ge_of_tendsto' hlim fun k => iInf₂_le (ψs k) (hA k)

end CrowdCollision
