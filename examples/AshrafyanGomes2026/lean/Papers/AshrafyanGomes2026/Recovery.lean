/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.Spec.Definitions
import Papers.AshrafyanGomes2026.RelaxedBasic
import Papers.AshrafyanGomes2026.RelaxedClosedness
import Papers.AshrafyanGomes2026.RelaxedEnergy
import Papers.AshrafyanGomes2026.RelaxedIdentity
import Papers.AshrafyanGomes2026.RecoveryExh
import Papers.AshrafyanGomes2026.RecoveryStep

/-!
# Theorem 5.5: boundary-preserving strict `TD²`-recovery

`strict_recovery` (`thm:TD_strict_recovery`, line 1398). The sequence is the paper's
`ψ_k = Σᵢ φᵢ ψ_{δ_{k,i}}` with `η = 1/(k+1)` (`recovery_step`). Lemma 5.1 (`relaxed_closedness`)
gives the weak-* convergence; lower semicontinuity of the variation
(`TD2Variation_le_liminf`) and the bound `|TD²ψ_k|(Ω) ≤ (1 + η)|TD²ψ|(Ω) + η` give
`|TD²ψ_k|(Ω) → |TD²ψ|(Ω)`.
-/

noncomputable section

namespace CrowdCollision

open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

/-- **Theorem 5.5** (`thm:TD_strict_recovery`, line 1398). For every `ψ ∈ ℬ` there are
`ψ_k ∈ 𝒜 ∩ C^∞(Ω)` with `ψ_k - ψ ∈ W^{1,1}_0(Ω)`, `ψ_k → ψ` in `W^{1,1}(Ω)`,
`TD²ψ_k ⇀* TD²ψ` in `𝓜(Ω; ℝ²)`, `|TD²ψ_k|(Ω) → |TD²ψ|(Ω)`
(`eq:TD_strict_recovery_variation`), and so `J[ψ_k] → 𝒥[ψ]`. The proof uses only that `Ω` is
open (line 1647). -/
theorem strict_recovery {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψb ψ : ℝ × ℝ → ℝ}
    (hψ : ψ ∈ classB Ω ψb) :
    ∃ ψs : ℕ → ℝ × ℝ → ℝ,
      (∀ k, ψs k ∈ classA Ω ψb ∧ ContDiffOn ℝ ∞ (ψs k) Ω ∧ MemW110 Ω (fun p => ψs k p - ψ p)) ∧
      TendstoW11 Ω ψs ψ ∧ TD2WeakStar Ω ψs ψ ∧
      Tendsto (fun k => TD2Variation Ω (ψs k)) atTop (𝓝 (TD2Variation Ω ψ)) ∧
      Tendsto (fun k => ENNReal.ofReal (energyA Ω (ψs k))) atTop (𝓝 (energyB Ω ψ)) := by
  classical
  obtain ⟨hW, hfin, hb⟩ := hψ
  obtain ⟨hψi, g₁, g₂, h₁, h₂, hg⟩ := hW
  obtain ⟨μ, hμ⟩ := (representsTD2_iff hΩ ⟨hψi, g₁, g₂, h₁, h₂, hg⟩).1.1 hfin
  have hμv : μ.variation univ = TD2Variation Ω ψ :=
    (representsTD2_iff hΩ ⟨hψi, g₁, g₂, h₁, h₂, hg⟩).2.1 μ hμ
  have E := (Relaxed.exists_exh hΩ).some
  set η : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hη
  have hη0 : ∀ k, 0 < η k := fun k => by simp only [hη]; positivity
  have hη1 : ∀ k, η k ≤ 1 := fun k => by
    simp only [hη]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have hηt : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose ψs d₁ d₂ hmain using fun k =>
    Relaxed.recovery_step hΩ E hψi h₁ h₂ hg hb hμ (hη0 k)
  have hA := fun k => (hmain k).1
  have hC := fun k => (hmain k).2.1
  have hW0 := fun k => (hmain k).2.2.1
  have hiψ := fun k => (hmain k).2.2.2.1
  have hi₁ := fun k => (hmain k).2.2.2.2.1
  have hi₂ := fun k => (hmain k).2.2.2.2.2.1
  have hwg := fun k => (hmain k).2.2.2.2.2.2.1
  have hdist := fun k => (hmain k).2.2.2.2.2.2.2.1
  have hvar := fun k => (hmain k).2.2.2.2.2.2.2.2
  -- convergence in `W^{1,1}`
  have hconv : TendstoW11 Ω ψs ψ := by
    refine ⟨d₁, d₂, g₁, g₂, ⟨hψi, h₁, h₂, hg⟩, fun k => ⟨hiψ k, hi₁ k, hi₂ k, hwg k⟩, ?_⟩
    refine squeeze_zero (fun k => integral_nonneg fun p => by positivity) hdist ?_
    simpa using hηt.const_mul 3
  have hAB : ∀ k, ψs k ∈ classB Ω ψb := fun k => Relaxed.classA_subset_classB hΩ (hA k)
  -- the bound on the energies
  set V : ℝ := (TD2Variation Ω ψ).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hμV : (μ.variation univ).toReal = V := by rw [hμv]
  have hvar' : ∀ k, TD2Variation Ω (ψs k) ≤ ENNReal.ofReal ((1 + η k) * V + η k) := fun k => by
    have := hvar k
    rwa [hμV] at this
  have hc0 : ENNReal.ofReal π⁻¹ ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hbd : ∃ M : ENNReal, M < ⊤ ∧ ∀ k, energyB Ω (ψs k) ≤ M := by
    refine ⟨ENNReal.ofReal π⁻¹ * ENNReal.ofReal (2 * V + 1),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top, fun k => ?_⟩
    refine mul_le_mul' le_rfl ((hvar' k).trans (ENNReal.ofReal_le_ofReal ?_))
    have := hη1 k; have := hη0 k
    nlinarith
  obtain ⟨-, hweak, -⟩ := relaxed_closedness hΩ hAB hconv hbd
  obtain ⟨hψi', hψs', hl⟩ := Relaxed.tendstoW11_l1 hconv
  -- the variations converge
  have hlsc : TD2Variation Ω ψ ≤ liminf (fun k => TD2Variation Ω (ψs k)) atTop :=
    Relaxed.TD2Variation_le_liminf hψi' hψs' hl
  have hb' : Tendsto (fun k => ENNReal.ofReal ((1 + η k) * V + η k)) atTop
      (𝓝 (TD2Variation Ω ψ)) := by
    have h : Tendsto (fun k => (1 + η k) * V + η k) atTop (𝓝 V) := by
      have := (((tendsto_const_nhds (x := (1 : ℝ))).add hηt).mul_const V).add hηt
      simpa using this
    have := ENNReal.tendsto_ofReal h
    rwa [hV, ENNReal.ofReal_toReal hfin.ne] at this
  have hvt : Tendsto (fun k => TD2Variation Ω (ψs k)) atTop (𝓝 (TD2Variation Ω ψ)) := by
    refine tendsto_of_le_liminf_of_limsup_le hlsc ?_
    calc limsup (fun k => TD2Variation Ω (ψs k)) atTop
        ≤ limsup (fun k => ENNReal.ofReal ((1 + η k) * V + η k)) atTop :=
          limsup_le_limsup (Eventually.of_forall hvar')
      _ = TD2Variation Ω ψ := hb'.limsup_eq
  refine ⟨ψs, fun k => ⟨hA k, hC k, hW0 k⟩, hconv, hweak, hvt, ?_⟩
  have e : ∀ k, ENNReal.ofReal (energyA Ω (ψs k)) = ENNReal.ofReal π⁻¹ * TD2Variation Ω (ψs k) :=
    fun k => (energyB_eq_energyA hΩ (hA k)).symm
  simp_rw [e]
  exact ENNReal.Tendsto.const_mul hvt (Or.inr ENNReal.ofReal_ne_top)

end CrowdCollision
