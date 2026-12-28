/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.LocallyFiniteSeries
import Papers.AshrafyanGomes2026.Spec.Definitions
import Papers.AshrafyanGomes2026.KernelMollify
import Papers.AshrafyanGomes2026.RelaxedBasic
import Papers.AshrafyanGomes2026.RelaxedClosedness
import Papers.AshrafyanGomes2026.RelaxedRepresent
import Papers.AshrafyanGomes2026.RelaxedEnergy
import Papers.AshrafyanGomes2026.RecoveryProduct
import Papers.AshrafyanGomes2026.RecoveryConvolution
import Papers.AshrafyanGomes2026.RecoveryMollify
import Papers.AshrafyanGomes2026.RecoveryAux
import Papers.AshrafyanGomes2026.RecoveryEnergy
import Papers.AshrafyanGomes2026.RecoveryW11
import Papers.AshrafyanGomes2026.RecoveryCompact
import Papers.AshrafyanGomes2026.RecoveryDensity
import Papers.AshrafyanGomes2026.RecoveryDensity2
import Papers.AshrafyanGomes2026.RecoveryIndex

/-!
# Theorem 5.5: one approximant

For `η > 0` the function `ψ' = ψ + Σᵢ φᵢ (ψ_{nᵢ} - ψ)` (the paper's `ψ_k`, line 1469, written as
`ψ + Σ φᵢ(ψ_δᵢ - ψ)`, which is `Σ φᵢ ψ_δᵢ` where `Σ φᵢ = 1`) lies in `𝒜 ∩ C^∞(Ω)`, has
`ψ' - ψ ∈ W^{1,1}_0(Ω)`, `‖ψ' - ψ‖_{W^{1,1}} ≤ 3η`, and `|TD²ψ'|(Ω) ≤ (1 + η)|TD²ψ|(Ω) + η`.
-/

noncomputable section

namespace CrowdCollision

namespace Relaxed

open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

variable {Ω : Set (ℝ × ℝ)}

theorem integral_abs_le_of_sum {f g h : ℝ × ℝ → ℝ} (hf : IntegrableOn f Ω) (hg : IntegrableOn g Ω)
    (hh : IntegrableOn h Ω) :
    (∫ p in Ω, |f p|) ≤ ∫ p in Ω, (|f p| + |g p| + |h p|) ∧
    (∫ p in Ω, |g p|) ≤ ∫ p in Ω, (|f p| + |g p| + |h p|) ∧
    (∫ p in Ω, |h p|) ≤ ∫ p in Ω, (|f p| + |g p| + |h p|) := by
  have s : IntegrableOn (fun p => |f p| + |g p| + |h p|) Ω := (hf.abs.add hg.abs).add hh.abs
  refine ⟨integral_mono hf.abs s fun p => ?_, integral_mono hg.abs s fun p => ?_,
    integral_mono hh.abs s fun p => ?_⟩ <;>
  · simp only; have := abs_nonneg (f p); have := abs_nonneg (g p); have := abs_nonneg (h p)
    linarith

theorem recovery_step (hΩ : IsOpen Ω) (E : Exh Ω) {ψ ψb g₁ g₂ : ℝ × ℝ → ℝ}
    (hψ : IntegrableOn ψ Ω) (h₁ : IntegrableOn g₁ Ω) (h₂ : IntegrableOn g₂ Ω)
    (hg : HasWeakGrad Ω ψ g₁ g₂) (hb : MemW110 Ω (fun p => ψ p - ψb p))
    {μ : VectorMeasure (ℝ × ℝ) Plane} (hμ : RepresentsTD2 Ω ψ μ) {η : ℝ} (hη : 0 < η) :
    ∃ ψ' h₁' h₂' : ℝ × ℝ → ℝ, ψ' ∈ classA Ω ψb ∧ ContDiffOn ℝ ∞ ψ' Ω ∧
      MemW110 Ω (fun p => ψ' p - ψ p) ∧ IntegrableOn ψ' Ω ∧ IntegrableOn h₁' Ω ∧
      IntegrableOn h₂' Ω ∧ HasWeakGrad Ω ψ' h₁' h₂' ∧
      (∫ p in Ω, (|ψ' p - ψ p| + |h₁' p - g₁ p| + |h₂' p - g₂ p|) ≤ 3 * η) ∧
      TD2Variation Ω ψ' ≤ ENNReal.ofReal ((1 + η) * (μ.variation univ).toReal + η) := by
  classical
  set ε : ℕ → ℝ := fun i => η / 2 / 2 ^ i with hεdef
  have hε0 : ∀ i, 0 < ε i := fun i => by simp only [hεdef]; positivity
  have hεs : Summable ε := summable_geometric_two' η
  have hεsum : ∑' i, ε i = η := tsum_geometric_two' η
  have hεpart : ∀ N, ∑ i ∈ Finset.range N, ε i ≤ η := fun N =>
    hεsum ▸ hεs.sum_le_tsum _ (fun i _ => (hε0 i).le)
  choose nn hnn using fun i => exists_index hΩ hψ h₁ h₂ hg (E.isTestFn_phi i) (hε0 i)
  have P := fun i => hnn i (nn i) le_rfl
  have hφ := E.isTestFn_phi
  -- the terms
  obtain ⟨u, hu_def⟩ : ∃ u : ℕ → ℝ × ℝ → ℝ, ∀ i p,
      u i p = E.phi i p * (molU Ω ψ (nn i) p - ψ p) := ⟨fun i p => _, fun _ _ => rfl⟩
  obtain ⟨a₁, ha₁_def⟩ : ∃ a : ℕ → ℝ × ℝ → ℝ, ∀ i p,
      a i p = dx (E.phi i) p * (molU Ω ψ (nn i) p - ψ p) +
        E.phi i p * (dx (molU Ω ψ (nn i)) p - g₁ p) := ⟨fun i p => _, fun _ _ => rfl⟩
  obtain ⟨a₂, ha₂_def⟩ : ∃ a : ℕ → ℝ × ℝ → ℝ, ∀ i p,
      a i p = dy (E.phi i) p * (molU Ω ψ (nn i) p - ψ p) +
        E.phi i p * (dy (molU Ω ψ (nn i)) p - g₂ p) := ⟨fun i p => _, fun _ _ => rfl⟩
  have hu_fun : ∀ i, u i = fun p => E.phi i p * (molU Ω ψ (nn i) p - ψ p) := fun i =>
    funext (hu_def i)
  have ha₁_fun : ∀ i, a₁ i = fun p => dx (E.phi i) p * (molU Ω ψ (nn i) p - ψ p) +
      E.phi i p * (dx (molU Ω ψ (nn i)) p - g₁ p) := fun i => funext (ha₁_def i)
  have ha₂_fun : ∀ i, a₂ i = fun p => dy (E.phi i) p * (molU Ω ψ (nn i) p - ψ p) +
      E.phi i p * (dy (molU Ω ψ (nn i)) p - g₂ p) := fun i => funext (ha₂_def i)
  -- integrability and weak gradients of the terms
  have iq : ∀ i, IntegrableOn (fun p => molU Ω ψ (nn i) p - ψ p) Ω := fun i =>
    (integrable_molU hΩ hψ (nn i)).integrableOn.sub hψ
  have iq₁ : ∀ i, IntegrableOn (fun p => dx (molU Ω ψ (nn i)) p - g₁ p) Ω := fun i =>
    (integrable_dx_molU hΩ hψ (nn i)).1.integrableOn.sub h₁
  have iq₂ : ∀ i, IntegrableOn (fun p => dy (molU Ω ψ (nn i)) p - g₂ p) Ω := fun i =>
    (integrable_dx_molU hΩ hψ (nn i)).2.integrableOn.sub h₂
  have wq : ∀ i, HasWeakGrad Ω (fun p => molU Ω ψ (nn i) p - ψ p)
      (fun p => dx (molU Ω ψ (nn i)) p - g₁ p) (fun p => dy (molU Ω ψ (nn i)) p - g₂ p) :=
    fun i => hasWeakGrad_sub (integrable_molU hΩ hψ (nn i)).integrableOn hψ
      (integrable_dx_molU hΩ hψ (nn i)).1.integrableOn
      (integrable_dx_molU hΩ hψ (nn i)).2.integrableOn h₁ h₂
      (hasWeakGrad_smooth (contDiff_molU hΩ.measurableSet hψ (nn i))) hg
  have wu : ∀ i, HasWeakGrad Ω (u i) (a₁ i) (a₂ i) := fun i => by
    rw [hu_fun, ha₁_fun, ha₂_fun]
    exact hasWeakGrad_mul_test (iq i) (iq₁ i) (iq₂ i) (wq i) (hφ i)
  have iu : ∀ i, IntegrableOn (u i) Ω := fun i => by
    rw [hu_fun]
    exact (tf_integrableOn_mul (hφ i) (iq i)).congr (ae_of_all _ fun p => by simp only; ring)
  have ia₁ : ∀ i, IntegrableOn (a₁ i) Ω := fun i => by
    rw [ha₁_fun]
    exact (integrable_comb (isTestFn_dx (hφ i)) (hφ i) isTestFn_zero (iq i) (iq₁ i) (iq₂ i)).congr
      (ae_of_all _ fun p => by simp only; ring)
  have ia₂ : ∀ i, IntegrableOn (a₂ i) Ω := fun i => by
    rw [ha₂_fun]
    exact (integrable_comb (isTestFn_dy (hφ i)) isTestFn_zero (hφ i) (iq i) (iq₁ i) (iq₂ i)).congr
      (ae_of_all _ fun p => by simp only; ring)
  -- the norm bounds `∫|·| ≤ εᵢ`
  have hbd : ∀ i, (∫ p in Ω, |u i p|) ≤ ε i ∧ (∫ p in Ω, |a₁ i p|) ≤ ε i ∧
      (∫ p in Ω, |a₂ i p|) ≤ ε i := fun i => by
    have h4 := (P i).2.2.2
    have e : ∫ p in Ω, (|E.phi i p * (molU Ω ψ (nn i) p - ψ p)| +
        |dx (E.phi i) p * (molU Ω ψ (nn i) p - ψ p) +
          E.phi i p * (dx (molU Ω ψ (nn i)) p - g₁ p)| +
        |dy (E.phi i) p * (molU Ω ψ (nn i) p - ψ p) +
          E.phi i p * (dy (molU Ω ψ (nn i)) p - g₂ p)|) =
        ∫ p in Ω, (|u i p| + |a₁ i p| + |a₂ i p|) :=
      integral_congr_ae (ae_of_all _ fun p => by simp only [hu_def, ha₁_def, ha₂_def])
    rw [e] at h4
    obtain ⟨b0, b1, b2⟩ := integral_abs_le_of_sum (iu i) (ia₁ i) (ia₂ i)
    exact ⟨b0.trans h4, b1.trans h4, b2.trans h4⟩
  -- local finiteness
  have hloc0 : ∀ p ∈ Ω, ∃ N : ℕ, ∀ i ≥ N, u i p = 0 ∧ a₁ i p = 0 ∧ a₂ i p = 0 := by
    intro p hp
    obtain ⟨N, W, hWo, hKW, hW⟩ := E.loc {p} isCompact_singleton (singleton_subset_iff.mpr hp)
    refine ⟨N, fun i hi => ?_⟩
    have hpW : p ∈ W := hKW rfl
    have hz : E.phi i =ᶠ[nhds p] fun _ => (0 : ℝ) :=
      Filter.mem_of_superset (hWo.mem_nhds hpW) fun x hx => E.phi_eq_zero hW hi hx
    have e0 : E.phi i p = 0 := E.phi_eq_zero hW hi hpW
    have ex : dx (E.phi i) p = 0 := dx_eq_zero_of_eventuallyEq hz
    have ey : dy (E.phi i) p = 0 := dy_eq_zero_of_eventuallyEq hz
    refine ⟨?_, ?_, ?_⟩
    · rw [hu_def, e0]; ring
    · rw [ha₁_def, e0, ex]; ring
    · rw [ha₂_def, e0, ey]; ring
  -- the series
  obtain ⟨iU, tU⟩ :=
    AnalysisBase.Lp.series_L1 hΩ.measurableSet iu (fun i => (hbd i).1) (fun i => (hε0 i).le) hεs
      (fun p hp => (hloc0 p hp).imp fun N h i hi => (h i hi).1)
  obtain ⟨iA₁, tA₁⟩ :=
    AnalysisBase.Lp.series_L1 hΩ.measurableSet ia₁ (fun i => (hbd i).2.1) (fun i => (hε0 i).le) hεs
      (fun p hp => (hloc0 p hp).imp fun N h i hi => (h i hi).2.1)
  obtain ⟨iA₂, tA₂⟩ :=
    AnalysisBase.Lp.series_L1 hΩ.measurableSet ia₂ (fun i => (hbd i).2.2) (fun i => (hε0 i).le) hεs
      (fun p hp => (hloc0 p hp).imp fun N h i hi => (h i hi).2.2)
  set U : ℝ × ℝ → ℝ := fun p => ∑' i, u i p with hU
  set A₁ : ℝ × ℝ → ℝ := fun p => ∑' i, a₁ i p with hA₁
  set A₂ : ℝ × ℝ → ℝ := fun p => ∑' i, a₂ i p with hA₂
  have tailtend : Tendsto (fun N => ∑' j, ε (j + N)) atTop (𝓝 0) := tendsto_sum_nat_add ε
  have l₀ : Tendsto (fun N => ∫ p in Ω, |(∑ i ∈ Finset.range N, u i p) - U p|) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => integral_nonneg fun p => abs_nonneg _) (fun N => ?_) tailtend
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun p => abs_sub_comm _ _))) (tU N)
  have l₁ : Tendsto (fun N => ∫ p in Ω, |(∑ i ∈ Finset.range N, a₁ i p) - A₁ p|) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => integral_nonneg fun p => abs_nonneg _) (fun N => ?_) tailtend
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun p => abs_sub_comm _ _))) (tA₁ N)
  have l₂ : Tendsto (fun N => ∫ p in Ω, |(∑ i ∈ Finset.range N, a₂ i p) - A₂ p|) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => integral_nonneg fun p => abs_nonneg _) (fun N => ?_) tailtend
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun p => abs_sub_comm _ _))) (tA₂ N)
  have wU : HasWeakGrad Ω U A₁ A₂ :=
    hasWeakGrad_of_tendsto iU iA₁ iA₂ (fun N => integrableOn_finsum iu N)
      (fun N => integrableOn_finsum ia₁ N) (fun N => integrableOn_finsum ia₂ N)
      (fun N => hasWeakGrad_finsum iu ia₁ ia₂ wu N) l₀ l₁ l₂
  -- the approximant
  refine ⟨fun p => ψ p + U p, fun p => g₁ p + A₁ p, fun p => g₂ p + A₂ p, ?_⟩
  have iψ' : IntegrableOn (fun p => ψ p + U p) Ω := hψ.add iU
  have ih₁ : IntegrableOn (fun p => g₁ p + A₁ p) Ω := h₁.add iA₁
  have ih₂ : IntegrableOn (fun p => g₂ p + A₂ p) Ω := h₂.add iA₂
  have wψ' : HasWeakGrad Ω (fun p => ψ p + U p) (fun p => g₁ p + A₁ p) (fun p => g₂ p + A₂ p) :=
    hasWeakGrad_add hψ iU h₁ h₂ iA₁ iA₂ hg wU
  -- `W^{1,1}_0`
  have h110u : ∀ i, MemW110 Ω (u i) := fun i =>
    memW110_of_compact hΩ (iu i) (ia₁ i) (ia₂ i) (wu i) (hφ i).2.1.isCompact (hφ i).2.2
      (fun p h => by rw [hu_def, image_eq_zero_of_notMem_tsupport h]; ring)
      (fun p h => by rw [ha₁_def, image_eq_zero_of_notMem_tsupport h, dx_eq_zero_of_notMem h]; ring)
      (fun p h => by rw [ha₂_def, image_eq_zero_of_notMem_tsupport h, dy_eq_zero_of_notMem h]; ring)
  have hW110 : MemW110 Ω (fun p => (ψ p + U p) - ψ p) := by
    have hconv : TendstoW11 Ω (fun N p => ψ p + ∑ i ∈ Finset.range N, u i p)
        (fun p => ψ p + U p) := by
      refine ⟨fun N p => g₁ p + ∑ i ∈ Finset.range N, a₁ i p,
        fun N p => g₂ p + ∑ i ∈ Finset.range N, a₂ i p, fun p => g₁ p + A₁ p,
        fun p => g₂ p + A₂ p, ⟨iψ', ih₁, ih₂, wψ'⟩, fun N => ⟨hψ.add (integrableOn_finsum iu N),
          h₁.add (integrableOn_finsum ia₁ N), h₂.add (integrableOn_finsum ia₂ N),
          hasWeakGrad_add hψ (integrableOn_finsum iu N) h₁ h₂ (integrableOn_finsum ia₁ N)
            (integrableOn_finsum ia₂ N) hg (hasWeakGrad_finsum iu ia₁ ia₂ wu N)⟩, ?_⟩
      have key : ∀ N, ∫ p in Ω, (|(ψ p + ∑ i ∈ Finset.range N, u i p) - (ψ p + U p)| +
          |(g₁ p + ∑ i ∈ Finset.range N, a₁ i p) - (g₁ p + A₁ p)| +
          |(g₂ p + ∑ i ∈ Finset.range N, a₂ i p) - (g₂ p + A₂ p)|) =
          (∫ p in Ω, |(∑ i ∈ Finset.range N, u i p) - U p|) +
          (∫ p in Ω, |(∑ i ∈ Finset.range N, a₁ i p) - A₁ p|) +
          ∫ p in Ω, |(∑ i ∈ Finset.range N, a₂ i p) - A₂ p| := fun N => by
        have j0 : IntegrableOn (fun p => |(∑ i ∈ Finset.range N, u i p) - U p|) Ω :=
          ((integrableOn_finsum iu N).sub iU).abs
        have j1 : IntegrableOn (fun p => |(∑ i ∈ Finset.range N, a₁ i p) - A₁ p|) Ω :=
          ((integrableOn_finsum ia₁ N).sub iA₁).abs
        have j2 : IntegrableOn (fun p => |(∑ i ∈ Finset.range N, a₂ i p) - A₂ p|) Ω :=
          ((integrableOn_finsum ia₂ N).sub iA₂).abs
        have j01 : IntegrableOn (fun p => |(∑ i ∈ Finset.range N, u i p) - U p| +
            |(∑ i ∈ Finset.range N, a₁ i p) - A₁ p|) Ω := j0.add j1
        calc ∫ p in Ω, (|(ψ p + ∑ i ∈ Finset.range N, u i p) - (ψ p + U p)| +
              |(g₁ p + ∑ i ∈ Finset.range N, a₁ i p) - (g₁ p + A₁ p)| +
              |(g₂ p + ∑ i ∈ Finset.range N, a₂ i p) - (g₂ p + A₂ p)|)
            = ∫ p in Ω, (|(∑ i ∈ Finset.range N, u i p) - U p| +
              |(∑ i ∈ Finset.range N, a₁ i p) - A₁ p| +
              |(∑ i ∈ Finset.range N, a₂ i p) - A₂ p|) :=
              integral_congr_ae (ae_of_all _ fun p => by simp only [add_sub_add_left_eq_sub])
          _ = _ := by rw [integral_add j01 j2, integral_add j0 j1]
      simp_rw [key]
      simpa using (l₀.add l₁).add l₂
    refine memW110_of_tendstoW11 hΩ (ψb := ψ) hconv fun N => ?_
    have := memW110_finsum h110u N
    have e : (fun p => (ψ p + ∑ i ∈ Finset.range N, u i p) - ψ p) =
        fun p => ∑ i ∈ Finset.range N, u i p := funext fun p => by ring
    rw [e]; exact this
  have hbb : MemW110 Ω (fun p => (ψ p + U p) - ψb p) := by
    have := memW110_add hW110 hb
    refine (show (fun p => ((ψ p + U p) - ψ p) + (ψ p - ψb p)) = fun p => (ψ p + U p) - ψb p from
      funext fun p => by ring) ▸ this
  -- the local form of `ψ'`
  have hform : ∀ {N : ℕ} {W : Set (ℝ × ℝ)}, (∀ n ≥ N, ∀ x ∈ W, E.χ n x = 1) →
      ∀ x ∈ W, ψ x + U x = ∑ i ∈ Finset.range N, E.phi i x * molU Ω ψ (nn i) x := by
    intro N W hW x hx
    have hz : ∀ i ∉ Finset.range N, u i x = 0 := fun i hi => by
      have : N ≤ i := by simpa using hi
      rw [hu_def, E.phi_eq_zero hW this hx]; ring
    have e1 : U x = ∑ i ∈ Finset.range N, u i x := tsum_eq_sum hz
    have e2 : ∑ i ∈ Finset.range N, E.phi i x = 1 := by rw [E.sum_phi]; exact hW N le_rfl x hx
    rw [e1]
    simp only [hu_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [e2]; ring
  have hsmooth : ∀ N : ℕ, ContDiff ℝ ∞ (fun p => ∑ i ∈ Finset.range N,
      E.phi i p * molU Ω ψ (nn i) p) := fun N =>
    ContDiff.sum fun i _ => (hφ i).1.mul (contDiff_molU hΩ.measurableSet hψ (nn i))
  have hlocal : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ω → ∃ N : ℕ, ∃ W : Set (ℝ × ℝ), IsOpen W ∧
      K ⊆ W ∧ (∀ n ≥ N, ∀ x ∈ W, E.χ n x = 1) := fun K hK hKΩ => E.loc K hK hKΩ
  have hC : ContDiffOn ℝ ∞ (fun p => ψ p + U p) Ω := by
    intro p hp
    obtain ⟨N, W, hWo, hKW, hW⟩ := hlocal {p} isCompact_singleton (singleton_subset_iff.mpr hp)
    have hpW : p ∈ W := hKW rfl
    have : (fun p => ψ p + U p) =ᶠ[nhds p] fun x => ∑ i ∈ Finset.range N,
        E.phi i x * molU Ω ψ (nn i) x :=
      Filter.mem_of_superset (hWo.mem_nhds hpW) fun x hx => hform hW x hx
    exact ((hsmooth N).contDiffAt.congr_of_eventuallyEq this).contDiffWithinAt
  -- the energy bound
  have hMW11 : MemW11 Ω (fun p => ψ p + U p) :=
    ⟨iψ', fun p => g₁ p + A₁ p, fun p => g₂ p + A₂ p, ih₁, ih₂, wψ'⟩
  have hB : ∀ Φ₁ Φ₂ : ℝ × ℝ → ℝ, IsTestFn Ω Φ₁ → IsTestFn Ω Φ₂ → (∀ p, Φ₁ p ^ 2 + Φ₂ p ^ 2 ≤ 1) →
      TD2Pairing Ω (fun p => ψ p + U p) Φ₁ Φ₂ ≤ (1 + η) * (μ.variation univ).toReal + η := by
    intro Φ₁ Φ₂ h1 h2 hΦ
    have hK : IsCompact (tsupport Φ₁ ∪ tsupport Φ₂) := h1.2.1.union h2.2.1
    obtain ⟨N, W, hWo, hKW, hW⟩ := hlocal _ hK (union_subset h1.2.2 h2.2.2)
    have e : TD2Pairing Ω (fun p => ψ p + U p) Φ₁ Φ₂ = TD2Pairing Ω (fun p => ∑ i ∈
        Finset.range N, E.phi i p * molU Ω ψ (nn i) p) Φ₁ Φ₂ := by
      rw [TD2Pairing_eq_kern, TD2Pairing_eq_kern]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ W
      · simp only [hform hW x hx]
      · have a1 : x ∉ tsupport Φ₁ := fun h => hx (hKW (Or.inl h))
        have a2 : x ∉ tsupport Φ₂ := fun h => hx (hKW (Or.inr h))
        simp only [kern_eq_zero_of_notMem a1 a2, mul_zero]
    rw [e]
    exact pairing_bound_partial hΩ E hψ h₁ h₂ hμ nn ε hη.le (fun i => (P i).1) hεpart
      (fun i t => (P i).2.1 t) (fun i => (P i).2.2.1) hWo hW h1 h2
      (fun x hx => hKW (Or.inl hx)) (fun x hx => hKW (Or.inr hx)) hΦ
  obtain ⟨d₁, d₂, hd, hdint⟩ := density_of_bound hΩ E hMW11
    (fun K hK hKΩ => by
      obtain ⟨N, W, hWo, hKW, hW⟩ := hlocal K hK hKΩ
      exact ⟨W, hWo, hKW, _, hsmooth N, fun x hx => hform hW x hx⟩) hB
  refine ⟨⟨hMW11, ⟨d₁, d₂, hd⟩, hbb⟩, hC, hW110, iψ', ih₁, ih₂, wψ', ?_, ?_⟩
  · -- the `W^{1,1}` distance
    have e : ∀ p, |(ψ p + U p) - ψ p| + |(g₁ p + A₁ p) - g₁ p| + |(g₂ p + A₂ p) - g₂ p| =
        |U p| + |A₁ p| + |A₂ p| := fun p => by simp
    simp_rw [e]
    have s01 : IntegrableOn (fun p => |U p| + |A₁ p|) Ω := iU.abs.add iA₁.abs
    rw [integral_add s01 iA₂.abs, integral_add iU.abs iA₁.abs]
    have b := fun (v : ℕ → ℝ × ℝ → ℝ) (V : ℝ × ℝ → ℝ) (t : ∀ N, ∫ p in Ω, |V p -
        ∑ i ∈ Finset.range N, v i p| ≤ ∑' j, ε (j + N)) => by
      have := t 0
      simpa [hεsum] using this
    have b0 := b u U tU
    have b1 := b a₁ A₁ tA₁
    have b2 := b a₂ A₂ tA₂
    linarith
  · exact iSup_le fun Φ₁ => iSup_le fun Φ₂ => iSup_le fun h1 => iSup_le fun h2 =>
      iSup_le fun hn => ENNReal.ofReal_le_ofReal (hB Φ₁ Φ₂ h1 h2 hn)

end Relaxed

end CrowdCollision
