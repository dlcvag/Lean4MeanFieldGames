/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Uniqueness.LasryLionsMonotone
import MFG.Spec.Uniqueness.Basic
import MFG.Uniqueness.LaplacianCalculus

/-!
# Stationary Lasry–Lions Pairing and Uniqueness of the Density

This module establishes the stationary Lasry–Lions cross-testing identities and uniqueness of the
equilibrium density on the periodic torus (Group 2 of `LASRY-LIONS-PLAN`), covering both the
separated ergodic system (`plan.md` §14, Representative MFG Target, stationary counterpart of
Gomes–Pimentel–Voskanyan 2016, Theorem 1.3, p. 13) and the non-separated discounted/ergodic
systems of Ferreira–Gomes–Üçer (2025):

* `MFG.Uniqueness.spatialGrad`: classical Euclidean spatial gradient `WithLp.toLp 2 (∂ᵢ u x)`.
* `MFG.Uniqueness.stationary_weakFP_of_classical`: classical stationary Fokker–Planck solutions
  satisfy the weak `C²`-test formulation on `euclideanCell d`.
* `MFG.Uniqueness.stationary_lasryLions_pairing`: stationary separated Lasry–Lions integral
  identity for classical HJB + weak Fokker–Planck pairs.
* `MFG.Uniqueness.stationary_mfg_unique_density`: uniqueness of `m` for the stationary MFG system
  on the torus (`plan.md` §14 Representative MFG Target).
* `MFG.Uniqueness.stationary_nonseparated_lasryLions_pairing` and
  `MFG.Uniqueness.stationary_nonseparated_mfg_unique`: non-separated discounted/ergodic pairing
  and uniqueness of `(m, spatialGrad u)` under strict Lasry–Lions monotonicity on `(0, ∞)`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.CylinderGreen

namespace MFG.Uniqueness

noncomputable section

/-! ### Private cell integration and continuity helpers -/

private theorem continuous_partialDeriv_of_c2 {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (i : Fin d) :
    Continuous (partialDeriv i u) :=
  ((hu.of_le one_le_two).continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem continuous_spatialLaplacian_of_c2 {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) :
    Continuous (spatialLaplacian u) := by
  unfold spatialLaplacian
  refine continuous_finsetSum _ fun i _ => ?_
  have hdu : ContDiff ℝ 1 (partialDeriv i u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  exact (hdu.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem continuous_periodic_eq_zero_of_integral_cell_eq_zero {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_per : IsPeriodic f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_int : (∫ x in euclideanCell d, f x) = 0) :
    ∀ x, f x = 0 := by
  have hae : f =ᵐ[volume.restrict (euclideanCell d)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => hf_nonneg x)
      (integrableOn_euclideanCell hf_cont)).mp hf_int
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    (WithLp.ofLp) ⁻¹' Set.pi Set.univ (fun _ : Fin d => Ioo (0 : ℝ) 1)
  have hU_open : IsOpen U :=
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).preimage (PiLp.continuous_ofLp 2 _)
  have hU_sub : U ⊆ euclideanCell d :=
    fun x hx i => Ioo_subset_Ioc_self (hx i (mem_univ i))
  have hae_U : f =ᵐ[volume.restrict U] 0 :=
    ae_mono (Measure.restrict_mono hU_sub le_rfl) hae
  have hzero_U : ∀ x ∈ U, f x = 0 := by
    intro x hxU
    by_contra hne
    have hpos : 0 < f x := lt_of_le_of_ne (hf_nonneg x) (Ne.symm hne)
    let V : Set (EuclideanSpace ℝ (Fin d)) := U ∩ {y | 0 < f y}
    have hV_open : IsOpen V := hU_open.inter (isOpen_lt continuous_const hf_cont)
    have hV_ne : V.Nonempty := ⟨x, hxU, hpos⟩
    have hV_pos : 0 < volume V := hV_open.measure_pos volume hV_ne
    have hV_zero : volume V = 0 := by
      have hae_vol : ∀ᵐ y ∂volume, y ∈ U → f y = 0 :=
        (ae_restrict_iff' hU_open.measurableSet).mp hae_U
      refine measure_mono_null (fun y hy => ?_) hae_vol
      intro hy0
      exact (hy.2.ne' (hy0 hy.1)).elim
    exact hV_pos.ne' hV_zero
  intro x
  let seq : ℕ → EuclideanSpace ℝ (Fin d) := fun n =>
    WithLp.toLp 2 (fun i =>
      if x i = (⌊x i⌋ : ℝ) then x i + 1 / ((n : ℝ) + 2) else x i)
  have hseq_zero : ∀ n : ℕ, f (seq n) = 0 := by
    intro n
    let k : Fin d → ℤ := fun i => -⌊x i⌋
    have hmem : seq n + WithLp.toLp 2 (fun i => (k i : ℝ)) ∈ U := by
      intro i _
      change (seq n) i + ((-⌊x i⌋ : ℤ) : ℝ) ∈ Ioo (0 : ℝ) 1
      dsimp only [seq]
      push_cast
      split_ifs with hxi
      · have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hn1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        constructor
        · have hpos_div : 0 < 1 / ((n : ℝ) + 2) := div_pos one_pos hn2
          linarith [hxi, hpos_div]
        · have hlt_div : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hn2).mpr hn1
          linarith [hxi, hlt_div]
      · exact ⟨by linarith [lt_of_le_of_ne (Int.floor_le (x i)) (Ne.symm hxi)],
          by linarith [Int.lt_floor_add_one (x i)]⟩
    rw [← hf_per k (seq n)]
    exact hzero_U _ hmem
  have hseq_tendsto : Tendsto seq atTop (𝓝 x) := by
    let g : ℕ → Fin d → ℝ := fun n i =>
      if x i = (⌊x i⌋ : ℝ) then x i + 1 / ((n : ℝ) + 2) else x i
    have hg : Tendsto g atTop (𝓝 (WithLp.ofLp x)) := by
      rw [tendsto_pi_nhds]
      intro i
      dsimp only [g]
      split_ifs with hxi
      · have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have heq : (fun n : ℕ => 1 / ((n : ℝ) + 2)) =
              (fun n : ℕ => 1 / ((↑(n + 1) : ℝ) + 1)) := by
            ext n; push_cast; ring
          rw [heq]
          exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        simpa only [add_zero] using (tendsto_const_nhds (x := x i)).add h0
      · exact tendsto_const_nhds
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).tendsto (WithLp.ofLp x)).comp hg
  exact tendsto_nhds_unique (hf_cont.tendsto x |>.comp hseq_tendsto)
    (by simpa only [Function.comp_def, hseq_zero] using tendsto_const_nhds)

/-! ### Group 2 public theorems -/

/-- **Classical stationary Fokker–Planck implies weak Fokker–Planck** (stationary counterpart of
Gomes–Pimentel–Voskanyan 2016, eq. (1.3), printed p. 9, and `plan.md` §14): if `m` is `C²` and
spatially periodic, `x ↦ DpH₀ x (spatialGrad u x) i` is `C¹` and spatially periodic, and
`-ν Δm - div(m DpH₀(·, Du)) = 0` holds pointwise, then `m` satisfies the weak Fokker–Planck
equation against every `C²` periodic test function `φ`. -/
theorem stationary_weakFP_of_classical {d : ℕ}
    (ν : ℝ)
    (DpH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (u m : EuclideanSpace ℝ (Fin d) → ℝ)
    (hm_per : IsPeriodic m)
    (hm_reg : ContDiff ℝ 2 m)
    (hDpH₀_per : ∀ i : Fin d, IsPeriodic (fun x => DpH₀ x (spatialGrad u x) i))
    (hDpH₀_c1 : ∀ i : Fin d, ContDiff ℝ 1 (fun x => DpH₀ x (spatialGrad u x) i))
    (hFP_classical : ∀ x,
      -ν * spatialLaplacian m x -
        (∑ i : Fin d, partialDeriv i (fun y => m y * DpH₀ y (spatialGrad u y) i) x) = 0)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ_per : IsPeriodic φ) (hφ_reg : ContDiff ℝ 2 φ) :
    (∫ x in euclideanCell d, m x * (-ν * spatialLaplacian φ x +
      ∑ i : Fin d, DpH₀ x (spatialGrad u x) i * partialDeriv i φ x)) = 0 := by
  have hm_c1 : ContDiff ℝ 1 m := hm_reg.of_le one_le_two
  have hφ_c1 : ContDiff ℝ 1 φ := hφ_reg.of_le one_le_two
  have hm_cont : Continuous m := hm_reg.continuous
  have hφ_cont : Continuous φ := hφ_reg.continuous
  have hlap_m_cont : Continuous (spatialLaplacian m) := continuous_spatialLaplacian_of_c2 hm_reg
  have hlap_φ_cont : Continuous (spatialLaplacian φ) := continuous_spatialLaplacian_of_c2 hφ_reg
  have hdφ_cont (i : Fin d) : Continuous (partialDeriv i φ) :=
    continuous_partialDeriv_of_c2 hφ_reg i
  have hflux_c1 (i : Fin d) : ContDiff ℝ 1 (fun y => m y * DpH₀ y (spatialGrad u y) i) :=
    hm_c1.mul (hDpH₀_c1 i)
  have hflux_per (i : Fin d) : IsPeriodic (fun y => m y * DpH₀ y (spatialGrad u y) i) :=
    fun k x => congrArg₂ (· * ·) (hm_per k x) (hDpH₀_per i k x)
  have hdflux_cont (i : Fin d) :
      Continuous (partialDeriv i (fun y => m y * DpH₀ y (spatialGrad u y) i)) :=
    ((hflux_c1 i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hlap_symm :
      (∫ x in euclideanCell d, spatialLaplacian m x * φ x) =
        ∫ x in euclideanCell d, m x * spatialLaplacian φ x := by
    rw [periodic_cell_laplacian_ibp_c2 m φ hm_per hφ_per hm_reg hφ_c1]
    have hcomm :
        (∫ x in euclideanCell d, ∑ i : Fin d, partialDeriv i φ x * partialDeriv i m x) =
          ∫ x in euclideanCell d, ∑ i : Fin d, partialDeriv i m x * partialDeriv i φ x :=
      integral_congr_ae (Eventually.of_forall fun x =>
        Finset.sum_congr rfl fun i _ => mul_comm _ _)
    rw [← hcomm, ← periodic_cell_laplacian_ibp_c2 φ m hφ_per hm_per hφ_reg hm_c1]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  have hdiv_ibp :
      (∫ x in euclideanCell d,
        (∑ i : Fin d, partialDeriv i (fun y => m y * DpH₀ y (spatialGrad u y) i) x) * φ x) =
      -(∫ x in euclideanCell d,
        m x * ∑ i : Fin d, DpH₀ x (spatialGrad u x) i * partialDeriv i φ x) := by
    simp_rw [Finset.sum_mul]
    have hsum1 :
        (∫ x in euclideanCell d, ∑ i : Fin d,
          partialDeriv i (fun y => m y * DpH₀ y (spatialGrad u y) i) x * φ x) =
        ∑ i : Fin d, ∫ x in euclideanCell d,
          partialDeriv i (fun y => m y * DpH₀ y (spatialGrad u y) i) x * φ x := by
      simpa only [Finset.sum_apply, Pi.mul_apply] using
        MeasureTheory.integral_finsetSum Finset.univ
          (fun i _ => integrableOn_euclideanCell ((hdflux_cont i).mul hφ_cont))
    rw [hsum1]
    have heach (i : Fin d) :
        (∫ x in euclideanCell d,
          partialDeriv i (fun y => m y * DpH₀ y (spatialGrad u y) i) x * φ x) =
        -(∫ x in euclideanCell d, m x * DpH₀ x (spatialGrad u x) i * partialDeriv i φ x) :=
      periodic_cell_integration_by_parts_c1 (hflux_c1 i) hφ_c1 (hflux_per i) hφ_per i
    simp_rw [heach, Finset.sum_neg_distrib]
    congr 1
    have hsum2 :
        (∫ x in euclideanCell d,
          ∑ i : Fin d, m x * DpH₀ x (spatialGrad u x) i * partialDeriv i φ x) =
        ∑ i : Fin d, ∫ x in euclideanCell d,
          m x * DpH₀ x (spatialGrad u x) i * partialDeriv i φ x := by
      simpa only [Finset.sum_apply, Pi.mul_apply] using
        MeasureTheory.integral_finsetSum Finset.univ (fun i _ =>
          integrableOn_euclideanCell ((hm_cont.mul (hDpH₀_c1 i).continuous).mul (hdφ_cont i)))
    rw [← hsum2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hzero :
      (∫ x in euclideanCell d,
        (-ν * spatialLaplacian m x -
          ∑ i : Fin d, partialDeriv i (fun y => m y * DpH₀ y (spatialGrad u y) i) x) * φ x) =
        0 := by
    simp_rw [hFP_classical, zero_mul, integral_zero]
  have hsplit_zero :
      (∫ x in euclideanCell d,
        (-ν * spatialLaplacian m x -
          ∑ i : Fin d, partialDeriv i (fun y => m y * DpH₀ y (spatialGrad u y) i) x) * φ x) =
      (-ν) * (∫ x in euclideanCell d, spatialLaplacian m x * φ x) -
        ∫ x in euclideanCell d,
          (∑ i : Fin d, partialDeriv i (fun y => m y * DpH₀ y (spatialGrad u y) i) x) * φ x := by
    have hpt :
        (fun x => (-ν * spatialLaplacian m x -
          ∑ i : Fin d, partialDeriv i (fun y => m y * DpH₀ y (spatialGrad u y) i) x) * φ x) =
        fun x => (-ν) * (spatialLaplacian m x * φ x) -
          (∑ i : Fin d, partialDeriv i (fun y => m y * DpH₀ y (spatialGrad u y) i) x) * φ x :=
      funext fun x => by ring
    have hs1 : IntegrableOn (fun x => (-ν) * (spatialLaplacian m x * φ x)) (euclideanCell d) :=
      integrableOn_euclideanCell (continuous_const.mul (hlap_m_cont.mul hφ_cont))
    have hs2 : IntegrableOn
        (fun x =>
          (∑ i : Fin d, partialDeriv i (fun y => m y * DpH₀ y (spatialGrad u y) i) x) * φ x)
        (euclideanCell d) :=
      integrableOn_euclideanCell ((continuous_finsetSum _ fun i _ => hdflux_cont i).mul hφ_cont)
    rw [hpt, integral_sub hs1 hs2, integral_const_mul]
  rw [hsplit_zero, hlap_symm, hdiv_ibp] at hzero
  have htarget_split :
      (∫ x in euclideanCell d, m x * (-ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH₀ x (spatialGrad u x) i * partialDeriv i φ x)) =
      (-ν) * (∫ x in euclideanCell d, m x * spatialLaplacian φ x) +
        ∫ x in euclideanCell d,
          m x * ∑ i : Fin d, DpH₀ x (spatialGrad u x) i * partialDeriv i φ x := by
    have hpt :
        (fun x => m x * (-ν * spatialLaplacian φ x +
          ∑ i : Fin d, DpH₀ x (spatialGrad u x) i * partialDeriv i φ x)) =
        fun x => (-ν) * (m x * spatialLaplacian φ x) +
          m x * ∑ i : Fin d, DpH₀ x (spatialGrad u x) i * partialDeriv i φ x :=
      funext fun x => by ring
    have ht1 : IntegrableOn (fun x => (-ν) * (m x * spatialLaplacian φ x)) (euclideanCell d) :=
      integrableOn_euclideanCell (continuous_const.mul (hm_cont.mul hlap_φ_cont))
    have ht2 : IntegrableOn
        (fun x => m x * ∑ i : Fin d, DpH₀ x (spatialGrad u x) i * partialDeriv i φ x)
        (euclideanCell d) :=
      integrableOn_euclideanCell
        (hm_cont.mul (continuous_finsetSum _ fun i _ =>
          (hDpH₀_c1 i).continuous.mul (hdφ_cont i)))
    rw [hpt, integral_add ht1 ht2, integral_const_mul]
  rw [htarget_split]
  linarith

/-- **Stationary Lasry–Lions integral pairing identity** (stationary counterpart of
Gomes–Pimentel–Voskanyan 2016, eq. (1.23), printed p. 13, and `plan.md` §14): testing the weak
Fokker–Planck equations for `m₁` and `m₂` with `φ = u₁ - u₂` and substituting the pointwise HJB
equations cancels the diffusion term `-ν Δ(u₁ - u₂)` and the ergodic constants `lam₁, lam₂`. -/
theorem stationary_lasryLions_pairing {d : ℕ}
    (ν : ℝ)
    (H₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (DpH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u₁ u₂ m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ lam₂ : ℝ)
    (hu₁_per : IsPeriodic u₁) (hu₂_per : IsPeriodic u₂)
    (_hm₁_per : IsPeriodic m₁) (_hm₂_per : IsPeriodic m₂)
    (hu₁_reg : ContDiff ℝ 2 u₁) (hu₂_reg : ContDiff ℝ 2 u₂)
    (hm₁_cont : Continuous m₁) (hm₂_cont : Continuous m₂)
    (hH₀_cont : ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 u →
      Continuous (fun x => H₀ x (spatialGrad u x)))
    (hDpH₀_cont : ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d), ContDiff ℝ 2 u →
      Continuous (fun x => DpH₀ x (spatialGrad u x) i))
    (hF_cont : ∀ m : EuclideanSpace ℝ (Fin d) → ℝ, Continuous m →
      Continuous (fun x => F x (m x)))
    (hm_mass : ∫ x in euclideanCell d, m₁ x = ∫ x in euclideanCell d, m₂ x)
    (hHJB₁ : ∀ x, -ν * spatialLaplacian u₁ x + H₀ x (spatialGrad u₁ x) + lam₁ = F x (m₁ x))
    (hHJB₂ : ∀ x, -ν * spatialLaplacian u₂ x + H₀ x (spatialGrad u₂ x) + lam₂ = F x (m₂ x))
    (hFP₁ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ →
      ∫ x in euclideanCell d, m₁ x * (-ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH₀ x (spatialGrad u₁ x) i * partialDeriv i φ x) = 0)
    (hFP₂ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ →
      ∫ x in euclideanCell d, m₂ x * (-ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH₀ x (spatialGrad u₂ x) i * partialDeriv i φ x) = 0) :
    ∫ x in euclideanCell d,
      ((F x (m₁ x) - F x (m₂ x)) * (m₁ x - m₂ x) +
        ((-H₀ x (spatialGrad u₁ x) + H₀ x (spatialGrad u₂ x)) * (m₁ x - m₂ x) +
          ∑ i : Fin d,
            (m₁ x * DpH₀ x (spatialGrad u₁ x) i - m₂ x * DpH₀ x (spatialGrad u₂ x) i) *
              (partialDeriv i u₁ x - partialDeriv i u₂ x))) = 0 := by
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => u₁ x - u₂ x
  have hφ_per : IsPeriodic φ := fun k x => by dsimp only [φ]; rw [hu₁_per k x, hu₂_per k x]
  have hφ_reg : ContDiff ℝ 2 φ := hu₁_reg.sub hu₂_reg
  have h₁ := hFP₁ φ hφ_per hφ_reg
  have h₂ := hFP₂ φ hφ_per hφ_reg
  have hlap_φ_cont : Continuous (spatialLaplacian φ) := continuous_spatialLaplacian_of_c2 hφ_reg
  have hdφ_cont (i : Fin d) : Continuous (partialDeriv i φ) :=
    continuous_partialDeriv_of_c2 hφ_reg i
  have hdu₁_cont (i : Fin d) : Continuous (partialDeriv i u₁) :=
    continuous_partialDeriv_of_c2 hu₁_reg i
  have hdu₂_cont (i : Fin d) : Continuous (partialDeriv i u₂) :=
    continuous_partialDeriv_of_c2 hu₂_reg i
  have hint₁ : IntegrableOn
      (fun x => m₁ x * (-ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH₀ x (spatialGrad u₁ x) i * partialDeriv i φ x))
      (euclideanCell d) :=
    integrableOn_euclideanCell (hm₁_cont.mul ((continuous_const.mul hlap_φ_cont).add
      (continuous_finsetSum _ fun i _ => (hDpH₀_cont u₁ i hu₁_reg).mul (hdφ_cont i))))
  have hint₂ : IntegrableOn
      (fun x => m₂ x * (-ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH₀ x (spatialGrad u₂ x) i * partialDeriv i φ x))
      (euclideanCell d) :=
    integrableOn_euclideanCell (hm₂_cont.mul ((continuous_const.mul hlap_φ_cont).add
      (continuous_finsetSum _ fun i _ => (hDpH₀_cont u₂ i hu₂_reg).mul (hdφ_cont i))))
  have hdiff :
      (∫ x in euclideanCell d,
        (m₁ x * (-ν * spatialLaplacian φ x +
            ∑ i : Fin d, DpH₀ x (spatialGrad u₁ x) i * partialDeriv i φ x) -
          m₂ x * (-ν * spatialLaplacian φ x +
            ∑ i : Fin d, DpH₀ x (spatialGrad u₂ x) i * partialDeriv i φ x))) = 0 := by
    rw [integral_sub hint₁ hint₂, h₁, h₂, sub_zero]
  have hpt : ∀ x,
      (m₁ x * (-ν * spatialLaplacian φ x +
          ∑ i : Fin d, DpH₀ x (spatialGrad u₁ x) i * partialDeriv i φ x) -
        m₂ x * (-ν * spatialLaplacian φ x +
          ∑ i : Fin d, DpH₀ x (spatialGrad u₂ x) i * partialDeriv i φ x)) =
      (((F x (m₁ x) - F x (m₂ x)) * (m₁ x - m₂ x) +
        ((-H₀ x (spatialGrad u₁ x) + H₀ x (spatialGrad u₂ x)) * (m₁ x - m₂ x) +
          ∑ i : Fin d,
            (m₁ x * DpH₀ x (spatialGrad u₁ x) i - m₂ x * DpH₀ x (spatialGrad u₂ x) i) *
              (partialDeriv i u₁ x - partialDeriv i u₂ x))) -
        (lam₁ - lam₂) * (m₁ x - m₂ x)) := by
    intro x
    have hlap : spatialLaplacian φ x = spatialLaplacian u₁ x - spatialLaplacian u₂ x :=
      spatialLaplacian_fun_sub hu₁_reg hu₂_reg x
    have hdφ (i : Fin d) : partialDeriv i φ x = partialDeriv i u₁ x - partialDeriv i u₂ x :=
      partialDeriv_fun_sub (hu₁_reg.of_le one_le_two) (hu₂_reg.of_le one_le_two) i x
    have hlap_eq : -ν * (spatialLaplacian u₁ x - spatialLaplacian u₂ x) =
        (F x (m₁ x) - F x (m₂ x)) + (-H₀ x (spatialGrad u₁ x) + H₀ x (spatialGrad u₂ x)) -
          (lam₁ - lam₂) := by
      linarith [hHJB₁ x, hHJB₂ x]
    have hsum :
        m₁ x * (∑ i : Fin d, DpH₀ x (spatialGrad u₁ x) i * partialDeriv i φ x) -
          m₂ x * (∑ i : Fin d, DpH₀ x (spatialGrad u₂ x) i * partialDeriv i φ x) =
        ∑ i : Fin d,
          (m₁ x * DpH₀ x (spatialGrad u₁ x) i - m₂ x * DpH₀ x (spatialGrad u₂ x) i) *
            (partialDeriv i u₁ x - partialDeriv i u₂ x) := by
      simp_rw [hdφ, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hexp :
        m₁ x * (-ν * spatialLaplacian φ x +
            ∑ i : Fin d, DpH₀ x (spatialGrad u₁ x) i * partialDeriv i φ x) -
          m₂ x * (-ν * spatialLaplacian φ x +
            ∑ i : Fin d, DpH₀ x (spatialGrad u₂ x) i * partialDeriv i φ x) =
        (m₁ x - m₂ x) * (-ν * spatialLaplacian φ x) +
          (m₁ x * (∑ i : Fin d, DpH₀ x (spatialGrad u₁ x) i * partialDeriv i φ x) -
            m₂ x * (∑ i : Fin d, DpH₀ x (spatialGrad u₂ x) i * partialDeriv i φ x)) := by
      ring
    rw [hexp, hlap, hlap_eq, hsum]
    ring
  simp_rw [hpt] at hdiff
  have hint_main : IntegrableOn
      (fun x => (F x (m₁ x) - F x (m₂ x)) * (m₁ x - m₂ x) +
        ((-H₀ x (spatialGrad u₁ x) + H₀ x (spatialGrad u₂ x)) * (m₁ x - m₂ x) +
          ∑ i : Fin d,
            (m₁ x * DpH₀ x (spatialGrad u₁ x) i - m₂ x * DpH₀ x (spatialGrad u₂ x) i) *
              (partialDeriv i u₁ x - partialDeriv i u₂ x)))
      (euclideanCell d) :=
    integrableOn_euclideanCell
      ((((hF_cont m₁ hm₁_cont).sub (hF_cont m₂ hm₂_cont)).mul (hm₁_cont.sub hm₂_cont)).add
        ((((hH₀_cont u₁ hu₁_reg).neg.add (hH₀_cont u₂ hu₂_reg)).mul (hm₁_cont.sub hm₂_cont)).add
          (continuous_finsetSum _ fun i _ =>
            (((hm₁_cont.mul (hDpH₀_cont u₁ i hu₁_reg)).sub
              (hm₂_cont.mul (hDpH₀_cont u₂ i hu₂_reg))).mul
              ((hdu₁_cont i).sub (hdu₂_cont i))))))
  have hint_lam : IntegrableOn (fun x => (lam₁ - lam₂) * (m₁ x - m₂ x)) (euclideanCell d) :=
    integrableOn_euclideanCell (continuous_const.mul (hm₁_cont.sub hm₂_cont))
  rw [integral_sub hint_main hint_lam, integral_const_mul,
    integral_sub (integrableOn_euclideanCell hm₁_cont) (integrableOn_euclideanCell hm₂_cont),
    hm_mass, sub_self, mul_zero, sub_zero] at hdiff
  exact hdiff

/-- **Stationary Lasry–Lions uniqueness of the density** (`plan.md` §14, Representative MFG
Target; stationary counterpart of Gomes–Pimentel–Voskanyan 2016, Theorem 1.3, printed p. 13):
for the stationary MFG system on the torus with convex Hamiltonian `H₀(x, ·)` and strictly
monotone coupling `F`, any two classical-HJB / weak-Fokker–Planck solution triples
`(u₁, m₁, lam₁)` and `(u₂, m₂, lam₂)` with `m₁, m₂ ≥ 0` and unit mass satisfy `m₁ = m₂`. -/
theorem stationary_mfg_unique_density {d : ℕ}
    (ν : ℝ)
    (H₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (DpH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u₁ u₂ m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ lam₂ : ℝ)
    (hu₁_per : IsPeriodic u₁) (hu₂_per : IsPeriodic u₂)
    (hm₁_per : IsPeriodic m₁) (hm₂_per : IsPeriodic m₂)
    (hu₁_reg : ContDiff ℝ 2 u₁) (hu₂_reg : ContDiff ℝ 2 u₂)
    (hm₁_cont : Continuous m₁) (hm₂_cont : Continuous m₂)
    (hm₁_nonneg : ∀ x, 0 ≤ m₁ x) (hm₂_nonneg : ∀ x, 0 ≤ m₂ x)
    (hm₁_mass : ∫ x in euclideanCell d, m₁ x = 1)
    (hm₂_mass : ∫ x in euclideanCell d, m₂ x = 1)
    (hH₀_cont : ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 u →
      Continuous (fun x => H₀ x (spatialGrad u x)))
    (hDpH₀_cont : ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d), ContDiff ℝ 2 u →
      Continuous (fun x => DpH₀ x (spatialGrad u x) i))
    (hF_cont : ∀ m : EuclideanSpace ℝ (Fin d) → ℝ, Continuous m →
      Continuous (fun x => F x (m x)))
    (hH₀_conv : ∀ x p q : EuclideanSpace ℝ (Fin d),
      0 ≤ H₀ x q - H₀ x p - ∑ i : Fin d, DpH₀ x p i * (q i - p i))
    (hF_strict : (∃ x, m₁ x ≠ m₂ x) →
      0 < ∫ x in euclideanCell d, (F x (m₁ x) - F x (m₂ x)) * (m₁ x - m₂ x))
    (hHJB₁ : ∀ x, -ν * spatialLaplacian u₁ x + H₀ x (spatialGrad u₁ x) + lam₁ = F x (m₁ x))
    (hHJB₂ : ∀ x, -ν * spatialLaplacian u₂ x + H₀ x (spatialGrad u₂ x) + lam₂ = F x (m₂ x))
    (hFP₁ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ →
      ∫ x in euclideanCell d, m₁ x * (-ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH₀ x (spatialGrad u₁ x) i * partialDeriv i φ x) = 0)
    (hFP₂ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ →
      ∫ x in euclideanCell d, m₂ x * (-ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH₀ x (spatialGrad u₂ x) i * partialDeriv i φ x) = 0) :
    m₁ = m₂ := by
  by_contra hne
  have hex : ∃ x, m₁ x ≠ m₂ x := Function.ne_iff.mp hne
  have hpair := stationary_lasryLions_pairing ν H₀ DpH₀ F u₁ u₂ m₁ m₂ lam₁ lam₂
    hu₁_per hu₂_per hm₁_per hm₂_per hu₁_reg hu₂_reg hm₁_cont hm₂_cont
    hH₀_cont hDpH₀_cont hF_cont (hm₁_mass.trans hm₂_mass.symm) hHJB₁ hHJB₂ hFP₁ hFP₂
  have hdu₁_cont (i : Fin d) : Continuous (partialDeriv i u₁) :=
    continuous_partialDeriv_of_c2 hu₁_reg i
  have hdu₂_cont (i : Fin d) : Continuous (partialDeriv i u₂) :=
    continuous_partialDeriv_of_c2 hu₂_reg i
  have hint_F : IntegrableOn
      (fun x => (F x (m₁ x) - F x (m₂ x)) * (m₁ x - m₂ x)) (euclideanCell d) :=
    integrableOn_euclideanCell
      (((hF_cont m₁ hm₁_cont).sub (hF_cont m₂ hm₂_cont)).mul (hm₁_cont.sub hm₂_cont))
  have hint_B : IntegrableOn
      (fun x => (-H₀ x (spatialGrad u₁ x) + H₀ x (spatialGrad u₂ x)) * (m₁ x - m₂ x) +
        ∑ i : Fin d,
          (m₁ x * DpH₀ x (spatialGrad u₁ x) i - m₂ x * DpH₀ x (spatialGrad u₂ x) i) *
            (partialDeriv i u₁ x - partialDeriv i u₂ x))
      (euclideanCell d) :=
    integrableOn_euclideanCell
      ((((hH₀_cont u₁ hu₁_reg).neg.add (hH₀_cont u₂ hu₂_reg)).mul (hm₁_cont.sub hm₂_cont)).add
        (continuous_finsetSum _ fun i _ =>
          (((hm₁_cont.mul (hDpH₀_cont u₁ i hu₁_reg)).sub
            (hm₂_cont.mul (hDpH₀_cont u₂ i hu₂_reg))).mul
            ((hdu₁_cont i).sub (hdu₂_cont i)))))
  rw [integral_add hint_F hint_B] at hpair
  have hB_nonneg :
      0 ≤ ∫ x in euclideanCell d,
        ((-H₀ x (spatialGrad u₁ x) + H₀ x (spatialGrad u₂ x)) * (m₁ x - m₂ x) +
          ∑ i : Fin d,
            (m₁ x * DpH₀ x (spatialGrad u₁ x) i - m₂ x * DpH₀ x (spatialGrad u₂ x) i) *
              (partialDeriv i u₁ x - partialDeriv i u₂ x)) := by
    refine integral_nonneg fun x => ?_
    simpa [spatialGrad] using
      bregman_lasryLions_nonneg H₀ DpH₀ hH₀_conv x (spatialGrad u₁ x) (spatialGrad u₂ x)
        (hm₁_nonneg x) (hm₂_nonneg x)
  have hF_pos := hF_strict hex
  linarith

/-- **Non-separated stationary Lasry–Lions pairing** (covering discounted and ergodic stationary
MFG systems; a project lemma, cf. Ferreira–Gomes–Üçer 2025, Problem 1.1):
cross-testing two solutions of `γ u - ν Δu + H(x, Du, m) + lam = V(x)` with weak Fokker–Planck
equations against `φ = u₁ - u₂` cancels `γ`, `-ν Δ`, `V`, `G`, and `lam`. -/
theorem stationary_nonseparated_lasryLions_pairing {d : ℕ}
    (γ ν : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (DpH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d))
    (V G u₁ u₂ m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ lam₂ : ℝ)
    (hu₁_per : IsPeriodic u₁) (hu₂_per : IsPeriodic u₂)
    (hu₁_reg : ContDiff ℝ 2 u₁) (hu₂_reg : ContDiff ℝ 2 u₂)
    (hm₁_cont : Continuous m₁) (hm₂_cont : Continuous m₂)
    (hG_cont : Continuous G)
    (hH_cont : ∀ (u m : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 2 u → Continuous m →
      Continuous (fun x => H x (spatialGrad u x) (m x)))
    (hDpH_cont : ∀ (u m : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d),
      ContDiff ℝ 2 u → Continuous m → Continuous (fun x => DpH x (spatialGrad u x) (m x) i))
    (hlam_mass : (lam₁ - lam₂) *
      ((∫ x in euclideanCell d, m₁ x) - ∫ x in euclideanCell d, m₂ x) = 0)
    (hHJB₁ : ∀ x,
      γ * u₁ x - ν * spatialLaplacian u₁ x + H x (spatialGrad u₁ x) (m₁ x) + lam₁ = V x)
    (hHJB₂ : ∀ x,
      γ * u₂ x - ν * spatialLaplacian u₂ x + H x (spatialGrad u₂ x) (m₂ x) + lam₂ = V x)
    (hFP₁ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ →
      ∫ x in euclideanCell d, (m₁ x * (γ * φ x - ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH x (spatialGrad u₁ x) (m₁ x) i * partialDeriv i φ x) - G x * φ x) = 0)
    (hFP₂ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ →
      ∫ x in euclideanCell d, (m₂ x * (γ * φ x - ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH x (spatialGrad u₂ x) (m₂ x) i * partialDeriv i φ x) - G x * φ x) = 0) :
    ∫ x in euclideanCell d,
      ((-H x (spatialGrad u₁ x) (m₁ x) + H x (spatialGrad u₂ x) (m₂ x)) * (m₁ x - m₂ x) +
        ∑ i : Fin d,
          (m₁ x * DpH x (spatialGrad u₁ x) (m₁ x) i -
              m₂ x * DpH x (spatialGrad u₂ x) (m₂ x) i) *
            (partialDeriv i u₁ x - partialDeriv i u₂ x)) = 0 := by
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => u₁ x - u₂ x
  have hφ_per : IsPeriodic φ := fun k x => by dsimp only [φ]; rw [hu₁_per k x, hu₂_per k x]
  have hφ_reg : ContDiff ℝ 2 φ := hu₁_reg.sub hu₂_reg
  have hφ_cont : Continuous φ := hφ_reg.continuous
  have hlap_φ_cont : Continuous (spatialLaplacian φ) := continuous_spatialLaplacian_of_c2 hφ_reg
  have hdφ_cont (i : Fin d) : Continuous (partialDeriv i φ) :=
    continuous_partialDeriv_of_c2 hφ_reg i
  have hdu₁_cont (i : Fin d) : Continuous (partialDeriv i u₁) :=
    continuous_partialDeriv_of_c2 hu₁_reg i
  have hdu₂_cont (i : Fin d) : Continuous (partialDeriv i u₂) :=
    continuous_partialDeriv_of_c2 hu₂_reg i
  have h₁ := hFP₁ φ hφ_per hφ_reg
  have h₂ := hFP₂ φ hφ_per hφ_reg
  have hint₁ : IntegrableOn
      (fun x => m₁ x * (γ * φ x - ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH x (spatialGrad u₁ x) (m₁ x) i * partialDeriv i φ x) - G x * φ x)
      (euclideanCell d) :=
    integrableOn_euclideanCell
      ((hm₁_cont.mul (((continuous_const.mul hφ_cont).sub (continuous_const.mul hlap_φ_cont)).add
        (continuous_finsetSum _ fun i _ =>
          (hDpH_cont u₁ m₁ i hu₁_reg hm₁_cont).mul (hdφ_cont i)))).sub (hG_cont.mul hφ_cont))
  have hint₂ : IntegrableOn
      (fun x => m₂ x * (γ * φ x - ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH x (spatialGrad u₂ x) (m₂ x) i * partialDeriv i φ x) - G x * φ x)
      (euclideanCell d) :=
    integrableOn_euclideanCell
      ((hm₂_cont.mul (((continuous_const.mul hφ_cont).sub (continuous_const.mul hlap_φ_cont)).add
        (continuous_finsetSum _ fun i _ =>
          (hDpH_cont u₂ m₂ i hu₂_reg hm₂_cont).mul (hdφ_cont i)))).sub (hG_cont.mul hφ_cont))
  have hdiff :
      (∫ x in euclideanCell d,
        ((m₁ x * (γ * φ x - ν * spatialLaplacian φ x +
            ∑ i : Fin d, DpH x (spatialGrad u₁ x) (m₁ x) i * partialDeriv i φ x) - G x * φ x) -
          (m₂ x * (γ * φ x - ν * spatialLaplacian φ x +
            ∑ i : Fin d, DpH x (spatialGrad u₂ x) (m₂ x) i * partialDeriv i φ x) -
            G x * φ x))) = 0 := by
    rw [integral_sub hint₁ hint₂, h₁, h₂, sub_zero]
  have hpt : ∀ x,
      ((m₁ x * (γ * φ x - ν * spatialLaplacian φ x +
          ∑ i : Fin d, DpH x (spatialGrad u₁ x) (m₁ x) i * partialDeriv i φ x) - G x * φ x) -
        (m₂ x * (γ * φ x - ν * spatialLaplacian φ x +
          ∑ i : Fin d, DpH x (spatialGrad u₂ x) (m₂ x) i * partialDeriv i φ x) - G x * φ x)) =
      (((-H x (spatialGrad u₁ x) (m₁ x) + H x (spatialGrad u₂ x) (m₂ x)) * (m₁ x - m₂ x) +
        ∑ i : Fin d,
          (m₁ x * DpH x (spatialGrad u₁ x) (m₁ x) i -
              m₂ x * DpH x (spatialGrad u₂ x) (m₂ x) i) *
            (partialDeriv i u₁ x - partialDeriv i u₂ x)) -
        (lam₁ - lam₂) * (m₁ x - m₂ x)) := by
    intro x
    have hlap : spatialLaplacian φ x = spatialLaplacian u₁ x - spatialLaplacian u₂ x :=
      spatialLaplacian_fun_sub hu₁_reg hu₂_reg x
    have hdφ (i : Fin d) : partialDeriv i φ x = partialDeriv i u₁ x - partialDeriv i u₂ x :=
      partialDeriv_fun_sub (hu₁_reg.of_le one_le_two) (hu₂_reg.of_le one_le_two) i x
    have hlin : γ * φ x - ν * (spatialLaplacian u₁ x - spatialLaplacian u₂ x) =
        -H x (spatialGrad u₁ x) (m₁ x) + H x (spatialGrad u₂ x) (m₂ x) - (lam₁ - lam₂) := by
      dsimp only [φ]
      linarith [hHJB₁ x, hHJB₂ x]
    have hsum :
        m₁ x * (∑ i : Fin d, DpH x (spatialGrad u₁ x) (m₁ x) i * partialDeriv i φ x) -
          m₂ x * (∑ i : Fin d, DpH x (spatialGrad u₂ x) (m₂ x) i * partialDeriv i φ x) =
        ∑ i : Fin d,
          (m₁ x * DpH x (spatialGrad u₁ x) (m₁ x) i -
              m₂ x * DpH x (spatialGrad u₂ x) (m₂ x) i) *
            (partialDeriv i u₁ x - partialDeriv i u₂ x) := by
      simp_rw [hdφ, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hexp :
        (m₁ x * (γ * φ x - ν * spatialLaplacian φ x +
            ∑ i : Fin d, DpH x (spatialGrad u₁ x) (m₁ x) i * partialDeriv i φ x) - G x * φ x) -
          (m₂ x * (γ * φ x - ν * spatialLaplacian φ x +
            ∑ i : Fin d, DpH x (spatialGrad u₂ x) (m₂ x) i * partialDeriv i φ x) - G x * φ x) =
        (m₁ x - m₂ x) * (γ * φ x - ν * spatialLaplacian φ x) +
          (m₁ x * (∑ i : Fin d, DpH x (spatialGrad u₁ x) (m₁ x) i * partialDeriv i φ x) -
            m₂ x * (∑ i : Fin d, DpH x (spatialGrad u₂ x) (m₂ x) i * partialDeriv i φ x)) := by
      ring
    rw [hexp, hlap, hlin, hsum]
    ring
  simp_rw [hpt] at hdiff
  have hint_main : IntegrableOn
      (fun x => (-H x (spatialGrad u₁ x) (m₁ x) + H x (spatialGrad u₂ x) (m₂ x)) *
          (m₁ x - m₂ x) +
        ∑ i : Fin d,
          (m₁ x * DpH x (spatialGrad u₁ x) (m₁ x) i -
              m₂ x * DpH x (spatialGrad u₂ x) (m₂ x) i) *
            (partialDeriv i u₁ x - partialDeriv i u₂ x))
      (euclideanCell d) :=
    integrableOn_euclideanCell
      ((((hH_cont u₁ m₁ hu₁_reg hm₁_cont).neg.add (hH_cont u₂ m₂ hu₂_reg hm₂_cont)).mul
        (hm₁_cont.sub hm₂_cont)).add
        (continuous_finsetSum _ fun i _ =>
          (((hm₁_cont.mul (hDpH_cont u₁ m₁ i hu₁_reg hm₁_cont)).sub
            (hm₂_cont.mul (hDpH_cont u₂ m₂ i hu₂_reg hm₂_cont))).mul
            ((hdu₁_cont i).sub (hdu₂_cont i)))))
  have hint_lam : IntegrableOn (fun x => (lam₁ - lam₂) * (m₁ x - m₂ x)) (euclideanCell d) :=
    integrableOn_euclideanCell (continuous_const.mul (hm₁_cont.sub hm₂_cont))
  rw [integral_sub hint_main hint_lam, integral_const_mul,
    integral_sub (integrableOn_euclideanCell hm₁_cont) (integrableOn_euclideanCell hm₂_cont),
    hlam_mass, sub_zero] at hdiff
  exact hdiff

/-- **Non-separated stationary uniqueness of density and gradient** (a project lemma; FGU
2025 does not treat uniqueness): for positive periodic densities `m₁, m₂ > 0`, if `(H, DpH)` is
Lasry–Lions monotone and strictly monotone whenever `(m₁, p₁) ≠ (m₂, p₂)`, any two solutions
have `m₁ = m₂` and `spatialGrad u₁ = spatialGrad u₂`. -/
theorem stationary_nonseparated_mfg_unique {d : ℕ}
    (γ ν : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (DpH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d))
    (V G u₁ u₂ m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ lam₂ : ℝ)
    (hu₁_per : IsPeriodic u₁) (hu₂_per : IsPeriodic u₂)
    (hm₁_per : IsPeriodic m₁) (hm₂_per : IsPeriodic m₂)
    (hu₁_reg : ContDiff ℝ 2 u₁) (hu₂_reg : ContDiff ℝ 2 u₂)
    (hm₁_cont : Continuous m₁) (hm₂_cont : Continuous m₂)
    (hm₁_pos : ∀ x, 0 < m₁ x) (hm₂_pos : ∀ x, 0 < m₂ x)
    (hG_cont : Continuous G)
    (hH_per : ∀ (u m : EuclideanSpace ℝ (Fin d) → ℝ), IsPeriodic u → IsPeriodic m →
      IsPeriodic (fun x => H x (spatialGrad u x) (m x)))
    (hDpH_per : ∀ (u m : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d),
      IsPeriodic u → IsPeriodic m → IsPeriodic (fun x => DpH x (spatialGrad u x) (m x) i))
    (hH_cont : ∀ (u m : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 2 u → Continuous m →
      Continuous (fun x => H x (spatialGrad u x) (m x)))
    (hDpH_cont : ∀ (u m : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d),
      ContDiff ℝ 2 u → Continuous m → Continuous (fun x => DpH x (spatialGrad u x) (m x) i))
    (hLL : IsLasryLionsMonotone H DpH)
    (hLL_strict : ∀ (x p₁ p₂ : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ),
      0 < r₁ → 0 < r₂ → (r₁ ≠ r₂ ∨ p₁ ≠ p₂) →
      0 < (-H x p₁ r₁ + H x p₂ r₂) * (r₁ - r₂) +
        ∑ i : Fin d, (r₁ * DpH x p₁ r₁ i - r₂ * DpH x p₂ r₂ i) * (p₁ i - p₂ i))
    (hlam_mass : (lam₁ - lam₂) *
      ((∫ x in euclideanCell d, m₁ x) - ∫ x in euclideanCell d, m₂ x) = 0)
    (hHJB₁ : ∀ x,
      γ * u₁ x - ν * spatialLaplacian u₁ x + H x (spatialGrad u₁ x) (m₁ x) + lam₁ = V x)
    (hHJB₂ : ∀ x,
      γ * u₂ x - ν * spatialLaplacian u₂ x + H x (spatialGrad u₂ x) (m₂ x) + lam₂ = V x)
    (hFP₁ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ →
      ∫ x in euclideanCell d, (m₁ x * (γ * φ x - ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH x (spatialGrad u₁ x) (m₁ x) i * partialDeriv i φ x) - G x * φ x) = 0)
    (hFP₂ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ →
      ∫ x in euclideanCell d, (m₂ x * (γ * φ x - ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH x (spatialGrad u₂ x) (m₂ x) i * partialDeriv i φ x) - G x * φ x) = 0) :
    m₁ = m₂ ∧ spatialGrad u₁ = spatialGrad u₂ := by
  have hpair := stationary_nonseparated_lasryLions_pairing γ ν H DpH V G u₁ u₂ m₁ m₂ lam₁ lam₂
    hu₁_per hu₂_per hu₁_reg hu₂_reg hm₁_cont hm₂_cont hG_cont hH_cont hDpH_cont
    hlam_mass hHJB₁ hHJB₂ hFP₁ hFP₂
  let D : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
    (-H x (spatialGrad u₁ x) (m₁ x) + H x (spatialGrad u₂ x) (m₂ x)) * (m₁ x - m₂ x) +
      ∑ i : Fin d,
        (m₁ x * DpH x (spatialGrad u₁ x) (m₁ x) i -
            m₂ x * DpH x (spatialGrad u₂ x) (m₂ x) i) *
          (partialDeriv i u₁ x - partialDeriv i u₂ x)
  have hdu₁_cont (i : Fin d) : Continuous (partialDeriv i u₁) :=
    continuous_partialDeriv_of_c2 hu₁_reg i
  have hdu₂_cont (i : Fin d) : Continuous (partialDeriv i u₂) :=
    continuous_partialDeriv_of_c2 hu₂_reg i
  have hD_cont : Continuous D :=
    (((hH_cont u₁ m₁ hu₁_reg hm₁_cont).neg.add (hH_cont u₂ m₂ hu₂_reg hm₂_cont)).mul
      (hm₁_cont.sub hm₂_cont)).add
      (continuous_finsetSum _ fun i _ =>
        (((hm₁_cont.mul (hDpH_cont u₁ m₁ i hu₁_reg hm₁_cont)).sub
          (hm₂_cont.mul (hDpH_cont u₂ m₂ i hu₂_reg hm₂_cont))).mul
          ((hdu₁_cont i).sub (hdu₂_cont i))))
  have hD_per : IsPeriodic D := by
    intro k x
    let z := x + WithLp.toLp 2 (fun i : Fin d => (k i : ℝ))
    have hH1 : H z (spatialGrad u₁ z) (m₁ z) = H x (spatialGrad u₁ x) (m₁ x) :=
      hH_per u₁ m₁ hu₁_per hm₁_per k x
    have hH2 : H z (spatialGrad u₂ z) (m₂ z) = H x (spatialGrad u₂ x) (m₂ x) :=
      hH_per u₂ m₂ hu₂_per hm₂_per k x
    have hm1 : m₁ z = m₁ x := hm₁_per k x
    have hm2 : m₂ z = m₂ x := hm₂_per k x
    change (-H z (spatialGrad u₁ z) (m₁ z) + H z (spatialGrad u₂ z) (m₂ z)) * (m₁ z - m₂ z) +
        (∑ i : Fin d,
          (m₁ z * DpH z (spatialGrad u₁ z) (m₁ z) i -
              m₂ z * DpH z (spatialGrad u₂ z) (m₂ z) i) *
            (partialDeriv i u₁ z - partialDeriv i u₂ z)) =
      (-H x (spatialGrad u₁ x) (m₁ x) + H x (spatialGrad u₂ x) (m₂ x)) * (m₁ x - m₂ x) +
        ∑ i : Fin d,
          (m₁ x * DpH x (spatialGrad u₁ x) (m₁ x) i -
              m₂ x * DpH x (spatialGrad u₂ x) (m₂ x) i) *
            (partialDeriv i u₁ x - partialDeriv i u₂ x)
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
    · rw [hH1, hH2, hm1, hm2]
    · have hDp1 : DpH z (spatialGrad u₁ z) (m₁ z) i = DpH x (spatialGrad u₁ x) (m₁ x) i :=
        hDpH_per u₁ m₁ i hu₁_per hm₁_per k x
      have hDp2 : DpH z (spatialGrad u₂ z) (m₂ z) i = DpH x (spatialGrad u₂ x) (m₂ x) i :=
        hDpH_per u₂ m₂ i hu₂_per hm₂_per k x
      have hdu1 : partialDeriv i u₁ z = partialDeriv i u₁ x := hu₁_per.partialDeriv i k x
      have hdu2 : partialDeriv i u₂ z = partialDeriv i u₂ x := hu₂_per.partialDeriv i k x
      rw [hDp1, hDp2, hm1, hm2, hdu1, hdu2]
  have hD_nonneg : ∀ x, 0 ≤ D x := fun x => by
    simpa [D, spatialGrad] using
      hLL x (spatialGrad u₁ x) (spatialGrad u₂ x) (m₁ x) (m₂ x) (hm₁_pos x) (hm₂_pos x)
  have hD_zero : ∀ x, D x = 0 :=
    continuous_periodic_eq_zero_of_integral_cell_eq_zero hD_cont hD_per hD_nonneg hpair
  have hpt : ∀ x, m₁ x = m₂ x ∧ spatialGrad u₁ x = spatialGrad u₂ x := by
    intro x
    by_contra hnot
    have hdisj : m₁ x ≠ m₂ x ∨ spatialGrad u₁ x ≠ spatialGrad u₂ x := not_and_or.mp hnot
    have hpos : 0 < D x := by
      simpa [D, spatialGrad] using
        hLL_strict x (spatialGrad u₁ x) (spatialGrad u₂ x) (m₁ x) (m₂ x)
          (hm₁_pos x) (hm₂_pos x) hdisj
    exact hpos.ne' (hD_zero x)
  exact ⟨funext fun x => (hpt x).1, funext fun x => (hpt x).2⟩

end
end MFG.Uniqueness
