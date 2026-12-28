/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.MainTheorems
import Papers.FerreiraGomesUcer2025.Exact.Reduction
import Papers.FerreiraGomesUcer2025.Exact.ZeroDensity
import Papers.FerreiraGomesUcer2025.Exact.ZeroDimension

/-!
# The main theorems of Ferreira, Gomes and Ucer (2025), in the paper's form

The solution module of the challenge `Challenges.Papers.FerreiraGomesUcer2025.Exact`. Each theorem
follows from its Borel form in `Papers.FerreiraGomesUcer2025.MainTheorems`: the Hamiltonian is
replaced by a Borel version that agrees with it for almost every `x` and at every `(p,m)`, and the
potential by its periodic extension from the cube. Every condition on a solution holds almost
everywhere in `x`, so a solution for the replaced data is a solution for the original ones.

* `StationaryMFGExact.exists_strongSolution_of_powerGrowth`
* `StationaryMFGExact.exists_strongSolution_of_congestionGrowth`
* `StationaryMFGExact.exists_weakSolution_of_weakGrowth`
* `StationaryMFGExact.tendsto_extendedH`, proved in
  `Papers.FerreiraGomesUcer2025.Exact.ZeroDensity`.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Papers.FerreiraGomesUcer2025.Exact

open StationaryMFGExact

variable {d : ℕ}

theorem one_le_ofReal_density {β : ℝ} (hβ : 0 < β) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (β + 1) :=
  ENNReal.one_le_ofReal.2 (by linarith)

theorem one_le_ofReal_gradient {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal (α * (β + 1) / β) := by
  refine ENNReal.one_le_ofReal.2 ((one_le_div hβ).2 ?_)
  nlinarith

/-- The periodic extension of the potential from the cube. -/
theorem memLp_potential {p : ℝ≥0∞} {V : Field d} (hV : MemLp V p (cubeMeasure d)) :
    MemLp (fun x => V (cubeRep x)) p (cubeMeasure d) :=
  hV.ae_eq (by filter_upwards [ae_cubeRep] with x hx; rw [hx])

theorem isPeriodic_potential (V : Field d) :
    StationaryMFGChallenge.Periodic.IsPeriodic fun x => V (cubeRep x) :=
  fun k x => congrArg V (cubeRep_add x k)

/-- A strong solution for the Borel version of the data is one for the data. -/
theorem strongSolution_of_version {α β : ℝ} (hα : 1 < α) (hβ : 0 < β)
    {V : Field d} {H H' : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {m u : Field d} {Du : Gradient d}
    (hH : ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m → H' x p m = H x p m)
    (hJ : ∀ᵐ x ∂cubeMeasure d, ∀ p m, J x p m = flux DpH x p m)
    (hsol : StationaryMFGChallenge.Solutions.Strong.IsStrongSolution
      (fun x => V (cubeRep x)) H' J Du m u)
    (hreg : StationaryMFGChallenge.SolutionRegularity α β m u Du) :
    IsStrongSolution V H DpH m u Du ∧
      MemLp m (ENNReal.ofReal (β + 1)) (cubeMeasure d) ∧
      HasSobolevGradient (ENNReal.ofReal (α * (β + 1) / β)) u Du := by
  obtain ⟨⟨hle, heq⟩, hint, htr⟩ := hsol
  have hm : MemLp m (ENNReal.ofReal (β + 1)) (cubeMeasure d) := hreg.density_memLp
  have hu : HasSobolevGradient (ENNReal.ofReal (α * (β + 1) / β)) u Du :=
    sobolev_of_challenge hreg.sobolev_gradient
  have hflux : (fun x => J x (Du x) (m x)) =ᵐ[cubeMeasure d]
      fun x => flux DpH x (Du x) (m x) := by
    filter_upwards [hJ] with x hx
    exact hx _ _
  refine ⟨⟨hm.integrable (one_le_ofReal_density hβ),
    sobolev_mono (one_le_ofReal_gradient hα hβ) hu, hreg.density_nonneg, hint.congr hflux,
    ?_, ?_, fun φ => ?_⟩, hm, hu⟩
  · filter_upwards [hle, hH, ae_cubeRep] with x hx he hr
    rw [extendedH_eq_of_version he, hr] at hx
    exact hx
  · filter_upwards [heq, hH, ae_cubeRep] with x hx he hr hpos
    have h := hx hpos
    rw [extendedH_eq_of_version he, hr] at h
    exact h
  · have h := htr ⟨φ.toFun, φ.smooth, φ.periodic⟩
    rw [gradient_eq φ] at h
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [hflux] with x hx
    exact congrArg (fun q : Point d => (m x - 1) * φ.toFun x + q ⬝ᵥ φ.gradient x) hx.symm

end Papers.FerreiraGomesUcer2025.Exact

namespace StationaryMFGExact

open Papers.FerreiraGomesUcer2025.Exact

variable {d : ℕ}

/-- Theorem `thm:main-simple.power.growth`: strong solutions under simple power growth. -/
theorem exists_strongSolution_of_powerGrowth {C α β : ℝ}
    (V : Field d) (H : Point d → Point d → ℝ → ℝ) (DpH : Point d → Point d → ℝ → Point d)
    (hmon : HypothesisMonotone H DpH) (hgrowth : PowerGrowth C α β H DpH)
    (hV : MemLp V (ENNReal.ofReal ((β + 1) / β)) (cubeMeasure d)) :
    ∃ (m u : Field d) (Du : Gradient d),
      IsStrongSolution V H DpH m u Du ∧
      MemLp m (ENNReal.ofReal (β + 1)) (cubeMeasure d) ∧
      HasSobolevGradient (ENNReal.ofReal (α * (β + 1) / β)) u Du := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨_, _, _, strongSolution_zero_dim V H DpH, memLp_zero_dim _ _, sobolev_zero_dim _ _ _⟩
  have : Fact (0 < d) := ⟨hd⟩
  obtain ⟨H', hper, hmeas, hH⟩ := exists_borel_version hmon.toRegularityH
  have hC := hgrowth.C_pos
  have hα := hgrowth.one_lt_α
  have hβ := hgrowth.β_pos
  set K : ℝ := ((d : ℝ) + 1) ^ (α - 1) with hK
  have hK1 : 1 ≤ K := one_le_rpow_dim d (by linarith)
  have hK0 : 0 < K := one_pos.trans_le hK1
  have hCK : C ≤ C * K := le_mul_of_one_le_right hC.le hK1
  have hinv : (C * K)⁻¹ ≤ C⁻¹ := inv_anti₀ hC hCK
  let hpow : StationaryMFGChallenge.Hamiltonian.HypothesisPowerGrowth H' DpH :=
    { C := C * K
      α := α
      β := β
      hC := mul_pos hC hK0
      hα := hα
      hβ := hβ
      H_zero_momentum_upper := by
        filter_upwards [hgrowth.upper, hH] with x hx he m hm
        rw [he 0 m hm]
        have h := hx m hm
        have hmβ : 0 ≤ m ^ β := Real.rpow_nonneg hm.le _
        have := mul_le_mul_of_nonneg_right hinv hmβ
        rw [div_eq_mul_inv]
        rw [one_div] at h
        linarith
      DpH_upper := by
        filter_upwards [hgrowth.gradient_upper] with x hx p m hm
        have h := (norm_le_euclNorm _).trans (hx p m hm)
        have hp := euclNorm_rpow_le p (a := α - 1) (by linarith)
        have hmβ : 0 ≤ m ^ (β - β / α) := Real.rpow_nonneg hm.le _
        have h2 : euclNorm p ^ (α - 1) + m ^ (β - β / α) + 1 ≤
            K * (‖p‖ ^ (α - 1) + m ^ (β - β / α) + 1) := by
          have := le_mul_of_one_le_left hmβ hK1
          linarith
        calc ‖DpH x p m‖ ≤ C * (euclNorm p ^ (α - 1) + m ^ (β - β / α) + 1) := h
          _ ≤ C * (K * (‖p‖ ^ (α - 1) + m ^ (β - β / α) + 1)) :=
            mul_le_mul_of_nonneg_left h2 hC.le
          _ = _ := by ring
      H_lower := by
        filter_upwards [hgrowth.lower, hH] with x hx he p m hm
        rw [he p m hm]
        have h := hx p m hm
        have hmβ : 0 ≤ m ^ β := Real.rpow_nonneg hm.le _
        have h1 : ‖p‖ ^ α ≤ euclNorm p ^ α :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_le_euclNorm p) (by linarith)
        have h2 : ‖p‖ ^ α * (C * K)⁻¹ ≤ euclNorm p ^ α * C⁻¹ :=
          mul_le_mul h1 hinv (inv_nonneg.2 (mul_pos hC hK0).le)
            (Real.rpow_nonneg (euclNorm_nonneg p) _)
        have h3 := mul_le_mul_of_nonneg_right hCK (by linarith : (0 : ℝ) ≤ m ^ β + 1)
        rw [ge_iff_le, div_eq_mul_inv]
        rw [one_div] at h
        linarith }
  have hflux : ∀ᵐ x ∂cubeMeasure d, ∀ p m,
      StationaryMFGChallenge.Hamiltonian.JsimpleExt DpH x p m = flux DpH x p m := by
    filter_upwards [Papers.FerreiraGomesUcer2025.SimplePower.tendsto_flux_zero hpow]
      with x hx p m
    unfold StationaryMFGChallenge.Hamiltonian.JsimpleExt flux
    split_ifs with hm
    · rfl
    · exact (hx p).limUnder_eq.symm
  obtain ⟨m, u, Du, hsol, hreg⟩ :=
    StationaryMFGChallenge.Theorems.SimplePower.thm_main_simplePowerGrowth_paper
      (fun x => V (cubeRep x)) H' DpH (hypothesisMonotone_of_version hmon hper hmeas hH) hpow
      (memLp_potential hV) (isPeriodic_potential V)
  exact ⟨m, u, Du, strongSolution_of_version hα hβ hH hflux hsol hreg⟩

/-- Theorem `thm:main-congestion.growth`: strong solutions under congestion growth. -/
theorem exists_strongSolution_of_congestionGrowth {C α β τ : ℝ}
    (V : Field d) (H : Point d → Point d → ℝ → ℝ) (DpH : Point d → Point d → ℝ → Point d)
    (hmon : HypothesisMonotone H DpH) (hgrowth : CongestionGrowth C α β τ H DpH)
    (hV : MemLp V (ENNReal.ofReal ((β + 1) / β)) (cubeMeasure d)) :
    ∃ (m u : Field d) (Du : Gradient d),
      IsStrongSolution V H DpH m u Du ∧
      MemLp m (ENNReal.ofReal (β + 1)) (cubeMeasure d) ∧
      HasSobolevGradient (ENNReal.ofReal (α * (β + 1) / β)) u Du := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨_, _, _, strongSolution_zero_dim V H DpH, memLp_zero_dim _ _, sobolev_zero_dim _ _ _⟩
  have : Fact (0 < d) := ⟨hd⟩
  obtain ⟨H', hper, hmeas, hH⟩ := exists_borel_version hmon.toRegularityH
  have hC := hgrowth.C_pos
  have hα := hgrowth.one_lt_α
  have hβ := hgrowth.β_pos
  have hτ := hgrowth.τ_mem
  set a : ℝ := α * (1 + τ / β) with ha
  have ha1 : 1 < a := by
    have : 0 ≤ τ / β := div_nonneg hτ.1 hβ.le
    nlinarith
  set K : ℝ := ((d : ℝ) + 1) ^ (a - 1) with hK
  have hK1 : 1 ≤ K := one_le_rpow_dim d (by linarith)
  have hK0 : 0 < K := one_pos.trans_le hK1
  have hCK : C ≤ C * K := le_mul_of_one_le_right hC.le hK1
  have hinv : (C * K)⁻¹ ≤ C⁻¹ := inv_anti₀ hC hCK
  let hcong : StationaryMFGChallenge.Hamiltonian.HypothesisCongestionGrowth H' DpH (flux DpH) :=
    { C := C * K
      α := α
      β := β
      τ := τ
      hC := mul_pos hC hK0
      hα := hα
      hβ := hβ
      hτ := hτ
      flux_extension :=
        { J_of_pos := fun x p m hm => ite_eq_left hm
          tendsto_at_zero := by
            filter_upwards [hgrowth.exists_limit] with x hx p
            have h : flux DpH x p 0 =
                limUnder (𝓝[>] (0 : ℝ)) fun s => s • DpH x p s := ite_eq_right (lt_irrefl _)
            rw [h]
            exact tendsto_nhds_limUnder (hx p)
          continuous_J := hgrowth.continuous_flux }
      H_zero_momentum_upper := by
        filter_upwards [hgrowth.upper, hH] with x hx he m hm
        rw [he 0 m hm]
        have h := hx m hm
        have hmβ : 0 ≤ m ^ β := Real.rpow_nonneg hm.le _
        have := mul_le_mul_of_nonneg_right hinv hmβ
        rw [div_eq_mul_inv]
        rw [one_div] at h
        linarith
      DpH_upper := by
        filter_upwards [hgrowth.gradient_upper] with x hx p m hm
        have h := (norm_le_euclNorm _).trans (hx p m hm)
        have hp := euclNorm_rpow_le p (a := a - 1) (by linarith)
        have hmβ : 0 ≤ m ^ (β - β / α) + 1 / m :=
          add_nonneg (Real.rpow_nonneg hm.le _) (one_div_nonneg.2 hm.le)
        have hcoef : 0 ≤ C * (1 / m + 1 / m ^ τ) :=
          mul_nonneg hC.le (add_nonneg (one_div_nonneg.2 hm.le)
            (one_div_nonneg.2 (Real.rpow_nonneg hm.le _)))
        have h1 := mul_le_mul_of_nonneg_left hp hcoef
        have h2 := mul_le_mul_of_nonneg_right hCK hmβ
        calc ‖DpH x p m‖ ≤ _ := h
          _ ≤ C * (1 / m + 1 / m ^ τ) * (K * ‖p‖ ^ (a - 1)) +
              C * K * (m ^ (β - β / α) + 1 / m) := add_le_add h1 h2
          _ = _ := by ring
      H_lower := by
        filter_upwards [hgrowth.lower, hH] with x hx he p m hm
        rw [he p m hm]
        have h := hx p m hm
        have hmβ : 0 ≤ m ^ β := Real.rpow_nonneg hm.le _
        have hw : 0 ≤ 1 / (m ^ τ + 1) :=
          one_div_nonneg.2 (add_nonneg (Real.rpow_nonneg hm.le _) zero_le_one)
        have h1 : ‖p‖ ^ a ≤ euclNorm p ^ a :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_le_euclNorm p) (by linarith)
        have h2 : 1 / (C * K) * (1 / (m ^ τ + 1)) * ‖p‖ ^ a ≤
            1 / C * (1 / (m ^ τ + 1)) * euclNorm p ^ a := by
          rw [one_div (C * K), one_div C]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hinv hw) h1
            (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg (inv_nonneg.2 hC.le) hw)
        have h3 := mul_le_mul_of_nonneg_right hCK (by linarith : (0 : ℝ) ≤ m ^ β + 1)
        rw [ge_iff_le]
        linarith }
  obtain ⟨m, u, Du, hsol, hreg⟩ :=
    StationaryMFGChallenge.Theorems.Congestion.thm_main_congestion_growth_paper
      (fun x => V (cubeRep x)) H' DpH (flux DpH)
      (hypothesisMonotone_of_version hmon hper hmeas hH) hcong
      (memLp_potential hV) (isPeriodic_potential V)
  exact ⟨m, u, Du, strongSolution_of_version hα hβ hH
    (Eventually.of_forall fun _ _ _ => rfl) hsol hreg⟩

/-- Theorem `thm:main-weak.power.growth`: weak solutions under weak growth. -/
theorem exists_weakSolution_of_weakGrowth {C α β : ℝ}
    (V : Field d) (H : Point d → Point d → ℝ → ℝ) (DpH : Point d → Point d → ℝ → Point d)
    (hmon : HypothesisMonotone H DpH) (hgrowth : WeakGrowth C α β H DpH)
    (hV : MemLp V (ENNReal.ofReal ((β + 1) / β)) (cubeMeasure d)) :
    ∃ (m u : Field d) (Du : Gradient d),
      IsWeakSolution V H DpH m u Du ∧
      MemLp m (ENNReal.ofReal (β + 1)) (cubeMeasure d) ∧
      HasSobolevGradient (ENNReal.ofReal (α * (β + 1) / β)) u Du := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨_, _, _, weakSolution_zero_dim V H DpH hmon, memLp_zero_dim _ _, sobolev_zero_dim _ _ _⟩
  have : Fact (0 < d) := ⟨hd⟩
  obtain ⟨H', hper, hmeas, hH⟩ := exists_borel_version hmon.toRegularityH
  have hC := hgrowth.C_pos
  have hα := hgrowth.one_lt_α
  have hβ := hgrowth.β_pos
  obtain ⟨f, hf, hfb⟩ := hgrowth.gradient_upper
  let hweak : StationaryMFGChallenge.Hamiltonian.HypothesisWeakGrowth H' DpH :=
    { C := C
      α := α
      β := β
      hC := hC
      hα := hα
      hβ := hβ
      f := f
      hf_continuous := hf
      H_zero_momentum_upper := by
        filter_upwards [hgrowth.upper, hH] with x hx he m hm
        rw [he 0 m hm]
        refine (hx m hm).trans_eq ?_
        ring
      DpH_upper := by
        filter_upwards [hfb] with x hx p m hm
        exact (norm_le_euclNorm _).trans (hx p m hm)
      H_lower := by
        filter_upwards [hgrowth.lower, hH] with x hx he p m hm
        rw [he p m hm]
        have h := hx p m hm
        have h1 : ‖p‖ ^ α ≤ euclNorm p ^ α :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_le_euclNorm p) (by linarith)
        have h2 := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.2 hC.le)
        rw [ge_iff_le, div_eq_mul_one_div, mul_comm (‖p‖ ^ α)]
        linarith }
  obtain ⟨m, u, Du, hsol, hreg⟩ :=
    StationaryMFGChallenge.Theorems.InfimalConvolution.thm_main_weak_power_growth_paper
      (fun x => V (cubeRep x)) (hypothesisMonotone_of_version hmon hper hmeas hH) hweak
      (memLp_potential hV) (isPeriodic_potential V)
  have hm : MemLp m (ENNReal.ofReal (β + 1)) (cubeMeasure d) := hreg.density_memLp
  have hu : HasSobolevGradient (ENNReal.ofReal (α * (β + 1) / β)) u Du :=
    sobolev_of_challenge hreg.sobolev_gradient
  refine ⟨m, u, Du, ⟨hm.integrable (one_le_ofReal_density hβ),
    sobolev_mono (one_le_ofReal_gradient hα hβ) hu, hreg.density_nonneg, ?_⟩, hm, hu⟩
  rintro μ υ Dυ hμ ⟨c, hc, hcμ⟩ hυ
  have hmax : (fun x => max (μ x) c) =ᵐ[cubeMeasure d] μ := by
    filter_upwards [hcμ] with x hx
    exact max_eq_left hx
  have h := hsol Dυ (fun x => max (μ x) c) υ
    ⟨⟨c, hc, fun x => le_max_right _ _⟩, hμ.ae_eq hmax.symm, sobolev_to_challenge le_top hυ⟩
  have he : (fun x => (-υ x - H' x (Dυ x) (max (μ x) c) + V (cubeRep x)) * (max (μ x) c - m x)
      + max (μ x) c * (DpH x (Dυ x) (max (μ x) c) ⬝ᵥ (Dυ x - Du x))
      + (max (μ x) c - 1) * (υ x - u x)) =ᵐ[cubeMeasure d]
      fun x => (-υ x - H x (Dυ x) (μ x) + V x) * (μ x - m x)
        + μ x * (DpH x (Dυ x) (μ x) ⬝ᵥ (Dυ x - Du x)) + (μ x - 1) * (υ x - u x) := by
    filter_upwards [hcμ, hH, ae_cubeRep] with x hx hHx hr
    rw [max_eq_left hx, hr, hHx _ _ (hc.trans_le hx)]
  exact ⟨h.1.congr he, h.2.trans_eq (integral_congr_ae he)⟩

end StationaryMFGExact
