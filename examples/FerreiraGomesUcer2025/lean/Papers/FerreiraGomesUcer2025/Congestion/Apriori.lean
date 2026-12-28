/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.Congestion.Transport
import Papers.FerreiraGomesUcer2025.SimplePower.Apriori

/-!
# Uniform estimates for congestion variational solutions

The energy identity bounds the mean below using the extended flux, whose value at
zero density need not vanish. The Hamiltonian hierarchy passes to the finite limit
along the solution and bounds the mean above and the gradient. The scalar absorption
and Poincaré estimates are reused from SimplePower.Apriori.

The resulting density and Sobolev bounds are independent of the nonnegative
regularization parameter and the chosen weak variational solution.
-/

open MeasureTheory Filter Set Topology
open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian AnalysisBase.Domains
open AnalysisBase.Sobolev
open scoped ENNReal

namespace Papers.FerreiraGomesUcer2025.Congestion

noncomputable section

private instance cubeMeasure_probability_apriori (d : ℕ) :
    IsProbabilityMeasure (cubeMeasure d) := ⟨SimplePower.cubeMeasure_univ d⟩

private lemma lpNorm_mono_exponent_cube {d : ℕ} {f : Field d} {p q : ℝ≥0∞}
    (hf : MemLp f q (cubeMeasure d)) (hpq : p ≤ q) :
    lpNorm f p (cubeMeasure d) ≤ lpNorm f q (cubeMeasure d) :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hpq)

private lemma integral_abs_le_lpNorm {d : ℕ} {f : Field d} {p : ℝ≥0∞}
    (hf : MemLp f p (cubeMeasure d)) (hp : 1 ≤ p) :
    (∫ x, |f x| ∂cubeMeasure d) ≤ lpNorm f p (cubeMeasure d) := by
  simpa only [lpNorm_one_eq_integral_norm hf.aestronglyMeasurable, Real.norm_eq_abs]
    using lpNorm_mono_exponent_cube hf hp

private lemma integral_mul_bound {d : ℕ} {f g : Field d} {p q : ℝ}
    (hpq : Real.HolderConjugate p q)
    (hf : MemLp f (ENNReal.ofReal p) (cubeMeasure d))
    (hg : MemLp g (ENNReal.ofReal q) (cubeMeasure d)) :
    |∫ x, f x * g x ∂cubeMeasure d| ≤
      lpNorm f (ENNReal.ofReal p) (cubeMeasure d) *
        lpNorm g (ENNReal.ofReal q) (cubeMeasure d) := by
  have h := integral_mul_norm_le_Lp_mul_Lq hpq hf hg
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hpq.pos).ne'
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
      ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hpq.pos.le, ENNReal.toReal_ofReal hpq.symm.pos.le]
  calc
    _ ≤ ∫ x, ‖f x * g x‖ ∂cubeMeasure d := norm_integral_le_integral_norm _
    _ ≤ _ := by simpa only [norm_mul, one_div] using h

private lemma lpNorm_norm_rpow_cube {d : ℕ} {f : Field d} {a : ℝ}
    (hf : AEStronglyMeasurable f (cubeMeasure d)) (ha : 0 < a) (p : ℝ≥0∞) :
    lpNorm (fun x => ‖f x‖ ^ a) p (cubeMeasure d) =
      lpNorm f (p * ENNReal.ofReal a) (cubeMeasure d) ^ a := by
  simp only [lpNorm, eLpNorm_norm_rpow _ hf ha, ENNReal.toReal_rpow]

section Estimates
variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
  {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}

/-- The explicit constant in the simple-power lower bound implied by congestion growth. -/
abbrev hierarchyConstant (hcong : HypothesisCongestionGrowth H DpH J) : ℝ :=
  max (hcong.C / (2 : ℝ) ^ (-hcong.β / (hcong.β + hcong.τ)))
    (hcong.C + 1 / hcong.C)

/-- The hierarchy constant is positive. -/
theorem hierarchyConstant_pos (hcong : HypothesisCongestionGrowth H DpH J) :
    0 < hierarchyConstant hcong :=
  (hamiltonian_hierarchy hcong).1

/-- The hierarchy constant dominates the original growth constant. -/
theorem le_hierarchyConstant (hcong : HypothesisCongestionGrowth H DpH J) :
    hcong.C ≤ hierarchyConstant hcong :=
  (le_add_of_nonneg_right (one_div_nonneg.mpr hcong.hC.le)).trans (le_max_right _ _)

/-- The hierarchy lower bound and HJB upper bound hold for the finite Hamiltonian
along a weak solution, including where its density is zero. -/
theorem hamiltonian_fin_bounds_of_weak_vi (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) :
    ∀ᵐ x ∂cubeMeasure d,
      ‖gradientRep hcong w x‖ ^ hcong.α / hierarchyConstant hcong -
          hierarchyConstant hcong * (densityRep hcong w x ^ hcong.β + 1) ≤
        SimplePower.Hfin H x (gradientRep hcong w x) (densityRep hcong w x) ∧
      SimplePower.Hfin H x (gradientRep hcong w x) (densityRep hcong w x) ≤
        V x - valueRep hcong w x := by
  have hb := hamiltonian_density_bounds_of_weak_vi hmon hcong hV hw hvi
  have hlow := (hamiltonian_hierarchy hcong).2
  filter_upwards [SimplePower.densityRep_nonneg (spaceData hcong) hw, hb,
    SimplePower.hamiltonian_antitone hmon, hlow] with x hm hx ha hl
  refine ⟨?_, (hext_eq_coe_Hfin_and_le_of_density_bounds x
    (gradientRep hcong w x) hm (ha (gradientRep hcong w x)) hx).2⟩
  have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    nhdsWithin_le_nhds
  have hmax : Tendsto (fun δ : ℝ => max (densityRep hcong w x) δ)
      (𝓝[>] (0 : ℝ)) (𝓝 (densityRep hcong w x)) := by
    simpa only [max_eq_left hm] using
      ((tendsto_const_nhds (x := densityRep hcong w x)).max hid)
  have hβ := (Real.continuous_rpow_const hcong.hβ.le).tendsto
    (densityRep hcong w x)
  have hlower : Tendsto (fun δ : ℝ =>
      ‖gradientRep hcong w x‖ ^ hcong.α / hierarchyConstant hcong -
        hierarchyConstant hcong * ((max (densityRep hcong w x) δ) ^ hcong.β + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (‖gradientRep hcong w x‖ ^ hcong.α /
        hierarchyConstant hcong - hierarchyConstant hcong *
          (densityRep hcong w x ^ hcong.β + 1))) :=
    tendsto_const_nhds.sub (((hβ.comp hmax).add_const 1).const_mul
      (hierarchyConstant hcong))
  apply le_of_tendsto_of_tendsto hlower
    (tendsto_hamiltonian_truncation_of_density_bounds x (gradientRep hcong w x)
      hm (ha (gradientRep hcong w x)) hx)
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact hl (gradientRep hcong w x) (max (densityRep hcong w x) δ)
    (lt_max_of_lt_right hδ)

private lemma density_power_norm (hcong : HypothesisCongestionGrowth H DpH J) (w : X hcong) :
    lpNorm (fun x => ‖densityRep hcong w x‖ ^ hcong.β)
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) = ‖w.1‖ ^ hcong.β := by
  rw [lpNorm_norm_rpow_cube
      (SimplePower.memLp_densityRep (spaceData hcong) w).aestronglyMeasurable hcong.hβ,
    mul_comm, SimplePower.ofReal_beta_mul_betaBar' hcong.hβ]
  simp only [lpNorm, SimplePower.eLpNorm_densityRep, ← Lp.norm_def]

private lemma density_power_memLp (hcong : HypothesisCongestionGrowth H DpH J) (w : X hcong) :
    MemLp (fun x => ‖densityRep hcong w x‖ ^ hcong.β)
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) := by
  rw [memLp_iff, eLpNorm_norm_rpow _
      (SimplePower.memLp_densityRep (spaceData hcong) w).aestronglyMeasurable hcong.hβ,
    mul_comm, SimplePower.ofReal_beta_mul_betaBar' hcong.hβ]
  exact ENNReal.rpow_lt_top_of_nonneg hcong.hβ.le
    (SimplePower.memLp_densityRep (spaceData hcong) w).eLpNorm_ne_top

/-- The energy identity bounds the mean below, with only a linear density error. -/
theorem mean_lower_of_weak_vi (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} (hε : 0 ≤ ε) {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) :
    ‖w.1‖ ^ betaBar hcong.β / hcong.C -
      (hcong.C + lpNorm V (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d)) * ‖w.1‖ ≤
        ∫ x, valueRep hcong w x ∂cubeMeasure d := by
  obtain ⟨hu, hH, hJ, hVm⟩ := integrable_energy_terms_of_weak_vi hmon hcong hV hw hvi
  have hm := (SimplePower.memLp_densityRep (spaceData hcong) w).integrable
    (densityExponentFact hcong).out
  have hlag := integral_mono_ae
    (((SimplePower.integrable_densityRep_rpow (spaceData hcong) hw).div_const hcong.C).sub
      (hm.const_mul hcong.C))
    (hJ.sub hH) (by
      filter_upwards [flux_lagrangian_lower hmon hcong,
        SimplePower.densityRep_nonneg (spaceData hcong) hw]
        with x hx hmx
      exact hx (gradientRep hcong w x) (densityRep hcong w x) hmx)
  simp only [Pi.sub_apply] at hlag
  rw [integral_sub
      ((SimplePower.integrable_densityRep_rpow (spaceData hcong) hw).div_const hcong.C)
      (hm.const_mul hcong.C), integral_div,
    SimplePower.integral_densityRep_rpow (spaceData hcong) hw,
    integral_const_mul, integral_sub hJ hH] at hlag
  have henergy := (energy_identity_of_weak_vi hmon hcong hV hw hvi).2
  dsimp only at henergy
  have he₁ := integral_add ((hu.neg.sub hH).add hJ) hVm
  have he₂ := integral_add (hu.neg.sub hH) hJ
  have he₃ := integral_sub hu.neg hH
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at he₁ he₂ he₃
  rw [he₁, he₂, he₃, integral_neg] at henergy
  have hreg : 0 ≤ ε * Torus.regularizerIso
      (SimplePower.gammaBar_gt_one hcong.hα hcong.hβ) w.2 w.2 :=
    mul_nonneg hε ((Real.rpow_nonneg (norm_nonneg w.2) _).trans
      (SimplePower.norm_snd_rpow_le_valueRegularizer_self (spaceData hcong) w))
  have hmnorm : (∫ x, densityRep hcong w x ∂cubeMeasure d) ≤ ‖w.1‖ := by
    have hb := integral_abs_le_lpNorm (SimplePower.memLp_densityRep (spaceData hcong) w)
      (densityExponentFact hcong).out
    have he : (∫ x, |densityRep hcong w x| ∂cubeMeasure d) =
        ∫ x, densityRep hcong w x ∂cubeMeasure d :=
      integral_congr_ae
        ((SimplePower.densityRep_nonneg (spaceData hcong) hw).mono fun _ hx => abs_of_nonneg hx)
    simpa only [he, lpNorm, densityRep, SimplePower.eLpNorm_densityRep, ← Lp.norm_def] using hb
  have hVmnorm := integral_mul_bound (SimplePower.betaBar_holderConjugate hcong.hβ).symm hV
    (SimplePower.memLp_densityRep (spaceData hcong) w)
  simp only [lpNorm, SimplePower.eLpNorm_densityRep, ← Lp.norm_def] at hVmnorm
  have hlowVm := (abs_le.mp hVmnorm).1
  have hCm := mul_le_mul_of_nonneg_left hmnorm hcong.hC.le
  change _ - (hcong.C + (eLpNorm V _ _).toReal) * _ ≤ _
  linarith

/-- The Hamilton–Jacobi inequality bounds the mean by a lower density power. -/
theorem mean_upper_of_weak_vi (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) :
    (∫ x, valueRep hcong w x ∂cubeMeasure d) ≤
      lpNorm V (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) +
        hierarchyConstant hcong * (‖w.1‖ ^ hcong.β + 1) := by
  have hq : 1 ≤ ENNReal.ofReal (betaBar' hcong.β) :=
    ENNReal.one_le_ofReal.mpr (SimplePower.betaBar'_gt_one hcong.hβ).le
  have hm := (density_power_memLp hcong w).integrable hq
  have hVint := hV.integrable hq
  have hpoint : ∀ᵐ x ∂cubeMeasure d, valueRep hcong w x ≤
      |V x| + hierarchyConstant hcong * (‖densityRep hcong w x‖ ^ hcong.β + 1) := by
    filter_upwards [hamiltonian_fin_bounds_of_weak_vi hmon hcong hV hw hvi,
      SimplePower.densityRep_nonneg (spaceData hcong) hw] with x hH hm
    obtain ⟨hlow, hj⟩ := hH
    rw [Real.norm_eq_abs, abs_of_nonneg hm]
    have hn : 0 ≤ ‖gradientRep hcong w x‖ ^ hcong.α / hierarchyConstant hcong :=
      div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hierarchyConstant_pos hcong).le
    linarith [le_abs_self (V x)]
  have hi := integral_mono_ae
    ((SimplePower.memLp_valueRep (spaceData hcong) w).integrable (gradientExponentFact hcong).out)
    (hVint.norm.add ((hm.add (integrable_const 1)).const_mul (hierarchyConstant hcong))) hpoint
  simp only [Pi.add_apply] at hi
  have he := integral_add hVint.norm
    ((hm.add (integrable_const 1)).const_mul (hierarchyConstant hcong))
  simp only [Pi.add_apply] at he
  rw [he, integral_const_mul, integral_add hm (integrable_const 1)] at hi
  simp only [integral_const, Measure.real, SimplePower.cubeMeasure_univ, ENNReal.toReal_one,
    one_smul, Real.norm_eq_abs] at hi
  have hmnorm := integral_abs_le_lpNorm (density_power_memLp hcong w) hq
  simp only [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), density_power_norm]
    at hmnorm
  simp only [Real.norm_eq_abs] at hmnorm
  have hVnorm := integral_abs_le_lpNorm hV hq
  nlinarith [mul_le_mul_of_nonneg_left hmnorm (hierarchyConstant_pos hcong).le]

/-- The coercive Hamiltonian bound controls the pointwise sup norm of the gradient. -/
theorem gradient_pointwise_of_weak_vi (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) :
    ∀ᵐ x ∂cubeMeasure d, ‖gradientRep hcong w x‖ ^ hcong.α ≤
      (hierarchyConstant hcong * (hierarchyConstant hcong + 1)) *
        (‖densityRep hcong w x‖ ^ hcong.β + |valueRep hcong w x| + |V x| + 1) := by
  filter_upwards [hamiltonian_fin_bounds_of_weak_vi hmon hcong hV hw hvi,
    SimplePower.densityRep_nonneg (spaceData hcong) hw] with x hH hm
  obtain ⟨hlow, hj⟩ := hH
  have hb : ‖gradientRep hcong w x‖ ^ hcong.α ≤
      (|valueRep hcong w x| + |V x| +
        hierarchyConstant hcong * (densityRep hcong w x ^ hcong.β + 1)) *
        (hierarchyConstant hcong) := (div_le_iff₀ (hierarchyConstant_pos hcong)).1 (by
      linarith [neg_le_abs (valueRep hcong w x), le_abs_self (V x)])
  rw [Real.norm_eq_abs, abs_of_nonneg hm]
  have hp := Real.rpow_nonneg hm hcong.β
  have hC := (hierarchyConstant_pos hcong).le
  nlinarith [mul_nonneg hC hp, mul_nonneg (mul_nonneg hC hC)
    (add_nonneg (abs_nonneg (valueRep hcong w x)) (abs_nonneg (V x)))]

/-- The dual density norm of the HJB estimate controls each gradient coordinate. -/
theorem gradient_norm_rpow_le_of_weak_vi (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w))
    (i : Fin d) :
    ‖Torus.gradient i w.2‖ ^ hcong.α ≤ (hierarchyConstant hcong * (hierarchyConstant hcong + 1)) *
      (‖w.1‖ ^ hcong.β + ‖Torus.value w.2‖ +
        lpNorm V (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) + 1) := by
  let q := ENNReal.ofReal (betaBar' hcong.β)
  let c := hierarchyConstant hcong * (hierarchyConstant hcong + 1)
  let S : Field d := fun x => ‖densityRep hcong w x‖ ^ hcong.β +
    |valueRep hcong w x| + |V x| + 1
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr (SimplePower.betaBar'_gt_one hcong.hβ).le
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hc : 0 ≤ c :=
    mul_nonneg (hierarchyConstant_pos hcong).le (by linarith [hierarchyConstant_pos hcong])
  have hm := density_power_memLp hcong w
  have hu := SimplePower.memLp_valueRep_densityDual (spaceData hcong) w
  have hS : MemLp S q (cubeMeasure d) := ((hm.add hu.norm).add hV.norm).add (memLp_const 1)
  have hg := SimplePower.memLp_gradientRep (spaceData hcong) w i
  have hga : AEStronglyMeasurable
      (fun x => ‖gradientRep hcong w x i‖ ^ hcong.α) (cubeMeasure d) :=
    (hg.aestronglyMeasurable.norm.aemeasurable.pow_const hcong.α).aestronglyMeasurable
  have hpoint : ∀ᵐ x ∂cubeMeasure d, ‖‖gradientRep hcong w x i‖ ^ hcong.α‖ ≤ c * S x := by
    filter_upwards [gradient_pointwise_of_weak_vi hmon hcong hV hw hvi] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact (Real.rpow_le_rpow (norm_nonneg _) (norm_le_pi_norm _ i)
      (zero_lt_one.trans hcong.hα).le).trans hx
  have hmono : lpNorm (fun x => ‖gradientRep hcong w x i‖ ^ hcong.α) q (cubeMeasure d) ≤
      lpNorm (fun x => c * S x) q (cubeMeasure d) :=
    ENNReal.toReal_mono (hS.const_mul c).eLpNorm_ne_top
      (eLpNorm_mono_ae_real hga hpoint)
  have hleft : lpNorm (fun x => ‖gradientRep hcong w x i‖ ^ hcong.α) q (cubeMeasure d) =
      ‖Torus.gradient i w.2‖ ^ hcong.α := by
    rw [lpNorm_norm_rpow_cube hg.aestronglyMeasurable (zero_lt_one.trans hcong.hα),
      mul_comm, ← SimplePower.ofReal_gammaBar_eq hcong.hα]
    simp only [lpNorm, SimplePower.eLpNorm_gradientRep, ← Lp.norm_def]
  have hscalar : lpNorm (fun x => c * S x) q (cubeMeasure d) =
      c * lpNorm S q (cubeMeasure d) := by
    simpa only [Pi.smul_def, smul_eq_mul, coe_nnnorm, Real.norm_of_nonneg hc]
      using lpNorm_const_smul c S (cubeMeasure d) (p := q)
  have hsum₁ := lpNorm_add_le hm (g := fun x => |valueRep hcong w x|) hq
  have hsum₂ := lpNorm_add_le (hm.add hu.norm) (g := fun x => |V x|) hq
  have hsum₃ := lpNorm_add_le ((hm.add hu.norm).add hV.norm) (g := fun _ => 1) hq
  have hone : lpNorm (fun _ : Point d => (1 : ℝ)) q (cubeMeasure d) = 1 := by
    simp [lpNorm_const' hq0 ENNReal.ofReal_ne_top]
  have hsum : lpNorm S q (cubeMeasure d) ≤ ‖w.1‖ ^ hcong.β +
      lpNorm (valueRep hcong w) q (cubeMeasure d) + lpNorm V q (cubeMeasure d) + 1 := by
    dsimp only [q] at hone ⊢
    simp only [Pi.add_def, ← Real.norm_eq_abs, density_power_norm,
      lpNorm_norm hu.aestronglyMeasurable, lpNorm_norm hV.aestronglyMeasurable,
      hone] at hsum₁ hsum₂ hsum₃
    dsimp only [S]
    simp only [← Real.norm_eq_abs]
    linarith
  have huincl : lpNorm (valueRep hcong w) q (cubeMeasure d) ≤ ‖Torus.value w.2‖ := by
    have h := lpNorm_mono_exponent_cube (SimplePower.memLp_valueRep (spaceData hcong) w)
      (ENNReal.ofReal_le_ofReal (SimplePower.betaBar'_le_gammaBar (spaceData hcong)))
    simpa only [lpNorm, valueRep, SimplePower.eLpNorm_valueRep, ← Lp.norm_def] using h
  rw [hleft, hscalar] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left (by linarith) hc)

/-- Fixed congestion data give uniform energy and product-norm bounds for every
nonnegative regularization and every weak variational solution. -/
theorem exists_uniform_weak_vi_bound (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ w ∈ K hcong,
      (∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) →
      ‖w.1‖ ^ betaBar hcong.β + ‖w.2‖ ^ gammaBar hcong.α hcong.β ≤ C₀ ∧ ‖w‖ ≤ C₀ := by
  let C := hierarchyConstant hcong
  let α := hcong.α
  let β := hcong.β
  let R := lpNorm V (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d)
  have hC : 0 < C := hierarchyConstant_pos hcong
  have hα : 1 < α := hcong.hα
  have hβ : 0 < β := hcong.hβ
  have hR : 0 ≤ R := lpNorm_nonneg
  obtain ⟨D, hD, hden⟩ := SimplePower.exists_density_mean_bound hβ hC hR
  let k := C * (C + 1)
  let E := D ^ β + D + R + 1
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hc : 0 ≤ k * (E + (d : ℝ) ^ 2) := by positivity
  obtain ⟨M, hM, hgrad⟩ := SimplePower.exists_bound_of_rpow_le zero_lt_one hα hc
  let B := D + ((d : ℝ) ^ 2 + 1) * M
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B + (B ^ betaBar β + B ^ gammaBar α β), by positivity, ?_⟩
  intro ε hε w hw hvi
  have hlo := mean_lower_of_weak_vi hmon hcong hV hε hw hvi
  have hhi := mean_upper_of_weak_vi hmon hcong hV hw hvi
  have hCC : hcong.C ≤ C := le_hierarchyConstant hcong
  have hlow : ‖w.1‖ ^ (β + 1) / C - (C + R) * ‖w.1‖ ≤
      ∫ x, valueRep hcong w x ∂cubeMeasure d := by
    have hdiv := div_le_div_of_nonneg_left
      (Real.rpow_nonneg (norm_nonneg w.1) (β + 1)) hcong.hC hCC
    have hmul := mul_le_mul_of_nonneg_right
      (show hcong.C + R ≤ C + R from add_le_add hCC le_rfl) (norm_nonneg w.1)
    exact (sub_le_sub hdiv hmul).trans hlo
  obtain ⟨hmD, huD⟩ := hden ‖w.1‖ (∫ x, valueRep hcong w x ∂cubeMeasure d)
    (norm_nonneg _) hlow hhi
  let G := ‖fun i => Torus.gradient i w.2‖
  have hG : 0 ≤ G := norm_nonneg _
  have huG : ‖Torus.value w.2‖ ≤ (d : ℝ) ^ 2 * G + D :=
    (SimplePower.value_norm_le_gradient_mean (spaceData hcong) w).trans
      (add_le_add le_rfl huD)
  have hmβ : ‖w.1‖ ^ β ≤ D ^ β := Real.rpow_le_rpow (norm_nonneg _) hmD hβ.le
  have hcoord (i : Fin d) : ‖Torus.gradient i w.2‖ ^ α ≤
      (k * (E + (d : ℝ) ^ 2)) * (G ^ (1 : ℝ) + 1) := by
    have h := gradient_norm_rpow_le_of_weak_vi hmon hcong hV hw hvi i
    rw [Real.rpow_one]
    calc
      _ ≤ k * (‖w.1‖ ^ β + ‖Torus.value w.2‖ + R + 1) := h
      _ ≤ k * (E + (d : ℝ) ^ 2 * G) := by
        apply mul_le_mul_of_nonneg_left _ hk
        dsimp only [E]
        linarith
      _ ≤ k * ((E + (d : ℝ) ^ 2) * (G + 1)) := by
        apply mul_le_mul_of_nonneg_left _ hk
        nlinarith [mul_nonneg hE hG, sq_nonneg (d : ℝ)]
      _ = _ := by ring
  have hGM : G ≤ M := by
    rcases isEmpty_or_nonempty (Fin d) with h | h
    · have hz : (fun i : Fin d => Torus.gradient i w.2) = 0 := Subsingleton.elim _ _
      simpa only [G, hz, norm_zero] using hM.le
    · obtain ⟨i, hi⟩ := (IsGreatest.pi_norm (fun i : Fin d => Torus.gradient i w.2)).1
      apply hgrad G hG
      simpa only [hi] using hcoord i
  have huB : ‖w.2‖ ≤ B := by
    have h := SimplePower.sobolev_norm_le_gradient_mean (spaceData hcong) w
    have hgM := mul_le_mul_of_nonneg_left hGM (by positivity : 0 ≤ (d : ℝ) ^ 2 + 1)
    change ‖w.2‖ ≤ D + ((d : ℝ) ^ 2 + 1) * M
    linarith
  have hmB : ‖w.1‖ ≤ B := hmD.trans (le_add_of_nonneg_right (by positivity))
  have hwB : ‖w‖ ≤ B := max_le hmB huB
  have henergy : ‖w.1‖ ^ betaBar hcong.β + ‖w.2‖ ^ gammaBar hcong.α hcong.β ≤
      B ^ betaBar β + B ^ gammaBar α β := by
    exact add_le_add
      (Real.rpow_le_rpow (norm_nonneg _) hmB
        (zero_lt_one.trans (SimplePower.betaBar_gt_one hβ)).le)
      (Real.rpow_le_rpow (norm_nonneg _) huB
        (zero_lt_one.trans (SimplePower.gammaBar_gt_one hα hβ)).le)
  exact ⟨henergy.trans (le_add_of_nonneg_left hB.le),
    hwB.trans (le_add_of_nonneg_right (by positivity))⟩

/-- Every reciprocal-parameter sequence has one common energy and norm bound. -/
theorem uniform_regularized_weak_vi_sequence (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {w : ℕ → X hcong}
    (hw : ∀ n, w n ∈ K hcong ∧ ∀ v ∈ Kc hcong,
      0 ≤ regularizedOperator hmon hcong hV (1 / ((n : ℝ) + 1)) v (v - w n)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ n,
      ‖(w n).1‖ ^ betaBar hcong.β + ‖(w n).2‖ ^ gammaBar hcong.α hcong.β ≤ C₀ ∧
        ‖w n‖ ≤ C₀ := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_uniform_weak_vi_bound hmon hcong hV
  exact ⟨C₀, hC₀, fun n => hbound _ (by positivity) (w n) (hw n).1 (hw n).2⟩

/-- Every sequence of reciprocal-parameter weak variational solutions is bounded in X. -/
theorem isBounded_regularized_weak_vi_sequence (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {w : ℕ → X hcong}
    (hw : ∀ n, w n ∈ K hcong ∧ ∀ v ∈ Kc hcong,
      0 ≤ regularizedOperator hmon hcong hV (1 / ((n : ℝ) + 1)) v (v - w n)) :
    Bornology.IsBounded (Set.range w) := by
  obtain ⟨C₀, _, hbound⟩ := uniform_regularized_weak_vi_sequence hmon hcong hV hw
  refine isBounded_iff_forall_norm_le.mpr ⟨C₀, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (hbound n).2

/-- Reciprocal-parameter weak solutions can be chosen as a bounded sequence in X. -/
theorem exists_bounded_regularized_weak_vi_sequence (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) :
    ∃ w : ℕ → X hcong, Bornology.IsBounded (Set.range w) ∧
      ∀ n, w n ∈ K hcong ∧ ∀ v ∈ Kc hcong,
        0 ≤ regularizedOperator hmon hcong hV (1 / ((n : ℝ) + 1)) v (v - w n) := by
  obtain ⟨w, hw⟩ := exists_regularized_weak_vi_sequence hmon hcong hV
  exact ⟨w, isBounded_regularized_weak_vi_sequence hmon hcong hV hw, hw⟩

end Estimates

end

end Papers.FerreiraGomesUcer2025.Congestion
