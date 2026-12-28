/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Weak.PowerGrowthApriori
import MFG.Spec.Weak.PowerGrowthOperator

/-!
# Uniform a priori bound with a separate coercivity constant

The simple power-growth hypothesis (A2) has one constant `C` for its three bounds. The uniform
estimate `MFG.Weak.PowerGrowth.uniform_estimates` reads only two of them quantitatively: the lower
bound `H_lower` and the zero-momentum upper bound `H_zero_momentum_upper`. The bound on `DpH`
enters only through the existence, integrability and regularity facts of the variational
formulation. This file states the same estimate with a constant `c` for those two bounds and an
arbitrary `hpow.C`, as the weak power-growth theorem of Ferreira, Gomes and Ucer needs: there the
regularized Hamiltonians `H^ε` satisfy the two bounds with a constant independent of `ε`, while
their `DpH` constant blows up as `ε → 0` (paper, Theorem on uniform estimates for the weak power
growth, lines 1881–1899, following lines 1190–1275 line by line).

* `MFG.Weak.PowerGrowth.CoercivityBounds`: the two bounds with constant `c`, defined in
  `MFG.Spec.Weak.PowerGrowthOperator`.
* `MFG.Weak.PowerGrowth.uniform_estimates_split_of_regularizer`: the uniform bound for `A + ε J`
  with any regularizer `J` ignoring densities and nonnegative on the diagonal at the solution.
* `MFG.Weak.PowerGrowth.uniform_estimates_split`: the same for the value regularizer, the
  operator `regularizedOperator`.

In both, `C₀` depends only on `d`, `c`, `α`, `β` and a bound `R` for `‖V‖`, never on `hpow.C`.
-/

open MeasureTheory Filter Set
open MFG.Systems.PowerGrowth AnalysisBase.Domains
open AnalysisBase.Sobolev
open scoped ENNReal

namespace MFG.Weak.PowerGrowth

noncomputable section

private instance cubeMeasure_probability_split (d : ℕ) :
    IsProbabilityMeasure (cubeMeasure d) := ⟨cubeMeasure_univ d⟩

/-- The simple power-growth hypothesis gives the two bounds with its own constant. -/
theorem coercivityBounds_of_powerGrowth {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} (hpow : HypothesisPowerGrowth H DpH) :
    CoercivityBounds H hpow.C hpow.α hpow.β :=
  ⟨hpow.H_zero_momentum_upper, hpow.H_lower, hpow.hC, hpow.hα, hpow.hβ⟩

private lemma lpNorm_mono_exponent_cube' {d : ℕ} {f : Field d} {p q : ℝ≥0∞}
    (hf : MemLp f q (cubeMeasure d)) (hpq : p ≤ q) :
    lpNorm f p (cubeMeasure d) ≤ lpNorm f q (cubeMeasure d) :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hpq)

private lemma integral_abs_le_lpNorm' {d : ℕ} {f : Field d} {p : ℝ≥0∞}
    (hf : MemLp f p (cubeMeasure d)) (hp : 1 ≤ p) :
    (∫ x, |f x| ∂cubeMeasure d) ≤ lpNorm f p (cubeMeasure d) := by
  simpa only [lpNorm_one_eq_integral_norm hf.aestronglyMeasurable, Real.norm_eq_abs]
    using lpNorm_mono_exponent_cube' hf hp

private lemma integral_mul_bound' {d : ℕ} {f g : Field d} {p q : ℝ}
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

private lemma lpNorm_norm_rpow_cube' {d : ℕ} {f : Field d} {a : ℝ}
    (hf : AEStronglyMeasurable f (cubeMeasure d)) (ha : 0 < a) (p : ℝ≥0∞) :
    lpNorm (fun x => ‖f x‖ ^ a) p (cubeMeasure d) =
      lpNorm f (p * ENNReal.ofReal a) (cubeMeasure d) ^ a := by
  simp only [lpNorm, eLpNorm_norm_rpow _ hf ha, ENNReal.toReal_rpow]

section Estimates
variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
  {DpH : Point d → Point d → ℝ → Point d} {V : Field d}

private lemma density_power_norm' (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    lpNorm (fun x => ‖densityRep hpow w x‖ ^ hpow.β)
      (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) = ‖w.1‖ ^ hpow.β := by
  rw [lpNorm_norm_rpow_cube' (memLp_densityRep hpow w).aestronglyMeasurable hpow.hβ,
    mul_comm, ofReal_beta_mul_betaBar' hpow.hβ]
  simp only [lpNorm, eLpNorm_densityRep, ← Lp.norm_def]

private lemma density_power_memLp' (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    MemLp (fun x => ‖densityRep hpow w x‖ ^ hpow.β)
      (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) := by
  rw [memLp_iff, eLpNorm_norm_rpow _ (memLp_densityRep hpow w).aestronglyMeasurable hpow.hβ,
    mul_comm, ofReal_beta_mul_betaBar' hpow.hβ]
  exact ENNReal.rpow_lt_top_of_nonneg hpow.hβ.le (memLp_densityRep hpow w).eLpNorm_ne_top

/-- The coercive lower bound with constant `c` remains valid at zero density, for the finite
extension `Hfin`. -/
theorem hamiltonian_fin_lower_of_bounds (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH) {c : ℝ}
    (hb : CoercivityBounds H c hpow.α hpow.β) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 ≤ m →
      ‖p‖ ^ hpow.α / c - c * (m ^ hpow.β + 1) ≤ Hfin H x p m := by
  filter_upwards [tendsto_hamiltonian_zero hmon hpow, hb.H_lower] with x ht hl
  intro p m hm
  rcases hm.eq_or_lt with rfl | hm
  · have hlim := (Real.continuous_rpow_const hpow.hβ.le).tendsto (0 : ℝ)
    exact le_of_tendsto_of_tendsto
      (tendsto_const_nhds.sub ((hlim.mono_left nhdsWithin_le_nhds).add_const 1 |>.const_mul _))
      (ht p) (by filter_upwards [self_mem_nhdsWithin] with m hm using hl p m hm)
  · simpa [Hfin, hm] using hl p m hm

/-- The density-weighted Legendre expression controls the density power with constant `c`,
including at zero density. -/
theorem lagrangian_lower_of_bounds (hmon : HypothesisMonotone H DpH)
    {c α β : ℝ} (hβ : 0 < β) (hb : CoercivityBounds H c α β) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 ≤ m →
      m ^ (β + 1) / c - c * m ≤
        dotProduct (simpleFlux DpH x p m) p - m * Hfin H x p m := by
  filter_upwards [hamiltonian_supporting hmon, hb.H_zero_momentum_upper] with x hs hzero
  intro p m hm
  rcases hm.eq_or_lt with rfl | hm
  · simp [simpleFlux, Real.zero_rpow (show β + 1 ≠ 0 by linarith)]
  · have hz : m ^ (β + 1) / c - c * m ≤ -H x 0 m * m := by
      rw [Real.rpow_add_one hm.ne']
      have h := mul_le_mul_of_nonneg_right (hzero m hm) hm.le
      simp only [div_eq_mul_inv] at h ⊢
      nlinarith
    have hs' := hs p 0 m hm
    simp only [zero_sub, dotProduct_neg] at hs'
    have hs'' := mul_le_mul_of_nonneg_left hs' hm.le
    simp only [simpleFlux, hm, ite_true, smul_dotProduct, smul_eq_mul, Hfin_of_pos H x p hm]
    nlinarith

/-- The energy identity bounds the mean below with constant `c`, with only a linear density
error. -/
theorem mean_lower_of_vi_of_bounds (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) {c : ℝ} (hc : 0 < c)
    (hb : CoercivityBounds H c hpow.α hpow.β)
    {J : X hpow → StrongDual ℝ (X hpow)} {ε : ℝ} (hε : 0 ≤ ε) {w : X hpow}
    (hw : w ∈ K hpow) (hJw : 0 ≤ J w w)
    (hvi : ∀ v ∈ K hpow, 0 ≤ (A hmon hpow hV + ε • J) w (v - w)) :
    ‖w.1‖ ^ betaBar hpow.β / c -
      (c + lpNorm V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d)) * ‖w.1‖ ≤
        ∫ x, valueRep hpow w x ∂cubeMeasure d := by
  obtain ⟨hu, hH, hJ, hVm⟩ := integrable_energy_terms hmon hpow hV hw
  have hm := (memLp_densityRep hpow w).integrable (densityExponentFact hpow).out
  have hlag := integral_mono_ae
    (((integrable_densityRep_rpow hpow hw).div_const c).sub (hm.const_mul c))
    (hJ.sub hH) (by
      filter_upwards [lagrangian_lower_of_bounds hmon hpow.hβ hb, densityRep_nonneg hpow hw]
        with x hx hmx
      exact hx (gradientRep hpow w x) (densityRep hpow w x) hmx)
  simp only [Pi.sub_apply] at hlag
  rw [integral_sub ((integrable_densityRep_rpow hpow hw).div_const c)
      (hm.const_mul c), integral_div, integral_densityRep_rpow hpow hw,
    integral_const_mul, integral_sub hJ hH] at hlag
  have henergy := (energy_identity_of_vi_of_regularizer hmon hpow hV hw hvi).2
  dsimp only at henergy
  have he₁ := integral_add ((hu.neg.sub hH).add hJ) hVm
  have he₂ := integral_add (hu.neg.sub hH) hJ
  have he₃ := integral_sub hu.neg hH
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at he₁ he₂ he₃
  rw [he₁, he₂, he₃, integral_neg] at henergy
  have hreg : 0 ≤ ε * J w w := mul_nonneg hε hJw
  have hmnorm : (∫ x, densityRep hpow w x ∂cubeMeasure d) ≤ ‖w.1‖ := by
    have hb := integral_abs_le_lpNorm' (memLp_densityRep hpow w)
      (densityExponentFact hpow).out
    have he : (∫ x, |densityRep hpow w x| ∂cubeMeasure d) =
        ∫ x, densityRep hpow w x ∂cubeMeasure d :=
      integral_congr_ae ((densityRep_nonneg hpow hw).mono fun _ hx => abs_of_nonneg hx)
    simpa only [he, lpNorm, eLpNorm_densityRep, ← Lp.norm_def] using hb
  have hVmnorm := integral_mul_bound' (betaBar_holderConjugate hpow.hβ).symm hV
    (memLp_densityRep hpow w)
  simp only [lpNorm, eLpNorm_densityRep, ← Lp.norm_def] at hVmnorm
  have hlowVm := (abs_le.mp hVmnorm).1
  have hCm := mul_le_mul_of_nonneg_left hmnorm hc.le
  change _ - (c + (eLpNorm V _ _).toReal) * _ ≤ _
  linarith

/-- The Hamilton–Jacobi inequality bounds the mean by a lower density power, with
constant `c`. -/
theorem mean_upper_of_vi_of_bounds (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) {c : ℝ} (hc : 0 < c)
    (hb : CoercivityBounds H c hpow.α hpow.β)
    {J : X hpow → StrongDual ℝ (X hpow)} {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hJ0 : ∀ η : Lp ℝ (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d), J w (η, 0) = 0)
    (hvi : ∀ v ∈ K hpow, 0 ≤ (A hmon hpow hV + ε • J) w (v - w)) :
    (∫ x, valueRep hpow w x ∂cubeMeasure d) ≤
      lpNorm V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) +
        c * (‖w.1‖ ^ hpow.β + 1) := by
  have hq : 1 ≤ ENNReal.ofReal (betaBar' hpow.β) :=
    ENNReal.one_le_ofReal.mpr (betaBar'_gt_one hpow.hβ).le
  have hm := (density_power_memLp' hpow w).integrable hq
  have hVint := hV.integrable hq
  have hpoint : ∀ᵐ x ∂cubeMeasure d, valueRep hpow w x ≤
      |V x| + c * (‖densityRep hpow w x‖ ^ hpow.β + 1) := by
    filter_upwards [hjb_inequality_of_vi_of_regularizer hmon hpow hV hw hJ0 hvi,
      hamiltonian_fin_lower_of_bounds hmon hpow hb, densityRep_nonneg hpow hw] with x hj hH hm
    have hlow := hH (gradientRep hpow w x) (densityRep hpow w x) hm
    rw [Real.norm_eq_abs, abs_of_nonneg hm]
    have hn : 0 ≤ ‖gradientRep hpow w x‖ ^ hpow.α / c :=
      div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hc.le
    linarith [le_abs_self (V x)]
  have hi := integral_mono_ae
    ((memLp_valueRep hpow w).integrable (gradientExponentFact hpow).out)
    (hVint.norm.add ((hm.add (integrable_const 1)).const_mul c)) hpoint
  simp only [Pi.add_apply] at hi
  have he := integral_add hVint.norm ((hm.add (integrable_const 1)).const_mul c)
  simp only [Pi.add_apply] at he
  rw [he, integral_const_mul, integral_add hm (integrable_const 1)] at hi
  simp only [integral_const, Measure.real, cubeMeasure_univ, ENNReal.toReal_one,
    one_smul, Real.norm_eq_abs] at hi
  have hmnorm := integral_abs_le_lpNorm' (density_power_memLp' hpow w) hq
  simp only [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), density_power_norm']
    at hmnorm
  simp only [Real.norm_eq_abs] at hmnorm
  have hVnorm := integral_abs_le_lpNorm' hV hq
  nlinarith [mul_le_mul_of_nonneg_left hmnorm hc.le]

/-- The coercive lower bound with constant `c` controls the pointwise sup norm of the
gradient. -/
theorem gradient_pointwise_of_vi_of_bounds (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) {c : ℝ} (hc : 0 < c)
    (hb : CoercivityBounds H c hpow.α hpow.β)
    {J : X hpow → StrongDual ℝ (X hpow)} {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hJ0 : ∀ η : Lp ℝ (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d), J w (η, 0) = 0)
    (hvi : ∀ v ∈ K hpow, 0 ≤ (A hmon hpow hV + ε • J) w (v - w)) :
    ∀ᵐ x ∂cubeMeasure d, ‖gradientRep hpow w x‖ ^ hpow.α ≤
      (c * (c + 1)) *
        (‖densityRep hpow w x‖ ^ hpow.β + |valueRep hpow w x| + |V x| + 1) := by
  filter_upwards [hjb_inequality_of_vi_of_regularizer hmon hpow hV hw hJ0 hvi,
    hamiltonian_fin_lower_of_bounds hmon hpow hb, densityRep_nonneg hpow hw] with x hj hH hm
  have hlow := hH (gradientRep hpow w x) (densityRep hpow w x) hm
  have hb : ‖gradientRep hpow w x‖ ^ hpow.α ≤
      (|valueRep hpow w x| + |V x| + c * (densityRep hpow w x ^ hpow.β + 1)) *
        c := (div_le_iff₀ hc).1 (by
      linarith [neg_le_abs (valueRep hpow w x), le_abs_self (V x)])
  rw [Real.norm_eq_abs, abs_of_nonneg hm]
  have hp := Real.rpow_nonneg hm hpow.β
  have hC := hc.le
  nlinarith [mul_nonneg hC hp, mul_nonneg (mul_nonneg hC hC)
    (add_nonneg (abs_nonneg (valueRep hpow w x)) (abs_nonneg (V x)))]

/-- The dual density norm of the HJB estimate controls each gradient coordinate, with
constant `c`. -/
theorem gradient_norm_rpow_le_of_vi_of_bounds (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) {c : ℝ} (hc : 0 < c)
    (hb : CoercivityBounds H c hpow.α hpow.β)
    {J : X hpow → StrongDual ℝ (X hpow)} {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hJ0 : ∀ η : Lp ℝ (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d), J w (η, 0) = 0)
    (hvi : ∀ v ∈ K hpow, 0 ≤ (A hmon hpow hV + ε • J) w (v - w))
    (i : Fin d) :
    ‖Torus.gradient i w.2‖ ^ hpow.α ≤ (c * (c + 1)) *
      (‖w.1‖ ^ hpow.β + ‖Torus.value w.2‖ +
        lpNorm V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) + 1) := by
  let q := ENNReal.ofReal (betaBar' hpow.β)
  let k := c * (c + 1)
  let S : Field d := fun x => ‖densityRep hpow w x‖ ^ hpow.β +
    |valueRep hpow w x| + |V x| + 1
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr (betaBar'_gt_one hpow.hβ).le
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hk : 0 ≤ k := mul_nonneg hc.le (by linarith)
  have hm := density_power_memLp' hpow w
  have hu := memLp_valueRep_densityDual hpow w
  have hS : MemLp S q (cubeMeasure d) := ((hm.add hu.norm).add hV.norm).add (memLp_const 1)
  have hg := memLp_gradientRep hpow w i
  have hga : AEStronglyMeasurable
      (fun x => ‖gradientRep hpow w x i‖ ^ hpow.α) (cubeMeasure d) :=
    (hg.aestronglyMeasurable.norm.aemeasurable.pow_const hpow.α).aestronglyMeasurable
  have hpoint : ∀ᵐ x ∂cubeMeasure d, ‖‖gradientRep hpow w x i‖ ^ hpow.α‖ ≤ k * S x := by
    filter_upwards [gradient_pointwise_of_vi_of_bounds hmon hpow hV hc hb hw hJ0 hvi] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact (Real.rpow_le_rpow (norm_nonneg _) (norm_le_pi_norm _ i)
      (zero_lt_one.trans hpow.hα).le).trans hx
  have hmono : lpNorm (fun x => ‖gradientRep hpow w x i‖ ^ hpow.α) q (cubeMeasure d) ≤
      lpNorm (fun x => k * S x) q (cubeMeasure d) :=
    ENNReal.toReal_mono (hS.const_mul k).eLpNorm_ne_top
      (eLpNorm_mono_ae_real hga hpoint)
  have hleft : lpNorm (fun x => ‖gradientRep hpow w x i‖ ^ hpow.α) q (cubeMeasure d) =
      ‖Torus.gradient i w.2‖ ^ hpow.α := by
    rw [lpNorm_norm_rpow_cube' hg.aestronglyMeasurable (zero_lt_one.trans hpow.hα),
      mul_comm, ← ofReal_gammaBar_eq hpow.hα]
    simp only [lpNorm, eLpNorm_gradientRep, ← Lp.norm_def]
  have hscalar : lpNorm (fun x => k * S x) q (cubeMeasure d) =
      k * lpNorm S q (cubeMeasure d) := by
    simpa only [Pi.smul_def, smul_eq_mul, coe_nnnorm, Real.norm_of_nonneg hk]
      using lpNorm_const_smul k S (cubeMeasure d) (p := q)
  have hsum₁ := lpNorm_add_le hm (g := fun x => |valueRep hpow w x|) hq
  have hsum₂ := lpNorm_add_le (hm.add hu.norm) (g := fun x => |V x|) hq
  have hsum₃ := lpNorm_add_le ((hm.add hu.norm).add hV.norm) (g := fun _ => 1) hq
  have hone : lpNorm (fun _ : Point d => (1 : ℝ)) q (cubeMeasure d) = 1 := by
    simp [lpNorm_const' hq0 ENNReal.ofReal_ne_top]
  have hsum : lpNorm S q (cubeMeasure d) ≤ ‖w.1‖ ^ hpow.β +
      lpNorm (valueRep hpow w) q (cubeMeasure d) + lpNorm V q (cubeMeasure d) + 1 := by
    dsimp only [q] at hone ⊢
    simp only [Pi.add_def, ← Real.norm_eq_abs, density_power_norm',
      lpNorm_norm hu.aestronglyMeasurable, lpNorm_norm hV.aestronglyMeasurable,
      hone] at hsum₁ hsum₂ hsum₃
    dsimp only [S]
    simp only [← Real.norm_eq_abs]
    linarith
  have huincl : lpNorm (valueRep hpow w) q (cubeMeasure d) ≤ ‖Torus.value w.2‖ := by
    have h := lpNorm_mono_exponent_cube' (memLp_valueRep hpow w)
      (ENNReal.ofReal_le_ofReal (betaBar'_le_gammaBar hpow))
    simpa only [lpNorm, eLpNorm_valueRep, ← Lp.norm_def] using h
  rw [hleft, hscalar] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left (by linarith) hk)

end Estimates

/-- Uniform energy and product-norm bounds whose constant depends on `d`, on the constant `c`
of the lower and zero-momentum bounds, on `α`, `β`, and on a bound `R` for `‖V‖`, for any
regularizer that ignores densities and is nonnegative on the diagonal at the solution. The
constant `hpow.C`, which also governs the bound on `DpH`, is arbitrary. -/
theorem uniform_estimates_split_of_regularizer (d : ℕ) {c α β R : ℝ}
    (hc : 0 < c) (hα : 1 < α) (hβ : 0 < β) (hR : 0 ≤ R) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (H : Point d → Point d → ℝ → ℝ) (DpH : Point d → Point d → ℝ → Point d)
        (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH),
        hpow.α = α → hpow.β = β → CoercivityBounds H c α β →
        ∀ (V : Field d) (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V),
          lpNorm V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) ≤ R →
          ∀ (J : X hpow → StrongDual ℝ (X hpow)) (ε : ℝ), 0 ≤ ε → ∀ w ∈ K hpow,
            (∀ η : Lp ℝ (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d),
              J w (η, 0) = 0) →
            0 ≤ J w w →
            (∀ v ∈ K hpow, 0 ≤ (A hmon hpow hV + ε • J) w (v - w)) →
            ‖w.1‖ ^ betaBar hpow.β + ‖w.2‖ ^ gammaBar hpow.α hpow.β ≤ C₀ ∧
              ‖w‖ ≤ C₀ := by
  obtain ⟨D, hD, hden⟩ := exists_density_mean_bound hβ hc hR
  let k := c * (c + 1)
  let E := D ^ β + D + R + 1
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hkE : 0 ≤ k * (E + (d : ℝ) ^ 2) := by positivity
  obtain ⟨M, hM, hgrad⟩ := exists_bound_of_rpow_le zero_lt_one hα hkE
  let B := D + ((d : ℝ) ^ 2 + 1) * M
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B + (B ^ betaBar β + B ^ gammaBar α β), by positivity, ?_⟩
  intro H DpH hmon hpow hαeq hβeq hb₀ V hV hVR J ε hε w hw hJ0 hJw hvi
  have hb : CoercivityBounds H c hpow.α hpow.β := by rw [hαeq, hβeq]; exact hb₀
  have hlo := mean_lower_of_vi_of_bounds hmon hpow hV hc hb hε hw hJw hvi
  have hhi := mean_upper_of_vi_of_bounds hmon hpow hV hc hb hw hJ0 hvi
  simp only [hβeq, betaBar] at hlo
  simp only [hβeq] at hhi
  have hVR' : lpNorm V (ENNReal.ofReal (betaBar' β)) (cubeMeasure d) ≤ R := by
    simpa only [hβeq] using hVR
  obtain ⟨hmD, huD⟩ := hden ‖w.1‖ (∫ x, valueRep hpow w x ∂cubeMeasure d)
    (norm_nonneg _) ((sub_le_sub le_rfl
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hVR') (norm_nonneg w.1))).trans hlo)
    (by linarith)
  let G := ‖fun i => Torus.gradient i w.2‖
  have hG : 0 ≤ G := norm_nonneg _
  have huG : ‖Torus.value w.2‖ ≤ (d : ℝ) ^ 2 * G + D :=
    (value_norm_le_gradient_mean hpow w).trans (add_le_add le_rfl huD)
  have hmβ : ‖w.1‖ ^ β ≤ D ^ β := Real.rpow_le_rpow (norm_nonneg _) hmD hβ.le
  have hcoord (i : Fin d) : ‖Torus.gradient i w.2‖ ^ α ≤
      (k * (E + (d : ℝ) ^ 2)) * (G ^ (1 : ℝ) + 1) := by
    have h := gradient_norm_rpow_le_of_vi_of_bounds hmon hpow hV hc hb hw hJ0 hvi i
    simp only [hαeq, hβeq] at h
    rw [Real.rpow_one]
    calc
      _ ≤ k * (‖w.1‖ ^ β + ‖Torus.value w.2‖ +
          lpNorm V (ENNReal.ofReal (betaBar' β)) (cubeMeasure d) + 1) := h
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
    have h := sobolev_norm_le_gradient_mean hpow w
    have hgM := mul_le_mul_of_nonneg_left hGM (by positivity : 0 ≤ (d : ℝ) ^ 2 + 1)
    change ‖w.2‖ ≤ D + ((d : ℝ) ^ 2 + 1) * M
    linarith
  have hmB : ‖w.1‖ ≤ B := hmD.trans (le_add_of_nonneg_right (by positivity))
  have hwB : ‖w‖ ≤ B := max_le hmB huB
  have henergy : ‖w.1‖ ^ betaBar hpow.β + ‖w.2‖ ^ gammaBar hpow.α hpow.β ≤
      B ^ betaBar β + B ^ gammaBar α β := by
    simp only [hαeq, hβeq]
    exact add_le_add
      (Real.rpow_le_rpow (norm_nonneg _) hmB (zero_lt_one.trans (betaBar_gt_one hβ)).le)
      (Real.rpow_le_rpow (norm_nonneg _) huB
        (zero_lt_one.trans (gammaBar_gt_one hα hβ)).le)
  exact ⟨henergy.trans (le_add_of_nonneg_left hB.le),
    hwB.trans (le_add_of_nonneg_right (by positivity))⟩

/-- Uniform energy and product-norm bounds for the value-regularized operator, whose constant
depends only on `d`, on the constant `c` of the lower and zero-momentum bounds, on `α`, `β`, and
on a bound `R` for `‖V‖`. The constant `hpow.C`, which also governs the bound on `DpH`, is
arbitrary. -/
theorem uniform_estimates_split (d : ℕ) {c α β R : ℝ}
    (hc : 0 < c) (hα : 1 < α) (hβ : 0 < β) (hR : 0 ≤ R) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (H : Point d → Point d → ℝ → ℝ) (DpH : Point d → Point d → ℝ → Point d)
        (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH),
        hpow.α = α → hpow.β = β → CoercivityBounds H c α β →
        ∀ (V : Field d) (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V),
          lpNorm V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) ≤ R →
          ∀ ε : ℝ, 0 ≤ ε → ∀ w ∈ K hpow,
            (∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) →
            ‖w.1‖ ^ betaBar hpow.β + ‖w.2‖ ^ gammaBar hpow.α hpow.β ≤ C₀ ∧
              ‖w‖ ≤ C₀ := by
  obtain ⟨C₀, hC₀, hbound⟩ := uniform_estimates_split_of_regularizer d hc hα hβ hR
  refine ⟨C₀, hC₀, ?_⟩
  intro H DpH hmon hpow hαeq hβeq hb V hV hVR ε hε w hw hvi
  exact hbound H DpH hmon hpow hαeq hβeq hb V hV hVR (valueRegularizer hpow) ε hε w hw
    (valueRegularizer_apply_density hpow w) (valueRegularizer_self_nonneg hpow w) hvi

end

end MFG.Weak.PowerGrowth
