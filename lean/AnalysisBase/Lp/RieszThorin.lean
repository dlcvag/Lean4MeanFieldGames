/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.PlanarNormComplexification
import AnalysisBase.Lp.SimpleFuncLpEmbedding
import AnalysisBase.Lp.DualitySaturation

/-!
# The Riesz–Thorin interpolation theorem

This module proves the Riesz–Thorin interpolation theorem on a finite measure space in the form of
Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Theorem 4.32:
a real linear operator bounded on `L¹(μ)` with norm `M₁` and bounded on `L∞(μ)` with norm `M∞`
defines a bounded linear operator on `Lᵖ(μ)` for every `1 < p < ∞`, with operator norm at most
`M₁ ^ (1 / p) * M∞ ^ (1 / q)` where `q` is the Hölder conjugate exponent of `p`.

## Proof strategy

1. Show that two-component complexification preserves the operator norm of a real bounded linear
   operator on `L¹(μ)` (by averaging `|a cos θ + b sin θ|` over `θ ∈ [0, 2π]` via Tonelli's
   theorem) and on `L∞(μ)` (by testing rational angles `θ ∈ ℚ`).
2. For two real simple functions `s, t` in the unit balls of `Lᵖ(μ)` and `L^q(μ)`, express each as
   a disjoint sum over its nonzero range and apply Hadamard's three-lines theorem
   (`Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'`) to the holomorphic
   strip pairing `Φ(z)`.
3. Deduce the `Lᵖ(μ)` norm bound on simple functions via `representer_memLp_and_norm_le` on the
   conjugate space `L^q(μ)`, and extend continuously from simple functions to `Lᵖ(μ)` using
   `LinearMap.extendOfNorm`.

## Main results

* `AnalysisBase.Lp.riesz_thorin_interpolation`: Brezis's `L¹`–`L∞` Riesz–Thorin interpolation
  theorem on a finite measure space for `1 < p < ∞`.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Lp

open RieszThorin

/-- Complex power with sign used in the holomorphic interpolation family on simple functions. -/
private def signedCPow (u : ℝ) (w : ℂ) : ℂ :=
  (if 0 < u then (1 : ℂ) else -1) * ((|u| : ℝ) : ℂ) ^ w

private lemma differentiable_signedCPow {u : ℝ} (hu : u ≠ 0) {a b : ℂ} :
    Differentiable ℂ fun z : ℂ => signedCPow u (a * z + b) := by
  unfold signedCPow
  apply Differentiable.const_mul
  apply Differentiable.const_cpow ((differentiable_id.const_mul a).add_const b)
  left
  exact Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hu)

private lemma norm_signedCPow {u : ℝ} (hu : u ≠ 0) (w : ℂ) :
    ‖signedCPow u w‖ = |u| ^ w.re := by
  have hsign : ‖(if 0 < u then (1 : ℂ) else -1)‖ = 1 := by
    split_ifs <;> simp
  rw [signedCPow, norm_mul, hsign, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hu)]

private lemma signedCPow_one {u : ℝ} (hu : u ≠ 0) :
    signedCPow u 1 = (u : ℂ) := by
  unfold signedCPow
  rw [Complex.cpow_one]
  rcases lt_trichotomy 0 u with hpos | rfl | hneg
  · rw [abs_of_pos hpos]
    simp [hpos]
  · exact False.elim (hu rfl)
  · have hnot : ¬ (0 < u) := not_lt.mpr hneg.le
    rw [abs_of_neg hneg]
    simp [hnot]

/-- Bilinear Riesz–Thorin estimate for real simple functions in the unit balls of `Lᵖ(μ)` and
`L^q(μ)`, proved via Hadamard's three-lines theorem. -/
private lemma abs_integral_T1_simpleFunc_le_unit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate p q] (hp : 1 < p) (hp_top : p ≠ ∞)
    (T₁ : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (T_top : Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ)
    (hT : ∀ (f : α → ℝ) (hf₁ : MemLp f 1 μ) (hf_top : MemLp f ∞ μ),
      (T₁ (hf₁.toLp f) : α → ℝ) =ᵐ[μ] (T_top (hf_top.toLp f) : α → ℝ))
    (s t : SimpleFunc α ℝ)
    (hs : ‖sfToLpLinear μ p s‖ ≤ 1) (ht : ‖sfToLpLinear μ q t‖ ≤ 1) :
    |∫ x, T₁ (sfToLpLinear μ 1 s) x * t x ∂μ| ≤
      ‖T₁‖ ^ (1 / p.toReal) * ‖T_top‖ ^ (1 / q.toReal) := by
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp).ne
  have hpq_real : p.toReal.HolderConjugate q.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
  let pr : ℝ := p.toReal
  let qr : ℝ := q.toReal
  have hpr_pos : 0 < pr := hpq_real.pos
  have hqr_pos : 0 < qr := hpq_real.symm.pos
  have hpr_gt_one : 1 < pr := hpq_real.lt
  have hqr_gt_one : 1 < qr := hpq_real.symm.lt
  have hinv_sum : 1 / pr + 1 / qr = 1 := by
    simpa only [one_div] using hpq_real.inv_add_inv_eq_one
  let S : Finset ℝ := s.range.erase 0
  let Tset : Finset ℝ := t.range.erase 0
  let B : SimpleFunc α ℝ → SimpleFunc α ℝ → ℝ := fun f g =>
    ∫ x, T₁ (sfToLpLinear μ 1 f) x * g x ∂μ
  have hB_int (f g : SimpleFunc α ℝ) : Integrable (fun x => T₁ (sfToLpLinear μ 1 f) x * g x) μ := by
    obtain ⟨Cg, hCg⟩ := g.exists_forall_norm_le
    have hmul : (fun x => T₁ (sfToLpLinear μ 1 f) x * g x) =
        fun x => g x * T₁ (sfToLpLinear μ 1 f) x := by funext x; ring
    rw [hmul]
    exact (L1.integrable_coeFn (T₁ (sfToLpLinear μ 1 f))).bdd_mul g.aestronglyMeasurable
      (Eventually.of_forall hCg)
  have hB_add_left (f₁ f₂ g : SimpleFunc α ℝ) : B (f₁ + f₂) g = B f₁ g + B f₂ g := by
    simp only [B]
    rw [map_add, map_add, ← integral_add (hB_int f₁ g) (hB_int f₂ g)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (T₁ (sfToLpLinear μ 1 f₁)) (T₁ (sfToLpLinear μ 1 f₂))] with x hx
    rw [hx, Pi.add_apply, add_mul]
  have hB_smul_left (c : ℝ) (f g : SimpleFunc α ℝ) : B (c • f) g = c * B f g := by
    simp only [B]
    rw [map_smul, map_smul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (T₁ (sfToLpLinear μ 1 f))] with x hx
    simp [hx, smul_eq_mul, mul_assoc]
  have hB_add_right (f g₁ g₂ : SimpleFunc α ℝ) : B f (g₁ + g₂) = B f g₁ + B f g₂ := by
    simp only [B]
    rw [← integral_add (hB_int f g₁) (hB_int f g₂)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [mul_add]
  have hB_smul_right (c : ℝ) (f g : SimpleFunc α ℝ) : B f (c • g) = c * B f g := by
    simp only [B]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [smul_eq_mul]
    ring
  have hB_sum_left (I : Finset ℝ) (c : ℝ → ℝ) (f : ℝ → SimpleFunc α ℝ)
      (g : SimpleFunc α ℝ) :
      B (∑ i ∈ I, c i • f i) g = ∑ i ∈ I, c i * B (f i) g := by
    classical
    induction I using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, B, map_zero]
      have h0 : ∫ x, (0 : Lp ℝ 1 μ) x * g x ∂μ = 0 := by
        refine (integral_congr_ae ?_).trans (integral_zero α ℝ)
        filter_upwards [Lp.coeFn_zero ℝ 1 μ] with x hx
        rw [hx, Pi.zero_apply, zero_mul]
      exact h0
    | @insert a I ha ih =>
      rw [Finset.sum_insert ha, hB_add_left, hB_smul_left, ih, Finset.sum_insert ha]
  have hB_sum_right (f : SimpleFunc α ℝ) (J : Finset ℝ) (d : ℝ → ℝ)
      (g : ℝ → SimpleFunc α ℝ) :
      B f (∑ j ∈ J, d j • g j) = ∑ j ∈ J, d j * B f (g j) := by
    classical
    induction J using Finset.induction_on with
    | empty => simp [B]
    | @insert b J hb ih =>
      rw [Finset.sum_insert hb, hB_add_right, hB_smul_right, ih, Finset.sum_insert hb]
  let indS (u : ℝ) : SimpleFunc α ℝ := sfInd (s ⁻¹' {u}) (s.measurableSet_preimage {u})
  let indT (v : ℝ) : SimpleFunc α ℝ := sfInd (t ⁻¹' {v}) (t.measurableSet_preimage {v})
  let αc (u : ℝ) (z : ℂ) : ℂ := signedCPow u (-(pr : ℂ) * z + (pr : ℂ))
  let βc (v : ℝ) (z : ℂ) : ℂ := signedCPow v ((qr : ℂ) * z)
  let Φ : ℂ → ℂ := fun z =>
    ∑ u ∈ S, ∑ v ∈ Tset, αc u z * βc v z * (B (indS u) (indT v) : ℂ)
  -- Express `Φ z` in terms of real and imaginary simple-function components.
  let sRe (z : ℂ) : SimpleFunc α ℝ := ∑ u ∈ S, (αc u z).re • indS u
  let sIm (z : ℂ) : SimpleFunc α ℝ := ∑ u ∈ S, (αc u z).im • indS u
  let tRe (z : ℂ) : SimpleFunc α ℝ := ∑ v ∈ Tset, (βc v z).re • indT v
  let tIm (z : ℂ) : SimpleFunc α ℝ := ∑ v ∈ Tset, (βc v z).im • indT v
  have hΦ_eq (z : ℂ) :
      Φ z = ((B (sRe z) (tRe z) - B (sIm z) (tIm z) : ℝ) : ℂ) +
        Complex.I * ((B (sRe z) (tIm z) + B (sIm z) (tRe z) : ℝ) : ℂ) := by
    dsimp only [Φ, sRe, sIm, tRe, tIm]
    rw [hB_sum_left S (fun u => (αc u z).re) indS,
      hB_sum_left S (fun u => (αc u z).im) indS,
      hB_sum_left S (fun u => (αc u z).re) indS,
      hB_sum_left S (fun u => (αc u z).im) indS]
    simp only [hB_sum_right, Finset.mul_sum]
    push_cast
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  -- Holomorphicity of `Φ` on the whole plane, hence `DiffContOnCl` on the strip.
  have hΦ_diff : Differentiable ℂ Φ := by
    dsimp only [Φ]
    refine Differentiable.fun_sum fun u hu => Differentiable.fun_sum fun v hv => ?_
    have hu0 : u ≠ 0 := Finset.ne_of_mem_erase hu
    have hv0 : v ≠ 0 := Finset.ne_of_mem_erase hv
    have hβ : Differentiable ℂ fun z => βc v z := by
      have h0 : (fun z : ℂ => βc v z) = fun z : ℂ => signedCPow v ((qr : ℂ) * z + 0) := by
        funext z
        simp [βc]
      rw [h0]
      exact differentiable_signedCPow hv0
    exact ((differentiable_signedCPow hu0).mul hβ).mul_const _
  -- Uniform boundedness of `Φ` on the closed vertical strip `0 ≤ z.re ≤ 1`.
  have hΦ_bdd : BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨∑ u ∈ S, ∑ v ∈ Tset,
        max 1 (|u| ^ pr) * max 1 (|v| ^ qr) * |B (indS u) (indT v)|, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [Complex.HadamardThreeLines.verticalClosedStrip, mem_preimage, mem_Icc] at hz
    simp only [Function.comp_apply, Φ]
    refine (norm_sum_le S _).trans (Finset.sum_le_sum fun u hu => ?_)
    refine (norm_sum_le Tset _).trans (Finset.sum_le_sum fun v hv => ?_)
    have hu0 : u ≠ 0 := Finset.ne_of_mem_erase hu
    have hv0 : v ≠ 0 := Finset.ne_of_mem_erase hv
    rw [norm_mul, norm_mul, norm_signedCPow hu0, norm_signedCPow hv0, Complex.norm_real,
      Real.norm_eq_abs]
    have hre_u : (-(pr : ℂ) * z + (pr : ℂ)).re = pr * (1 - z.re) := by
      simp [Complex.mul_re]; ring
    have hre_v : ((qr : ℂ) * z).re = qr * z.re := by simp [Complex.mul_re]
    rw [hre_u, hre_v]
    have h1 : |u| ^ (pr * (1 - z.re)) ≤ max 1 (|u| ^ pr) := by
      have hexp0 : 0 ≤ pr * (1 - z.re) := mul_nonneg hpr_pos.le (sub_nonneg.mpr hz.2)
      have hexp1 : pr * (1 - z.re) ≤ pr := by nlinarith [hz.1]
      by_cases hu1 : 1 ≤ |u|
      · exact (Real.rpow_le_rpow_of_exponent_le hu1 hexp1).trans (le_max_right _ _)
      · push Not at hu1
        exact (Real.rpow_le_one (abs_nonneg u) hu1.le hexp0).trans (le_max_left _ _)
    have h2 : |v| ^ (qr * z.re) ≤ max 1 (|v| ^ qr) := by
      have hexp0 : 0 ≤ qr * z.re := mul_nonneg hqr_pos.le hz.1
      have hexp1 : qr * z.re ≤ qr := by nlinarith [hz.2]
      by_cases hv1 : 1 ≤ |v|
      · exact (Real.rpow_le_rpow_of_exponent_le hv1 hexp1).trans (le_max_right _ _)
      · push Not at hv1
        exact (Real.rpow_le_one (abs_nonneg v) hv1.le hexp0).trans (le_max_left _ _)
    gcongr
  -- Pointwise norm formulas for `(sRe z, sIm z)` and `(tRe z, tIm z)`.
  have hs_cNorm (z : ℂ) (x : α) :
      cNorm (sRe z x) (sIm z x) =
        if s x = 0 then 0 else |s x| ^ (pr * (1 - z.re)) := by
    have hre : sRe z x = if s x = 0 then 0 else (αc (s x) z).re :=
      sum_nonzero_range_apply s (fun u => (αc u z).re) x
    have him : sIm z x = if s x = 0 then 0 else (αc (s x) z).im :=
      sum_nonzero_range_apply s (fun u => (αc u z).im) x
    rw [hre, him]
    split_ifs with hsx
    · simp
    · have hre_u : (-(pr : ℂ) * z + (pr : ℂ)).re = pr * (1 - z.re) := by
        simp [Complex.mul_re]; ring
      change ‖(⟨(αc (s x) z).re, (αc (s x) z).im⟩ : ℂ)‖ = _
      have hmk : (⟨(αc (s x) z).re, (αc (s x) z).im⟩ : ℂ) = αc (s x) z := Complex.eta _
      rw [hmk, norm_signedCPow hsx, hre_u]
  have ht_cNorm (z : ℂ) (x : α) :
      cNorm (tRe z x) (tIm z x) =
        if t x = 0 then 0 else |t x| ^ (qr * z.re) := by
    have hre : tRe z x = if t x = 0 then 0 else (βc (t x) z).re :=
      sum_nonzero_range_apply t (fun v => (βc v z).re) x
    have him : tIm z x = if t x = 0 then 0 else (βc (t x) z).im :=
      sum_nonzero_range_apply t (fun v => (βc v z).im) x
    rw [hre, him]
    split_ifs with htx
    · simp
    · have hre_v : ((qr : ℂ) * z).re = qr * z.re := by simp [Complex.mul_re]
      change ‖(⟨(βc (t x) z).re, (βc (t x) z).im⟩ : ℂ)‖ = _
      have hmk : (⟨(βc (t x) z).re, (βc (t x) z).im⟩ : ℂ) = βc (t x) z := Complex.eta _
      rw [hmk, norm_signedCPow htx, hre_v]
  -- Convert `‖sfToLpLinear μ p s‖ ≤ 1` into `∫ |s|^pr ≤ 1`, and similarly for `t`.
  have hs_pow_int : ∫ x, |s x| ^ pr ∂μ ≤ 1 :=
    integral_abs_simpleFunc_rpow_le_one (ENNReal.HolderConjugate.ne_zero p q) hp_top s hs
  have ht_pow_int : ∫ x, |t x| ^ qr ∂μ ≤ 1 :=
    integral_abs_simpleFunc_rpow_le_one (ENNReal.HolderConjugate.ne_zero q p) hq_top t ht
  -- General integral bound for `‖Φ z‖`.
  have hΦ_norm_le (z : ℂ) :
      ‖Φ z‖ ≤ ∫ x, cNorm (T₁ (sfToLpLinear μ 1 (sRe z)) x)
        (T₁ (sfToLpLinear μ 1 (sIm z)) x) * cNorm (tRe z x) (tIm z x) ∂μ := by
    rw [hΦ_eq z]
    dsimp only [B]
    rw [← integral_sub (hB_int (sRe z) (tRe z)) (hB_int (sIm z) (tIm z)),
      ← integral_add (hB_int (sRe z) (tIm z)) (hB_int (sIm z) (tRe z))]
    obtain ⟨C₁, hC₁⟩ := (tRe z).exists_forall_norm_le
    obtain ⟨C₂, hC₂⟩ := (tIm z).exists_forall_norm_le
    have hprod : Integrable (fun x =>
        cNorm (T₁ (sfToLpLinear μ 1 (sRe z)) x) (T₁ (sfToLpLinear μ 1 (sIm z)) x) *
          cNorm (tRe z x) (tIm z x)) μ := by
      have hcL1 := integrable_cNorm_L1 (T₁ (sfToLpLinear μ 1 (sRe z)))
        (T₁ (sfToLpLinear μ 1 (sIm z)))
      have hmul_eq : (fun x =>
          cNorm (T₁ (sfToLpLinear μ 1 (sRe z)) x) (T₁ (sfToLpLinear μ 1 (sIm z)) x) *
            cNorm (tRe z x) (tIm z x)) =
          fun x => cNorm (tRe z x) (tIm z x) *
            cNorm (T₁ (sfToLpLinear μ 1 (sRe z)) x) (T₁ (sfToLpLinear μ 1 (sIm z)) x) := by
        funext x; ring
      rw [hmul_eq]
      refine hcL1.bdd_mul ?_ (c := |C₁| + |C₂|) (Eventually.of_forall fun x => ?_)
      · exact (continuous_cNorm.measurable.comp
          ((tRe z).measurable.prodMk (tIm z).measurable)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (cNorm_nonneg _ _)]
        have h1 : |tRe z x| ≤ |C₁| := (Real.norm_eq_abs _ ▸ hC₁ x).trans (le_abs_self C₁)
        have h2 : |tIm z x| ≤ |C₂| := (Real.norm_eq_abs _ ▸ hC₂ x).trans (le_abs_self C₂)
        exact (cNorm_le_add_abs _ _).trans (add_le_add h1 h2)
    exact norm_complex_pairing_le (hB_int (sRe z) (tRe z)) (hB_int (sIm z) (tIm z))
      (hB_int (sRe z) (tIm z)) (hB_int (sIm z) (tRe z)) hprod
  -- Left edge bound `z.re = 0`: `‖Φ z‖ ≤ ‖T₁‖`.
  have hΦ_edge0 : ∀ z ∈ Complex.re ⁻¹' ({0} : Set ℝ), ‖Φ z‖ ≤ ‖T₁‖ := by
    intro z hz
    simp only [mem_preimage, mem_singleton_iff] at hz
    have ht_le_one (x : α) : cNorm (tRe z x) (tIm z x) ≤ 1 := by
      rw [ht_cNorm z x, hz, mul_zero, Real.rpow_zero]
      split_ifs <;> norm_num
    have hs_eq_pow (x : α) : cNorm (sRe z x) (sIm z x) = |s x| ^ pr := by
      rw [hs_cNorm z x, hz, sub_zero, mul_one]
      split_ifs with hsx
      · rw [hsx, abs_zero, Real.zero_rpow hpr_pos.ne']
      · rfl
    have hcT1_int := integrable_cNorm_L1 (T₁ (sfToLpLinear μ 1 (sRe z)))
      (T₁ (sfToLpLinear μ 1 (sIm z)))
    have hprod_int : Integrable (fun x =>
        cNorm (T₁ (sfToLpLinear μ 1 (sRe z)) x) (T₁ (sfToLpLinear μ 1 (sIm z)) x) *
          cNorm (tRe z x) (tIm z x)) μ := by
      refine hcT1_int.mono' ?_ (Eventually.of_forall fun x => ?_)
      · exact (hcT1_int.aestronglyMeasurable).mul
          ((continuous_cNorm.measurable.comp
            ((tRe z).measurable.prodMk (tIm z).measurable)).aestronglyMeasurable)
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cNorm_nonneg _ _) (cNorm_nonneg _ _))]
        exact mul_le_of_le_one_right (cNorm_nonneg _ _) (ht_le_one x)
    have hinput_ae :
        (fun x => cNorm (sfToLpLinear μ 1 (sRe z) x) (sfToLpLinear μ 1 (sIm z) x)) =ᵐ[μ]
          fun x => |s x| ^ pr := by
      filter_upwards [sfToLpLinear_coeFn 1 (sRe z), sfToLpLinear_coeFn 1 (sIm z)] with x hre him
      rw [hre, him, hs_eq_pow x]
    calc ‖Φ z‖
        ≤ ∫ x, cNorm (T₁ (sfToLpLinear μ 1 (sRe z)) x)
            (T₁ (sfToLpLinear μ 1 (sIm z)) x) * cNorm (tRe z x) (tIm z x) ∂μ := hΦ_norm_le z
      _ ≤ ∫ x, cNorm (T₁ (sfToLpLinear μ 1 (sRe z)) x)
            (T₁ (sfToLpLinear μ 1 (sIm z)) x) ∂μ :=
          integral_mono hprod_int hcT1_int fun x =>
            mul_le_of_le_one_right (cNorm_nonneg _ _) (ht_le_one x)
      _ ≤ ‖T₁‖ * ∫ x, cNorm (sfToLpLinear μ 1 (sRe z) x)
            (sfToLpLinear μ 1 (sIm z) x) ∂μ :=
          integral_cNorm_T1_le T₁ _ _
      _ = ‖T₁‖ * ∫ x, |s x| ^ pr ∂μ := by
          rw [integral_congr_ae hinput_ae]
      _ ≤ ‖T₁‖ * 1 := mul_le_mul_of_nonneg_left hs_pow_int (norm_nonneg T₁)
      _ = ‖T₁‖ := mul_one _
  -- Right edge bound `z.re = 1`: `‖Φ z‖ ≤ ‖T_top‖`.
  have hΦ_edge1 : ∀ z ∈ Complex.re ⁻¹' ({1} : Set ℝ), ‖Φ z‖ ≤ ‖T_top‖ := by
    intro z hz
    simp only [mem_preimage, mem_singleton_iff] at hz
    have hs_le_one (x : α) : cNorm (sRe z x) (sIm z x) ≤ 1 := by
      rw [hs_cNorm z x, hz, sub_self, mul_zero, Real.rpow_zero]
      split_ifs <;> norm_num
    have ht_eq_pow (x : α) : cNorm (tRe z x) (tIm z x) = |t x| ^ qr := by
      rw [ht_cNorm z x, hz, mul_one]
      split_ifs with htx
      · rw [htx, abs_zero, Real.zero_rpow hqr_pos.ne']
      · rfl
    have hs_ae_top : ∀ᵐ x ∂μ,
        cNorm (sfToLpLinear μ ∞ (sRe z) x) (sfToLpLinear μ ∞ (sIm z) x) ≤ 1 := by
      filter_upwards [sfToLpLinear_coeFn ∞ (sRe z), sfToLpLinear_coeFn ∞ (sIm z)] with x hre him
      rw [hre, him]
      exact hs_le_one x
    have hTinfty_ae :=
      ae_cNorm_Tinfty_le T_top (sfToLpLinear μ ∞ (sRe z)) (sfToLpLinear μ ∞ (sIm z))
        zero_le_one hs_ae_top
    have hcompat_re : (T₁ (sfToLpLinear μ 1 (sRe z)) : α → ℝ) =ᵐ[μ]
        (T_top (sfToLpLinear μ ∞ (sRe z)) : α → ℝ) :=
      hT (sRe z) ((sRe z).memLp_of_isFiniteMeasure 1 μ) ((sRe z).memLp_of_isFiniteMeasure ∞ μ)
    have hcompat_im : (T₁ (sfToLpLinear μ 1 (sIm z)) : α → ℝ) =ᵐ[μ]
        (T_top (sfToLpLinear μ ∞ (sIm z)) : α → ℝ) :=
      hT (sIm z) ((sIm z).memLp_of_isFiniteMeasure 1 μ) ((sIm z).memLp_of_isFiniteMeasure ∞ μ)
    have hT1_bound_ae : ∀ᵐ x ∂μ,
        cNorm (T₁ (sfToLpLinear μ 1 (sRe z)) x) (T₁ (sfToLpLinear μ 1 (sIm z)) x) ≤ ‖T_top‖ := by
      filter_upwards [hcompat_re, hcompat_im, hTinfty_ae] with x hre him hle
      rw [hre, him]
      simpa using hle
    have ht_pow_integrable : Integrable (fun x => |t x| ^ qr) μ :=
      integrable_abs_simpleFunc_rpow t hqr_pos.le
    have hprod_int : Integrable (fun x =>
        cNorm (T₁ (sfToLpLinear μ 1 (sRe z)) x) (T₁ (sfToLpLinear μ 1 (sIm z)) x) *
          cNorm (tRe z x) (tIm z x)) μ := by
      refine (ht_pow_integrable.const_mul ‖T_top‖).mono' ?_ ?_
      · exact (measurable_cNorm_L1 _ _).aestronglyMeasurable.mul
          ((continuous_cNorm.measurable.comp
            ((tRe z).measurable.prodMk (tIm z).measurable)).aestronglyMeasurable)
      · filter_upwards [hT1_bound_ae] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cNorm_nonneg _ _) (cNorm_nonneg _ _)),
          ht_eq_pow x]
        exact mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg (abs_nonneg _) _)
    calc ‖Φ z‖
        ≤ ∫ x, cNorm (T₁ (sfToLpLinear μ 1 (sRe z)) x)
            (T₁ (sfToLpLinear μ 1 (sIm z)) x) * cNorm (tRe z x) (tIm z x) ∂μ := hΦ_norm_le z
      _ ≤ ∫ x, ‖T_top‖ * |t x| ^ qr ∂μ := by
          refine integral_mono_ae hprod_int (ht_pow_integrable.const_mul ‖T_top‖) ?_
          filter_upwards [hT1_bound_ae] with x hx
          rw [ht_eq_pow x]
          exact mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg (abs_nonneg _) _)
      _ = ‖T_top‖ * ∫ x, |t x| ^ qr ∂μ := integral_const_mul _ _
      _ ≤ ‖T_top‖ * 1 := mul_le_mul_of_nonneg_left ht_pow_int (norm_nonneg T_top)
      _ = ‖T_top‖ := mul_one _
  -- Evaluate at `z₀ = 1 / qr` via Hadamard's three-lines theorem.
  let z₀ : ℂ := ((1 / qr : ℝ) : ℂ)
  have hz₀_mem : z₀ ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    simp only [z₀, Complex.HadamardThreeLines.verticalClosedStrip, mem_preimage,
      Complex.ofReal_re, mem_Icc]
    refine ⟨by positivity, ?_⟩
    exact div_le_one_of_le₀ hqr_gt_one.le hqr_pos.le
  have hhadamard :=
    Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' Φ hz₀_mem
      hΦ_diff.diffContOnCl hΦ_bdd hΦ_edge0 hΦ_edge1
  have hz₀_re : z₀.re = 1 / qr := Complex.ofReal_re _
  have h1_sub_z₀ : 1 - z₀.re = 1 / pr := by
    rw [hz₀_re]
    linarith [hinv_sum]
  rw [h1_sub_z₀, hz₀_re] at hhadamard
  -- Show `Φ z₀ = (B s t : ℂ)`.
  have hΦ_z₀ : Φ z₀ = (B s t : ℂ) := by
    have hs_decomp := simpleFunc_eq_sum_nonzero_range s
    have ht_decomp := simpleFunc_eq_sum_nonzero_range t
    have hbst : B s t = ∑ u ∈ S, ∑ v ∈ Tset, u * (v * B (indS u) (indT v)) := by
      conv_lhs => rw [hs_decomp, ht_decomp]
      change B (∑ u ∈ S, u • indS u) (∑ v ∈ Tset, v • indT v) = _
      rw [hB_sum_left S (fun u => u) indS]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hB_sum_right _ Tset (fun v => v) indT, Finset.mul_sum]
    rw [hbst]
    dsimp only [Φ]
    push_cast
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    have hu0 : u ≠ 0 := Finset.ne_of_mem_erase hu
    have hv0 : v ≠ 0 := Finset.ne_of_mem_erase hv
    have hexp_u : -(pr : ℂ) * z₀ + (pr : ℂ) = 1 := by
      dsimp only [z₀]
      have h1 : (1 - 1 / qr : ℝ) = 1 / pr := by linarith [hinv_sum]
      have h2 : -(pr : ℂ) * ((1 / qr : ℝ) : ℂ) + (pr : ℂ) = ((pr * (1 - 1 / qr) : ℝ) : ℂ) := by
        push_cast; ring
      rw [h2, h1, mul_one_div_cancel hpr_pos.ne', Complex.ofReal_one]
    have hexp_v : (qr : ℂ) * z₀ = 1 := by
      dsimp only [z₀]
      have h2 : (qr : ℂ) * ((1 / qr : ℝ) : ℂ) = ((qr * (1 / qr) : ℝ) : ℂ) := by push_cast; ring
      rw [h2, mul_one_div_cancel hqr_pos.ne', Complex.ofReal_one]
    dsimp only [αc, βc]
    rw [hexp_u, hexp_v, signedCPow_one hu0, signedCPow_one hv0]
    ring
  rw [hΦ_z₀, Complex.norm_real, Real.norm_eq_abs] at hhadamard
  exact hhadamard

/-- Scaling the unit-ball bilinear estimate to arbitrary real simple functions. -/
private lemma abs_integral_T1_simpleFunc_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate p q] (hp : 1 < p) (hp_top : p ≠ ∞)
    (T₁ : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (T_top : Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ)
    (hT : ∀ (f : α → ℝ) (hf₁ : MemLp f 1 μ) (hf_top : MemLp f ∞ μ),
      (T₁ (hf₁.toLp f) : α → ℝ) =ᵐ[μ] (T_top (hf_top.toLp f) : α → ℝ))
    (s t : SimpleFunc α ℝ) :
    |∫ x, T₁ (sfToLpLinear μ 1 s) x * t x ∂μ| ≤
      ‖T₁‖ ^ (1 / p.toReal) * ‖T_top‖ ^ (1 / q.toReal) *
        ‖sfToLpLinear μ p s‖ * ‖sfToLpLinear μ q t‖ := by
  let M : ℝ := ‖T₁‖ ^ (1 / p.toReal) * ‖T_top‖ ^ (1 / q.toReal)
  have hM_nn : 0 ≤ M := mul_nonneg (Real.rpow_nonneg (norm_nonneg T₁) _)
    (Real.rpow_nonneg (norm_nonneg T_top) _)
  by_cases hs0 : ‖sfToLpLinear μ p s‖ = 0
  · have hs_eq0 : sfToLpLinear μ p s = 0 := norm_eq_zero.mp hs0
    have hs_ae0 : (s : α → ℝ) =ᵐ[μ] 0 := by
      have h1 := (sfToLpLinear_coeFn (μ := μ) p s).symm
      rw [hs_eq0] at h1
      exact h1.trans (Lp.coeFn_zero ℝ p μ)
    have hs1_eq0 : sfToLpLinear μ 1 s = 0 := by
      apply Lp.ext
      exact (sfToLpLinear_coeFn 1 s).trans (hs_ae0.trans (Lp.coeFn_zero ℝ 1 μ).symm)
    have hint0 : ∫ x, T₁ (sfToLpLinear μ 1 s) x * t x ∂μ = 0 := by
      rw [hs1_eq0, map_zero]
      refine (integral_congr_ae ?_).trans (integral_zero α ℝ)
      filter_upwards [Lp.coeFn_zero ℝ 1 μ] with x hx
      rw [hx, Pi.zero_apply, zero_mul]
    rw [hint0, hs0]
    simp
  · by_cases ht0 : ‖sfToLpLinear μ q t‖ = 0
    · have ht_eq0 : sfToLpLinear μ q t = 0 := norm_eq_zero.mp ht0
      have ht_ae0 : (t : α → ℝ) =ᵐ[μ] 0 := by
        have h1 := (sfToLpLinear_coeFn (μ := μ) q t).symm
        rw [ht_eq0] at h1
        exact h1.trans (Lp.coeFn_zero ℝ q μ)
      have hint0 : ∫ x, T₁ (sfToLpLinear μ 1 s) x * t x ∂μ = 0 := by
        refine (integral_congr_ae ?_).trans (integral_zero α ℝ)
        filter_upwards [ht_ae0] with x hx
        rw [hx, Pi.zero_apply, mul_zero]
      rw [hint0, ht0]
      simp
    · have hs_pos : 0 < ‖sfToLpLinear μ p s‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hs0)
      have ht_pos : 0 < ‖sfToLpLinear μ q t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ht0)
      let a : ℝ := (‖sfToLpLinear μ p s‖)⁻¹
      let b : ℝ := (‖sfToLpLinear μ q t‖)⁻¹
      have hsa : ‖sfToLpLinear μ p (a • s)‖ ≤ 1 := by
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos),
          inv_mul_cancel₀ hs0]
      have htb : ‖sfToLpLinear μ q (b • t)‖ ≤ 1 := by
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos),
          inv_mul_cancel₀ ht0]
      have hunit := abs_integral_T1_simpleFunc_le_unit hp hp_top T₁ T_top hT (a • s) (b • t) hsa htb
      have hscale : ∫ x, T₁ (sfToLpLinear μ 1 (a • s)) x * (b • t) x ∂μ =
          a * b * ∫ x, T₁ (sfToLpLinear μ 1 s) x * t x ∂μ := by
        rw [map_smul, map_smul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul a (T₁ (sfToLpLinear μ 1 s))] with x hx
        simp only [hx, Pi.smul_apply, SimpleFunc.coe_smul, smul_eq_mul]
        ring
      rw [hscale, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr hs_pos) (inv_pos.mpr ht_pos))] at hunit
      have hmul := mul_le_mul_of_nonneg_left hunit
        (mul_nonneg hs_pos.le ht_pos.le)
      have hab_cancel : ‖sfToLpLinear μ p s‖ * ‖sfToLpLinear μ q t‖ *
          (a * b * |∫ x, T₁ (sfToLpLinear μ 1 s) x * t x ∂μ|) =
          |∫ x, T₁ (sfToLpLinear μ 1 s) x * t x ∂μ| := by
        simp only [a, b]
        field_simp
      rw [hab_cancel] at hmul
      calc |∫ x, T₁ (sfToLpLinear μ 1 s) x * t x ∂μ|
          ≤ ‖sfToLpLinear μ p s‖ * ‖sfToLpLinear μ q t‖ * M := hmul
        _ = M * ‖sfToLpLinear μ p s‖ * ‖sfToLpLinear μ q t‖ := by ring

/-- **Riesz–Thorin interpolation theorem** (Brezis, Theorem 4.32): on a finite measure space, a
bounded linear operator `T₁` on `L¹(μ)` that restricts on `L∞(μ)` to a bounded linear operator
`T_top` induces, for every `1 < p < ∞` with conjugate exponent `q`, a bounded linear operator `Tₚ`
on `Lᵖ(μ)` agreeing with `T₁` on `Lᵖ(μ)` and satisfying
`‖Tₚ‖ ≤ ‖T₁‖ ^ (1 / p.toReal) * ‖T_top‖ ^ (1 / q.toReal)`. -/
theorem riesz_thorin_interpolation {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (hp : 1 < p) (hp_top : p ≠ ∞)
    (T₁ : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (T_top : Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ)
    (hT : ∀ (f : α → ℝ) (hf₁ : MemLp f 1 μ) (hf_top : MemLp f ∞ μ),
      (T₁ (hf₁.toLp f) : α → ℝ) =ᵐ[μ] (T_top (hf_top.toLp f) : α → ℝ)) :
    ∃ Tₚ : Lp ℝ p μ →L[ℝ] Lp ℝ p μ,
      (∀ (f : α → ℝ) (hf₁ : MemLp f 1 μ) (hfₚ : MemLp f p μ),
        (Tₚ (hfₚ.toLp f) : α → ℝ) =ᵐ[μ] (T₁ (hf₁.toLp f) : α → ℝ)) ∧
      ‖Tₚ‖ ≤ ‖T₁‖ ^ (1 / p.toReal) * ‖T_top‖ ^ (1 / q.toReal) := by
  have hq_gt_one : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp hp_top.lt_top
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp).ne
  have : Fact (1 ≤ q) := ⟨hq_gt_one.le⟩
  let M : ℝ := ‖T₁‖ ^ (1 / p.toReal) * ‖T_top‖ ^ (1 / q.toReal)
  have hM_nn : 0 ≤ M := mul_nonneg (Real.rpow_nonneg (norm_nonneg T₁) _)
    (Real.rpow_nonneg (norm_nonneg T_top) _)
  -- Linear action on simple functions via `L∞ ⊆ Lᵖ`.
  let L : SimpleFunc α ℝ →ₗ[ℝ] Lp ℝ p μ :=
    (lpInclusion μ p ∞ le_top).toLinearMap.comp (T_top.toLinearMap.comp (sfToLpLinear μ ∞))
  have hL_ae_T1 (s : SimpleFunc α ℝ) :
      (L s : α → ℝ) =ᵐ[μ] (T₁ (sfToLpLinear μ 1 s) : α → ℝ) := by
    have h1 : (L s : α → ℝ) =ᵐ[μ] (T_top (sfToLpLinear μ ∞ s) : α → ℝ) :=
      lpInclusion_coeFn p ∞ le_top (T_top (sfToLpLinear μ ∞ s))
    have h2 : (T₁ (sfToLpLinear μ 1 s) : α → ℝ) =ᵐ[μ] (T_top (sfToLpLinear μ ∞ s) : α → ℝ) :=
      hT s (s.memLp_of_isFiniteMeasure 1 μ) (s.memLp_of_isFiniteMeasure ∞ μ)
    exact h1.trans h2.symm
  -- Bound `‖L s‖ ≤ M * ‖sfToLpLinear μ p s‖` using conjugate pairing saturation on `Lp ℝ q μ`.
  have hL_bound (s : SimpleFunc α ℝ) : ‖L s‖ ≤ M * ‖sfToLpLinear μ p s‖ := by
    let φ : Lp ℝ q μ →L[ℝ] ℝ := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q (L s)
    have hφ_on_sf (t : SimpleFunc α ℝ) :
        ‖φ (sfToLpLinear μ q t)‖ ≤ (M * ‖sfToLpLinear μ p s‖) * ‖sfToLpLinear μ q t‖ := by
      have hpair : φ (sfToLpLinear μ q t) = ∫ x, T₁ (sfToLpLinear μ 1 s) x * t x ∂μ := by
        dsimp only [φ]
        rw [ContinuousLinearMap.lpPairing_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [hL_ae_T1 s, sfToLpLinear_coeFn q t] with x hsx htx
        change (L s : α → ℝ) x * (sfToLpLinear μ q t : α → ℝ) x = _
        rw [hsx, htx]
      rw [hpair, Real.norm_eq_abs]
      exact abs_integral_T1_simpleFunc_le hp hp_top T₁ T_top hT s t
    have hφ_bound : ‖φ‖ ≤ M * ‖sfToLpLinear μ p s‖ := by
      refine φ.opNorm_le_bound (mul_nonneg hM_nn (norm_nonneg _)) fun x => ?_
      exact (denseRange_sfToLpLinear hq_top).induction_on x
        (isClosed_le (by fun_prop) (by fun_prop)) hφ_on_sf
    have hrepr : ∀ (h : Lp ℝ q μ) (C : ℝ), (∀ᵐ x ∂μ, ‖h x‖ ≤ C) →
        φ h = ∫ x, h x * (L s : α → ℝ) x ∂μ := by
      intro h _ _
      dsimp only [φ]
      rw [ContinuousLinearMap.lpPairing_eq_integral]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change (L s : α → ℝ) x * h x = h x * (L s : α → ℝ) x
      ring
    obtain ⟨_, hgnorm⟩ := representer_memLp_and_norm_le (p := q) (q := p)
      hq_gt_one hq_top φ (L s : α → ℝ) (Lp.aestronglyMeasurable (L s)) hrepr
    have hLs_le_φ : ‖L s‖ ≤ ‖φ‖ := by
      rw [Lp.norm_def]
      exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg φ) hgnorm
    exact hLs_le_φ.trans hφ_bound
  -- Extend `L` from simple functions to all of `Lp ℝ p μ`.
  let Tₚ : Lp ℝ p μ →L[ℝ] Lp ℝ p μ := L.extendOfNorm (sfToLpLinear μ p)
  have hdense_p : DenseRange (sfToLpLinear μ p) := denseRange_sfToLpLinear hp_top
  have hTₚ_norm : ‖Tₚ‖ ≤ M :=
    LinearMap.opNorm_extendOfNorm_le hdense_p hM_nn hL_bound
  -- Check `(lpInclusion 1 p) ∘ Tₚ = T₁ ∘ (lpInclusion 1 p)` by density of simple functions.
  let incl₁p : Lp ℝ p μ →L[ℝ] Lp ℝ 1 μ := lpInclusion μ 1 p Fact.out
  have heq_on_Lp : incl₁p.comp Tₚ = T₁.comp incl₁p := by
    apply DFunLike.ext'
    apply hdense_p.equalizer (incl₁p.comp Tₚ).continuous (T₁.comp incl₁p).continuous
    funext s
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
    have hTₚ_s : Tₚ (sfToLpLinear μ p s) = L s :=
      LinearMap.extendOfNorm_eq hdense_p ⟨M, hL_bound⟩ s
    rw [hTₚ_s]
    have hincl_s : incl₁p (sfToLpLinear μ p s) = sfToLpLinear μ 1 s := by
      apply Lp.ext
      exact (lpInclusion_coeFn 1 p Fact.out _).trans
        ((sfToLpLinear_coeFn p s).trans (sfToLpLinear_coeFn 1 s).symm)
    rw [hincl_s]
    apply Lp.ext
    exact (lpInclusion_coeFn 1 p Fact.out (L s)).trans (hL_ae_T1 s)
  refine ⟨Tₚ, ?_, hTₚ_norm⟩
  intro f hf₁ hfₚ
  have hincl_f : incl₁p (hfₚ.toLp f) = hf₁.toLp f := by
    apply Lp.ext
    exact (lpInclusion_coeFn 1 p Fact.out (hfₚ.toLp f)).trans
      (hfₚ.coeFn_toLp.trans hf₁.coeFn_toLp.symm)
  have happ : incl₁p (Tₚ (hfₚ.toLp f)) = T₁ (hf₁.toLp f) := by
    rw [← hincl_f]
    exact congrArg (fun S : Lp ℝ p μ →L[ℝ] Lp ℝ 1 μ => S (hfₚ.toLp f)) heq_on_Lp
  have hcoe := lpInclusion_coeFn 1 p Fact.out (Tₚ (hfₚ.toLp f))
  rw [happ] at hcoe
  exact hcoe.symm

end AnalysisBase.Lp
