/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.Cylinder
import AnalysisBase.Sobolev.CylinderRepresentative
import AnalysisBase.Sobolev.CylinderSmoothing
import AnalysisBase.Sobolev.LpLintegralNorm
import AnalysisBase.Sobolev.Torus
import AnalysisBase.Sobolev.TorusDensity
import AnalysisBase.Sobolev.TorusPoincare
import AnalysisBase.Sobolev.TorusPoincareTop

/-!
# Poincaré–Wirtinger inequalities on the space-time cylinder

This file proves the slice-by-slice spatial Poincaré–Wirtinger inequality and the full space-time
Poincaré–Wirtinger inequality on the cylinder `(0, T) × 𝕋^d`:

1. It uses `ae_hasWeakDeriv_of_hasWeakSpaceDeriv` from `AnalysisBase.Sobolev.CylinderSmoothing`:
   if `(f, g)` satisfies `HasWeakSpaceDeriv i f g` on `cylinderMeasure d T`, then for almost
   every time slice `t ∈ (0, T)`, the spatial section `x ↦ f (t, x)` has weak `i`-th torus
   derivative `x ↦ g (t, x)`.
2. `cylinder_spatial_poincare_wirtinger`: for `1 ≤ p ≤ ∞`, if `f` and `g i` belong to `L^p` on
   `(0, T) × 𝕋^d` and satisfy `HasWeakSpaceDeriv i f (g i)` for every `i : Fin d`, then subtracting
   the slice spatial mean `m(t) = ∫ y, f (t, y) ∂torusMeasure d` satisfies
   `‖f - m‖_{L^p} ≤ d * ∑ i, ‖g i‖_{L^p}`.
   The endpoint `p = ∞` is `cylinder_spatial_poincare_top`, which uses `torus_poincare_top`.
3. `cylinder_poincare_wirtinger`: for `0 < T`, `1 ≤ p ≤ ∞`, and `u : SobolevGraph d T p`,
   subtracting the cylinder mean `ū = T⁻¹ * ∫ w, u w ∂cylinderMeasure d T` satisfies
   `‖u - ū‖_{L^p} ≤ (d + 1) * (T * ‖∂_t u‖_{L^p} + ∑ i, ‖∂_i u‖_{L^p})`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderRepresentative

namespace AnalysisBase.Sobolev

noncomputable section

/-- Power-integral Poincaré–Wirtinger inequality for torus Sobolev functions `u : Torus.W1p d p`
with `1 ≤ p < ∞`. -/
theorem torus_poincare_power {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : Torus.W1p d p) :
    (∫⁻ x, ‖Torus.value u x - ∫ y, Torus.value u y ∂torusMeasure d‖ₑ ^ p.toReal
      ∂torusMeasure d) ≤
        (d : ℝ≥0∞) ^ (p.toReal - 1) *
          ∑ i : Fin d, ∫⁻ x, ‖Torus.gradient i u x‖ₑ ^ p.toReal ∂torusMeasure d := by
  have hp1 : 1 ≤ p := Fact.out
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hq0 : 0 ≤ p.toReal := zero_le_one.trans hq
  have hc_eq (v : Torus.W1p d p) :
      (∫⁻ x, ‖Torus.value v x - ∫ y, Torus.value v y ∂torusMeasure d‖ₑ ^ p.toReal
        ∂torusMeasure d) = ENNReal.ofReal (‖TorusPoincare.centeredValue v‖ ^ p.toReal) := by
    rw [← lintegral_rpow_enorm_eq_ofReal_norm_rpow hp (TorusPoincare.centeredValue v)]
    refine lintegral_congr_ae ?_
    filter_upwards [TorusPoincare.centeredValue_ae_eq v] with x hx
    rw [hx]
  have hrhs_eq (v : Torus.W1p d p) :
      (d : ℝ≥0∞) ^ (p.toReal - 1) *
        ∑ i : Fin d, (∫⁻ x, ‖Torus.gradient i v x‖ₑ ^ p.toReal ∂torusMeasure d) =
        ENNReal.ofReal ((d : ℝ) ^ (p.toReal - 1) *
          ∑ i : Fin d, ‖Torus.gradient i v‖ ^ p.toReal) := by
    simp_rw [lintegral_rpow_enorm_eq_ofReal_norm_rpow hp (Torus.gradient _ v)]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg d) _),
      ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg d) (sub_nonneg.mpr hq),
      ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)]
  rw [hc_eq u, hrhs_eq u]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (TorusDensity.denseRange_ofSmooth d p hp).induction_on
    (p := fun v => ‖TorusPoincare.centeredValue v‖ ^ p.toReal ≤
      (d : ℝ) ^ (p.toReal - 1) * ∑ i : Fin d, ‖Torus.gradient i v‖ ^ p.toReal)
    u ?_ ?_
  · refine isClosed_le ?_ ?_
    · exact TorusPoincare.centeredValue.continuous.norm.rpow_const (fun _ => Or.inr hq0)
    · refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
      exact (Torus.gradient i).continuous.norm.rpow_const (fun _ => Or.inr hq0)
  · intro φ
    have hmean : (∫ y, Torus.value (Torus.ofSmooth p φ) y ∂torusMeasure d) =
        ∫ y, φ.toTorus y ∂torusMeasure d :=
      integral_congr_ae (Torus.value_ofSmooth p φ)
    have h_lhs : (∫⁻ x, ‖Torus.value (Torus.ofSmooth p φ) x -
        ∫ y, Torus.value (Torus.ofSmooth p φ) y ∂torusMeasure d‖ₑ ^ p.toReal ∂torusMeasure d) =
        ∫⁻ x, ‖φ.toTorus x - ∫ y, φ.toTorus y ∂torusMeasure d‖ₑ ^ p.toReal ∂torusMeasure d := by
      refine lintegral_congr_ae ?_
      filter_upwards [Torus.value_ofSmooth p φ] with x hx
      rw [hx, hmean]
    have h_rhs (i : Fin d) :
        (∫⁻ x, ‖Torus.gradient i (Torus.ofSmooth p φ) x‖ₑ ^ p.toReal ∂torusMeasure d) =
          ∫⁻ x, ‖φ.derivToTorus i x‖ₑ ^ p.toReal ∂torusMeasure d := by
      refine lintegral_congr_ae ?_
      filter_upwards [Torus.gradient_ofSmooth p φ i] with x hx
      rw [hx]
    have hsmooth := TorusPoincare.smooth_poincare_power φ hq
    rw [← h_lhs] at hsmooth
    simp_rw [← h_rhs] at hsmooth
    rw [hc_eq (Torus.ofSmooth p φ), hrhs_eq (Torus.ofSmooth p φ)] at hsmooth
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
        (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _))).mp hsmooth

/-- Power-integral spatial Poincaré–Wirtinger inequality on the space-time cylinder. -/
theorem cylinder_spatial_poincare_power {d : ℕ} {T : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} {g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f p (cylinderMeasure d T))
    (hg : ∀ i : Fin d, MemLp (g i) p (cylinderMeasure d T))
    (hweak : ∀ i : Fin d, HasWeakSpaceDeriv (d := d) (T := T) i f (g i)) :
    (∫⁻ z, ‖f z - ∫ y, f (z.1, y) ∂torusMeasure d‖ₑ ^ p.toReal ∂cylinderMeasure d T) ≤
      (d : ℝ≥0∞) ^ (p.toReal - 1) *
        ∑ i : Fin d, ∫⁻ z, ‖g i z‖ₑ ^ p.toReal ∂cylinderMeasure d T := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq
  have hconst_ne : (d : ℝ≥0∞) ^ (p.toReal - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hq) (by simp)
  have hm_meas : AEStronglyMeasurable
      (fun z : ℝ × UnitAddTorus (Fin d) => f z - ∫ y, f (z.1, y) ∂torusMeasure d)
      (cylinderMeasure d T) :=
    hf.aestronglyMeasurable.sub
      (hf.aestronglyMeasurable.integral_prod_right'.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst)
  have h_lhs_prod :
      (∫⁻ z, ‖f z - ∫ y, f (z.1, y) ∂torusMeasure d‖ₑ ^ p.toReal ∂cylinderMeasure d T) =
        ∫⁻ t in Ioo 0 T, ∫⁻ x,
          ‖f (t, x) - ∫ y, f (t, y) ∂torusMeasure d‖ₑ ^ p.toReal ∂torusMeasure d :=
    lintegral_prod _ (hm_meas.enorm.pow_const p.toReal)
  have h_rhs_prod (i : Fin d) :
      (∫⁻ z, ‖g i z‖ₑ ^ p.toReal ∂cylinderMeasure d T) =
        ∫⁻ t in Ioo 0 T, ∫⁻ x, ‖g i (t, x)‖ₑ ^ p.toReal ∂torusMeasure d :=
    lintegral_prod _ ((hg i).aestronglyMeasurable.enorm.pow_const p.toReal)
  have hf_slice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      MemLp (fun x => f (t, x)) p (torusMeasure d) := by
    have h_int : (∫⁻ t in Ioo 0 T, ∫⁻ x, ‖f (t, x)‖ₑ ^ p.toReal ∂torusMeasure d) < ⊤ := by
      rw [← lintegral_prod _ (hf.aestronglyMeasurable.enorm.pow_const p.toReal)]
      exact lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp_top hf.eLpNorm_lt_top
    filter_upwards [(hf.integrable hp).prod_right_ae,
      ae_lt_top' (hf.aestronglyMeasurable.enorm.pow_const p.toReal).lintegral_prod_right'
        h_int.ne] with t hft_int hft_lt
    rw [MemLp, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hft_int.aestronglyMeasurable]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) hft_lt.ne
  have hg_slice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ i : Fin d, MemLp (fun x => g i (t, x)) p (torusMeasure d) := by
    rw [ae_all_iff]
    intro i
    have h_int : (∫⁻ t in Ioo 0 T, ∫⁻ x, ‖g i (t, x)‖ₑ ^ p.toReal ∂torusMeasure d) < ⊤ := by
      rw [← lintegral_prod _ ((hg i).aestronglyMeasurable.enorm.pow_const p.toReal)]
      exact lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp_top (hg i).eLpNorm_lt_top
    filter_upwards [((hg i).integrable hp).prod_right_ae,
      ae_lt_top' ((hg i).aestronglyMeasurable.enorm.pow_const p.toReal).lintegral_prod_right'
        h_int.ne] with t hgt_int hgt_lt
    rw [MemLp, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hgt_int.aestronglyMeasurable]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) hgt_lt.ne
  have hweak_slice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ i : Fin d, HasWeakDeriv i (fun x => f (t, x)) (fun x => g i (t, x)) :=
    ae_all_iff.mpr fun i => ae_hasWeakDeriv_of_hasWeakSpaceDeriv (hweak i)
  have h_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∫⁻ x, ‖f (t, x) - ∫ y, f (t, y) ∂torusMeasure d‖ₑ ^ p.toReal ∂torusMeasure d) ≤
        (d : ℝ≥0∞) ^ (p.toReal - 1) *
          ∑ i : Fin d, ∫⁻ x, ‖g i (t, x)‖ₑ ^ p.toReal ∂torusMeasure d := by
    filter_upwards [hf_slice, hg_slice, hweak_slice] with t hft hgt hwt
    let ut : Torus.W1p d p :=
      Torus.ofWeakGradient (fun x => f (t, x)) (fun i x => g i (t, x)) hft hgt hwt
    have hpoinc := torus_poincare_power hp_top ut
    have hval_ae : Torus.value ut =ᵐ[torusMeasure d] fun x => f (t, x) :=
      MemLp.coeFn_toLp hft
    have hmean_eq : (∫ y, Torus.value ut y ∂torusMeasure d) =
        ∫ y, f (t, y) ∂torusMeasure d := integral_congr_ae hval_ae
    have hlhs : (∫⁻ x, ‖Torus.value ut x - ∫ y, Torus.value ut y ∂torusMeasure d‖ₑ ^ p.toReal
        ∂torusMeasure d) =
        ∫⁻ x, ‖f (t, x) - ∫ y, f (t, y) ∂torusMeasure d‖ₑ ^ p.toReal ∂torusMeasure d := by
      refine lintegral_congr_ae ?_
      filter_upwards [hval_ae] with x hx
      rw [hx, hmean_eq]
    have hrhs (i : Fin d) :
        (∫⁻ x, ‖Torus.gradient i ut x‖ₑ ^ p.toReal ∂torusMeasure d) =
          ∫⁻ x, ‖g i (t, x)‖ₑ ^ p.toReal ∂torusMeasure d := by
      have hgrad_ae : Torus.gradient i ut =ᵐ[torusMeasure d] fun x => g i (t, x) :=
        MemLp.coeFn_toLp (hgt i)
      refine lintegral_congr_ae ?_
      filter_upwards [hgrad_ae] with x hx
      rw [hx]
    rw [hlhs] at hpoinc
    simp_rw [hrhs] at hpoinc
    exact hpoinc
  rw [h_lhs_prod]
  simp_rw [h_rhs_prod]
  refine (lintegral_mono_ae h_ae).trans ?_
  have hF_meas (i : Fin d) :
      AEMeasurable (fun t => ∫⁻ x, ‖g i (t, x)‖ₑ ^ p.toReal ∂torusMeasure d)
        (volume.restrict (Ioo 0 T)) :=
    ((hg i).aestronglyMeasurable.enorm.pow_const p.toReal).lintegral_prod_right'
  rw [lintegral_const_mul' ((d : ℝ≥0∞) ^ (p.toReal - 1))
    (fun t => ∑ i : Fin d, ∫⁻ x, ‖g i (t, x)‖ₑ ^ p.toReal ∂torusMeasure d) hconst_ne,
    lintegral_finsetSum' Finset.univ fun i _ => hF_meas i]

/-- The endpoint `p = ∞` of the spatial Poincaré–Wirtinger inequality on the cylinder.
For almost every time `t` the slices of `f` and `g i` are bounded and the slice `x ↦ f (t, x)`
has weak derivatives `x ↦ g i (t, x)`, so `torus_poincare_top` bounds the slice deviation by
`d * ∑ i, ‖g i‖_{L^∞}`, and the bound passes to the cylinder through a measurable representative. -/
theorem cylinder_spatial_poincare_top {d : ℕ} {T : ℝ}
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} {g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f ⊤ (cylinderMeasure d T))
    (hg : ∀ i : Fin d, MemLp (g i) ⊤ (cylinderMeasure d T))
    (hweak : ∀ i : Fin d, HasWeakSpaceDeriv (d := d) (T := T) i f (g i)) :
    eLpNorm (fun z => f z - ∫ y, f (z.1, y) ∂torusMeasure d)
      ⊤ (cylinderMeasure d T) ≤
        (d : ℝ≥0∞) * ∑ i : Fin d, eLpNorm (g i) ⊤ (cylinderMeasure d T) := by
  have hm_meas : AEStronglyMeasurable
      (fun z : ℝ × UnitAddTorus (Fin d) => f z - ∫ y, f (z.1, y) ∂torusMeasure d)
      (cylinderMeasure d T) :=
    hf.aestronglyMeasurable.sub
      (hf.aestronglyMeasurable.integral_prod_right'.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst)
  have hgM (i : Fin d) : eLpNorm (g i) ⊤ (cylinderMeasure d T) =
      eLpNormEssSup (g i) (cylinderMeasure d T) :=
    eLpNorm_exponent_top (hg i).aestronglyMeasurable
  have hMf : eLpNormEssSup f (cylinderMeasure d T) ≠ ⊤ := by
    have h := hf.eLpNorm_lt_top
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at h
    exact h.ne
  have hMg (i : Fin d) : eLpNormEssSup (g i) (cylinderMeasure d T) ≠ ⊤ := by
    have h := (hg i).eLpNorm_lt_top
    rw [eLpNorm_exponent_top (hg i).aestronglyMeasurable] at h
    exact h.ne
  have hfz : ∀ᵐ z ∂cylinderMeasure d T, ‖f z‖ₑ ≤ eLpNormEssSup f (cylinderMeasure d T) :=
    ae_le_eLpNormEssSup
  have hgz : ∀ᵐ z ∂cylinderMeasure d T,
      ∀ i : Fin d, ‖g i z‖ₑ ≤ eLpNormEssSup (g i) (cylinderMeasure d T) :=
    ae_all_iff.mpr fun i => ae_le_eLpNormEssSup
  have hfs : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂torusMeasure d,
      ‖f (t, x)‖ₑ ≤ eLpNormEssSup f (cylinderMeasure d T) :=
    Measure.ae_ae_of_ae_prod (μ := volume.restrict (Ioo 0 T)) (ν := torusMeasure d)
      (p := fun z => ‖f z‖ₑ ≤ eLpNormEssSup f (cylinderMeasure d T)) hfz
  have hgs : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂torusMeasure d,
      ∀ i : Fin d, ‖g i (t, x)‖ₑ ≤ eLpNormEssSup (g i) (cylinderMeasure d T) :=
    Measure.ae_ae_of_ae_prod (μ := volume.restrict (Ioo 0 T)) (ν := torusMeasure d)
      (p := fun z => ∀ i : Fin d, ‖g i z‖ₑ ≤ eLpNormEssSup (g i) (cylinderMeasure d T)) hgz
  have hfm : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      AEStronglyMeasurable (fun x => f (t, x)) (torusMeasure d) :=
    AEStronglyMeasurable.prodMk_left (μ := volume.restrict (Ioo 0 T)) (ν := torusMeasure d)
      hf.aestronglyMeasurable
  have hgm : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ i : Fin d,
      AEStronglyMeasurable (fun x => g i (t, x)) (torusMeasure d) :=
    ae_all_iff.mpr fun i =>
      AEStronglyMeasurable.prodMk_left (μ := volume.restrict (Ioo 0 T)) (ν := torusMeasure d)
        (hg i).aestronglyMeasurable
  have hweak_slice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ i : Fin d, HasWeakDeriv i (fun x => f (t, x)) (fun x => g i (t, x)) :=
    ae_all_iff.mpr fun i => ae_hasWeakDeriv_of_hasWeakSpaceDeriv (hweak i)
  have h_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂torusMeasure d,
      ‖f (t, x) - ∫ y, f (t, y) ∂torusMeasure d‖ₑ ≤
        (d : ℝ≥0∞) * ∑ i : Fin d, eLpNormEssSup (g i) (cylinderMeasure d T) := by
    filter_upwards [hfs, hgs, hfm, hgm, hweak_slice] with t hft hgt hfmt hgmt hwt
    have hft_mem : MemLp (fun x => f (t, x)) ⊤ (torusMeasure d) :=
      memLp_top_of_bound_enorm hfmt (eLpNormEssSup f (cylinderMeasure d T)).toNNReal
        (hft.mono fun x hx => hx.trans_eq (ENNReal.coe_toNNReal hMf).symm)
    have hgt_mem : ∀ i : Fin d, MemLp (fun x => g i (t, x)) ⊤ (torusMeasure d) := fun i =>
      memLp_top_of_bound_enorm (hgmt i) (eLpNormEssSup (g i) (cylinderMeasure d T)).toNNReal
        (hgt.mono fun x hx => (hx i).trans_eq (ENNReal.coe_toNNReal (hMg i)).symm)
    let ut : Torus.W1p d ⊤ :=
      Torus.ofWeakGradient (fun x => f (t, x)) (fun i x => g i (t, x)) hft_mem hgt_mem hwt
    have hpoinc := torus_poincare_top ut
    have hval_ae : Torus.value ut =ᵐ[torusMeasure d] fun x => f (t, x) :=
      MemLp.coeFn_toLp hft_mem
    have hmean_eq : (∫ y, Torus.value ut y ∂torusMeasure d) =
        ∫ y, f (t, y) ∂torusMeasure d := integral_congr_ae hval_ae
    have hlhs : eLpNorm (fun x => Torus.value ut x - ∫ y, Torus.value ut y ∂torusMeasure d) ⊤
        (torusMeasure d) =
        eLpNorm (fun x => f (t, x) - ∫ y, f (t, y) ∂torusMeasure d) ⊤ (torusMeasure d) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [hval_ae] with x hx
      rw [hx, hmean_eq]
    have hrhs (i : Fin d) : eLpNorm (Torus.gradient i ut) ⊤ (torusMeasure d) =
        eLpNorm (fun x => g i (t, x)) ⊤ (torusMeasure d) :=
      eLpNorm_congr_ae (MemLp.coeFn_toLp (hgt_mem i))
    rw [hlhs] at hpoinc
    simp_rw [hrhs] at hpoinc
    have hslice_le (i : Fin d) : eLpNorm (fun x => g i (t, x)) ⊤ (torusMeasure d) ≤
        eLpNormEssSup (g i) (cylinderMeasure d T) := by
      rw [eLpNorm_exponent_top (hgt_mem i).aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_enorm_bound (hgt.mono fun x hx => hx i)
    have hbound : eLpNorm (fun x => f (t, x) - ∫ y, f (t, y) ∂torusMeasure d) ⊤
        (torusMeasure d) ≤
        (d : ℝ≥0∞) * ∑ i : Fin d, eLpNormEssSup (g i) (cylinderMeasure d T) :=
      hpoinc.trans (mul_le_mul_right (Finset.sum_le_sum fun i _ => hslice_le i) _)
    have hmeas_t : AEStronglyMeasurable
        (fun x => f (t, x) - ∫ y, f (t, y) ∂torusMeasure d) (torusMeasure d) :=
      hfmt.sub aestronglyMeasurable_const
    have := ae_le_eLpNormEssSup (f := fun x => f (t, x) - ∫ y, f (t, y) ∂torusMeasure d)
      (μ := torusMeasure d)
    rw [← eLpNorm_exponent_top hmeas_t] at this
    exact this.mono fun x hx => hx.trans hbound
  -- Lift the slice bound to the product through a strongly measurable representative.
  set F : ℝ × UnitAddTorus (Fin d) → ℝ :=
    fun z => f z - ∫ y, f (z.1, y) ∂torusMeasure d with hF
  have hFeq : F =ᵐ[cylinderMeasure d T] hm_meas.mk F := hm_meas.ae_eq_mk
  have hcurry : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Function.curry F t =ᵐ[torusMeasure d] Function.curry (hm_meas.mk F) t :=
    Measure.ae_ae_eq_curry_of_prod (μ := volume.restrict (Ioo 0 T)) (ν := torusMeasure d) hFeq
  have hset : MeasurableSet {z : ℝ × UnitAddTorus (Fin d) |
      ‖hm_meas.mk F z‖ₑ ≤ (d : ℝ≥0∞) * ∑ i : Fin d,
        eLpNormEssSup (g i) (cylinderMeasure d T)} :=
    measurableSet_le hm_meas.stronglyMeasurable_mk.measurable.enorm measurable_const
  have hmain : ∀ᵐ z ∂cylinderMeasure d T, ‖hm_meas.mk F z‖ₑ ≤ (d : ℝ≥0∞) * ∑ i : Fin d,
      eLpNormEssSup (g i) (cylinderMeasure d T) := by
    refine (Measure.ae_prod_iff_ae_ae (μ := volume.restrict (Ioo 0 T)) (ν := torusMeasure d)
      hset).mpr ?_
    filter_upwards [h_ae, hcurry] with t ht hc
    filter_upwards [ht, hc] with x hx hxc
    have hxc' : hm_meas.mk F (t, x) = F (t, x) := hxc.symm
    rw [hxc']
    exact hx
  have hmain' : ∀ᵐ z ∂cylinderMeasure d T, ‖F z‖ₑ ≤ (d : ℝ≥0∞) * ∑ i : Fin d,
      eLpNormEssSup (g i) (cylinderMeasure d T) := by
    filter_upwards [hmain, hFeq] with z hz he
    rw [he]
    exact hz
  rw [eLpNorm_exponent_top hm_meas]
  simp_rw [hgM]
  exact eLpNormEssSup_le_of_ae_enorm_bound hmain'

/-- The finite-exponent case of the spatial Poincaré–Wirtinger inequality on the cylinder, proved
through the power-integral form: for `1 ≤ p < ∞`, if `f` has weak spatial derivatives `g i`
in `L^p((0, T) × 𝕋^d)`, then subtracting the spatial mean `m(t) = ∫ y, f (t, y) ∂torusMeasure d` is
bounded in `L^p((0, T) × 𝕋^d)` by `d * ∑ i, ‖g i‖_{L^p}`. -/
theorem cylinder_spatial_poincare_wirtinger_finite {d : ℕ} {T : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} {g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f p (cylinderMeasure d T))
    (hg : ∀ i : Fin d, MemLp (g i) p (cylinderMeasure d T))
    (hweak : ∀ i : Fin d, HasWeakSpaceDeriv (d := d) (T := T) i f (g i)) :
    eLpNorm (fun z => f z - ∫ y, f (z.1, y) ∂torusMeasure d)
      p (cylinderMeasure d T) ≤
        (d : ℝ≥0∞) * ∑ i : Fin d, eLpNorm (g i) p (cylinderMeasure d T) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq
  let S := ∑ i : Fin d, eLpNorm (g i) p (cylinderMeasure d T)
  have hgrad (i : Fin d) :
      (∫⁻ z, ‖g i z‖ₑ ^ p.toReal ∂cylinderMeasure d T) =
        (eLpNorm (g i) p (cylinderMeasure d T)) ^ p.toReal := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top (hg i).aestronglyMeasurable,
      ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  have hsum : (∑ i : Fin d, (eLpNorm (g i) p (cylinderMeasure d T)) ^ p.toReal) ≤
      (d : ℝ≥0∞) * S ^ p.toReal := by
    calc
      _ ≤ ∑ _i : Fin d, S ^ p.toReal := Finset.sum_le_sum fun i hi =>
        ENNReal.rpow_le_rpow (Finset.single_le_sum (fun _ _ => zero_le) hi) hq0.le
      _ = _ := by simp [nsmul_eq_mul]
  have hdim : (d : ℝ≥0∞) ^ (p.toReal - 1) * d = (d : ℝ≥0∞) ^ p.toReal := by
    conv_rhs => rw [show p.toReal = (p.toReal - 1) + 1 by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hq) zero_le_one]
    simp
  have hbound := cylinder_spatial_poincare_power hp hp_top hf hg hweak
  simp_rw [hgrad] at hbound
  have hbound' : (∫⁻ z, ‖f z - ∫ y, f (z.1, y) ∂torusMeasure d‖ₑ ^ p.toReal
      ∂cylinderMeasure d T) ≤ ((d : ℝ≥0∞) * S) ^ p.toReal := by
    refine hbound.trans ((mul_le_mul_right hsum _).trans_eq ?_)
    rw [← mul_assoc, hdim, ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
  have h := ENNReal.rpow_le_rpow hbound' (one_div_nonneg.mpr hq0.le)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at h
  have hm_meas : AEStronglyMeasurable
      (fun z : ℝ × UnitAddTorus (Fin d) => f z - ∫ y, f (z.1, y) ∂torusMeasure d)
      (cylinderMeasure d T) :=
    hf.aestronglyMeasurable.sub
      (hf.aestronglyMeasurable.integral_prod_right'.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hm_meas]
  exact h

/-- **Spatial Poincaré–Wirtinger inequality on the cylinder**
(`Cylinder-Spatial-Poincare-Wirtinger`): for `1 ≤ p ≤ ∞`, if `f` has weak spatial derivatives `g i`
in `L^p((0, T) × 𝕋^d)`, then subtracting the spatial mean `m(t) = ∫ y, f (t, y) ∂torusMeasure d` is
bounded in `L^p((0, T) × 𝕋^d)` by `d * ∑ i, ‖g i‖_{L^p}`. -/
theorem cylinder_spatial_poincare_wirtinger {d : ℕ} {T : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p)
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} {g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f p (cylinderMeasure d T))
    (hg : ∀ i : Fin d, MemLp (g i) p (cylinderMeasure d T))
    (hweak : ∀ i : Fin d, HasWeakSpaceDeriv (d := d) (T := T) i f (g i)) :
    eLpNorm (fun z => f z - ∫ y, f (z.1, y) ∂torusMeasure d)
      p (cylinderMeasure d T) ≤
        (d : ℝ≥0∞) * ∑ i : Fin d, eLpNorm (g i) p (cylinderMeasure d T) := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · exact cylinder_spatial_poincare_top hf hg hweak
  · exact cylinder_spatial_poincare_wirtinger_finite hp hp_top hf hg hweak

/-- Time-mean Poincaré estimate on `(0, T) × 𝕋^d`: if `(f, g₀)` satisfies `HasWeakTimeDeriv f g₀`,
then the deviation of the spatial slice mean `m(t) = ∫ y, f (t, y) ∂torusMeasure d` from the
cylinder mean `ū = T⁻¹ * ∫ w, f w ∂cylinderMeasure d T` is bounded in `L^p((0, T) × 𝕋^d)` by
`T * ‖g₀‖_{L^p}`. -/
theorem cylinder_time_mean_poincare {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞}
    (hp : 1 ≤ p)
    {f g₀ : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f p (cylinderMeasure d T))
    (hg₀ : MemLp g₀ p (cylinderMeasure d T))
    (htime : HasWeakTimeDeriv (d := d) (T := T) f g₀) :
    eLpNorm
      (fun z : ℝ × UnitAddTorus (Fin d) =>
        (∫ y, f (z.1, y) ∂torusMeasure d) - T⁻¹ * ∫ w, f w ∂cylinderMeasure d T)
      p (cylinderMeasure d T) ≤
        ENNReal.ofReal T * eLpNorm g₀ p (cylinderMeasure d T) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hf₁ : MemLp f 1 (cylinderMeasure d T) := memLp_one_iff_integrable.mpr htime.1
  have hg₁ : MemLp g₀ 1 (cylinderMeasure d T) := memLp_one_iff_integrable.mpr htime.2.1
  let R := canonicalRep T f g₀
  let M : ℝ → ℝ := fun t => ∫ x, R (t, x) ∂torusMeasure d
  let U := canonicalTimeRep hT.le hf₁ hg₁
  have hM_eq_U : ∀ t ∈ Icc 0 T, M t = ∫ x, U t x ∂torusMeasure d := by
    intro t ht
    dsimp [M, U]
    rw [canonicalTimeRep_of_mem hT.le hf₁ hg₁ ht]
    exact (integral_congr_ae (MemLp.coeFn_toLp _)).symm
  have hM_sub_le : ∀ {s t : ℝ}, s ∈ Icc 0 T → t ∈ Icc 0 T →
      ‖M t - M s‖ ≤ ‖hg₁.toLp g₀‖ := by
    intro s t hs ht
    rw [hM_eq_U t ht, hM_eq_U s hs,
      ← integral_sub ((Lp.memLp (U t)).integrable le_rfl) ((Lp.memLp (U s)).integrable le_rfl)]
    have h_int_sub : (∫ x, (U t x - U s x) ∂torusMeasure d) =
        ∫ x, (U t - U s) x ∂torusMeasure d :=
      integral_congr_ae (Lp.coeFn_sub (U t) (U s)).symm
    rw [h_int_sub]
    have h_norm_int : ‖∫ x, (U t - U s) x ∂torusMeasure d‖ ≤ ‖U t - U s‖ := by
      have h1 := norm_integral_le_integral_norm (fun x => (U t - U s) x) (μ := torusMeasure d)
      have h2 : (∫ x, ‖(U t - U s) x‖ ∂torusMeasure d) = ‖U t - U s‖ := by
        rw [Lp.norm_def,
          eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable (U t - U s)),
          ← ofReal_integral_norm_eq_lintegral_enorm ((Lp.memLp (U t - U s)).integrable le_rfl),
          ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
      exact h1.trans_eq h2
    have h_inc := norm_canonicalTimeRep_sub_le hT.le hf₁ hg₁ hs ht
    simp only [ENNReal.toReal_one, inv_one, sub_self, Real.rpow_zero, one_mul] at h_inc
    exact h_norm_int.trans h_inc
  have hR_ae : f =ᵐ[cylinderMeasure d T] R :=
    HasWeakTimeDeriv.ae_eq_canonicalRep hT htime
  have hR_int : Integrable R (cylinderMeasure d T) := htime.1.congr hR_ae
  have hM_int : Integrable M (volume.restrict (Ioo 0 T)) := hR_int.integral_prod_left
  have h_cyl_int : (∫ w, f w ∂cylinderMeasure d T) = ∫ s in Ioo 0 T, M s := by
    rw [integral_congr_ae hR_ae, cylinder_fubini hR_int]
  have hm_eq_M : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∫ y, f (t, y) ∂torusMeasure d) = M t := by
    filter_upwards [Measure.ae_ae_of_ae_prod hR_ae] with t ht
    exact integral_congr_ae ht
  have h_ae_bound : ∀ᵐ z ∂cylinderMeasure d T,
      ‖(∫ y, f (z.1, y) ∂torusMeasure d) - T⁻¹ * ∫ w, f w ∂cylinderMeasure d T‖ ≤
        ‖hg₁.toLp g₀‖ := by
    have ht_mem : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    have ht_eq : ∀ᵐ z ∂cylinderMeasure d T,
        (∫ y, f (z.1, y) ∂torusMeasure d) = M z.1 :=
      Measure.quasiMeasurePreserving_fst.ae hm_eq_M
    filter_upwards [ht_mem, ht_eq] with z hz hz_eq
    rw [hz_eq, h_cyl_int]
    have h_const : M z.1 = T⁻¹ * ∫ _s in Ioo 0 T, M z.1 := by
      rw [setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left hT.le, smul_eq_mul,
        inv_mul_cancel_left₀ hT.ne']
    have h_diff : M z.1 - T⁻¹ * ∫ s in Ioo 0 T, M s =
        T⁻¹ * ∫ s in Ioo 0 T, (M z.1 - M s) := by
      conv_lhs => rw [h_const]
      rw [← mul_sub, ← integral_sub (integrable_const _) hM_int]
    rw [h_diff, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
    have h_sub_int : IntegrableOn (fun s => ‖M z.1 - M s‖) (Ioo 0 T) volume :=
      ((integrable_const (M z.1)).sub hM_int).norm
    have h_int_le : ‖∫ s in Ioo 0 T, (M z.1 - M s)‖ ≤
        ∫ s in Ioo 0 T, ‖hg₁.toLp g₀‖ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      exact setIntegral_mono_on h_sub_int (integrable_const _) measurableSet_Ioo fun s hs =>
        hM_sub_le (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hz)
    calc
      T⁻¹ * ‖∫ s in Ioo 0 T, (M z.1 - M s)‖ ≤
          T⁻¹ * ∫ _s in Ioo 0 T, ‖hg₁.toLp g₀‖ :=
        mul_le_mul_of_nonneg_left h_int_le (inv_nonneg.mpr hT.le)
      _ = ‖hg₁.toLp g₀‖ := by
        rw [setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left hT.le, smul_eq_mul,
          inv_mul_cancel_left₀ hT.ne']
  have hm_meas : AEStronglyMeasurable
      (fun z : ℝ × UnitAddTorus (Fin d) =>
        (∫ y, f (z.1, y) ∂torusMeasure d) - T⁻¹ * ∫ w, f w ∂cylinderMeasure d T)
      (cylinderMeasure d T) :=
    (hf.aestronglyMeasurable.integral_prod_right'.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).sub aestronglyMeasurable_const
  have h_lp := eLpNorm_le_of_ae_bound (p := p) hm_meas h_ae_bound
  rw [cylinderMeasure_univ d T, Lp.norm_toLp,
    ENNReal.ofReal_toReal hg₁.eLpNorm_ne_top] at h_lp
  have h_holder :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hg₀.aestronglyMeasurable
  simp only [ENNReal.toReal_one, div_one, one_div, cylinderMeasure_univ d T] at h_holder
  refine h_lp.trans ?_
  calc
    ENNReal.ofReal T ^ p.toReal⁻¹ * eLpNorm g₀ 1 (cylinderMeasure d T) ≤
        ENNReal.ofReal T ^ p.toReal⁻¹ *
          (eLpNorm g₀ p (cylinderMeasure d T) * ENNReal.ofReal T ^ (1 - p.toReal⁻¹)) :=
      mul_le_mul_right h_holder _
    _ = (ENNReal.ofReal T ^ p.toReal⁻¹ * ENNReal.ofReal T ^ (1 - p.toReal⁻¹)) *
          eLpNorm g₀ p (cylinderMeasure d T) := by ring
    _ = ENNReal.ofReal T * eLpNorm g₀ p (cylinderMeasure d T) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (one_sub_toReal_inv_nonneg p),
        add_sub_cancel, ENNReal.rpow_one]

/-- Sharp space-time Poincaré–Wirtinger inequality on `(0, T) × 𝕋^d` with separate constants `1`
(on `T ‖∂_t u‖_{L^p}`) and `d` (on `∑ i, ‖∂_i u‖_{L^p}`). -/
theorem cylinder_poincare_wirtinger_sharp {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SobolevGraph d T p) :
    eLpNorm
      (fun z => valueMap d T p u z -
        T⁻¹ * ∫ w, valueMap d T p u w ∂cylinderMeasure d T)
      p (cylinderMeasure d T) ≤
        ENNReal.ofReal T *
          eLpNorm (timeDerivativeMap d T p u) p (cylinderMeasure d T) +
          (d : ℝ≥0∞) * ∑ i : Fin d,
            eLpNorm (spaceDerivativeMap d T p i u) p (cylinderMeasure d T) := by
  have hp : 1 ≤ p := Fact.out
  let f : ℝ × UnitAddTorus (Fin d) → ℝ := valueMap d T p u
  let g₀ : ℝ × UnitAddTorus (Fin d) → ℝ := timeDerivativeMap d T p u
  let g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ := fun i => spaceDerivativeMap d T p i u
  have hf : MemLp f p (cylinderMeasure d T) := Lp.memLp (valueMap d T p u)
  have hg₀ : MemLp g₀ p (cylinderMeasure d T) := Lp.memLp (timeDerivativeMap d T p u)
  have hg : ∀ i : Fin d, MemLp (g i) p (cylinderMeasure d T) :=
    fun i => Lp.memLp (spaceDerivativeMap d T p i u)
  have hgraph := (mem_weakGraph_iff u.1).mp u.2
  have h_decomp : (fun z => f z - T⁻¹ * ∫ w, f w ∂cylinderMeasure d T) =
      (fun z => (∫ y, f (z.1, y) ∂torusMeasure d) - T⁻¹ * ∫ w, f w ∂cylinderMeasure d T) +
        (fun z => f z - ∫ y, f (z.1, y) ∂torusMeasure d) := by
    ext z; simp [Pi.add_apply]
  rw [h_decomp]
  refine (eLpNorm_add_le hp).trans ?_
  exact add_le_add (cylinder_time_mean_poincare hT hp hf hg₀ hgraph.1)
    (cylinder_spatial_poincare_wirtinger hp hf hg hgraph.2)

/-- **Space-time Poincaré–Wirtinger inequality on the cylinder** (`Cylinder-Poincare-Wirtinger`,
Evans, §5.8.1, Theorem 1, on `(0, T) × 𝕋^d`): for `0 < T`, `1 ≤ p ≤ ∞`, and
`u : SobolevGraph d T p`, the `L^p` norm of `u - ū` (where `ū` is the mean of `u` over the
cylinder) is bounded by `(d + 1) * (T * ‖∂_t u‖_{L^p} + ∑ i, ‖∂_i u‖_{L^p})`. -/
theorem cylinder_poincare_wirtinger {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SobolevGraph d T p) :
    eLpNorm
      (fun z => valueMap d T p u z -
        T⁻¹ * ∫ w, valueMap d T p u w ∂cylinderMeasure d T)
      p (cylinderMeasure d T) ≤
        ((d : ℝ≥0∞) + 1) *
          (ENNReal.ofReal T *
            eLpNorm (timeDerivativeMap d T p u) p (cylinderMeasure d T) +
            ∑ i : Fin d,
              eLpNorm (spaceDerivativeMap d T p i u) p (cylinderMeasure d T)) := by
  refine (cylinder_poincare_wirtinger_sharp hT u).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · exact le_mul_of_one_le_left' (le_add_self : (1 : ℝ≥0∞) ≤ (d : ℝ≥0∞) + 1)
  · exact mul_le_mul_of_nonneg_right (self_le_add_right (d : ℝ≥0∞) 1) zero_le

end

end AnalysisBase.Sobolev
