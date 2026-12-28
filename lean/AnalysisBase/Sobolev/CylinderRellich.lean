/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.MinkowskiIntegral
import AnalysisBase.Sobolev.Cylinder
import AnalysisBase.Sobolev.CylinderRepresentative
import AnalysisBase.Sobolev.CylinderSmoothing
import AnalysisBase.Sobolev.LpLintegralNorm
import AnalysisBase.Sobolev.CylinderRellichEndpoint
import AnalysisBase.Sobolev.Torus
import AnalysisBase.Sobolev.TorusDensity
import AnalysisBase.Sobolev.TorusKernel

/-!
# Rellich–Kondrachov compactness on the space-time cylinder

This file proves Rellich compactness for the first-order Sobolev graph `SobolevGraph d T p` on the
space-time cylinder `(0, T) × 𝕋^d` (`0 < T`):
1. `cylinder_rellich_compact`: for `0 < T` and `1 ≤ p ≤ ∞`, the image of every bounded set in
   `SobolevGraph d T p` under `valueMap d T p` has compact closure in `CylinderLp d T p`.
2. `cylinder_rellich_subsequence` (`Cylinder-Rellich-Subsequence`): for `0 < T` and `1 ≤ p ≤ ∞`,
   every bounded sequence in `SobolevGraph d T p` admits a strictly increasing subsequence whose
   values converge strongly in `CylinderLp d T p`.
3. `cylinder_rellich_strong_weak_limit` (`Cylinder-Rellich-Strong-Weak-Limit`): for `0 < T` and
   `1 < p < ∞`, every bounded sequence in `SobolevGraph d T p` admits a limit
   `v : SobolevGraph d T p` and a strictly increasing subsequence converging weakly in
   `SobolevGraph d T p` to `v` and strongly in `CylinderLp d T p` on values to `valueMap d T p v`.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderRepresentative

namespace AnalysisBase.Sobolev

noncomputable section

/-! ### Section 1: Finite-exponent spatial translation estimates -/

private theorem torus_translation_power {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (h : EuclideanSpace ℝ (Fin d)) (u : Torus.W1p d p) :
    (∫⁻ x, ‖Torus.value u (x + torusQuotient d h) - Torus.value u x‖ₑ ^ p.toReal ∂torusMeasure d) ≤
      (d : ℝ≥0∞) ^ (p.toReal - 1) * ‖h‖ₑ ^ p.toReal *
        ∑ i : Fin d, ∫⁻ x, ‖Torus.gradient i u x‖ₑ ^ p.toReal ∂torusMeasure d := by
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hq0 : 0 ≤ p.toReal := zero_le_one.trans hq; let a := torusQuotient d h
  have hlhs_eq (v : Torus.W1p d p) :
      (∫⁻ x, ‖Torus.value v (x + a) - Torus.value v x‖ₑ ^ p.toReal ∂torusMeasure d) =
        ENNReal.ofReal (‖torusTranslate a (Torus.value v) - Torus.value v‖ ^ p.toReal) := by
    rw [← lintegral_rpow_enorm_eq_ofReal_norm_rpow hp
      (torusTranslate a (Torus.value v) - Torus.value v)]
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (torusTranslate a (Torus.value v)) (Torus.value v),
      Lp.coeFn_compMeasurePreserving (Torus.value v)
        (measurePreserving_add_right (torusMeasure d) a)] with x hx ht
    rw [hx, Pi.sub_apply]
    change ‖Torus.value v (x + a) - Torus.value v x‖ₑ ^ p.toReal =
      ‖(Lp.compMeasurePreserving (fun y => y + a)
        (measurePreserving_add_right (torusMeasure d) a) (Torus.value v)) x -
          Torus.value v x‖ₑ ^ p.toReal
    rw [ht]; rfl
  have hrhs_eq (v : Torus.W1p d p) :
      (d : ℝ≥0∞) ^ (p.toReal - 1) * ‖h‖ₑ ^ p.toReal *
        ∑ i : Fin d, (∫⁻ x, ‖Torus.gradient i v x‖ₑ ^ p.toReal ∂torusMeasure d) =
        ENNReal.ofReal ((d : ℝ) ^ (p.toReal - 1) * ‖h‖ ^ p.toReal *
          ∑ i : Fin d, ‖Torus.gradient i v‖ ^ p.toReal) := by
    simp_rw [lintegral_rpow_enorm_eq_ofReal_norm_rpow hp (Torus.gradient _ v)]
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
        (Real.rpow_nonneg (norm_nonneg h) _)),
      ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg d) _),
      ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg d) (sub_nonneg.mpr hq),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg h) hq0, ENNReal.ofReal_natCast, ofReal_norm,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)]
  rw [hlhs_eq u, hrhs_eq u]
  refine ENNReal.ofReal_le_ofReal ((TorusDensity.denseRange_ofSmooth d p hp).induction_on
    (p := fun v => ‖torusTranslate a (Torus.value v) - Torus.value v‖ ^ p.toReal ≤
      (d : ℝ) ^ (p.toReal - 1) * ‖h‖ ^ p.toReal *
        ∑ i : Fin d, ‖Torus.gradient i v‖ ^ p.toReal) u ?_ ?_)
  · exact isClosed_le
      ((((torusTranslate_isometry a).continuous.comp Torus.value.continuous).sub
        Torus.value.continuous).norm.rpow_const (fun _ => Or.inr hq0))
      (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (Torus.gradient i).continuous.norm.rpow_const (fun _ => Or.inr hq0)))
  · intro φ
    have h_lhs : (∫⁻ x, ‖Torus.value (Torus.ofSmooth p φ) (x + a) -
        Torus.value (Torus.ofSmooth p φ) x‖ₑ ^ p.toReal ∂torusMeasure d) =
        ∫⁻ x, ‖φ.toTorus (x + a) - φ.toTorus x‖ₑ ^ p.toReal ∂torusMeasure d := by
      have hv := Torus.value_ofSmooth p φ; refine lintegral_congr_ae ?_
      filter_upwards [hv, (measurePreserving_add_right (torusMeasure d) a).quasiMeasurePreserving.ae
        hv] with x hx hxa; rw [hxa, hx]
    have h_rhs (i : Fin d) :
        (∫⁻ x, ‖Torus.gradient i (Torus.ofSmooth p φ) x‖ₑ ^ p.toReal ∂torusMeasure d) =
          ∫⁻ x, ‖φ.derivToTorus i x‖ₑ ^ p.toReal ∂torusMeasure d := by
      refine lintegral_congr_ae ?_
      filter_upwards [Torus.gradient_ofSmooth p φ i] with x hx; rw [hx]
    have hsmooth := smooth_translation_power φ h hq
    rw [mul_comm (‖h‖ₑ ^ p.toReal)] at hsmooth
    rw [← h_lhs] at hsmooth; simp_rw [← h_rhs] at hsmooth
    rw [hlhs_eq (Torus.ofSmooth p φ), hrhs_eq (Torus.ofSmooth p φ)] at hsmooth
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg d) _) (Real.rpow_nonneg (norm_nonneg h) _))
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _))).mp hsmooth

private theorem ae_memLp_slice_of_memLp {d : ℕ} {T : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f p (cylinderMeasure d T)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), MemLp (fun x => f (t, x)) p (torusMeasure d) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have h_int : (∫⁻ t in Ioo 0 T, ∫⁻ x, ‖f (t, x)‖ₑ ^ p.toReal ∂torusMeasure d) < ⊤ := by
    rw [← lintegral_prod _ (hf.aestronglyMeasurable.enorm.pow_const p.toReal)]
    exact lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp_top hf.eLpNorm_lt_top
  filter_upwards [(hf.integrable hp).prod_right_ae,
    ae_lt_top' (hf.aestronglyMeasurable.enorm.pow_const p.toReal).lintegral_prod_right'
      h_int.ne] with t hft_int hft_lt
  rw [MemLp, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hft_int.aestronglyMeasurable]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) hft_lt.ne

private theorem cylinder_spatial_translation_power {d : ℕ} {T : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} {g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f p (cylinderMeasure d T)) (hg : ∀ i : Fin d, MemLp (g i) p (cylinderMeasure d T))
    (hweak : ∀ i : Fin d, HasWeakSpaceDeriv (d := d) (T := T) i f (g i))
    (h : EuclideanSpace ℝ (Fin d)) :
    (∫⁻ z, ‖f (z.1, z.2 + torusQuotient d h) - f z‖ₑ ^ p.toReal ∂cylinderMeasure d T) ≤
      (d : ℝ≥0∞) ^ (p.toReal - 1) * ‖h‖ₑ ^ p.toReal *
        ∑ i : Fin d, ∫⁻ z, ‖g i z‖ₑ ^ p.toReal ∂cylinderMeasure d T := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  let a := torusQuotient d h
  have hconst_ne : (d : ℝ≥0∞) ^ (p.toReal - 1) * ‖h‖ₑ ^ p.toReal ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hq) (by simp))
    (ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hq) (by simp))
  have hmp_a : MeasurePreserving (fun z : ℝ × UnitAddTorus (Fin d) => (z.1, z.2 + a))
      (cylinderMeasure d T) (cylinderMeasure d T) :=
    (MeasurePreserving.id (volume.restrict (Ioo 0 T))).prod
      (measurePreserving_add_right (torusMeasure d) a)
  have hm_meas : AEStronglyMeasurable
      (fun z : ℝ × UnitAddTorus (Fin d) => f (z.1, z.2 + a) - f z) (cylinderMeasure d T) :=
    (hf.aestronglyMeasurable.comp_measurePreserving hmp_a).sub hf.aestronglyMeasurable
  have h_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∫⁻ x, ‖f (t, x + a) - f (t, x)‖ₑ ^ p.toReal ∂torusMeasure d) ≤
        (d : ℝ≥0∞) ^ (p.toReal - 1) * ‖h‖ₑ ^ p.toReal *
          ∑ i : Fin d, ∫⁻ x, ‖g i (t, x)‖ₑ ^ p.toReal ∂torusMeasure d := by
    filter_upwards [ae_memLp_slice_of_memLp hp hp_top hf,
      ae_all_iff.mpr fun i => ae_memLp_slice_of_memLp hp hp_top (hg i),
      ae_all_iff.mpr fun i => ae_hasWeakDeriv_of_hasWeakSpaceDeriv (hweak i)] with t hft hgt hwt
    let ut : Torus.W1p d p :=
      Torus.ofWeakGradient (fun x => f (t, x)) (fun i x => g i (t, x)) hft hgt hwt
    have htrans := torus_translation_power hp_top h ut
    have hval_ae : Torus.value ut =ᵐ[torusMeasure d] fun x => f (t, x) := MemLp.coeFn_toLp hft
    have hlhs : (∫⁻ x, ‖Torus.value ut (x + a) - Torus.value ut x‖ₑ ^ p.toReal
        ∂torusMeasure d) = ∫⁻ x, ‖f (t, x + a) - f (t, x)‖ₑ ^ p.toReal ∂torusMeasure d := by
      refine lintegral_congr_ae ?_
      filter_upwards [hval_ae, (measurePreserving_add_right (torusMeasure d)
        a).quasiMeasurePreserving.ae hval_ae] with x hx hxa; rw [hxa, hx]
    have hrhs (i : Fin d) :
        (∫⁻ x, ‖Torus.gradient i ut x‖ₑ ^ p.toReal ∂torusMeasure d) =
          ∫⁻ x, ‖g i (t, x)‖ₑ ^ p.toReal ∂torusMeasure d := by
      refine lintegral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (hgt i)] with x hx
      change ‖(hgt i).toLp (fun y => g i (t, y)) x‖ₑ ^ p.toReal = _; rw [hx]
    rw [hlhs] at htrans; simp_rw [hrhs] at htrans; exact htrans
  change (∫⁻ z, ‖f (z.1, z.2 + a) - f z‖ₑ ^ p.toReal ∂cylinderMeasure d T) ≤ _
  rw [cylinderMeasure, lintegral_prod _ (hm_meas.enorm.pow_const p.toReal)]
  simp_rw [fun i => lintegral_prod _ ((hg i).aestronglyMeasurable.enorm.pow_const p.toReal)]
  refine (lintegral_mono_ae h_ae).trans ?_
  rw [lintegral_const_mul' _ _ hconst_ne, lintegral_finsetSum' Finset.univ fun i _ =>
    ((hg i).aestronglyMeasurable.enorm.pow_const p.toReal).lintegral_prod_right']

private theorem eLpNorm_cylinder_space_translate_sub_le {d : ℕ} {T : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) (u : SobolevGraph d T p) (h : EuclideanSpace ℝ (Fin d)) :
    eLpNorm (fun z => u.1 none (z.1, z.2 + torusQuotient d h) - u.1 none z)
      p (cylinderMeasure d T) ≤
        (d : ℝ≥0∞) * ‖h‖ₑ * ∑ i : Fin d, eLpNorm (u.1 (some (some i))) p (cylinderMeasure d T) := by
  have hp : 1 ≤ p := Fact.out; have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq
  let f : ℝ × UnitAddTorus (Fin d) → ℝ := u.1 none
  let g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ := fun i => u.1 (some (some i))
  have hf : MemLp f p (cylinderMeasure d T) := Lp.memLp (u.1 none)
  have hg (i : Fin d) : MemLp (g i) p (cylinderMeasure d T) := Lp.memLp (u.1 (some (some i)))
  let S := ∑ i : Fin d, eLpNorm (g i) p (cylinderMeasure d T)
  have hgrad (i : Fin d) : (∫⁻ z, ‖g i z‖ₑ ^ p.toReal ∂cylinderMeasure d T) =
      (eLpNorm (g i) p (cylinderMeasure d T)) ^ p.toReal := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top (hg i).aestronglyMeasurable,
      ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  have hsum : (∑ i : Fin d, (eLpNorm (g i) p (cylinderMeasure d T)) ^ p.toReal) ≤
      (d : ℝ≥0∞) * S ^ p.toReal := by
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        (eLpNorm (g i) p (cylinderMeasure d T)) ^ p.toReal ≤ S ^ p.toReal := fun i hi =>
      ENNReal.rpow_le_rpow
        (Finset.single_le_sum (f := fun j => eLpNorm (g j) p (cylinderMeasure d T))
          (fun _ _ => zero_le) hi) hq0.le
    refine (Finset.sum_le_sum hle).trans_eq (by simp [nsmul_eq_mul])
  have hdim : (d : ℝ≥0∞) ^ (p.toReal - 1) * d = (d : ℝ≥0∞) ^ p.toReal := by
    conv_rhs => rw [show p.toReal = (p.toReal - 1) + 1 by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hq) zero_le_one]; simp
  have hbound := cylinder_spatial_translation_power hp hp_top hf hg
    (((mem_weakGraph_iff u.1).mp u.2).2) h
  simp_rw [hgrad] at hbound
  have hbound' : (∫⁻ z, ‖f (z.1, z.2 + torusQuotient d h) - f z‖ₑ ^ p.toReal
      ∂cylinderMeasure d T) ≤ ((d : ℝ≥0∞) * ‖h‖ₑ * S) ^ p.toReal := by
    refine hbound.trans ((mul_le_mul_right hsum _).trans_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    calc
      (d : ℝ≥0∞) ^ (p.toReal - 1) * ‖h‖ₑ ^ p.toReal * ((d : ℝ≥0∞) * S ^ p.toReal)
          = ((d : ℝ≥0∞) ^ (p.toReal - 1) * d) * ‖h‖ₑ ^ p.toReal * S ^ p.toReal := by ring
      _ = (d : ℝ≥0∞) ^ p.toReal * ‖h‖ₑ ^ p.toReal * S ^ p.toReal := by rw [hdim]
  have hb := ENNReal.rpow_le_rpow hbound' (one_div_nonneg.mpr hq0.le)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at hb
  have hmp_a : MeasurePreserving
      (fun z : ℝ × UnitAddTorus (Fin d) => (z.1, z.2 + torusQuotient d h))
      (cylinderMeasure d T) (cylinderMeasure d T) :=
    (MeasurePreserving.id (volume.restrict (Ioo 0 T))).prod
      (measurePreserving_add_right (torusMeasure d) (torusQuotient d h))
  have hm_sub : AEStronglyMeasurable
      (fun z : ℝ × UnitAddTorus (Fin d) => f (z.1, z.2 + torusQuotient d h) - f z)
      (cylinderMeasure d T) :=
    (hf.aestronglyMeasurable.comp_measurePreserving hmp_a).sub hf.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hm_sub]; exact hb

/-! ### Section 2: Finite-exponent time smoothing error -/

private theorem eLpNorm_timeSmooth_sub_le {d : ℕ} {T θ : ℝ} (hT : 0 < T)
    (hθ : 0 < θ) (hθ_le : θ ≤ 1 / 2) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (u : SobolevGraph d T p) :
    eLpNorm (fun z => timeSmooth T (timeKernel T θ hT hθ) (u.1 none) z - u.1 none z)
      p (cylinderMeasure d T) ≤
        ENNReal.ofReal (2 * θ * T) * eLpNorm (u.1 (some none)) p (cylinderMeasure d T) := by
  have hp : 1 ≤ p := Fact.out; have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq
  let f : ℝ × UnitAddTorus (Fin d) → ℝ := u.1 none
  let g : ℝ × UnitAddTorus (Fin d) → ℝ := u.1 (some none)
  let R := canonicalRep T f g; let w := timeKernel T θ hT hθ
  have hf : MemLp f p (cylinderMeasure d T) := Lp.memLp (u.1 none)
  have hg : MemLp g p (cylinderMeasure d T) := Lp.memLp (u.1 (some none))
  have htime : HasWeakTimeDeriv (d := d) (T := T) f g := ((mem_weakGraph_iff u.1).mp u.2).1
  have hR_ae : f =ᵐ[cylinderMeasure d T] R := HasWeakTimeDeriv.ae_eq_canonicalRep hT htime
  have h_congr : (fun z => timeSmooth T w f z - f z) =ᵐ[cylinderMeasure d T]
      fun z => timeSmooth T w R z - R z := by
    filter_upwards [timeSmooth_congr_ae w hR_ae, hR_ae] with z hz1 hz2; rw [hz1, hz2]
  have hm_meas : AEStronglyMeasurable (fun z => timeSmooth T w f z - f z)
      (cylinderMeasure d T) :=
    (aestronglyMeasurable_timeSmooth (continuous_timeKernel hT hθ) htime.1).sub
      hf.aestronglyMeasurable
  let δ := θ * T; let μT := volume.restrict (Ioo 0 T)
  have h_x_bound : ∀ᵐ x ∂torusMeasure d,
      (∫⁻ t, ‖timeSmooth T w R (t, x) - R (t, x)‖ₑ ^ p.toReal ∂μT) ≤
        (ENNReal.ofReal (2 * δ)) ^ p.toReal * ∫⁻ r, ‖g (r, x)‖ₑ ^ p.toReal ∂μT := by
    filter_upwards [ae_intervalIntegrable_of_integrable hT.le htime.2.1] with x ⟨hgx, hgx_iv⟩
    let K : ℝ → ℝ → ℝ≥0∞ := fun t r =>
      (Icc (t - δ) (t + δ)).indicator (fun r => ‖g (r, x)‖ₑ ^ p.toReal) r
    have h_pt : ∀ᵐ t ∂μT,
        ‖timeSmooth T w R (t, x) - R (t, x)‖ₑ ^ p.toReal ≤
          (ENNReal.ofReal (2 * δ) ^ (1 - p.toReal⁻¹)) ^ p.toReal * ∫⁻ r, K t r ∂μT := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      let μ_t := μT.restrict (Icc (t - δ) (t + δ))
      have hμt_le : μ_t univ ≤ ENNReal.ofReal (2 * δ) := by
        rw [Measure.restrict_apply_univ]; refine (Measure.restrict_apply_le _ _).trans ?_
        rw [Real.volume_Icc]; ring_nf; exact le_rfl
      have : Fact (μ_t univ < ⊤) := ⟨lt_of_le_of_lt hμt_le ENNReal.ofReal_lt_top⟩
      have hgx_t : AEStronglyMeasurable (fun r => g (r, x)) μ_t := hgx.aestronglyMeasurable.restrict
      have h1 : ‖timeSmooth T w R (t, x) - R (t, x)‖ₑ ≤ eLpNorm (fun r => g (r, x)) 1 μ_t := by
        rw [eLpNorm_one_eq_lintegral_enorm hgx_t]
        exact norm_timeSmooth_canonicalRep_sub_le hT hθ hθ_le ht hgx hgx_iv
      have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hgx_t
      simp only [ENNReal.toReal_one, div_one, one_div] at h2
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hgx_t, one_div] at h2
      have h3 : ‖timeSmooth T w R (t, x) - R (t, x)‖ₑ ≤
          ENNReal.ofReal (2 * δ) ^ (1 - p.toReal⁻¹) *
            (∫⁻ r, ‖g (r, x)‖ₑ ^ p.toReal ∂μ_t) ^ p.toReal⁻¹ := by
        refine (h1.trans h2).trans ?_; rw [mul_comm]
        exact mul_le_mul_left (ENNReal.rpow_le_rpow hμt_le (one_sub_toReal_inv_nonneg p)) _
      have h4 := ENNReal.rpow_le_rpow h3 hq0.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.rpow_inv_rpow hq0.ne',
        ← lintegral_indicator measurableSet_Icc] at h4; exact h4
    have hK_meas : AEMeasurable (Function.uncurry K) (μT.prod μT) := by
      have h_set : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Icc (q.1 - δ) (q.1 + δ)} :=
        (measurableSet_le (measurable_fst.sub_const δ) measurable_snd).inter
          (measurableSet_le measurable_snd (measurable_fst.add_const δ))
      have h_fn : AEMeasurable (fun q : ℝ × ℝ => ‖g (q.2, x)‖ₑ ^ p.toReal) (μT.prod μT) :=
        (hgx.aestronglyMeasurable.enorm.pow_const p.toReal).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
      exact h_fn.indicator h_set
    have h_int_K : (∫⁻ t, ∫⁻ r, K t r ∂μT ∂μT) ≤
        ENNReal.ofReal (2 * δ) * ∫⁻ r, ‖g (r, x)‖ₑ ^ p.toReal ∂μT := by
      rw [lintegral_lintegral_swap hK_meas]
      have h_inner (r : ℝ) : (∫⁻ t, K t r ∂μT) ≤
          ENNReal.ofReal (2 * δ) * ‖g (r, x)‖ₑ ^ p.toReal := by
        have h_eq_ind : (fun t => K t r) =
            (Icc (r - δ) (r + δ)).indicator (fun _ => ‖g (r, x)‖ₑ ^ p.toReal) := by
          ext t; dsimp [K]; by_cases htr : r ∈ Icc (t - δ) (t + δ)
          · have hrt : t ∈ Icc (r - δ) (r + δ) := ⟨by linarith [htr.2], by linarith [htr.1]⟩
            simp [htr, hrt]
          · have hrt : t ∉ Icc (r - δ) (r + δ) := fun h =>
              htr ⟨by linarith [h.2], by linarith [h.1]⟩
            simp [htr, hrt]
        rw [h_eq_ind, lintegral_indicator measurableSet_Icc, setLIntegral_const]
        have hμr : μT (Icc (r - δ) (r + δ)) ≤ ENNReal.ofReal (2 * δ) := by
          refine (Measure.restrict_apply_le _ _).trans ?_
          rw [Real.volume_Icc]; ring_nf; exact le_rfl
        rw [mul_comm]; exact mul_le_mul_left hμr _
      refine (lintegral_mono h_inner).trans ?_
      rw [lintegral_const_mul'' _ (hgx.aestronglyMeasurable.enorm.pow_const p.toReal)]
    calc
      (∫⁻ t, ‖timeSmooth T w R (t, x) - R (t, x)‖ₑ ^ p.toReal ∂μT)
          ≤ ∫⁻ t, (ENNReal.ofReal (2 * δ) ^ (1 - p.toReal⁻¹)) ^ p.toReal *
              ∫⁻ r, K t r ∂μT ∂μT := lintegral_mono_ae h_pt
      _ = (ENNReal.ofReal (2 * δ) ^ (1 - p.toReal⁻¹)) ^ p.toReal *
            ∫⁻ t, ∫⁻ r, K t r ∂μT ∂μT := lintegral_const_mul'' _ hK_meas.lintegral_prod_right'
      _ ≤ (ENNReal.ofReal (2 * δ) ^ (1 - p.toReal⁻¹)) ^ p.toReal *
            (ENNReal.ofReal (2 * δ) * ∫⁻ r, ‖g (r, x)‖ₑ ^ p.toReal ∂μT) :=
          mul_le_mul_right h_int_K _
      _ = (ENNReal.ofReal (2 * δ)) ^ p.toReal * ∫⁻ r, ‖g (r, x)‖ₑ ^ p.toReal ∂μT := by
          rw [← mul_assoc, ← ENNReal.rpow_mul,
            show (1 - p.toReal⁻¹) * p.toReal = p.toReal - 1 by
              rw [sub_mul, one_mul, inv_mul_cancel₀ hq0.ne']]
          have hpow : ENNReal.ofReal (2 * δ) ^ (p.toReal - 1) * ENNReal.ofReal (2 * δ) =
              ENNReal.ofReal (2 * δ) ^ p.toReal := by
            conv_rhs => rw [show p.toReal = (p.toReal - 1) + 1 by ring]
            rw [ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hq) zero_le_one, ENNReal.rpow_one]
          rw [hpow]
  have hR_sub_meas : AEStronglyMeasurable (fun z => timeSmooth T w R z - R z)
      (cylinderMeasure d T) := hm_meas.congr h_congr
  have h_prod_le :
      (∫⁻ z, ‖timeSmooth T w R z - R z‖ₑ ^ p.toReal ∂cylinderMeasure d T) ≤
        (ENNReal.ofReal (2 * δ) * eLpNorm g p (cylinderMeasure d T)) ^ p.toReal := by
    rw [cylinderMeasure, lintegral_prod_symm _ (hR_sub_meas.enorm.pow_const p.toReal)]
    refine (lintegral_mono_ae h_x_bound).trans ?_
    rw [lintegral_const_mul'' _
      ((hg.aestronglyMeasurable.enorm.pow_const p.toReal).lintegral_prod_left'),
      ← lintegral_prod_symm _ (hg.aestronglyMeasurable.enorm.pow_const p.toReal),
      ← cylinderMeasure, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hg.aestronglyMeasurable,
      ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  rw [eLpNorm_congr_ae h_congr, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hR_sub_meas]
  have hb := ENNReal.rpow_le_rpow h_prod_le (one_div_nonneg.mpr hq0.le)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at hb
  rw [show 2 * θ * T = 2 * δ by ring]; exact hb

/-! ### Section 3: Finite-exponent space-time smoothing error -/

private theorem eLpNorm_spaceTimeSmooth_sub_le {d : ℕ} {T : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {w : ℝ → ℝ → ℝ} (hw : Continuous (Function.uncurry w))
    {κ : UnitAddTorus (Fin d) → ℝ} (hκ : Continuous κ)
    (hκ_nn : ∀ y, 0 ≤ κ y) (hκ_one : ∫ y, κ y ∂torusMeasure d = 1)
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : MemLp f p (cylinderMeasure d T))
    {E_t E_x : ℝ≥0∞} (hEt : E_t ≠ ⊤)
    (htime_err : eLpNorm (fun z => timeSmooth T w f z - f z) p (cylinderMeasure d T) ≤ E_t)
    (hspace_err : ∀ y, κ y ≠ 0 →
      eLpNorm (fun z => f (z.1, z.2 + y) - f z) p (cylinderMeasure d T) ≤ E_x) :
    eLpNorm (fun z => spaceTimeSmooth T w κ f z - f z) p (cylinderMeasure d T) ≤ E_t + E_x := by
  have hp : 1 ≤ p := Fact.out; have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq
  have hf_int : Integrable f (cylinderMeasure d T) := hf.integrable hp
  have htf_meas : AEStronglyMeasurable (timeSmooth T w f) (cylinderMeasure d T) :=
    aestronglyMeasurable_timeSmooth hw hf_int
  have htf_sub_mem : MemLp (fun z => timeSmooth T w f z - f z) p (cylinderMeasure d T) :=
    htime_err.trans_lt (lt_top_iff_ne_top.mpr hEt)
  have htf_mem : MemLp (timeSmooth T w f) p (cylinderMeasure d T) :=
    (htf_sub_mem.add hf).ae_eq (Eventually.of_forall fun z => sub_add_cancel _ _)
  have htf_int : Integrable (timeSmooth T w f) (cylinderMeasure d T) := htf_mem.integrable hp
  let tf' := htf_meas.mk (timeSmooth T w f); let f' := hf.aestronglyMeasurable.mk f
  have htf'_meas : Measurable tf' := htf_meas.stronglyMeasurable_mk.measurable
  have hf'_meas : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have htf'_ae : timeSmooth T w f =ᵐ[cylinderMeasure d T] tf' := htf_meas.ae_eq_mk
  have hf'_ae : f =ᵐ[cylinderMeasure d T] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hκ_int : Integrable κ (torusMeasure d) :=
    hκ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rcases isCompact_univ.exists_bound_of_continuousOn hκ.continuousOn with ⟨Cκ, hCκ⟩
  have hpt : ∀ᵐ z ∂cylinderMeasure d T,
      ‖spaceTimeSmooth T w κ f z - f z‖ₑ ≤
        ∫⁻ y, ENNReal.ofReal (κ y) * ‖tf' (z.1, z.2 + y) - f' z‖ₑ ∂torusMeasure d := by
    filter_upwards [hf'_ae,
      Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod htf'_ae),
      Measure.quasiMeasurePreserving_fst.ae htf_int.prod_right_ae] with z hfz htfz htf_int_z
    have h_eq_y : ∀ᵐ y ∂torusMeasure d, timeSmooth T w f (z.1, z.2 + y) = tf' (z.1, z.2 + y) :=
      (measurePreserving_add_left (torusMeasure d) z.2).quasiMeasurePreserving.ae htfz
    have htf'_y_int : Integrable (fun y => tf' (z.1, z.2 + y)) (torusMeasure d) :=
      (((memLp_one_iff_integrable.mpr htf_int_z).comp_measurePreserving
        (measurePreserving_add_left (torusMeasure d) z.2)).integrable le_rfl).congr h_eq_y
    have h1 : Integrable (fun y => κ y * tf' (z.1, z.2 + y)) (torusMeasure d) :=
      htf'_y_int.bdd_mul (c := Cκ) hκ.aestronglyMeasurable
        (Eventually.of_forall fun y => hCκ y (mem_univ _))
    have h2 : Integrable (fun y => κ y * f' z) (torusMeasure d) := hκ_int.mul_const (f' z)
    have h_st : spaceTimeSmooth T w κ f z = ∫ y, κ y * tf' (z.1, z.2 + y) ∂torusMeasure d := by
      rw [spaceTimeSmooth_eq_torus_integral hw hκ hf_int z]
      refine integral_congr_ae ?_; filter_upwards [h_eq_y] with y hy; rw [hy]
    have h_fz : f z = ∫ y, κ y * f' z ∂torusMeasure d := by
      rw [hfz, integral_mul_const, hκ_one, one_mul]
    have h_sub : spaceTimeSmooth T w κ f z - f z =
        ∫ y, κ y * (tf' (z.1, z.2 + y) - f' z) ∂torusMeasure d := by
      rw [h_st, h_fz, ← integral_sub h1 h2]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    rw [h_sub]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
    rw [enorm_mul, Real.enorm_of_nonneg (hκ_nn y)]
  let G : (ℝ × UnitAddTorus (Fin d)) → UnitAddTorus (Fin d) → ℝ≥0∞ :=
    fun z y => ENNReal.ofReal (κ y) * ‖tf' (z.1, z.2 + y) - f' z‖ₑ
  have hG_meas : Measurable (Function.uncurry G) := by
    refine ((ENNReal.measurable_ofReal.comp hκ.measurable).comp measurable_snd).mul ?_
    exact ((htf'_meas.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).add measurable_snd))).sub
      (hf'_meas.comp measurable_fst)).enorm
  have hMink := AnalysisBase.Lp.lintegral_Lp_lintegral_le
    (μ := cylinderMeasure d T) (ν := torusMeasure d) hq hG_meas
  have h_inner (y : UnitAddTorus (Fin d)) :
      (∫⁻ z, (G z y) ^ p.toReal ∂cylinderMeasure d T) ^ (1 / p.toReal) ≤
        ENNReal.ofReal (κ y) * (E_t + E_x) := by
    have hΔ_meas : Measurable (fun z : ℝ × UnitAddTorus (Fin d) => tf' (z.1, z.2 + y) - f' z) :=
      (htf'_meas.comp (measurable_fst.prodMk (measurable_snd.add_const y))).sub hf'_meas
    have h_eq : (∫⁻ z, (G z y) ^ p.toReal ∂cylinderMeasure d T) ^ (1 / p.toReal) =
        ENNReal.ofReal (κ y) *
          eLpNorm (fun z => tf' (z.1, z.2 + y) - f' z) p (cylinderMeasure d T) := by
      have h_int : (∫⁻ z, (G z y) ^ p.toReal ∂cylinderMeasure d T) =
          ENNReal.ofReal (κ y) ^ p.toReal *
            ∫⁻ z, ‖tf' (z.1, z.2 + y) - f' z‖ₑ ^ p.toReal ∂cylinderMeasure d T := by
        rw [← lintegral_const_mul _ (hΔ_meas.enorm.pow_const _)]
        exact lintegral_congr fun z => ENNReal.mul_rpow_of_nonneg _ _ hq0.le
      rw [h_int, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le),
        ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one,
        eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hΔ_meas.aestronglyMeasurable]
    rw [h_eq]; by_cases hκy : κ y = 0
    · simp [hκy]
    · apply mul_le_mul_right
      have hmp_y : MeasurePreserving (fun z : ℝ × UnitAddTorus (Fin d) => (z.1, z.2 + y))
          (cylinderMeasure d T) (cylinderMeasure d T) :=
        (MeasurePreserving.id (volume.restrict (Ioo 0 T))).prod
          (measurePreserving_add_right (torusMeasure d) y)
      have h_ae : (fun z => tf' (z.1, z.2 + y) - f' z) =ᵐ[cylinderMeasure d T]
          (fun z => timeSmooth T w f (z.1, z.2 + y) - f (z.1, z.2 + y)) +
            (fun z => f (z.1, z.2 + y) - f z) := by
        filter_upwards [hmp_y.quasiMeasurePreserving.ae_eq_comp htf'_ae, hf'_ae] with z hz1 hz2
        change timeSmooth T w f (z.1, z.2 + y) = tf' (z.1, z.2 + y) at hz1
        change tf' (z.1, z.2 + y) - f' z =
          (timeSmooth T w f (z.1, z.2 + y) - f (z.1, z.2 + y)) + (f (z.1, z.2 + y) - f z)
        rw [← hz1, ← hz2]; ring
      rw [eLpNorm_congr_ae h_ae]
      refine (eLpNorm_add_le hp).trans (add_le_add ?_ (hspace_err y hκy))
      have hcomp := eLpNorm_comp_measurePreserving
        (p := p) (htf_meas.sub hf.aestronglyMeasurable) hmp_y
      exact hcomp.le.trans htime_err
  have h_sub_meas : AEStronglyMeasurable
      (fun z => spaceTimeSmooth T w κ f z - f z) (cylinderMeasure d T) :=
    (aestronglyMeasurable_spaceTimeSmooth hw hκ hf_int).sub hf.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top h_sub_meas]
  have hstep :
      (∫⁻ z, ‖spaceTimeSmooth T w κ f z - f z‖ₑ ^ p.toReal ∂cylinderMeasure d T) ^
          (1 / p.toReal) ≤
        (∫⁻ z, (∫⁻ y, G z y ∂torusMeasure d) ^ p.toReal ∂cylinderMeasure d T) ^
          (1 / p.toReal) := by
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (one_div_nonneg.mpr hq0.le)
    filter_upwards [hpt] with z hz; exact ENNReal.rpow_le_rpow hz hq0.le
  refine (hstep.trans hMink).trans ((lintegral_mono h_inner).trans_eq ?_)
  rw [lintegral_mul_const _ (hκ.measurable.ennreal_ofReal),
    ← ofReal_integral_eq_lintegral_ofReal hκ_int (Eventually.of_forall hκ_nn),
    hκ_one, ENNReal.ofReal_one, one_mul]

/-! ### Section 4: Rellich–Kondrachov compactness and strong-weak subsequence extraction -/

private theorem totallyBounded_valueMap_image {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {s : Set (SobolevGraph d T p)} (hs : Bornology.IsBounded s) :
    TotallyBounded (valueMap d T p '' s) := by
  have hp : 1 ≤ p := Fact.out; obtain ⟨R, hR0, hR⟩ := hs.exists_pos_norm_le
  have h_eLp_le (u : SobolevGraph d T p) (hu : u ∈ s) (k : Option (Option (Fin d))) :
      eLpNorm (u.1 k) p (cylinderMeasure d T) ≤ ENNReal.ofReal R := by
    have h1 : ‖u.1 k‖ ≤ R := (norm_le_pi_norm u.1 k).trans (hR u hu)
    rw [Lp.norm_def] at h1; rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (u.1 k))]
    exact ENNReal.ofReal_le_ofReal h1
  rw [Metric.totallyBounded_iff]; intro ε hε
  let ε' : ℝ := ε / 6; have hε'_pos : 0 < ε' := by positivity
  let θ : ℝ := min (1 / 2) (ε' / (2 * T * (R + 1)))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_le : θ ≤ 1 / 2 := min_le_left _ _
  let w := timeKernel T θ hT hθ_pos
  have hw_cont : Continuous (Function.uncurry w) := continuous_timeKernel hT hθ_pos
  have htime_u (u : SobolevGraph d T p) (hu : u ∈ s) :
      eLpNorm (fun z => timeSmooth T w (u.1 none) z - u.1 none z) p (cylinderMeasure d T) ≤
        ENNReal.ofReal ε' := by
    refine (eLpNorm_timeSmooth_sub_le hT hθ_pos hθ_le hp_top u).trans ?_
    refine (mul_le_mul_right (h_eLp_le u hu (some none)) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
    have hθ_bound : θ ≤ ε' / (2 * T * (R + 1)) := min_le_right _ _
    have h1 : 2 * θ * T * R ≤ 2 * (ε' / (2 * T * (R + 1))) * T * R :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_bound zero_le_two) hT.le) hR0.le
    have h2 : 2 * (ε' / (2 * T * (R + 1))) * T * R ≤ ε' := by
      rw [show 2 * (ε' / (2 * T * (R + 1))) * T * R =
        ε' * ((2 * T * R) / (2 * T * (R + 1))) by ring]
      have hle1 : (2 * T * R) / (2 * T * (R + 1)) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by nlinarith)
      nlinarith
    exact h1.trans h2
  let δ_x : ℝ := ε' / (((d : ℝ) + 1) * (((d : ℝ) + 1) * (R + 1)))
  have hδ_x_pos : 0 < δ_x := by positivity
  have h_nhds : torusQuotient d '' Metric.ball 0 δ_x ∈ 𝓝 (0 : UnitAddTorus (Fin d)) := by
    have h0 : torusQuotient d (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
      ext i; change ((0 : ℝ) : UnitAddCircle) = 0; rfl
    rw [← h0, ← (TorusDensity.torusQuotient_isOpenQuotientMap d).map_nhds_eq 0]
    exact Filter.image_mem_map (Metric.ball_mem_nhds 0 hδ_x_pos)
  obtain ⟨κ, hκ_cont, hκ_nn, hκ_one, hκ_supp⟩ := exists_torus_kernel h_nhds
  have hspace_u (u : SobolevGraph d T p) (hu : u ∈ s) (y : UnitAddTorus (Fin d)) (hκy : κ y ≠ 0) :
      eLpNorm (fun z => u.1 none (z.1, z.2 + y) - u.1 none z) p (cylinderMeasure d T) ≤
        ENNReal.ofReal ε' := by
    obtain ⟨h, hh_ball, rfl⟩ := hκ_supp y hκy
    rw [Metric.mem_ball, dist_zero_right] at hh_ball
    refine (eLpNorm_cylinder_space_translate_sub_le hp_top u h).trans ?_
    have hsum_le : (∑ i : Fin d, eLpNorm (u.1 (some (some i))) p (cylinderMeasure d T)) ≤
        (d : ℝ≥0∞) * ENNReal.ofReal R := by
      refine (Finset.sum_le_sum fun i _ => h_eLp_le u hu (some (some i))).trans_eq ?_
      simp [nsmul_eq_mul]
    refine (mul_le_mul_right hsum_le _).trans ?_
    have h_enorm : ‖h‖ₑ ≤ ENNReal.ofReal δ_x := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hh_ball.le
    refine (mul_le_mul_left (mul_le_mul_right h_enorm (d : ℝ≥0∞)) _).trans ?_
    rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (Nat.cast_nonneg d),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hd1 : (d : ℝ) ≤ (d : ℝ) + 1 := by linarith
    have hR1 : R ≤ R + 1 := by linarith
    have hprod : (d : ℝ) * δ_x * ((d : ℝ) * R) ≤
        ((d : ℝ) + 1) * δ_x * (((d : ℝ) + 1) * (R + 1)) := by
      have : (d : ℝ) * R ≤ ((d : ℝ) + 1) * (R + 1) :=
        mul_le_mul hd1 hR1 hR0.le (by positivity)
      have : (d : ℝ) * δ_x ≤ ((d : ℝ) + 1) * δ_x :=
        mul_le_mul_of_nonneg_right hd1 hδ_x_pos.le
      exact mul_le_mul this ‹(d : ℝ) * R ≤ ((d : ℝ) + 1) * (R + 1)› (by positivity) (by positivity)
    refine hprod.trans_eq ?_; dsimp [δ_x]
    have hne : ((d : ℝ) + 1) * (((d : ℝ) + 1) * (R + 1)) ≠ 0 := by positivity
    calc
      ((d : ℝ) + 1) * (ε' / (((d : ℝ) + 1) * (((d : ℝ) + 1) * (R + 1)))) *
          (((d : ℝ) + 1) * (R + 1))
          = (ε' / (((d : ℝ) + 1) * (((d : ℝ) + 1) * (R + 1)))) *
              (((d : ℝ) + 1) * (((d : ℝ) + 1) * (R + 1))) := by ring
      _ = ε' := div_mul_cancel₀ ε' hne
  have hst_u (u : SobolevGraph d T p) (hu : u ∈ s) :
      eLpNorm (fun z => spaceTimeSmooth T w κ (u.1 none) z - u.1 none z)
        p (cylinderMeasure d T) ≤ ENNReal.ofReal (2 * ε') := by
    refine (eLpNorm_spaceTimeSmooth_sub_le hp_top hw_cont hκ_cont hκ_nn hκ_one
      (Lp.memLp (u.1 none)) ENNReal.ofReal_ne_top (htime_u u hu) (hspace_u u hu)).trans_eq ?_
    rw [← ENNReal.ofReal_add hε'_pos.le hε'_pos.le, two_mul]
  obtain ⟨F, hF_sub, hF_finite, hF_net⟩ :=
    exists_finite_net_spaceTimeSmooth hw_cont hκ_cont hs hε'_pos
  refine ⟨valueMap d T p '' F, hF_finite.image _, ?_⟩
  rintro _ ⟨u, hu, rfl⟩; obtain ⟨v, hvF, h_uv⟩ := hF_net u hu; have hv_s : v ∈ s := hF_sub hvF
  refine Set.mem_iUnion₂.mpr ⟨valueMap d T p v, ⟨v, hvF, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, Lp.norm_def]
  have h_sub_ae : ⇑(valueMap d T p u - valueMap d T p v) =ᵐ[cylinderMeasure d T]
      fun z => u.1 none z - v.1 none z := Lp.coeFn_sub (u.1 none) (v.1 none)
  rw [eLpNorm_congr_ae h_sub_ae]
  let gu := spaceTimeSmooth T w κ (u.1 none); let gv := spaceTimeSmooth T w κ (v.1 none)
  have h_decomp : (fun z => u.1 none z - v.1 none z) =
      ((fun z => u.1 none z - gu z) + (fun z => gu z - gv z)) +
        (fun z => gv z - v.1 none z) := by ext z; simp only [Pi.add_apply]; ring
  have h_u_gu : eLpNorm (fun z => u.1 none z - gu z) p (cylinderMeasure d T) ≤
      ENNReal.ofReal (2 * ε') := by
    have h_neg : (fun z => u.1 none z - gu z) = -(fun z => gu z - u.1 none z) := by
      ext z; exact (neg_sub _ _).symm
    rw [h_neg, eLpNorm_neg]; exact hst_u u hu
  have h_total : eLpNorm (fun z => u.1 none z - v.1 none z) p (cylinderMeasure d T) ≤
      ENNReal.ofReal (5 * ε') := by
    rw [h_decomp]
    refine ((eLpNorm_add_le hp).trans (add_le_add (eLpNorm_add_le hp) le_rfl)).trans ?_
    refine (add_le_add (add_le_add h_u_gu h_uv) (hst_u v hv_s)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) hε'_pos.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have h_toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_total
  rw [ENNReal.toReal_ofReal (by positivity)] at h_toReal
  have h5 : 5 * ε' < ε := by dsimp [ε']; linarith
  exact h_toReal.trans_lt h5

/-- For `0 < T` and `1 ≤ p ≤ ∞`, the image of every bounded set in `SobolevGraph d T p` under
`valueMap d T p` has compact closure in `CylinderLp d T p`. -/
theorem cylinder_rellich_compact {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {s : Set (SobolevGraph d T p)} (hs : Bornology.IsBounded s) :
    IsCompact (closure (valueMap d T p '' s)) := by
  have htot : TotallyBounded (valueMap d T p '' s) := by
    rcases eq_or_ne p ⊤ with rfl | hp
    · exact totallyBounded_valueMap_image_top hT hs
    · exact totallyBounded_valueMap_image hT hp hs
  exact htot.closure.isCompact_of_isClosed isClosed_closure

/-- **Cylinder-Rellich-Subsequence.** For `0 < T` and `1 ≤ p ≤ ∞`, every bounded sequence in
`SobolevGraph d T p` admits a strictly increasing subsequence whose values under `valueMap d T p`
converge strongly in `CylinderLp d T p`. -/
theorem cylinder_rellich_subsequence {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : ℕ → SobolevGraph d T p}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (f : CylinderLp d T p) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => valueMap d T p (u (φ n))) atTop (𝓝 f) := by
  obtain ⟨f, -, φ, hφ, hf⟩ := (cylinder_rellich_compact hT hu).tendsto_subseq
    (fun n => subset_closure (mem_image_of_mem (valueMap d T p) (mem_range_self n)))
  exact ⟨f, φ, hφ, hf⟩

private theorem sobolevGraph_separableSpace_dual {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (StrongDual ℝ (SobolevGraph d T p)) := by
  have : IsSeparable (cylinderMeasure d T) := isSeparable_of_sigmaFinite (cylinderMeasure d T)
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (CylinderLp d T p)) :=
    AnalysisBase.Lp.separableSpace_dual_lp hp hp_top
  let E : Option (Option (Fin d)) → Type := fun _ => CylinderLp d T p
  let Φ : (∀ i, StrongDual ℝ (E i)) →L[ℝ] StrongDual ℝ (Jet d T p) :=
    ∑ i, ((ContinuousLinearMap.proj (R := ℝ) (φ := E) i).precomp ℝ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun i => StrongDual ℝ (E i)) i)
  have hΦ : Function.Surjective Φ := fun f =>
    ⟨fun i => f.comp (ContinuousLinearMap.single ℝ E i),
      ContinuousLinearMap.ext fun v => by
        simpa [Φ, Finset.sum_apply] using
          ContinuousLinearMap.sum_comp_single (R := ℝ) (φ := E) f v⟩
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (Jet d T p)) :=
    hΦ.denseRange.separableSpace Φ.continuous
  let Ψ : StrongDual ℝ (Jet d T p) →L[ℝ] StrongDual ℝ (SobolevGraph d T p) :=
    (weakGraph d T p).subtypeL.precomp ℝ
  have hΨ : Function.Surjective Ψ := fun g => by
    obtain ⟨f, hf, -⟩ := exists_extension_norm_eq (weakGraph d T p) g
    exact ⟨f, ContinuousLinearMap.ext hf⟩
  exact hΨ.denseRange.separableSpace Ψ.continuous

/-- **Cylinder-Rellich-Strong-Weak-Limit.** For `0 < T` and `1 < p < ∞`, every bounded sequence in
`SobolevGraph d T p` admits a limit `v : SobolevGraph d T p` and a strictly increasing subsequence
that converges weakly in `SobolevGraph d T p` to `v` and strongly in `CylinderLp d T p` on values to
`valueMap d T p v`. -/
theorem cylinder_rellich_strong_weak_limit {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {u : ℕ → SobolevGraph d T p}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (v : SobolevGraph d T p) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => valueMap d T p (u (φ n))) atTop (𝓝 (valueMap d T p v)) ∧
      ∀ F : StrongDual ℝ (SobolevGraph d T p),
        Tendsto (fun n => F (u (φ n))) atTop (𝓝 (F v)) := by
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (SobolevGraph d T p)) :=
    sobolevGraph_separableSpace_dual hp hp_top
  obtain ⟨v, φ₁, hφ₁, hweak⟩ :=
    AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto
      (sobolevGraph_reflexive d T p hp hp_top) hu
  have hc := cylinder_rellich_compact hT hu
  obtain ⟨f, -, φ₂, hφ₂, hstrong⟩ := hc.tendsto_subseq
    (fun n => subset_closure (mem_image_of_mem (valueMap d T p) (mem_range_self (φ₁ n))))
  have hfv : f = valueMap d T p v := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr; intro G
    exact tendsto_nhds_unique ((G.continuous.tendsto f).comp hstrong)
      ((hweak (G.comp (valueMap d T p))).comp hφ₂.tendsto_atTop)
  refine ⟨v, φ₁ ∘ φ₂, hφ₁.comp hφ₂, ?_, fun F => (hweak F).comp hφ₂.tendsto_atTop⟩
  simpa [Function.comp_def, hfv] using hstrong

end
end AnalysisBase.Sobolev
