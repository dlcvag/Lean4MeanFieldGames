/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.TorusLattice
import AnalysisBase.Sobolev.TorusW11

/-!
# Products and maxima in torus Sobolev spaces

This file proves the smooth-multiplier product rule (Evans, §5.2.3, Theorem 1(iv), p. 261),
the bounded Sobolev product rule (Evans–Gariepy, §4.2.2, Theorem 4.4(i), p. 153; Brezis,
§9.1, Proposition 9.4, p. 269), and the pointwise maximum formula (Evans–Gariepy, §4.2.2,
Theorem 4.4(iii), p. 153) for the torus Sobolev space `AnalysisBase.Sobolev.Torus.W1p d p`
with `1 ≤ p ≤ ∞`.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal ContDiff Convolution
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

open Torus (toW11 value_toW11 gradient_toW11)
open TorusLattice (memLp_bounded_mul tendsto_bounded_mul_fixed)

noncomputable section

private theorem tendsto_fixed_bounded_mul {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a : UnitAddTorus (Fin d) → ℝ} {C : ℝ}
    (ha : AEStronglyMeasurable a (torusMeasure d))
    (haC : ∀ᵐ x ∂torusMeasure d, ‖a x‖ ≤ C)
    {g : ℕ → Lp ℝ p (torusMeasure d)} {v : Lp ℝ p (torusMeasure d)}
    (hg : Tendsto g atTop (𝓝 v)) :
    Tendsto (fun n => (memLp_bounded_mul ha haC (g n)).toLp (fun x => a x * g n x))
      atTop (𝓝 ((memLp_bounded_mul ha haC v).toLp (fun x => a x * v x))) := by
  let A n := (memLp_bounded_mul ha haC (g n)).toLp (fun x => a x * g n x)
  let B := (memLp_bounded_mul ha haC v).toLp (fun x => a x * v x)
  have hnorm (n : ℕ) : ‖A n - B‖ ≤ C * ‖g n - v‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (A n) B,
      MemLp.coeFn_toLp (memLp_bounded_mul ha haC (g n)),
      MemLp.coeFn_toLp (memLp_bounded_mul ha haC v),
      Lp.coeFn_sub (g n) v, haC] with x hs hA hB hsub hx
    change A n x = a x * g n x at hA
    change B x = a x * v x at hB
    simp only [hs, hA, hB, hsub, Pi.sub_apply, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) hnorm
    (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hg).const_mul C)

private theorem ae_norm_le_toReal_eLpNorm_top {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f ⊤ (torusMeasure d)) :
    ∀ᵐ x ∂torusMeasure d, ‖f x‖ ≤ (eLpNorm f ⊤ (torusMeasure d)).toReal := by
  simpa only [toReal_eLpNorm] using ae_le_lpNorm_exponent_top hf

private def mulSmoothPeriodic {d : ℕ} (φ ψ : SmoothPeriodic d) : SmoothPeriodic d where
  toFun x := φ x * ψ x
  smooth := φ.smooth.mul ψ.smooth
  periodic k x := by
    dsimp only
    rw [φ.periodic k x, ψ.periodic k x]

private theorem mulSmoothPeriodic_toTorus {d : ℕ} (φ ψ : SmoothPeriodic d)
    (x : UnitAddTorus (Fin d)) :
    (mulSmoothPeriodic φ ψ).toTorus x = φ.toTorus x * ψ.toTorus x :=
  rfl

private theorem mulSmoothPeriodic_derivToTorus {d : ℕ} (φ ψ : SmoothPeriodic d)
    (i : Fin d) (x : UnitAddTorus (Fin d)) :
    (mulSmoothPeriodic φ ψ).derivToTorus i x =
      φ.derivToTorus i x * ψ.toTorus x + φ.toTorus x * ψ.derivToTorus i x := by
  change partialDeriv i (fun y => φ y * ψ y) (torusSection d x) =
    partialDeriv i φ (torusSection d x) * ψ (torusSection d x) +
      φ (torusSection d x) * partialDeriv i ψ (torusSection d x)
  unfold partialDeriv
  rw [fderiv_fun_mul (φ.smooth.differentiable (by decide) _)
    (ψ.smooth.differentiable (by decide) _)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem memLp_smooth_mul_value {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Torus.W1p d p) (φ : SmoothPeriodic d) :
    MemLp (fun x => φ.toTorus x * Torus.value u x) p (torusMeasure d) :=
  memLp_bounded_mul φ.toTorus_memLp_top.aestronglyMeasurable
    (ae_norm_le_toReal_eLpNorm_top φ.toTorus_memLp_top) (Torus.value u)

private theorem memLp_smooth_mul_gradient {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Torus.W1p d p) (φ : SmoothPeriodic d) (i : Fin d) :
    MemLp (fun x => φ.toTorus x * Torus.gradient i u x +
        Torus.value u x * φ.derivToTorus i x)
      p (torusMeasure d) := by
  have h1 : MemLp (fun x => φ.toTorus x * Torus.gradient i u x) p (torusMeasure d) :=
    memLp_bounded_mul φ.toTorus_memLp_top.aestronglyMeasurable
      (ae_norm_le_toReal_eLpNorm_top φ.toTorus_memLp_top) (Torus.gradient i u)
  have h2_comm : MemLp (fun x => φ.derivToTorus i x * Torus.value u x) p (torusMeasure d) :=
    memLp_bounded_mul (φ.derivToTorus_memLp_top i).aestronglyMeasurable
      (ae_norm_le_toReal_eLpNorm_top (φ.derivToTorus_memLp_top i)) (Torus.value u)
  have h2 : MemLp (fun x => Torus.value u x * φ.derivToTorus i x) p (torusMeasure d) := by
    convert h2_comm using 1
    ext x
    exact mul_comm _ _
  exact h1.add h2

private theorem hasWeakDeriv_smooth_multiplier {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Torus.W1p d p) (φ : SmoothPeriodic d) (i : Fin d) :
    HasWeakDeriv i (fun x => φ.toTorus x * Torus.value u x)
      (fun x => φ.toTorus x * Torus.gradient i u x +
        Torus.value u x * φ.derivToTorus i x) := by
  apply Torus.hasWeakDeriv_of_integral_eq
    ((memLp_smooth_mul_value u φ).integrable (Fact.out : 1 ≤ p))
    ((memLp_smooth_mul_gradient u φ i).integrable (Fact.out : 1 ≤ p))
  intro ψ
  have h := (Torus.hasWeakDeriv u i).integral_eq (mulSmoothPeriodic φ ψ)
  simp_rw [mulSmoothPeriodic_toTorus, mulSmoothPeriodic_derivToTorus] at h
  have h1 : MemLp (fun x => φ.toTorus x * Torus.gradient i u x) p (torusMeasure d) :=
    memLp_bounded_mul φ.toTorus_memLp_top.aestronglyMeasurable
      (ae_norm_le_toReal_eLpNorm_top φ.toTorus_memLp_top) (Torus.gradient i u)
  have h2_comm : MemLp (fun x => φ.derivToTorus i x * Torus.value u x) p (torusMeasure d) :=
    memLp_bounded_mul (φ.derivToTorus_memLp_top i).aestronglyMeasurable
      (ae_norm_le_toReal_eLpNorm_top (φ.derivToTorus_memLp_top i)) (Torus.value u)
  have h2 : MemLp (fun x => Torus.value u x * φ.derivToTorus i x) p (torusMeasure d) := by
    convert h2_comm using 1
    ext x
    exact mul_comm _ _
  have hint_g1 : Integrable
      (fun x => φ.toTorus x * Torus.gradient i u x * ψ.toTorus x) (torusMeasure d) :=
    (h1.integrable (Fact.out : 1 ≤ p)).mul_of_top_left ψ.toTorus_memLp_top
  have hint_g2 : Integrable
      (fun x => Torus.value u x * φ.derivToTorus i x * ψ.toTorus x) (torusMeasure d) :=
    (h2.integrable (Fact.out : 1 ≤ p)).mul_of_top_left ψ.toTorus_memLp_top
  have hint_f : Integrable
      (fun x => φ.toTorus x * Torus.value u x * ψ.derivToTorus i x) (torusMeasure d) :=
    ((memLp_smooth_mul_value u φ).integrable (Fact.out : 1 ≤ p)).mul_of_top_left
      (ψ.derivToTorus_memLp_top i)
  have hlhs_eq :
      (∫ x, Torus.gradient i u x * (φ.toTorus x * ψ.toTorus x) ∂torusMeasure d) =
        ∫ x, φ.toTorus x * Torus.gradient i u x * ψ.toTorus x ∂torusMeasure d := by
    congr 1; ext x; ring
  have hrhs_eq :
      (∫ x, Torus.value u x *
          (φ.derivToTorus i x * ψ.toTorus x + φ.toTorus x * ψ.derivToTorus i x)
          ∂torusMeasure d) =
        (∫ x, Torus.value u x * φ.derivToTorus i x * ψ.toTorus x ∂torusMeasure d) +
          ∫ x, φ.toTorus x * Torus.value u x * ψ.derivToTorus i x ∂torusMeasure d := by
    have hcongr :
        (fun x => Torus.value u x *
            (φ.derivToTorus i x * ψ.toTorus x + φ.toTorus x * ψ.derivToTorus i x)) =
          (fun x => Torus.value u x * φ.derivToTorus i x * ψ.toTorus x +
            φ.toTorus x * Torus.value u x * ψ.derivToTorus i x) := by
      ext x; ring
    rw [hcongr, integral_add hint_g2 hint_f]
  have hgoal_lhs :
      (∫ x, (φ.toTorus x * Torus.gradient i u x +
            Torus.value u x * φ.derivToTorus i x) * ψ.toTorus x ∂torusMeasure d) =
        (∫ x, φ.toTorus x * Torus.gradient i u x * ψ.toTorus x ∂torusMeasure d) +
          ∫ x, Torus.value u x * φ.derivToTorus i x * ψ.toTorus x ∂torusMeasure d := by
    simp_rw [add_mul]
    exact integral_add hint_g1 hint_g2
  rw [hlhs_eq, hrhs_eq] at h
  rw [hgoal_lhs]
  linarith

/-- Multiply a Sobolev element on the torus by a smooth periodic function. -/
def mulSmooth {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Torus.W1p d p) (φ : SmoothPeriodic d) : Torus.W1p d p :=
  Torus.ofWeakGradient (fun x => φ.toTorus x * Torus.value u x)
    (fun i x => φ.toTorus x * Torus.gradient i u x + Torus.value u x * φ.derivToTorus i x)
    (memLp_smooth_mul_value u φ) (memLp_smooth_mul_gradient u φ)
    (hasWeakDeriv_smooth_multiplier u φ)

/-- The smooth-multiplier product has the pointwise product representative. -/
theorem value_mulSmooth {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Torus.W1p d p) (φ : SmoothPeriodic d) :
    Torus.value (mulSmooth u φ) =ᵐ[torusMeasure d]
      fun x => φ.toTorus x * Torus.value u x :=
  MemLp.coeFn_toLp (memLp_smooth_mul_value u φ)

/-- Coordinate weak derivatives of a smooth-multiplier product satisfy Leibniz's rule. -/
theorem gradient_mulSmooth {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Torus.W1p d p) (φ : SmoothPeriodic d) (i : Fin d) :
    Torus.gradient i (mulSmooth u φ) =ᵐ[torusMeasure d]
      fun x => φ.toTorus x * Torus.gradient i u x +
        Torus.value u x * φ.derivToTorus i x :=
  MemLp.coeFn_toLp (memLp_smooth_mul_gradient u φ i)

/-- Smooth periodic multipliers preserve `W¹,ᵖ(𝕋ᵈ)` and satisfy Leibniz's formula
(Evans, §5.2.3, Theorem 1(iv), p. 261). -/
theorem torus_sobolev_smooth_multiplier {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Torus.W1p d p) (φ : SmoothPeriodic d) :
    ∃ w : Torus.W1p d p,
      (Torus.value w =ᵐ[torusMeasure d] fun x => φ.toTorus x * Torus.value u x) ∧
        ∀ i : Fin d,
          Torus.gradient i w =ᵐ[torusMeasure d]
            fun x => φ.toTorus x * Torus.gradient i u x +
              Torus.value u x * φ.derivToTorus i x :=
  ⟨mulSmooth u φ, value_mulSmooth u φ, gradient_mulSmooth u φ⟩

private instance torusMeasure_isNegInvariant (d : ℕ) : (torusMeasure d).IsNegInvariant := by
  constructor
  exact (measurePreserving_pi (fun _ : Fin d => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle)
    (fun _ => Measure.measurePreserving_neg AddCircle.haarAddCircle)).map_eq

private theorem norm_smoothConvolution_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : Lp ℝ p (torusMeasure d)} (hu : MemLp u ⊤ (torusMeasure d)) (n : ℕ)
    (x : UnitAddTorus (Fin d)) :
    ‖(TorusDensity.smoothConvolution
        (TorusDensity.torusSmoothKernel d n) u).toTorus x‖ ≤
      (eLpNorm u ⊤ (torusMeasure d)).toReal := by
  let κ := TorusDensity.torusSmoothKernel d n
  let M := (eLpNorm u ⊤ (torusMeasure d)).toReal
  obtain ⟨hκ_nonneg, hκ_int⟩ := TorusDensity.torusSmoothKernel_properties d n
  have heq : (TorusDensity.smoothConvolution κ u).toTorus x =
      ∫ a, κ.toTorus a * u (x - a) ∂torusMeasure d := by
    change (κ.toTorus ⋆[ContinuousLinearMap.lsmul ℝ ℝ, torusMeasure d]
      (u : _ → ℝ)) (torusQuotient d (torusSection d x)) = _
    rw [show torusQuotient d (torusSection d x) = x from (cellEquiv d).symm_apply_apply x]
    rfl
  rw [heq]
  have hmp : MeasurePreserving (fun a : UnitAddTorus (Fin d) => x - a)
      (torusMeasure d) (torusMeasure d) := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_left (torusMeasure d) x).comp
        (Measure.measurePreserving_neg (torusMeasure d))
  have hae_shift : ∀ᵐ a ∂torusMeasure d, ‖u (x - a)‖ ≤ M :=
    hmp.quasiMeasurePreserving.ae (ae_norm_le_toReal_eLpNorm_top hu)
  have hκ_cont : Continuous κ.toTorus := TorusDensity.continuous_toTorus κ
  have hκ_integrable : Integrable (fun a => κ.toTorus a * M) (torusMeasure d) :=
    (hκ_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).mul_const M
  have hbound : ‖∫ a, κ.toTorus a * u (x - a) ∂torusMeasure d‖ ≤
      ∫ a, κ.toTorus a * M ∂torusMeasure d := by
    refine norm_integral_le_of_norm_le hκ_integrable ?_
    filter_upwards [hae_shift] with a ha
    rw [norm_mul, Real.norm_of_nonneg (hκ_nonneg a)]
    exact mul_le_mul_of_nonneg_left ha (hκ_nonneg a)
  rw [integral_mul_const, hκ_int, one_mul] at hbound
  exact hbound

private theorem hasWeakDeriv_bounded_product_finite {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u v : Torus.W1p d p)
    (hu : MemLp (Torus.value u) ⊤ (torusMeasure d))
    (hv : MemLp (Torus.value v) ⊤ (torusMeasure d)) (i : Fin d) :
    HasWeakDeriv i (fun x => Torus.value u x * Torus.value v x)
      (fun x => Torus.value u x * Torus.gradient i v x +
        Torus.value v x * Torus.gradient i u x) := by
  let φ n := TorusDensity.smoothConvolution (TorusDensity.torusSmoothKernel d n) (Torus.value v)
  let V n := Torus.ofSmooth p (φ n)
  have hV : Tendsto V atTop (𝓝 v) := TorusDensity.smoothApproximation_tendsto hp v
  have hV_val := Torus.value.continuous.tendsto v |>.comp hV
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hV_val).exists_seq_tendsto_ae
  let M_u := (eLpNorm (Torus.value u) ⊤ (torusMeasure d)).toReal
  let M_v := (eLpNorm (Torus.value v) ⊤ (torusMeasure d)).toReal
  have ha_meas (k : ℕ) : AEStronglyMeasurable (φ (ns k)).toTorus (torusMeasure d) :=
    (TorusDensity.continuous_toTorus (φ (ns k))).aestronglyMeasurable
  have hb_meas : AEStronglyMeasurable (Torus.value v) (torusMeasure d) :=
    Lp.aestronglyMeasurable (Torus.value v)
  have ha_bound (k : ℕ) : ∀ᵐ x ∂torusMeasure d, ‖(φ (ns k)).toTorus x‖ ≤ M_v :=
    Eventually.of_forall (norm_smoothConvolution_le hv (ns k))
  have hb_bound : ∀ᵐ x ∂torusMeasure d, ‖Torus.value v x‖ ≤ M_v :=
    ae_norm_le_toReal_eLpNorm_top hv
  have hu_meas : AEStronglyMeasurable (Torus.value u) (torusMeasure d) :=
    Lp.aestronglyMeasurable (Torus.value u)
  have hu_bound : ∀ᵐ x ∂torusMeasure d, ‖Torus.value u x‖ ≤ M_u :=
    ae_norm_le_toReal_eLpNorm_top hu
  have hae_φ : ∀ᵐ x ∂torusMeasure d,
      Tendsto (fun k => (φ (ns k)).toTorus x) atTop (𝓝 (Torus.value v x)) := by
    have hall : ∀ᵐ x ∂torusMeasure d, ∀ k,
        Torus.value (V (ns k)) x = (φ (ns k)).toTorus x :=
      ae_all_iff.mpr fun k => Torus.value_ofSmooth p (φ (ns k))
    filter_upwards [hae, hall] with x hx hφx
    exact hx.congr (fun k => hφx k)
  let W k := mulSmooth u (φ (ns k))
  let w_val := (memLp_bounded_mul hb_meas hb_bound (Torus.value u)).toLp
    (fun x => Torus.value v x * Torus.value u x)
  let w_grad j :=
    (memLp_bounded_mul hb_meas hb_bound (Torus.gradient j u)).toLp
      (fun x => Torus.value v x * Torus.gradient j u x) +
    (memLp_bounded_mul hu_meas hu_bound (Torus.gradient j v)).toLp
      (fun x => Torus.value u x * Torus.gradient j v x)
  have hW_val (k : ℕ) : Torus.value (W k) =
      (memLp_bounded_mul (ha_meas k) (ha_bound k) (Torus.value u)).toLp
        (fun x => (φ (ns k)).toTorus x * Torus.value u x) := by
    apply Lp.ext
    exact (value_mulSmooth u (φ (ns k))).trans
      (MemLp.coeFn_toLp (memLp_bounded_mul (ha_meas k) (ha_bound k) (Torus.value u))).symm
  have hW_grad (k : ℕ) (j : Fin d) : Torus.gradient j (W k) =
      (memLp_bounded_mul (ha_meas k) (ha_bound k) (Torus.gradient j u)).toLp
        (fun x => (φ (ns k)).toTorus x * Torus.gradient j u x) +
      (memLp_bounded_mul hu_meas hu_bound (Torus.gradient j (V (ns k)))).toLp
        (fun x => Torus.value u x * Torus.gradient j (V (ns k)) x) := by
    apply Lp.ext
    filter_upwards [gradient_mulSmooth u (φ (ns k)) j,
      Lp.coeFn_add
        ((memLp_bounded_mul (ha_meas k) (ha_bound k) (Torus.gradient j u)).toLp
          (fun x => (φ (ns k)).toTorus x * Torus.gradient j u x))
        ((memLp_bounded_mul hu_meas hu_bound (Torus.gradient j (V (ns k)))).toLp
          (fun x => Torus.value u x * Torus.gradient j (V (ns k)) x)),
      MemLp.coeFn_toLp (memLp_bounded_mul (ha_meas k) (ha_bound k) (Torus.gradient j u)),
      MemLp.coeFn_toLp (memLp_bounded_mul hu_meas hu_bound (Torus.gradient j (V (ns k)))),
      Torus.gradient_ofSmooth p (φ (ns k)) j] with x hW hadd h1 h2 hgV
    change _ = (φ (ns k)).toTorus x * Torus.gradient j u x at h1
    change _ = Torus.value u x * Torus.gradient j (V (ns k)) x at h2
    change Torus.gradient j (V (ns k)) x = (φ (ns k)).derivToTorus j x at hgV
    rw [hW, hadd, Pi.add_apply, h1, h2, hgV]
  have hv_lim : Tendsto (fun k => Torus.value (W k)) atTop (𝓝 w_val) := by
    simp_rw [hW_val]
    exact tendsto_bounded_mul_fixed hp ha_meas hb_meas ha_bound hb_bound hae_φ (Torus.value u)
  have hg_lim (j : Fin d) : Tendsto (fun k => Torus.gradient j (W k)) atTop (𝓝 (w_grad j)) := by
    simp_rw [hW_grad _ j]
    have h1 := tendsto_bounded_mul_fixed hp ha_meas hb_meas ha_bound hb_bound hae_φ
      (Torus.gradient j u)
    have h2 := tendsto_fixed_bounded_mul hu_meas hu_bound
      ((Torus.gradient j).continuous.tendsto v |>.comp (hV.comp hns.tendsto_atTop))
    exact h1.add h2
  have hmem : (w_val, w_grad) ∈ Torus.weakGradientGraph d p :=
    (Torus.weakGradientGraph_closed d p).mem_of_tendsto
      (hv_lim.prodMk_nhds (tendsto_pi_nhds.mpr hg_lim))
      (Eventually.of_forall fun k => (W k).property)
  have hw := (Torus.mem_weakGradientGraph_iff (w_val, w_grad)).mp hmem i
  have hw_val_ae : (w_val : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      fun x => Torus.value u x * Torus.value v x := by
    filter_upwards [MemLp.coeFn_toLp (memLp_bounded_mul hb_meas hb_bound (Torus.value u))]
      with x hx
    change w_val x = Torus.value v x * Torus.value u x at hx
    exact hx.trans (mul_comm _ _)
  have hw_grad_ae : (w_grad i : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      fun x => Torus.value u x * Torus.gradient i v x +
        Torus.value v x * Torus.gradient i u x := by
    filter_upwards [Lp.coeFn_add
        ((memLp_bounded_mul hb_meas hb_bound (Torus.gradient i u)).toLp
          (fun x => Torus.value v x * Torus.gradient i u x))
        ((memLp_bounded_mul hu_meas hu_bound (Torus.gradient i v)).toLp
          (fun x => Torus.value u x * Torus.gradient i v x)),
      MemLp.coeFn_toLp (memLp_bounded_mul hb_meas hb_bound (Torus.gradient i u)),
      MemLp.coeFn_toLp (memLp_bounded_mul hu_meas hu_bound (Torus.gradient i v))]
      with x hadd h1 h2
    change _ = Torus.value v x * Torus.gradient i u x at h1
    change _ = Torus.value u x * Torus.gradient i v x at h2
    rw [hadd, Pi.add_apply, h1, h2, add_comm]
  exact (hasWeakDeriv_congr hw_val_ae hw_grad_ae).mp hw

/-- The bounded product rule for every `1 ≤ p ≤ ∞`: the torus has finite measure, so `u` and
`v` lie in `W¹,¹(𝕋ᵈ)`, and the weak derivative identity transfers from the `p = 1` case. -/
private theorem hasWeakDeriv_bounded_product {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : Torus.W1p d p)
    (hu : MemLp (Torus.value u) ⊤ (torusMeasure d))
    (hv : MemLp (Torus.value v) ⊤ (torusMeasure d)) (i : Fin d) :
    HasWeakDeriv i (fun x => Torus.value u x * Torus.value v x)
      (fun x => Torus.value u x * Torus.gradient i v x +
        Torus.value v x * Torus.gradient i u x) := by
  have hw := hasWeakDeriv_bounded_product_finite ENNReal.one_ne_top (toW11 u) (toW11 v)
    (hu.ae_eq (value_toW11 u).symm) (hv.ae_eq (value_toW11 v).symm) i
  have hval : (fun x => Torus.value (toW11 u) x * Torus.value (toW11 v) x) =ᵐ[torusMeasure d]
      fun x => Torus.value u x * Torus.value v x := by
    filter_upwards [value_toW11 u, value_toW11 v] with x hux hvx
    rw [hux, hvx]
  have hgrad : (fun x => Torus.value (toW11 u) x * Torus.gradient i (toW11 v) x +
        Torus.value (toW11 v) x * Torus.gradient i (toW11 u) x) =ᵐ[torusMeasure d]
      fun x => Torus.value u x * Torus.gradient i v x +
        Torus.value v x * Torus.gradient i u x := by
    filter_upwards [value_toW11 u, value_toW11 v, gradient_toW11 u i, gradient_toW11 v i]
      with x hux hvx hgu hgv
    rw [hux, hvx, hgu, hgv]
  exact (hasWeakDeriv_congr hval hgrad).mp hw

private theorem memLp_bounded_product_top {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : Torus.W1p d p)
    (hu : MemLp (Torus.value u) ⊤ (torusMeasure d))
    (hv : MemLp (Torus.value v) ⊤ (torusMeasure d)) :
    MemLp (fun x => Torus.value u x * Torus.value v x) ⊤ (torusMeasure d) := by
  refine memLp_top_of_bound
    ((Lp.aestronglyMeasurable (Torus.value u)).mul (Lp.aestronglyMeasurable (Torus.value v)))
    ((eLpNorm (Torus.value u) ⊤ (torusMeasure d)).toReal *
      (eLpNorm (Torus.value v) ⊤ (torusMeasure d)).toReal) ?_
  filter_upwards [ae_norm_le_toReal_eLpNorm_top hu, ae_norm_le_toReal_eLpNorm_top hv]
    with x hux hvx
  rw [norm_mul]
  exact mul_le_mul hux hvx (norm_nonneg _) ENNReal.toReal_nonneg

private theorem memLp_bounded_product_value {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : Torus.W1p d p)
    (hu : MemLp (Torus.value u) ⊤ (torusMeasure d)) :
    MemLp (fun x => Torus.value u x * Torus.value v x) p (torusMeasure d) :=
  memLp_bounded_mul (Lp.aestronglyMeasurable (Torus.value u))
    (ae_norm_le_toReal_eLpNorm_top hu) (Torus.value v)

private theorem memLp_bounded_product_gradient {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : Torus.W1p d p)
    (hu : MemLp (Torus.value u) ⊤ (torusMeasure d))
    (hv : MemLp (Torus.value v) ⊤ (torusMeasure d)) (i : Fin d) :
    MemLp (fun x => Torus.value u x * Torus.gradient i v x +
        Torus.value v x * Torus.gradient i u x)
      p (torusMeasure d) :=
  (memLp_bounded_mul (Lp.aestronglyMeasurable (Torus.value u))
    (ae_norm_le_toReal_eLpNorm_top hu) (Torus.gradient i v)).add
  (memLp_bounded_mul (Lp.aestronglyMeasurable (Torus.value v))
    (ae_norm_le_toReal_eLpNorm_top hv) (Torus.gradient i u))

/-- Pointwise product of two essentially bounded Sobolev functions on the torus. -/
def mulBounded {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : Torus.W1p d p)
    (hu : MemLp (Torus.value u) ⊤ (torusMeasure d))
    (hv : MemLp (Torus.value v) ⊤ (torusMeasure d)) : Torus.W1p d p :=
  Torus.ofWeakGradient (fun x => Torus.value u x * Torus.value v x)
    (fun i x => Torus.value u x * Torus.gradient i v x +
      Torus.value v x * Torus.gradient i u x)
    (memLp_bounded_product_value u v hu) (memLp_bounded_product_gradient u v hu hv)
    (hasWeakDeriv_bounded_product u v hu hv)

/-- The bounded Sobolev product has the pointwise product representative. -/
theorem value_mulBounded {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : Torus.W1p d p)
    (hu : MemLp (Torus.value u) ⊤ (torusMeasure d))
    (hv : MemLp (Torus.value v) ⊤ (torusMeasure d)) :
    Torus.value (mulBounded u v hu hv) =ᵐ[torusMeasure d]
      fun x => Torus.value u x * Torus.value v x :=
  MemLp.coeFn_toLp (memLp_bounded_product_value u v hu)

/-- Coordinate weak derivatives of the bounded Sobolev product satisfy the product rule. -/
theorem gradient_mulBounded {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : Torus.W1p d p)
    (hu : MemLp (Torus.value u) ⊤ (torusMeasure d))
    (hv : MemLp (Torus.value v) ⊤ (torusMeasure d)) (i : Fin d) :
    Torus.gradient i (mulBounded u v hu hv) =ᵐ[torusMeasure d]
      fun x => Torus.value u x * Torus.gradient i v x +
        Torus.value v x * Torus.gradient i u x :=
  MemLp.coeFn_toLp (memLp_bounded_product_gradient u v hu hv i)

/-- The product of two essentially bounded elements of `W¹,ᵖ(𝕋ᵈ)` (`1 ≤ p ≤ ∞`) belongs to
`W¹,ᵖ(𝕋ᵈ) ∩ L^∞(𝕋ᵈ)` and satisfies the product rule almost everywhere (Evans–Gariepy, §4.2.2,
Theorem 4.4(i), p. 153; Brezis, §9.1, Proposition 9.4, p. 269). -/
theorem torus_sobolev_bounded_product {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : Torus.W1p d p)
    (hu : MemLp (Torus.value u) ⊤ (torusMeasure d))
    (hv : MemLp (Torus.value v) ⊤ (torusMeasure d)) :
    ∃ w : Torus.W1p d p,
      MemLp (Torus.value w) ⊤ (torusMeasure d) ∧
        (Torus.value w =ᵐ[torusMeasure d] fun x => Torus.value u x * Torus.value v x) ∧
          ∀ i : Fin d,
            Torus.gradient i w =ᵐ[torusMeasure d]
              fun x => Torus.value u x * Torus.gradient i v x +
                Torus.value v x * Torus.gradient i u x :=
  ⟨mulBounded u v hu hv,
    (memLp_bounded_product_top u v hu hv).ae_eq (value_mulBounded u v hu hv).symm,
    value_mulBounded u v hu hv,
    gradient_mulBounded u v hu hv⟩

/-- Pointwise maximum of two Sobolev elements on the torus, defined via `-inf (-u) (-v)`. -/
def sup {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u v : Torus.W1p d p) : Torus.W1p d p :=
  -TorusLattice.inf (-u) (-v)

/-- The Sobolev maximum has the pointwise maximum representative. -/
theorem value_sup {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : Torus.W1p d p) :
    Torus.value (sup u v) =ᵐ[torusMeasure d]
      fun x => max (Torus.value u x) (Torus.value v x) := by
  simp only [sup, map_neg]
  filter_upwards [Lp.coeFn_neg (Torus.value (TorusLattice.inf (-u) (-v))),
    TorusLattice.value_inf (-u) (-v),
    Lp.coeFn_neg (Torus.value u), Lp.coeFn_neg (Torus.value v)] with x hneg hinf hu hv
  simp only [map_neg] at hinf
  simp only [Pi.neg_apply] at hneg hu hv
  rw [hneg, hinf, hu, hv, min_neg_neg, neg_neg]

/-- The Sobolev maximum uses `∂ᵢu` where `v ≤ u` and `∂ᵢv` where `u < v`. -/
theorem gradient_sup {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : Torus.W1p d p) (i : Fin d) :
    Torus.gradient i (sup u v) =ᵐ[torusMeasure d] fun x =>
      if Torus.value v x ≤ Torus.value u x then
        Torus.gradient i u x else Torus.gradient i v x := by
  simp only [sup, map_neg]
  filter_upwards [Lp.coeFn_neg (Torus.gradient i (TorusLattice.inf (-u) (-v))),
    TorusLattice.gradient_inf (-u) (-v) i,
    Lp.coeFn_neg (Torus.value u), Lp.coeFn_neg (Torus.value v),
    Lp.coeFn_neg (Torus.gradient i u), Lp.coeFn_neg (Torus.gradient i v)]
    with x hneg hinf hu hv hgu hgv
  simp only [map_neg] at hinf
  simp only [Pi.neg_apply] at hneg hu hv hgu hgv
  rw [hneg, hinf, hu, hv, hgu, hgv]
  by_cases h : Torus.value v x ≤ Torus.value u x
  · have hnot : ¬ (-Torus.value v x < -Torus.value u x) := by linarith
    simp [h, hnot]
  · have hlt : -Torus.value v x < -Torus.value u x := by linarith
    simp [h, hlt]

/-- Pointwise maximum of two elements of `W¹,ᵖ(𝕋ᵈ)` (`1 ≤ p ≤ ∞`), adapted from Evans–Gariepy,
§4.2.2, Theorem 4.4(iii), p. 153. -/
theorem torus_sobolev_max {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : Torus.W1p d p) :
    ∃ w : Torus.W1p d p,
      (Torus.value w =ᵐ[torusMeasure d] fun x => max (Torus.value u x) (Torus.value v x)) ∧
        ∀ i : Fin d,
          Torus.gradient i w =ᵐ[torusMeasure d]
            fun x => if Torus.value v x ≤ Torus.value u x then
              Torus.gradient i u x else Torus.gradient i v x :=
  ⟨sup u v, value_sup u v, gradient_sup u v⟩

end

end AnalysisBase.Sobolev
