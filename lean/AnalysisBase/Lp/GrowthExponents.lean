/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Mixed growth exponents for MFG nonlinearities

These estimates implement L1–L3 of the Gomes–Üçer early-route plan, from
`GomesUcer2026/main.tex`, lines 615–616, 1472–1479 and 1497. They use Mathlib's
native real powers and Hölder inequality and do not require a finite measure.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace AnalysisBase.Lp

private lemma memLp_norm_rpow_real
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}
    {p r : ℝ} {f : Ω → E} (hf : MemLp f (ENNReal.ofReal p) μ) (hr : 0 < r) :
    MemLp (fun z => ‖f z‖ ^ r) (ENNReal.ofReal (p / r)) μ := by
  simpa only [ENNReal.toReal_ofReal hr.le, ← ENNReal.ofReal_div_of_pos hr]
    using hf.norm_rpow_div (ENNReal.ofReal r)

private lemma memLp_hamiltonian_majorant
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}
    {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    {p : Ω → E} {m V : Ω → ℝ}
    (hp : MemLp p (ENNReal.ofReal (a * (b / (b - 1)))) μ)
    (hm : MemLp m (ENNReal.ofReal b) μ)
    (hV : MemLp V (ENNReal.ofReal (b / (b - 1))) μ) :
    MemLp (fun z => ‖p z‖ ^ a + |m z| ^ (b - 1) + |V z|)
      (ENNReal.ofReal (b / (b - 1))) μ := by
  have ha0 : 0 < a := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have hp' := memLp_norm_rpow_real hp ha0
  rw [mul_div_cancel_left₀ _ ha0.ne'] at hp'
  have hm' := memLp_norm_rpow_real hm hb1
  simpa only [Real.norm_eq_abs, Pi.add_def] using (hp'.add hm').add hV.norm

private lemma memLp_drift_majorant
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}
    {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    {p : Ω → E} {m V : Ω → ℝ}
    (hp : MemLp p (ENNReal.ofReal (a * (b / (b - 1)))) μ)
    (hm : MemLp m (ENNReal.ofReal b) μ)
    (hV : MemLp V (ENNReal.ofReal (b / (b - 1))) μ) :
    MemLp (fun z => ‖p z‖ ^ (a - 1) +
      |m z| ^ ((a - 1) / a * (b - 1)) + |V z| ^ ((a - 1) / a))
      (ENNReal.ofReal (a * (b / (b - 1)) / (a - 1))) μ := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have hp' := memLp_norm_rpow_real hp ha1
  have hm' := memLp_norm_rpow_real hm (mul_pos (div_pos ha1 ha0) hb1)
  have hV' := memLp_norm_rpow_real hV (div_pos ha1 ha0)
  have hm_exp : b / ((a - 1) / a * (b - 1)) =
      a * (b / (b - 1)) / (a - 1) := by field_simp
  have hV_exp : (b / (b - 1)) / ((a - 1) / a) =
      a * (b / (b - 1)) / (a - 1) := by field_simp
  rw [hm_exp] at hm'
  rw [hV_exp] at hV'
  simpa only [Real.norm_eq_abs, Pi.add_def] using (hp'.add hm').add hV'

private lemma mfg_drift_holder {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    Real.HolderTriple b (a * (b / (b - 1)) / (a - 1))
      ((a * (b / (b - 1))) / (a * (b / (b - 1)) - 1)) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have hb1 : 0 < b - 1 := by linarith
  refine ⟨?_, hb0, by positivity⟩
  field_simp
  ring

/-- The mixed Hamiltonian growth bound gives the dual density exponent. -/
theorem memLp_of_mfg_hamiltonian_growth
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}
    {a b C : ℝ} (ha : 1 < a) (hb : 1 < b) (hC : 0 ≤ C)
    {p : Ω → E} {m V H : Ω → ℝ}
    (hp : MemLp p (ENNReal.ofReal (a * (b / (b - 1)))) μ)
    (hm : MemLp m (ENNReal.ofReal b) μ)
    (hV : MemLp V (ENNReal.ofReal (b / (b - 1))) μ)
    (hH : AEStronglyMeasurable H μ)
    (hgrowth : ∀ᵐ z ∂μ,
      |H z| ≤ C * (‖p z‖ ^ a + |m z| ^ (b - 1) + |V z|)) :
    MemLp H (ENNReal.ofReal (b / (b - 1))) μ := by
  apply ((memLp_hamiltonian_majorant ha hb hp hm hV).const_mul C).mono' hH
  simpa only [Real.norm_eq_abs, Pi.add_def] using hgrowth

/-- The drift growth bound puts the flux in the dual gradient exponent. -/
theorem memLp_smul_of_mfg_drift_growth
    {Ω E F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure Ω}
    {a b C : ℝ} (ha : 1 < a) (hb : 1 < b) (hC : 0 ≤ C)
    {p : Ω → E} {m V : Ω → ℝ} {D : Ω → F}
    (hp : MemLp p (ENNReal.ofReal (a * (b / (b - 1)))) μ)
    (hm : MemLp m (ENNReal.ofReal b) μ)
    (hV : MemLp V (ENNReal.ofReal (b / (b - 1))) μ)
    (hD : AEStronglyMeasurable D μ)
    (hgrowth : ∀ᵐ z ∂μ,
      ‖D z‖ ≤ C * (‖p z‖ ^ (a - 1) +
        |m z| ^ ((a - 1) / a * (b - 1)) + |V z| ^ ((a - 1) / a))) :
    MemLp (fun z => m z • D z)
      (ENNReal.ofReal ((a * (b / (b - 1))) / (a * (b / (b - 1)) - 1))) μ := by
  have hD' : MemLp D (ENNReal.ofReal (a * (b / (b - 1)) / (a - 1))) μ :=
    ((memLp_drift_majorant ha hb hp hm hV).const_mul C).mono' hD hgrowth
  let := (mfg_drift_holder ha hb).ennrealOfReal
  exact hm.smul hD'

/-- A fixed integrable majorant for the two nonlinear terms along a segment. -/
theorem integrable_mfg_segment_majorant
    {Ω E F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedAddCommGroup F] {μ : Measure Ω}
    {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    {p₀ p₁ : Ω → E} {m₀ m₁ V η : Ω → ℝ} {q : Ω → F}
    (hp₀ : MemLp p₀ (ENNReal.ofReal (a * (b / (b - 1)))) μ)
    (hp₁ : MemLp p₁ (ENNReal.ofReal (a * (b / (b - 1)))) μ)
    (hm₀ : MemLp m₀ (ENNReal.ofReal b) μ)
    (hm₁ : MemLp m₁ (ENNReal.ofReal b) μ)
    (hV : MemLp V (ENNReal.ofReal (b / (b - 1))) μ)
    (hη : MemLp η (ENNReal.ofReal b) μ)
    (hq : MemLp q (ENNReal.ofReal (a * (b / (b - 1)))) μ) :
    Integrable (fun z =>
      ((‖p₀ z‖ + ‖p₁ z‖) ^ a + (|m₀ z| + |m₁ z|) ^ (b - 1) + |V z|) * |η z| +
      (|m₀ z| + |m₁ z|) *
        ((‖p₀ z‖ + ‖p₁ z‖) ^ (a - 1) +
          (|m₀ z| + |m₁ z|) ^ ((a - 1) / a * (b - 1)) +
          |V z| ^ ((a - 1) / a)) * ‖q z‖) μ := by
  have hP : MemLp (fun z => ‖p₀ z‖ + ‖p₁ z‖)
      (ENNReal.ofReal (a * (b / (b - 1)))) μ := by
    simpa only [Pi.add_def] using hp₀.norm.add hp₁.norm
  have hM : MemLp (fun z => |m₀ z| + |m₁ z|) (ENNReal.ofReal b) μ := by
    simpa only [Real.norm_eq_abs, Pi.add_def] using hm₀.norm.add hm₁.norm
  have hH : MemLp (fun z =>
      (‖p₀ z‖ + ‖p₁ z‖) ^ a + (|m₀ z| + |m₁ z|) ^ (b - 1) + |V z|)
      (ENNReal.ofReal (b / (b - 1))) μ := by
    convert memLp_hamiltonian_majorant ha hb hP hM hV using 1
    funext z
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      abs_of_nonneg (add_nonneg (abs_nonneg (m₀ z)) (abs_nonneg (m₁ z)))]
  have hD : MemLp (fun z =>
      (‖p₀ z‖ + ‖p₁ z‖) ^ (a - 1) +
        (|m₀ z| + |m₁ z|) ^ ((a - 1) / a * (b - 1)) +
        |V z| ^ ((a - 1) / a))
      (ENNReal.ofReal (a * (b / (b - 1)) / (a - 1))) μ := by
    convert memLp_drift_majorant ha hb hP hM hV using 1
    funext z
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      abs_of_nonneg (add_nonneg (abs_nonneg (m₀ z)) (abs_nonneg (m₁ z)))]
  have hη' : MemLp (fun z => |η z|) (ENNReal.ofReal b) μ := by
    simpa only [Real.norm_eq_abs, Pi.add_def] using hη.norm
  let : ENNReal.HolderTriple (ENNReal.ofReal (b / (b - 1))) (ENNReal.ofReal b) 1 := by
    simpa only [Real.conjExponent] using
      (Real.HolderConjugate.conjExponent hb).symm.ennrealOfReal
  have hfirst := hH.integrable_mul hη'
  let := (mfg_drift_holder ha hb).ennrealOfReal
  have hflux : MemLp (fun z =>
      (|m₀ z| + |m₁ z|) * ((‖p₀ z‖ + ‖p₁ z‖) ^ (a - 1) +
        (|m₀ z| + |m₁ z|) ^ ((a - 1) / a * (b - 1)) +
        |V z| ^ ((a - 1) / a)))
      (ENNReal.ofReal ((a * (b / (b - 1))) / (a * (b / (b - 1)) - 1))) μ :=
    hM.fun_mul hD
  have hb1 : 0 < b - 1 := by linarith
  have hb' : 1 < b / (b - 1) := (lt_div_iff₀ hb1).2 (by linarith)
  have hg : 1 < a * (b / (b - 1)) := one_lt_mul_of_lt_of_le ha hb'.le
  let : ENNReal.HolderTriple
      (ENNReal.ofReal ((a * (b / (b - 1))) / (a * (b / (b - 1)) - 1)))
      (ENNReal.ofReal (a * (b / (b - 1)))) 1 := by
    simpa only [Real.conjExponent] using
      (Real.HolderConjugate.conjExponent hg).symm.ennrealOfReal
  simpa only [Pi.add_def, Pi.mul_def] using hfirst.add (hflux.integrable_mul hq.norm)

end AnalysisBase.Lp
