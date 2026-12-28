/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.RectangleTrace
import AnalysisBase.BoundedVariation.RectangleTraceSlices
import AnalysisBase.Sobolev.RectangleZeroSlices
import Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions
import Papers.AlmadehBakaryanGomesUcer2026.ReferencePotential
import Papers.AlmadehBakaryanGomesUcer2026.Existence.AdmissibleSet
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Operator
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Compactness

/-!
# Lateral traces of the limit

Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*, Proposition 3.21
(`lem:temporal_trace`, lines 1318-1332), first half: the traces of the limit `ψ` of
`CompactnessLimit` satisfy `ψ(t, 0) ≥ 0` and `ψ(t, 1) ≤ 0` for almost every `t ∈ (0, T)`.

The proof follows the paper. For `C` a bound of `φ⁰_x` (`partialX_phi0_bounds`), membership in the
admissible set gives `ψ_{k,x} ≥ -C` almost everywhere (`traceLat_Wx_ge`); the library's slice
theorem `RectW1p0.ae_bounds_of_derivSnd_ge_neg` integrates this in `x` to
`-C x ≤ ψ_k ≤ C (1 - x)` (`traceLat_bounds`); the bounds pass to the limit along the almost
everywhere convergent subsequence (`traceLat_limit_bounds`); and the order lemmas
`rectangle_bv_traces_ge_of_ae_ge_near_sides`, `rectangle_bv_traces_le_of_ae_le_near_sides` turn
them into inequalities for any traces of the limit (`traceLat_lateral_of_green`).
`traceLat_lateral` is the same statement for traces given as in `IsBVRect`. The step the paper
leaves implicit (the trace of an inequality that holds in the interior) is the library's order
lemma.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set AnalysisBase.Sobolev AnalysisBase.BoundedVariation
open scoped ENNReal

namespace RankingMFPChallenge.Existence

section TraceLateral

variable {m₀ mT : ℝ → ℝ} {T : ℝ} {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

/-- Step 1 (line 1321): `ψ_x ≥ -C` almost everywhere on `Ω` for `ψ` in the admissible set, if
`φ⁰_x ≤ C` on the closed rectangle. -/
theorem traceLat_Wx_ge (hT : 0 < T) {C : ℝ}
    (hC : ∀ z ∈ closedRect T, partialX T (phi0 T m₀ mT) z ≤ C)
    {w : W hT (ENNReal.ofReal q)} (hw : w ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT) :
    ∀ᵐ z ∂(rectMeasure 0 T 0 1), -C ≤ Wx hT q w z := by
  have hmem : ∀ᵐ z ∂(rectMeasure 0 T 0 1), z ∈ Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1 :=
    ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  filter_upwards [hw, hmem] with z hz hzm
  have := hC z ⟨Ioo_subset_Icc_self hzm.1, Ioo_subset_Icc_self hzm.2⟩
  linarith

/-- Step 2 (lines 1322-1325): `-C x ≤ ψ(t, x) ≤ C (1 - x)` almost everywhere, from `ψ_x ≥ -C`;
the library's `RectW1p0.ae_bounds_of_derivSnd_ge_neg`. -/
theorem traceLat_bounds (hT : 0 < T) {C : ℝ}
    (hC : ∀ z ∈ closedRect T, partialX T (phi0 T m₀ mT) z ≤ C)
    {w : W hT (ENNReal.ofReal q)} (hw : w ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT) :
    ∀ᵐ z ∂(rectMeasure 0 T 0 1),
      -C * z.2 ≤ Wv hT q w z ∧ Wv hT q w z ≤ C * (1 - z.2) := by
  have h := RectW1p0.ae_bounds_of_derivSnd_ge_neg w (traceLat_Wx_ge hT hC hw)
  filter_upwards [h] with z hz
  have h1 : -C * (z.2 - 0) ≤ Wv hT q w z := hz.1
  have h2 : Wv hT q w z ≤ C * (1 - z.2) := hz.2
  exact ⟨by linarith, h2⟩

/-- Step 3 (lines 1326-1327): the bounds pass to the `L¹` and almost everywhere limit. -/
theorem traceLat_limit_bounds {hT : 0 < T} {ε : ℕ → ℝ} {ψ : ℕ → W hT (ENNReal.ofReal q)}
    {κ : ℝ} (L : CompactnessLimit T hT q m₀ mT ε ψ κ) {C : ℝ}
    (hC : ∀ z ∈ closedRect T, partialX T (phi0 T m₀ mT) z ≤ C) :
    ∀ᵐ z ∂(rectMeasure 0 T 0 1), -C * z.2 ≤ L.lim z ∧ L.lim z ≤ C * (1 - z.2) := by
  have hk : ∀ᵐ z ∂(rectMeasure 0 T 0 1), ∀ k, -C * z.2 ≤ Wv hT q (ψ (L.phi k)) z ∧
      Wv hT q (ψ (L.phi k)) z ≤ C * (1 - z.2) :=
    ae_all_iff.mpr fun k => traceLat_bounds hT hC (L.mem_admissible k)
  filter_upwards [hk, L.tendsto_ae] with z hz hlim
  exact ⟨ge_of_tendsto hlim (Eventually.of_forall fun k => (hz k).1),
    le_of_tendsto hlim (Eventually.of_forall fun k => (hz k).2)⟩

/-- A bound `C` of `φ⁰_x` on the closed rectangle (`partialX_phi0_bounds`). -/
theorem traceLat_exists_bound (hT : 0 < T) (hdata : HypothesisData m₀ mT) :
    ∃ C : ℝ, ∀ z ∈ closedRect T, partialX T (phi0 T m₀ mT) z ≤ C := by
  obtain ⟨_, C, _, h⟩ := partialX_phi0_bounds hT hdata
  exact ⟨C, fun z hz => (h z hz).2⟩

/-- **Proposition 3.21, lateral half** (`lem:temporal_trace`, lines 1318-1332): for any
integrable traces `f_a, f_b, f_c, f_d` of `L.lim` on the four sides `t = 0`, `t = T`, `x = 0`,
`x = 1` satisfying the Gauss-Green identities of the library (`exists_rectangle_bv_traces`
produces them; `rectangle_bv_traces_unique` says they are unique), the trace on `x = 0` is
nonnegative and the trace on `x = 1` is nonpositive, almost everywhere in `t`. -/
theorem traceLat_lateral_of_green (hT : 0 < T) (hdata : HypothesisData m₀ mT)
    {ε : ℕ → ℝ} {ψ : ℕ → W hT (ENNReal.ofReal q)} {κ : ℝ}
    (L : CompactnessLimit T hT q m₀ mT ε ψ κ)
    {f_a f_b f_c f_d : ℝ → ℝ}
    (hfa : IntegrableOn f_a (Ioo (0 : ℝ) 1) volume) (hfb : IntegrableOn f_b (Ioo (0 : ℝ) 1) volume)
    (hfc : IntegrableOn f_c (Ioo (0 : ℝ) T) volume) (hfd : IntegrableOn f_d (Ioo (0 : ℝ) T) volume)
    (hgreen : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, L.lim z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂L.νt.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂L.νt.toJordanDecomposition.negPart) +
          ∫ x in (0 : ℝ)..1, (f_b x * ζ (T, x) - f_a x * ζ (0, x)) ∧
      (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, L.lim z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂L.νx.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂L.νx.toJordanDecomposition.negPart) +
          ∫ t in (0 : ℝ)..T, (f_d t * ζ (t, 1) - f_c t * ζ (t, 0))) :
    (∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), 0 ≤ f_c t) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), f_d t ≤ 0) := by
  obtain ⟨C, hC⟩ := traceLat_exists_bound hT hdata
  have hlim := traceLat_limit_bounds L hC
  have hone : (0 : ℝ) < 1 := zero_lt_one
  have hf := L.integrableOn_lim
  constructor
  · have hg : ContinuousOn (fun z : ℝ × ℝ => -C * z.2)
        (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) :=
      (continuous_const.mul continuous_snd).continuousOn
    have h := (rectangle_bv_traces_ge_of_ae_ge_near_sides hT hone hf hg L.carried_t L.carried_x
      hfa hfb hfc hfd hgreen).2.2.1 ⟨1, one_pos, ?_⟩
    · filter_upwards [h] with t ht
      simpa using ht
    · refine ae_restrict_of_ae_restrict_of_subset
        (prod_mono (subset_refl _) (Ioo_subset_Ioo_right (min_le_left _ _))) ?_
      filter_upwards [hlim] with z hz using hz.1
  · have hg : ContinuousOn (fun z : ℝ × ℝ => C * (1 - z.2))
        (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) :=
      (continuous_const.mul (continuous_const.sub continuous_snd)).continuousOn
    have h := (rectangle_bv_traces_le_of_ae_le_near_sides hT hone hf hg L.carried_t L.carried_x
      hfa hfb hfc hfd hgreen).2.2.2 ⟨1, one_pos, ?_⟩
    · filter_upwards [h] with t ht
      simpa using ht
    · refine ae_restrict_of_ae_restrict_of_subset
        (prod_mono (subset_refl _) (Ioo_subset_Ioo_left (le_max_left _ _))) ?_
      filter_upwards [hlim] with z hz using hz.2

/-- The product of an integrable function on `(a, b)` and a continuous one is interval
integrable. -/
theorem traceLat_intervalIntegrable {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b) volume) (hg : Continuous g) :
    IntervalIntegrable (fun x => f x * g x) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr
    (hf.mul_continuousOn_of_subset hg.continuousOn measurableSet_Ioo isCompact_Icc
      Ioo_subset_Icc_self)

/-- **Proposition 3.21, lateral half**, for traces as in `IsBVRect` (the form the final theorem
needs): if `φL, φR` are the traces of `L.lim` on `x = 0`, `x = 1`, with `φ0, φT` those on
`t = 0`, `t = T`, then `φL ≥ 0` and `φR ≤ 0` almost everywhere on `(0, T)`. -/
theorem traceLat_lateral (hT : 0 < T) (hdata : HypothesisData m₀ mT)
    {ε : ℕ → ℝ} {ψ : ℕ → W hT (ENNReal.ofReal q)} {κ : ℝ}
    (L : CompactnessLimit T hT q m₀ mT ε ψ κ) {φ0 φT φL φR : ℝ → ℝ}
    (hbv : IsBVRect T L.lim L.νt L.νx φ0 φT φL φR) :
    (∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), 0 ≤ φL t) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), φR t ≤ 0) := by
  refine traceLat_lateral_of_green hT hdata L (f_a := φ0) (f_b := φT) (f_c := φL) (f_d := φR)
    hbv.integrable_initial hbv.integrable_terminal hbv.integrable_left hbv.integrable_right
    fun ζ hζ => ?_
  have hc := hζ.continuous
  have h1 : IntervalIntegrable (fun x => φT x * ζ (T, x)) volume 0 1 :=
    traceLat_intervalIntegrable zero_lt_one hbv.integrable_terminal (by fun_prop)
  have h2 : IntervalIntegrable (fun x => φ0 x * ζ (0, x)) volume 0 1 :=
    traceLat_intervalIntegrable zero_lt_one hbv.integrable_initial (by fun_prop)
  have h3 : IntervalIntegrable (fun t => φR t * ζ (t, 1)) volume 0 T :=
    traceLat_intervalIntegrable hT hbv.integrable_right (by fun_prop)
  have h4 : IntervalIntegrable (fun t => φL t * ζ (t, 0)) volume 0 T :=
    traceLat_intervalIntegrable hT hbv.integrable_left (by fun_prop)
  refine ⟨?_, ?_⟩
  · have := hbv.green_t ζ hζ
    rw [intervalIntegral.integral_sub h1 h2]
    refine this.trans ?_
    unfold integralSigned
    ring
  · have := hbv.green_x ζ hζ
    rw [intervalIntegral.integral_sub h3 h4]
    refine this.trans ?_
    unfold integralSigned
    ring

end TraceLateral

end RankingMFPChallenge.Existence
