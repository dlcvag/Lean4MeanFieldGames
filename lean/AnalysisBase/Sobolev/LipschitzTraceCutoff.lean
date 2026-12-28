/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.LipschitzTraceStrip
import AnalysisBase.Sobolev.LipschitzMollification

/-!
# Boundary-layer cut-offs in a Lipschitz chart

Auxiliary results for the functions of zero trace (Evans, *Partial Differential Equations*, 2nd ed.,
§5.5, Theorem 2, proof, Step 3). Evans multiplies by `1 - ζ(m x_n)` in flattened coordinates. Our
boundary is only Lipschitz, so the height `s = t - φ(y)` above the graph is only Lipschitz; we
replace `φ` by a smooth `G` with `|G - φ| ≤ 1 / (4m)` and `Lip G ≤ Lip φ` (a mollification), and
use the smooth cut-off `Z_m = θ(m (t - G(y)) - 1)`, `θ` the smooth transition function. Then
`Z_m = 0` where `s ≤ 3 / (4m)`, `Z_m = 1` near the points where `s ≥ 10 / (4m)`, and
`|DZ_m| ≤ C m`.

## Main results

* `exists_smooth_approx_of_lipschitzWith`: smooth uniform approximation of a Lipschitz function
  with the same Lipschitz constant.
* `exists_deriv_smoothTransition_le`: `θ'` is bounded.
* `exists_layerCutoff`: the cut-off `Z_m`.
* `gradient_ae_eq_zero_of_value_ae_eq_zero`: the weak gradient vanishes where the function does,
  on an open set.
-/

noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace
open scoped ENNReal NNReal ContDiff Topology Gradient Convolution

namespace AnalysisBase.Sobolev

open AnalysisBase.Domains

variable {n : ℕ}

/-- A Lipschitz function on `ℝ^n` is uniformly within `δ` of a smooth function with the same
Lipschitz constant (mollification, `LipschitzMollification`). -/
theorem exists_smooth_approx_of_lipschitzWith {φ : Ambient n → ℝ} {L : ℝ≥0}
    (hφ : LipschitzWith L φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : Ambient n → ℝ, ContDiff ℝ ∞ G ∧ LipschitzWith L G ∧ ∀ y, |G y - φ y| ≤ δ := by
  set ε := δ / (L + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  let b : ContDiffBump (0 : Ambient n) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  set ρ := b.normed volume
  have hsupp : tsupport ρ ⊆ closedBall (0 : Ambient n) ε := by
    rw [b.tsupport_normed_eq]
  refine ⟨ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ, ?_, ?_, fun y => ?_⟩
  · exact (contDiff_mollify_lipschitz hφ b.contDiff_normed hsupp).of_le (by simp)
  · exact lipschitzWith_mollify hφ b.continuous_normed b.nonneg_normed hsupp b.integral_normed
  · refine (abs_mollify_sub_le hε.le hφ b.continuous_normed b.nonneg_normed hsupp
      b.integral_normed y).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [L.2]

/-- The derivative of the smooth transition function is bounded. -/
theorem exists_deriv_smoothTransition_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖deriv Real.smoothTransition t‖ ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hsupp : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht => ?_
    rcases not_and_or.1 ht with h | h
    · push_neg at h
      have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h] with s hs
        exact Real.smoothTransition.zero_of_nonpos hs.le
      rw [this.deriv_eq, deriv_const]
    · push_neg at h
      have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds h] with s hs
        exact Real.smoothTransition.one_of_one_le hs.le
      rw [this.deriv_eq, deriv_const]
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hsupp
  exact ⟨max C 0, le_max_right _ _, fun t => (hC t).trans (le_max_left _ _)⟩

/-- **The boundary-layer cut-off.** For a chart `c` with `L`-Lipschitz graph and `m > 0` there is
a smooth `Z` with `0 ≤ Z ≤ 1`, `|DZ| ≤ C m` (`C` independent of `m`), `Z = 0` at the points of
height `s ≤ 3 / (4m)` above the graph and `Z = 1`, `DZ = 0` at the points of height
`s ≥ 10 / (4m)`. -/
theorem exists_layerCutoff (c : LipschitzChart n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℝ, 0 < m → ∃ Z : Ambient (n + 1) → ℝ, ContDiff ℝ ∞ Z ∧
      (∀ z, 0 ≤ Z z ∧ Z z ≤ 1) ∧ (∀ z, ‖fderiv ℝ Z z‖ ≤ C * m) ∧
      (∀ z, (c.chartCoordInv z).2 ≤ 3 / (4 * m) → Z z = 0) ∧
      (∀ z, 10 / (4 * m) ≤ (c.chartCoordInv z).2 → Z z = 1 ∧ fderiv ℝ Z z = 0) := by
  obtain ⟨C0, hC0, hθ⟩ := exists_deriv_smoothTransition_le
  refine ⟨C0 * (1 + c.lip), by positivity, fun m hm => ?_⟩
  obtain ⟨G, hGs, hGL, hGφ⟩ := exists_smooth_approx_of_lipschitzWith c.lipschitz
    (δ := 1 / (4 * m)) (by positivity)
  set e := c.motion
  -- the smoothed height `t - G y` in the chart, and the cut-off
  set g : Ambient (n + 1) → ℝ := fun z => (e z).fst - G (e z).snd
  set arg : Ambient (n + 1) → ℝ := fun z => m * g z - 1
  have hfst : ContDiff ℝ ∞ fun w : ChartSpace n => w.fst :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Ambient n)).contDiff.fst
  have hsnd : ContDiff ℝ ∞ fun w : ChartSpace n => w.snd :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Ambient n)).contDiff.snd
  have he : ContDiff ℝ ∞ (e : Ambient (n + 1) → ChartSpace n) := contDiff_affineIsometryEquiv e
  have hg : ContDiff ℝ ∞ g := (hfst.comp he).sub (hGs.comp (hsnd.comp he))
  have harg : ContDiff ℝ ∞ arg := (contDiff_const.mul hg).sub contDiff_const
  -- `g` is `(1 + L)`-Lipschitz
  have hgL : LipschitzWith (1 + c.lip) g := by
    have h1 : LipschitzWith 1 fun z : Ambient (n + 1) => (e z).fst := by
      refine LipschitzWith.of_dist_le_mul fun z w => ?_
      rw [NNReal.coe_one, one_mul, ← e.dist_map z w, WithLp.prod_dist_eq_of_L2]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have h2 : LipschitzWith c.lip fun z : Ambient (n + 1) => G (e z).snd := by
      exact (hGL.comp (lipschitzWith_snd.comp e.isometry.lipschitz)).weaken (by simp)
    exact h1.sub h2
  refine ⟨fun z => Real.smoothTransition (arg z), Real.smoothTransition.contDiff.comp harg,
    fun z => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun z => ?_,
    fun z hz => ?_, fun z hz => ?_⟩
  · -- the derivative bound
    have hd : HasFDerivAt (fun z => Real.smoothTransition (arg z))
        (deriv Real.smoothTransition (arg z) • (m • fderiv ℝ g z)) z := by
      have ha : HasFDerivAt arg (m • fderiv ℝ g z) z := by
        have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
        have := ((hg1.differentiable one_ne_zero z).hasFDerivAt.const_mul m).sub_const 1
        simpa [arg] using this
      exact ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        _).hasDerivAt.comp_hasFDerivAt
        z ha
    rw [hd.fderiv, norm_smul, norm_smul, Real.norm_of_nonneg hm.le]
    have hgd : ‖fderiv ℝ g z‖ ≤ 1 + c.lip := by
      exact_mod_cast norm_fderiv_le_of_lipschitz ℝ hgL
    calc ‖deriv Real.smoothTransition (arg z)‖ * (m * ‖fderiv ℝ g z‖)
        ≤ C0 * (m * (1 + c.lip)) := by gcongr; exact hθ _
      _ = C0 * (1 + c.lip) * m := by ring
  · -- vanishing near the graph
    refine Real.smoothTransition.zero_of_nonpos ?_
    have hs : (c.chartCoordInv z).2 = (e z).fst - c.graph (e z).snd := rfl
    have hG := hGφ (e z).snd
    have : g z ≤ (c.chartCoordInv z).2 + 1 / (4 * m) := by
      simp only [g]
      rw [hs]
      linarith [(abs_le.1 hG).1]
    have h4 : m * (1 / (4 * m)) = 1 / 4 := by field_simp
    have h3 : m * (3 / (4 * m)) = 3 / 4 := by field_simp
    have := mul_le_mul_of_nonneg_left (this.trans (add_le_add_left hz _)) hm.le
    simp only [arg]
    nlinarith
  · -- equal to one away from the graph
    have hs : (c.chartCoordInv z).2 = (e z).fst - c.graph (e z).snd := rfl
    -- on a neighbourhood of `z`, `m g ≥ 2`
    have hopen : ∀ᶠ w in 𝓝 z, 1 ≤ arg w := by
      have hcont : Continuous arg := harg.continuous
      have hz' : 1 < arg z := by
        have hG := hGφ (e z).snd
        have : (c.chartCoordInv z).2 - 1 / (4 * m) ≤ g z := by
          simp only [g]
          rw [hs]
          linarith [(abs_le.1 hG).2]
        have h1 : m * (10 / (4 * m)) = 10 / 4 := by field_simp
        have h4 : m * (1 / (4 * m)) = 1 / 4 := by field_simp
        have := mul_le_mul_of_nonneg_left ((sub_le_sub_right hz _).trans this) hm.le
        simp only [arg]
        nlinarith
      exact (hcont.tendsto z).eventually (lt_mem_nhds hz') |>.mono fun _ h => h.le
    have hloc : (fun w => Real.smoothTransition (arg w)) =ᶠ[𝓝 z] fun _ => 1 :=
      hopen.mono fun w hw => Real.smoothTransition.one_of_one_le hw
    exact ⟨hloc.self_of_nhds, by rw [hloc.fderiv_eq]; exact fderiv_const_apply 1⟩

/-- On an open set where a `W^{1,p}` function vanishes, so does its weak gradient. -/
theorem gradient_ae_eq_zero_of_value_ae_eq_zero {Ω : Opens (Ambient (n + 1))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : W1p volume Ω p) {V : Set (Ambient (n + 1))} (hV : IsOpen V)
    (hVΩ : V ⊆ Ω) (hu : ∀ᵐ z ∂volume.restrict V, TauCeti.W1p.value u z = 0) :
    ∀ᵐ z ∂volume.restrict V, TauCeti.W1p.gradient u z = 0 := by
  set V' : Opens (Ambient (n + 1)) := ⟨V, hV⟩
  have hle : V' ≤ Ω := hVΩ
  have hv0 : TauCeti.W1p.value (0 : W1p volume V' p) = 0 := by
    simpa [TauCeti.W1p.valueL_apply] using
      (TauCeti.W1p.valueL (mu := (volume : Measure (Ambient (n + 1)))) (Omega := V')
        (p := p)).map_zero
  have hg0 : TauCeti.W1p.gradient (0 : W1p volume V' p) = 0 := by
    simpa [TauCeti.W1p.gradientL_apply] using
      (TauCeti.W1p.gradientL (mu := (volume : Measure (Ambient (n + 1)))) (Omega := V')
        (p := p)).map_zero
  have h0 : w1p_restrictL hle u = 0 := by
    refine TauCeti.W1p.ext_value ?_
    rw [hv0]
    refine Lp.ext ?_
    filter_upwards [w1p_value_restrictL_ae hle u, hu,
      Lp.coeFn_zero ℝ p (volume.restrict (V' : Set (Ambient (n + 1))))] with z h1 h2 h3
    rw [h1, h2, h3]
    rfl
  filter_upwards [w1p_gradient_restrictL_ae hle u,
    Lp.coeFn_zero (Ambient (n + 1)) p (volume.restrict (V' : Set (Ambient (n + 1))))]
    with z hz h3
  rw [← hz, h0, hg0, h3]
  rfl

end AnalysisBase.Sobolev
