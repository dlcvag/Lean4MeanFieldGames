/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.LipschitzBoundary
import AnalysisBase.Interface.Sobolev.Boundary
import AnalysisBase.Interface.Sobolev.WholeSpace

/-!
# Auxiliary lemmas for the Poincaré–Sobolev inequalities on Lipschitz domains

Generic tools used in `AnalysisBase.Sobolev.LipschitzPoincare`:

* `exists_eLpNorm_le_mul_eLpNorm`: Hölder's inequality between `L^r` and `L^s` norms on a finite
  measure space, with a finite constant.
* `exists_ae_eq_const_of_forall_exists_ball`: a function that is almost everywhere constant on a
  ball around every point of a connected set is almost everywhere constant on that set.
* `exists_value_ae_eq_const_of_gradient_eq_zero`: a Sobolev function with zero weak gradient on a
  connected open set is almost everywhere constant (via the Poincaré inequality on balls).
* `exists_norm_apply_le_mul_norm_apply_of_isCompactOperator`: the abstract compactness argument
  of Evans, *PDE*, §5.8.1, Theorem 1, as a statement about compact operators.
* `exists_continuousLinearMap_integral`: the integral is a continuous linear functional on `L^p`
  of a finite measure space.
* `exists_rpow_mul_rpow_le`: a Young-type inequality used to derive Ehrling's inequality.
-/

open MeasureTheory TopologicalSpace Metric Filter
open scoped ENNReal Topology
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

/-! ### Hölder's inequality between Lebesgue norms on a finite measure space -/

/-- On a finite measure space, `‖f‖_{L^r} ≤ K ‖f‖_{L^s}` for `0 < r ≤ s < ∞`, with `K` finite. -/
theorem exists_eLpNorm_le_mul_eLpNorm {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [IsFiniteMeasure μ] {F : Type*} [NormedAddCommGroup F] {r s : ℝ≥0∞} (hr : 0 < r)
    (hs : s ≠ ⊤) (hrs : r ≤ s) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f : α → F, eLpNorm f r μ ≤ K * eLpNorm f s μ := by
  have hr' : r ≠ ⊤ := ne_top_of_le_ne_top hs hrs
  have hr0 : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hr'
  have hrs' : r.toReal ≤ s.toReal := ENNReal.toReal_mono hs hrs
  have hexp : 0 ≤ 1 / r.toReal - 1 / s.toReal :=
    sub_nonneg.2 (one_div_le_one_div_of_le hr0 hrs')
  refine ⟨μ Set.univ ^ (1 / r.toReal - 1 / s.toReal),
    ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top _ _), fun f => ?_⟩
  rw [mul_comm]
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hrs hr

/-! ### Locally almost constant functions on connected sets -/

/-- If `f` is almost everywhere constant on some ball around each point of a connected set `s`
(and the balls lie in `s`), then `f` is almost everywhere constant on `s`. -/
theorem exists_ae_eq_const_of_forall_exists_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {s : Set E} (hs : IsConnected s) (f : E → ℝ)
    (h : ∀ x ∈ s, ∃ r > 0, ∃ c : ℝ, ball x r ⊆ s ∧ ∀ᵐ y ∂μ.restrict (ball x r), f y = c) :
    ∃ c : ℝ, ∀ᵐ y ∂μ.restrict s, f y = c := by
  choose! r hr c hsub hae using h
  -- the constants of two overlapping balls agree
  have hloc : ∀ x ∈ s, ∀ y ∈ ball x (r x), c y = c x := by
    intro x hx y hy
    have hys : y ∈ s := hsub x hx hy
    set B : Set E := ball y (r y) ∩ ball x (r x) with hB
    have hBne : B.Nonempty := ⟨y, mem_ball_self (hr y hys), hy⟩
    have hB0 : μ B ≠ 0 := ((isOpen_ball.inter isOpen_ball).measure_pos μ hBne).ne'
    have h1 : ∀ᵐ z ∂μ.restrict B, f z = c y :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left (hae y hys)
    have h2 : ∀ᵐ z ∂μ.restrict B, f z = c x :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right (hae x hx)
    have : (ae (μ.restrict B)).NeBot :=
      ae_neBot.2 (fun h => hB0 (Measure.restrict_eq_zero.1 h))
    obtain ⟨z, hz1, hz2⟩ := (h1.and h2).exists
    exact hz1.symm.trans hz2
  have hlc : IsLocallyConstant (fun x : s => c x) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    refine ⟨Subtype.val ⁻¹' ball (x : E) (r x), isOpen_ball.preimage continuous_subtype_val,
      mem_ball_self (hr x x.2), fun y hy => hloc x x.2 y hy⟩
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs.isPreconnected
  obtain ⟨x0, hx0⟩ := hs.nonempty
  have hcst : ∀ x ∈ s, c x = c x0 := fun x hx => hlc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨x0, hx0⟩
  obtain ⟨t, hts, htc, hcov⟩ := countable_cover_nhdsWithin (f := fun x => ball x (r x)) (s := s)
    (fun x hx => mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (hr x hx)))
  refine ⟨c x0, ?_⟩
  have hU : ∀ᵐ y ∂μ.restrict (⋃ x ∈ t, ball x (r x)), f y = c x0 := by
    rw [ae_restrict_biUnion_iff (fun x => ball x (r x)) htc]
    intro x hx
    filter_upwards [hae x (hts hx)] with y hy
    rw [hy, hcst x (hts hx)]
  exact ae_restrict_of_ae_restrict_of_subset hcov hU

/-- A Sobolev function with zero weak gradient on a connected open set is almost everywhere
equal to a constant. -/
theorem exists_value_ae_eq_const_of_gradient_eq_zero {n : ℕ} {Ω : Opens (Ambient (n + 1))}
    (hc : IsConnected (Ω : Set (Ambient (n + 1)))) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p volume Ω p) (hg : TauCeti.W1p.gradient u = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict (Ω : Set (Ambient (n + 1)))),
      (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) x = c := by
  refine exists_ae_eq_const_of_forall_exists_ball hc (TauCeti.W1p.value u) ?_
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  refine ⟨r, hr, ⨍ y in ball x r, TauCeti.W1p.value u y, hball, ?_⟩
  have : IsFiniteMeasure (volume.restrict (ball x r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hint : Integrable (TauCeti.W1p.value u : Ambient (n + 1) → ℝ)
      (volume.restrict (ball x r)) := by
    have h1 := (Lp.memLp (TauCeti.W1p.value u)).restrict (ball x r)
    rw [Measure.restrict_restrict measurableSet_ball, Set.inter_eq_left.2 hball] at h1
    exact h1.integrable Fact.out
  have hle := w1p_setIntegral_abs_value_sub_setAverage_le_of_ball_subset hr hball u
  have hz : ∫ y in ball x r, ‖TauCeti.W1p.gradient u y‖ = 0 := by
    have h0 : (TauCeti.W1p.gradient u : Ambient (n + 1) → _) =ᵐ[volume.restrict Ω] 0 := by
      rw [hg]
      exact Lp.coeFn_zero _ _ _
    have h2 : ∀ᵐ y ∂(volume.restrict (ball x r)), ‖TauCeti.W1p.gradient u y‖ = 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hball h0] with y hy
      simp [hy]
    exact integral_eq_zero_of_ae h2
  rw [hz, mul_zero] at hle
  set m : ℝ := ⨍ y in ball x r, TauCeti.W1p.value u y
  have hnn : 0 ≤ ∫ y in ball x r, |TauCeti.W1p.value u y - m| :=
    integral_nonneg fun y => abs_nonneg _
  have h0 : ∫ y in ball x r, |TauCeti.W1p.value u y - m| = 0 := le_antisymm hle hnn
  have hi : Integrable (fun y => |(TauCeti.W1p.value u : Ambient (n + 1) → ℝ) y - m|)
      (volume.restrict (ball x r)) := (hint.sub (integrable_const m)).abs
  have h3 := (integral_eq_zero_iff_of_nonneg (fun y => abs_nonneg _) hi).1 h0
  filter_upwards [h3] with y hy
  have : |(TauCeti.W1p.value u : Ambient (n + 1) → ℝ) y - m| = 0 := hy
  have := abs_eq_zero.1 this
  linarith

/-! ### Compactness argument -/

/-- **Compactness argument for Poincaré-type inequalities.** Let `T : X →L Y` be a compact
operator on a Banach space and `G : X →L Z` a bounded operator with `‖x‖ ≤ ‖T x‖ + ‖G x‖`. Let
`M ⊆ X` be a closed set, stable under scalar multiplication, such that `G x = 0` forces `T x = 0`
for `x ∈ M`. Then `‖T x‖ ≤ C ‖G x‖` for `x ∈ M`. -/
theorem exists_norm_apply_le_mul_norm_apply_of_isCompactOperator
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {T : X →L[ℝ] Y} (hT : IsCompactOperator T) {G : X →L[ℝ] Z}
    (hX : ∀ x, ‖x‖ ≤ ‖T x‖ + ‖G x‖) {M : Set X} (hM : IsClosed M)
    (hMs : ∀ x ∈ M, ∀ c : ℝ, c • x ∈ M) (h0 : ∀ x ∈ M, G x = 0 → T x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ M, ‖T x‖ ≤ C * ‖G x‖ := by
  by_contra hcon
  have hcon' : ∀ C : ℝ, ∃ x ∈ M, C * ‖G x‖ < ‖T x‖ := by
    intro C
    by_contra hC
    push Not at hC
    exact hcon ⟨max C 0, le_max_right _ _, fun x hx =>
      (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  choose x hxM hx using fun k : ℕ => hcon' ((k : ℝ) + 1)
  have hTpos : ∀ k, 0 < ‖T (x k)‖ := fun k =>
    lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) (hx k)
  set y : ℕ → X := fun k => (‖T (x k)‖)⁻¹ • x k with hy
  have hyM : ∀ k, y k ∈ M := fun k => hMs _ (hxM k) _
  have hTy : ∀ k, ‖T (y k)‖ = 1 := by
    intro k
    simp only [hy, map_smul, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (hTpos k).ne'
  have hGy : ∀ k : ℕ, ((k : ℝ) + 1) * ‖G (y k)‖ < 1 := by
    intro k
    simp only [hy, map_smul, norm_smul, norm_inv, norm_norm]
    have h1 : ((k : ℝ) + 1) * (‖T (x k)‖⁻¹ * ‖G (x k)‖) =
        (((k : ℝ) + 1) * ‖G (x k)‖) / ‖T (x k)‖ := by ring
    rw [h1, div_lt_one (hTpos k)]
    exact hx k
  have hGy1 : ∀ k, ‖G (y k)‖ ≤ 1 := by
    intro k
    have := hGy k
    nlinarith [norm_nonneg (G (y k)), (Nat.cast_nonneg k : (0 : ℝ) ≤ k),
      mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (norm_nonneg (G (y k)))]
  have hbdd : Bornology.IsBounded (Set.range y) := by
    refine isBounded_iff_forall_norm_le.2 ⟨2, ?_⟩
    rintro _ ⟨k, rfl⟩
    have := hX (y k)
    rw [hTy k] at this
    linarith [hGy1 k]
  obtain ⟨K, hK, hKS⟩ := IsCompactOperator.image_subset_compact_of_bounded
    (f := (T : X →ₗ[ℝ] Y)) hT hbdd
  obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun k => T (y k))
    (fun k => hKS ⟨y k, ⟨k, rfl⟩, rfl⟩)
  -- `G (y (φ k)) → 0`
  have hG0 : Tendsto (fun k => ‖G (y (φ k))‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hk : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ.id_le k
    have h1 := hGy (φ k)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [norm_nonneg (G (y (φ k))),
      mul_nonneg (sub_nonneg.2 hk) (norm_nonneg (G (y (φ k))))]
  -- `y ∘ φ` is Cauchy
  have hcauchy : CauchySeq (fun k => y (φ k)) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N1, hN1⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq (ε / 4) (by positivity)
    obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 hG0 (ε / 4) (by positivity)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have a1 : dist (T (y (φ n))) (T (y (φ N1))) < ε / 4 :=
      hN1 n (le_trans (le_max_left _ _) hn)
    have a2 : dist (T (y (φ (max N1 N2)))) (T (y (φ N1))) < ε / 4 :=
      hN1 (max N1 N2) (le_max_left _ _)
    have b1 : ‖G (y (φ n))‖ < ε / 4 := by
      have := hN2 n (le_trans (le_max_right _ _) hn)
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using this
    have b2 : ‖G (y (φ (max N1 N2)))‖ < ε / 4 := by
      have := hN2 (max N1 N2) (le_max_right _ _)
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using this
    have hdist : dist (y (φ n)) (y (φ (max N1 N2))) ≤
        dist (T (y (φ n))) (T (y (φ (max N1 N2)))) + ‖G (y (φ n))‖ +
          ‖G (y (φ (max N1 N2)))‖ := by
      rw [dist_eq_norm, dist_eq_norm]
      have := hX (y (φ n) - y (φ (max N1 N2)))
      simp only [map_sub] at this
      have h1 := norm_sub_le (G (y (φ n))) (G (y (φ (max N1 N2))))
      linarith
    have h3 : dist (T (y (φ n))) (T (y (φ (max N1 N2)))) ≤
        dist (T (y (φ n))) (T (y (φ N1))) + dist (T (y (φ (max N1 N2)))) (T (y (φ N1))) :=
      dist_triangle_right _ _ _
    linarith
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hzM : z ∈ M := hM.mem_of_tendsto hz (Eventually.of_forall fun k => hyM _)
  have hTz : Tendsto (fun k => ‖T (y (φ k))‖) atTop (𝓝 ‖T z‖) :=
    ((T.continuous.tendsto z).comp hz).norm
  have hGz : Tendsto (fun k => ‖G (y (φ k))‖) atTop (𝓝 ‖G z‖) :=
    ((G.continuous.tendsto z).comp hz).norm
  have h1 : ‖T z‖ = 1 := by
    refine tendsto_nhds_unique hTz ?_
    simp [hTy]
  have h2 : ‖G z‖ = 0 := tendsto_nhds_unique hGz hG0
  have h3 := h0 z hzM (norm_eq_zero.1 h2)
  rw [h3, norm_zero] at h1
  exact zero_ne_one h1

/-! ### The integral as a continuous linear functional -/

/-- On a finite measure space, `f ↦ ∫ f` is a continuous linear functional on `L^p`, `p ≠ ∞`. -/
theorem exists_continuousLinearMap_integral {α : Type*} {m : MeasurableSpace α} (μ : Measure α)
    [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ∃ L : Lp ℝ p μ →L[ℝ] ℝ, ∀ f : Lp ℝ p μ, L f = ∫ x, f x ∂μ := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  obtain ⟨K, hK, hKf⟩ := exists_eLpNorm_le_mul_eLpNorm (μ := μ) (F := ℝ) (r := 1) (s := p)
    one_pos hp hp1
  have hint : ∀ f : Lp ℝ p μ, Integrable (fun x => f x) μ := fun f =>
    (Lp.memLp f).integrable hp1
  refine ⟨LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => by
        change ∫ x, (f + g) x ∂μ = ∫ x, f x ∂μ + ∫ x, g x ∂μ
        rw [integral_congr_ae (Lp.coeFn_add f g)]
        exact integral_add (hint f) (hint g)
      map_smul' := fun c f => by
        change ∫ x, (c • f) x ∂μ = (RingHom.id ℝ) c • ∫ x, f x ∂μ
        rw [integral_congr_ae (Lp.coeFn_smul c f)]
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact integral_const_mul c _ } K.toReal (fun f => ?_), fun f => rfl⟩
  change ‖∫ x, f x ∂μ‖ ≤ K.toReal * ‖f‖
  have h1 : ‖∫ x, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
  have h2 : ∫ x, ‖f x‖ ∂μ = (eLpNorm f 1 μ).toReal := by
    rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f),
      eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable f)]
  have h3 : (eLpNorm f 1 μ).toReal ≤ K.toReal * (eLpNorm f p μ).toReal := by
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hK (Lp.eLpNorm_ne_top f)) (hKf f)
  rw [Lp.norm_def]
  linarith

/-! ### A Young-type inequality -/

/-- For `0 ≤ θ < 1` and `δ > 0` there is a finite `C` with
`x ^ (1 - θ) * y ^ θ ≤ δ * y + C * x`. -/
theorem exists_rpow_mul_rpow_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {δ : ℝ≥0∞} (hδ : 0 < δ)
    (hδt : δ ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x y : ℝ≥0∞, x ^ (1 - θ) * y ^ θ ≤ δ * y + C * x := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  set K : ℝ≥0∞ := (δ⁻¹) ^ (1 - θ)⁻¹ with hKdef
  have hKt : K ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 h1θ.le) (ENNReal.inv_ne_top.2 hδ.ne')
  have hK1 : K ^ (1 - θ) = δ⁻¹ := by
    rw [hKdef, ← ENNReal.rpow_mul, inv_mul_cancel₀ h1θ.ne', ENNReal.rpow_one]
  refine ⟨K ^ θ, ENNReal.rpow_ne_top_of_nonneg hθ0 hKt, fun x y => ?_⟩
  by_cases hxy : y ≤ K * x
  · calc x ^ (1 - θ) * y ^ θ ≤ x ^ (1 - θ) * (K * x) ^ θ :=
          mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hxy hθ0)
      _ = K ^ θ * x := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0]
          calc x ^ (1 - θ) * (K ^ θ * x ^ θ) = K ^ θ * (x ^ (1 - θ) * x ^ θ) := by ring
            _ = K ^ θ * x := by
              rw [← ENNReal.rpow_add_of_nonneg _ _ h1θ.le hθ0]
              norm_num
      _ ≤ δ * y + K ^ θ * x := le_add_self
  · push Not at hxy
    have h2 : (K * x) ^ (1 - θ) ≤ y ^ (1 - θ) := ENNReal.rpow_le_rpow hxy.le h1θ.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ h1θ.le, hK1] at h2
    have h3 : x ^ (1 - θ) ≤ δ * y ^ (1 - θ) := by
      calc x ^ (1 - θ) = δ * (δ⁻¹ * x ^ (1 - θ)) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hδ.ne' hδt, one_mul]
        _ ≤ δ * y ^ (1 - θ) := mul_le_mul' le_rfl h2
    calc x ^ (1 - θ) * y ^ θ ≤ δ * y ^ (1 - θ) * y ^ θ := mul_le_mul' h3 le_rfl
      _ = δ * y := by
          rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ h1θ.le hθ0]
          norm_num
      _ ≤ δ * y + K ^ θ * x := le_self_add

end AnalysisBase.Sobolev
