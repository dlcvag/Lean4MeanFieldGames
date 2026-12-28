/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceCutoffMass
import AnalysisBase.BoundedVariation.DeformationStrainMass
import AnalysisBase.BoundedVariation.DeformationTraceAgree

/-! # The trace of a field of bounded deformation near a boundary point

Temam and Strang, *Functions of bounded deformation* (1980), proof of Theorem 1.1, localized by
a cutoff. Let `Ω` be open, the chart `c` fit `Ω` at `x₀`, `u` have symmetric gradient `ε` on `Ω`,
and `η` be smooth with compact support in the ball of the chart. The vector trace of `η u` in the
chart, read on the boundary, gives a Borel field `Γ` vanishing off the ball, with

* the Green formula `Bᵢⱼ^u(η Φ) = ∫ Φ ½ (Γᵢ νⱼ + Γⱼ νᵢ) dS` for every smooth `Φ` with compact
  support in the ball, `ν` the outward normal of the chart
  (`HasBDDerivative.exists_local_trace`), and
* the bound `∫ |Γ| dS ≤ K (∫_Ω |u| + ∑ᵢⱼ |εᵢⱼ|)`, with `K` depending on `c` and `η` only.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function AnalysisBase.Domains
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace Gradient

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {n : ℕ}

/-- The area element of the graph of a chart is at most `1 + C`. -/
theorem areaFactor_le (c : LipschitzChart n) (y : E n) : areaFactor c.graph y ≤ 1 + c.lip := by
  have h := areaFactor_smul_outwardNormal c y
  have hpos : 0 < areaFactor c.graph y := lt_of_lt_of_le zero_lt_one (one_le_areaFactor _ _)
  have h1 := congrArg norm h
  rw [norm_smul, c.norm_outwardNormal, norm_neg, mul_one, Real.norm_eq_abs,
    abs_of_pos hpos] at h1
  rw [h1]
  exact norm_chartNormal_le c y

/-- The surface integral of the norm of a field vanishing off a chart ball is at most `1 + C`
times the integral of the norm of the chart trace. -/
theorem lintegral_norm_boundary_le {Ω : Set (E (n + 1))} {c : LipschitzChart n}
    {x₀ : E (n + 1)} (hfit : c.Fits Ω x₀) {γ : E n → E (n + 1)} {Γ : E (n + 1) → E (n + 1)}
    (hΓm : Measurable Γ) (hsupp : ∀ x ∉ ball x₀ c.radius, Γ x = 0)
    (hΓ : ∀ y, ‖Γ (chartEquiv c (c.graph y, y))‖ ≤ ‖γ y‖) :
    ∫⁻ x, ENNReal.ofReal ‖Γ x‖ ∂Sobolev.boundaryMeasure Ω ≤
      ENNReal.ofReal (1 + c.lip) * ∫⁻ y, ENNReal.ofReal ‖γ y‖ := by
  have hsub : Function.support (fun x => ENNReal.ofReal ‖Γ x‖) ⊆ ball x₀ c.radius :=
    fun x hx => by
      by_contra h
      exact hx (by simp [hsupp x h])
  rw [← setLIntegral_eq_of_support_subset hsub,
    lintegral_boundaryMeasure_ball_of_fits hfit (g := fun x => ENNReal.ofReal ‖Γ x‖)
      hΓm.norm.ennreal_ofReal]
  calc ∫⁻ y, (ball x₀ c.radius).indicator (fun x => ENNReal.ofReal ‖Γ x‖)
          (c.motion.symm (WithLp.toLp 2 (c.graph y, y))) *
          ENNReal.ofReal (√(1 + ‖∇ c.graph y‖ ^ 2))
      ≤ ∫⁻ y, ENNReal.ofReal (1 + c.lip) * ENNReal.ofReal ‖γ y‖ := by
        refine lintegral_mono fun y => ?_
        rw [mul_comm]
        refine mul_le_mul' ?_ ?_
        · rw [← areaFactor_eq_sqrt_gradient]
          exact ENNReal.ofReal_le_ofReal (areaFactor_le c y)
        · exact (indicator_le_self _ _ _).trans (ENNReal.ofReal_le_ofReal (hΓ y))
    _ = ENNReal.ofReal (1 + c.lip) * ∫⁻ y, ENNReal.ofReal ‖γ y‖ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- An almost-everywhere statement in the chart variable holds almost everywhere on the part of
the boundary in the chart ball. -/
theorem ae_boundary_of_ae_chart {Ω : Set (E (n + 1))} {c : LipschitzChart n}
    {x₀ : E (n + 1)} (hfit : c.Fits Ω x₀) {Q : E (n + 1) → Prop}
    (hQ : MeasurableSet {x | Q x})
    (h : ∀ᵐ y ∂(volume : Measure (E n)), Q (chartEquiv c (c.graph y, y))) :
    ∀ᵐ x ∂Sobolev.boundaryMeasure Ω, x ∈ ball x₀ c.radius → Q x := by
  have hX : Measurable fun y : E n => c.motion.symm (graphPoint c.graph y) :=
    (c.motion.symm.continuous.comp (continuous_graphPoint c.lipschitz.continuous)).measurable
  rw [← ae_restrict_iff' measurableSet_ball, boundaryMeasure_restrict_ball_of_fits hfit]
  refine ae_restrict_of_ae ?_
  rw [ae_map_iff hX.aemeasurable hQ]
  exact (withDensity_absolutelyContinuous _ _).ae_le h

/-- A function with compact support vanishes outside a ball. -/
theorem exists_vanish_of_hasCompactSupport {d : ℕ} {η : E d → ℝ} (hηc : HasCompactSupport η) :
    ∃ M : ℝ, ∀ x : E d, M < ‖x‖ → η x = 0 := by
  obtain ⟨M, hM⟩ := hηc.isBounded.subset_closedBall (0 : E d)
  refine ⟨M, fun x hx => image_eq_zero_of_notMem_tsupport fun hxK => ?_⟩
  have := hM hxK
  rw [mem_closedBall_zero_iff] at this
  exact absurd this (not_le.2 hx)

/-- **The trace of a cutoff field near a boundary point.** Let `Ω` be open, `c` a chart fitting
`Ω` at `x₀`, `u` a field with symmetric gradient `ε` on `Ω`, and `η` smooth with compact support
in the ball of the chart. There is a Borel field `Γ`, vanishing off the ball, with
`Bᵢⱼ^u(η Φ) = ∫ Φ ½ (Γᵢ νⱼ + Γⱼ νᵢ) dS` for every smooth `Φ` with compact support in the ball,
and `∫ |Γ| dS ≤ K (∫_Ω |u| + ∑ᵢⱼ |εᵢⱼ|)`, with `K` depending on `c` and `η` only. -/
theorem exists_local_trace (c : LipschitzChart n) {η : E (n + 1) → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Ω : Set (E (n + 1))} {x₀ : E (n + 1)} {u : E (n + 1) → E (n + 1)}
      {ε : Fin (n + 1) → Fin (n + 1) → SignedMeasure (E (n + 1))}, IsOpen Ω → c.Fits Ω x₀ →
      tsupport η ⊆ ball x₀ c.radius → HasBDDerivative Ω u ε →
      ∃ Γ : E (n + 1) → E (n + 1), Measurable Γ ∧ (∀ x ∉ ball x₀ c.radius, Γ x = 0) ∧
        ∫⁻ x, ENNReal.ofReal ‖Γ x‖ ∂Sobolev.boundaryMeasure Ω ≤
          ENNReal.ofReal (K * ((∫ x in Ω, ‖u x‖) + strainMass ε)) ∧
        (ContinuousOn u (closure Ω) →
          ∀ᵐ x ∂Sobolev.boundaryMeasure Ω, Γ x = η x • u x) ∧
        ∀ {Φ : E (n + 1) → ℝ}, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
          tsupport Φ ⊆ ball x₀ c.radius → ∀ i j : Fin (n + 1),
          strainPairing Ω u ε i j (fun x => η x * Φ x) =
            ∫ x, Φ x * ((Γ x i * c.outwardNormal x j + Γ x j * c.outwardNormal x i) / 2)
              ∂Sobolev.boundaryMeasure Ω := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hmass⟩ := exists_strainMass_cutoffStrain_le hη hηc
  obtain ⟨Bη, hBη⟩ := hη.continuous.norm.bounded_above_of_compact_support hηc.norm
  have hBη' : ∀ x, ‖η x‖ ≤ max Bη 0 := fun x =>
    le_trans (by simpa using hBη x) (le_max_left _ _)
  have hcb := chartBoundConst_nonneg c
  have hL : (0 : ℝ) ≤ c.lip := c.lip.coe_nonneg
  refine ⟨(1 + c.lip) * chartBoundConst c * max (max Bη 0 + K₂) K₁, by positivity, ?_⟩
  intro Ω x₀ u ε hΩ hfit hηB hε
  have hW := LipschitzChart.Fits.inter_ball hfit
  have hεU := hε.cutoff hΩ (isOpen_chartRegion c) hW hη hηc hηB
  obtain ⟨M, hM⟩ := exists_vanish_of_hasCompactSupport hηc
  have hU0 : ∃ M : ℝ, ∀ x : E (n + 1), M < ‖x‖ → (fun x => η x • u x) x = 0 :=
    ⟨M, fun x hx => by simp [hM x hx]⟩
  obtain ⟨γ, hγm, hγi, hγ⟩ := hεU.exists_isChartTrace hU0
  set Γ' : E (n + 1) → E (n + 1) := fun x => γ ((chartEquiv c).symm x).2 with hΓ'
  have hΓ'm : Measurable Γ' :=
    hγm.comp (measurable_snd.comp (chartEquiv c).symm.measurable)
  set Γ : E (n + 1) → E (n + 1) := (ball x₀ c.radius).indicator Γ' with hΓdef
  have hΓm : Measurable Γ := hΓ'm.indicator measurableSet_ball
  have hsupp : ∀ x ∉ ball x₀ c.radius, Γ x = 0 := fun x hx => indicator_of_notMem hx _
  have hΓy : ∀ y, ‖Γ (chartEquiv c (c.graph y, y))‖ ≤ ‖γ y‖ := fun y => by
    by_cases hx : chartEquiv c (c.graph y, y) ∈ ball x₀ c.radius
    · rw [hΓdef, indicator_of_mem hx]
      simp [hΓ']
    · rw [hsupp _ hx]; simp
  refine ⟨Γ, hΓm, hsupp, ?_, ?_, ?_⟩
  · -- the bound
    refine (lintegral_norm_boundary_le hfit hΓm hsupp hΓy).trans ?_
    set J := ∫ x in Ω, ‖u x‖ with hJ
    set S := strainMass ε with hS
    have hJ0 : 0 ≤ J := setIntegral_nonneg hΩ.measurableSet fun _ _ => norm_nonneg _
    have hS0 := strainMass_nonneg ε
    have hint := hεU.integral_norm_chartTrace_le hU0 hγi hγ
    -- the integral of `‖η u‖` over the chart region
    have hI : ∫ x in chartRegion c, ‖(fun x => η x • u x) x‖ ≤ max Bη 0 * J := by
      have hK : Ω ∩ tsupport η = chartRegion c ∩ tsupport η := by
        have h1 : Ω ∩ tsupport η = (Ω ∩ ball x₀ c.radius) ∩ tsupport η := by
          rw [inter_assoc, inter_eq_self_of_subset_right hηB]
        have h2 : chartRegion c ∩ tsupport η = (chartRegion c ∩ ball x₀ c.radius) ∩ tsupport η := by
          rw [inter_assoc, inter_eq_self_of_subset_right hηB]
        rw [h1, h2, hW]
      have hH0 : ∀ x, x ∉ tsupport η → ‖(fun x => η x • u x) x‖ = 0 := fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx]
      have hswap : ∫ x in chartRegion c, ‖(fun x => η x • u x) x‖ =
          ∫ x in Ω, ‖(fun x => η x • u x) x‖ := by
        rw [← integral_indicator (isOpen_chartRegion c).measurableSet,
          ← integral_indicator hΩ.measurableSet]
        congr 1
        funext x
        by_cases hx : x ∈ tsupport η
        · have hiff : x ∈ chartRegion c ↔ x ∈ Ω := by
            constructor
            · intro h
              have : x ∈ chartRegion c ∩ tsupport η := ⟨h, hx⟩
              rw [← hK] at this
              exact this.1
            · intro h
              have : x ∈ Ω ∩ tsupport η := ⟨h, hx⟩
              rw [hK] at this
              exact this.1
          by_cases hxΩ : x ∈ Ω
          · rw [indicator_of_mem hxΩ, indicator_of_mem (hiff.2 hxΩ)]
          · rw [indicator_of_notMem hxΩ, indicator_of_notMem (fun h => hxΩ (hiff.1 h))]
        · simp [indicator, hH0 x hx]
      rw [hswap]
      calc ∫ x in Ω, ‖(fun x => η x • u x) x‖ ≤ ∫ x in Ω, max Bη 0 * ‖u x‖ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _)
              (hε.1.norm.const_mul _) (ae_of_all _ fun x => ?_)
            simp only [norm_smul]
            exact mul_le_mul_of_nonneg_right (hBη' x) (norm_nonneg _)
        _ = max Bη 0 * J := integral_const_mul _ _
    have hM' := hmass hε hΩ
    have hβ : strainMass (cutoffStrain Ω η u ε) ≤ K₁ * S + K₂ * J := hM'
    have h1 : ∫ y, ‖γ y‖ ≤ chartBoundConst c * (max Bη 0 * J + (K₁ * S + K₂ * J)) :=
      hint.trans (mul_le_mul_of_nonneg_left (add_le_add hI hβ) hcb)
    have hn : ∫⁻ y, ENNReal.ofReal ‖γ y‖ = ENNReal.ofReal (∫ y, ‖γ y‖) :=
      (ofReal_integral_eq_lintegral_ofReal hγi.norm (ae_of_all _ fun _ => norm_nonneg _)).symm
    rw [hn, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : max Bη 0 * J + (K₁ * S + K₂ * J) ≤ max (max Bη 0 + K₂) K₁ * (J + S) := by
      nlinarith [mul_nonneg hJ0 (le_max_left (max Bη 0 + K₂) K₁ |> fun h => by
          have := le_max_right Bη 0; linarith),
        mul_nonneg hS0 hK₁, le_max_left (max Bη 0 + K₂) K₁, le_max_right (max Bη 0 + K₂) K₁,
        mul_le_mul_of_nonneg_right (le_max_left (max Bη 0 + K₂) K₁) hJ0,
        mul_le_mul_of_nonneg_right (le_max_right (max Bη 0 + K₂) K₁) hS0]
    calc (1 + (c.lip : ℝ)) * ∫ y, ‖γ y‖
        ≤ (1 + (c.lip : ℝ)) * (chartBoundConst c * (max Bη 0 * J + (K₁ * S + K₂ * J))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (1 + (c.lip : ℝ)) * (chartBoundConst c * (max (max Bη 0 + K₂) K₁ * (J + S))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hcb) (by positivity)
      _ = _ := by ring
  · -- agreement with a field continuous up to the boundary
    intro hcu
    classical
    have hball : closure (chartRegion c) ∩ ball x₀ c.radius ⊆ closure Ω := by
      intro x hx
      have h1 : x ∈ closure (ball x₀ c.radius ∩ chartRegion c) :=
        isOpen_ball.inter_closure ⟨hx.2, hx.1⟩
      have h2 : ball x₀ c.radius ∩ chartRegion c = ball x₀ c.radius ∩ Ω := by
        ext x
        have := Set.ext_iff.1 hW x
        simp only [mem_inter_iff] at this ⊢
        tauto
      rw [h2] at h1
      exact closure_mono inter_subset_right h1
    have hUcont : ContinuousOn (fun x => η x • u x) (closure (chartRegion c)) := by
      intro x hx
      by_cases hxK : x ∈ tsupport η
      · have hxb := hηB hxK
        have h1 : ContinuousWithinAt u (closure (chartRegion c) ∩ ball x₀ c.radius) x :=
          (hcu x (hball ⟨hx, hxb⟩)).mono hball
        have h2 : ContinuousWithinAt u (closure (chartRegion c)) x :=
          (continuousWithinAt_inter (isOpen_ball.mem_nhds hxb)).1 h1
        exact (hη.continuous.continuousWithinAt).smul h2
      · have hev : (fun y => η y • u y) =ᶠ[nhds x] fun _ => (0 : E (n + 1)) := by
          filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hxK] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
        exact (continuousAt_const.congr hev.symm).continuousWithinAt
    have h1 := hεU.chartTrace_ae_eq_of_continuousOn hU0 hγ hUcont
    set Ũ : E (n + 1) → E (n + 1) := (closure Ω).piecewise (fun x => η x • u x) 0 with hŨ
    have hŨm : Measurable Ũ := ContinuousOn.measurable_piecewise
      (hη.continuous.continuousOn.smul hcu) continuousOn_const isClosed_closure.measurableSet
    have himg : chartEquiv c '' aboveGraph c.graph = chartRegion c := by
      rw [← chartEquiv_preimage_chartRegion c]
      exact image_preimage_eq _ (chartEquiv c).surjective
    have hptcl : ∀ y : E n, chartEquiv c (c.graph y, y) ∈ closure (chartRegion c) := fun y => by
      have h3 : chartEquiv c (c.graph y, y) ∈ closure (chartEquiv c '' aboveGraph c.graph) :=
        image_closure_subset_closure_image (chartHomeo c).continuous
          ⟨(c.graph y, y), mem_closure_aboveGraph (le_refl _), rfl⟩
      rwa [himg] at h3
    have h2 := ae_boundary_of_ae_chart hfit (Q := fun x => Γ' x = Ũ x)
      (measurableSet_eq_fun hΓ'm hŨm) (by
        filter_upwards [h1] with y hy
        have e1 : Γ' (chartEquiv c (c.graph y, y)) = γ y := by simp [hΓ']
        change Γ' (chartEquiv c (c.graph y, y)) = Ũ (chartEquiv c (c.graph y, y))
        rw [e1, hy]
        by_cases hmem : chartEquiv c (c.graph y, y) ∈ closure Ω
        · simp only [hŨ, piecewise_eq_of_mem _ _ _ hmem]
        · have hnb : chartEquiv c (c.graph y, y) ∉ ball x₀ c.radius := fun hb' =>
            hmem (hball ⟨hptcl y, hb'⟩)
          have : η (chartEquiv c (c.graph y, y)) = 0 :=
            image_eq_zero_of_notMem_tsupport fun h => hnb (hηB h)
          simp [hŨ, indicator_of_notMem hmem, this])
    have hfr : ∀ᵐ x ∂Sobolev.boundaryMeasure Ω, x ∈ frontier Ω :=
      ae_restrict_mem isClosed_frontier.measurableSet
    filter_upwards [h2, hfr] with x hx hxf
    by_cases hxb : x ∈ ball x₀ c.radius
    · rw [hΓdef, indicator_of_mem hxb, hx hxb]
      simp only [hŨ, piecewise_eq_of_mem _ _ _ (frontier_subset_closure hxf)]
    · rw [hsupp x hxb]
      have : η x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxb (hηB h)
      simp [this]
  · -- the Green formula
    intro Φ hΦ hΦc hΦB i j
    have h1 := hεU.green_chart_boundary c hfit hU0 hγi hγ (Γ := Γ') hΓ'm
      (fun y => by simp [hΓ']) hΦ hΦc hΦB i j
    have h2 := hε.cutoff_pairing hΩ (isOpen_chartRegion c) hW hη hηc hηB hΦ hΦc i j
    rw [← h2]
    refine h1.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
    by_cases hx : x ∈ ball x₀ c.radius
    · simp only [hΓdef, indicator_of_mem hx]
    · have : Φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hΦB h)
      simp [this]

end

end AnalysisBase.BoundedVariation
