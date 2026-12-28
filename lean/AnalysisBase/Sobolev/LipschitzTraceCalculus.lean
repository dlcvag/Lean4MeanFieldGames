/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.LipschitzTraceAverage

/-!
# Traces of continuous functions and the calculus of the trace

Let `Ω ⊆ ℝ^(n+1)` be a bounded open set with Lipschitz boundary, `1 ≤ p < ⊤` and
`T = lipschitzTrace` the trace operator. From the estimate along vertical lines
`∫_{S_h} |u(w) - Tu(base w)| ≤ h ∫_{S_h} |∇u|` (`lintegral_strip_sub_trace_le`), in every chart:

* `lipschitzTrace_ae_eq_of_continuousOn`: if `u` agrees almost everywhere in `Ω` with a function
  `f` continuous on `closure Ω`, then `Tu = f` on `∂Ω` (Evans, *Partial Differential Equations*,
  2nd ed., §5.5, Theorem 1(i)). So `lipschitzTrace` is a trace operator (`isBoundaryTrace`).
* `lipschitzTrace_comp_ae_eq`: if `v = θ ∘ u` with `θ : ℝ → ℝ` Lipschitz, then `Tv = θ ∘ Tu`.
* `lipschitzTrace_le_of_ae_le`: if `u ≤ m` almost everywhere in `Ω`, then `Tu ≤ m` on `∂Ω`.

Kinderlehrer and Stampacchia, *An Introduction to Variational Inequalities and Their
Applications*, Chapter II, Appendix A, Theorem A.1 and Corollaries A.5 and A.6, prove the
corresponding statements inside `Ω` (`θ(u) ∈ H^{1,s}` with the chain rule); the statements for the
trace are their boundary counterparts.

In each case the averages of the two sides over the segments of length `h` above the boundary
points differ by `o(1)` in `L¹`, which forces equality (or the inequality) on the part of `∂Ω`
covered by the chart; finitely many charts cover `∂Ω`.
-/

noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace
open scoped ENNReal NNReal ContDiff Topology

namespace AnalysisBase.Sobolev

open AnalysisBase.Domains AnalysisBase.Domains.LipschitzChart

variable {n : ℕ}

/-! ### Localization on the boundary -/

/-- A property that holds `σ`-almost everywhere near each boundary point holds `σ`-almost
everywhere, for a bounded set. -/
theorem ae_boundaryMeasure_of_local {Ω : Set (Ambient (n + 1))} (hb : Bornology.IsBounded Ω)
    {P : Ambient (n + 1) → Prop}
    (H : ∀ x ∈ frontier Ω, ∃ ρ > 0, ∀ᵐ z ∂boundaryMeasure Ω, z ∈ ball x ρ → P z) :
    ∀ᵐ z ∂boundaryMeasure Ω, P z := by
  classical
  have hcomp : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hb.closure.subset frontier_subset_closure)
  choose! ρ hρ hP using H
  obtain ⟨t, htb, htf, hcover⟩ := hcomp.elim_finite_subcover_image (b := frontier Ω)
    (c := fun x => ball x (ρ x)) (fun _ _ => isOpen_ball)
    (fun x hx => mem_iUnion₂.2 ⟨x, hx, mem_ball_self (hρ x hx)⟩)
  have hall : ∀ᵐ z ∂boundaryMeasure Ω, ∀ x ∈ t, z ∈ ball x (ρ x) → P z :=
    (Filter.eventually_all_finite htf).2 fun x hx => hP x (htb hx)
  have hfr : ∀ᵐ z ∂boundaryMeasure Ω, z ∈ frontier Ω :=
    ae_restrict_mem isClosed_frontier.measurableSet
  filter_upwards [hall, hfr] with z hz hzf
  obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (hcover hzf)
  exact hz x hxt hzx

/-- If `∀ h ∈ (0, h₀]`, `h I ≤ h B(h)` and `B(h) → b` as `h → 0⁺`, then `I ≤ b`. -/
theorem le_of_mul_le_of_tendsto {I b : ℝ≥0∞} {B : ℝ → ℝ≥0∞} {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hle : ∀ h, 0 < h → h ≤ h₀ → ENNReal.ofReal h * I ≤ ENNReal.ofReal h * B h)
    (hB : Tendsto B (𝓝[>] 0) (𝓝 b)) : I ≤ b := by
  refine ge_of_tendsto hB ?_
  filter_upwards [Ioc_mem_nhdsGT hh₀] with h hh
  have hpos : ENNReal.ofReal h ≠ 0 := (ENNReal.ofReal_pos.2 hh.1).ne'
  exact (ENNReal.mul_le_mul_iff_right hpos ENNReal.ofReal_ne_top).1 (hle h hh.1 hh.2)

variable {Ω : Opens (Ambient (n + 1))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- From `∫_Y |g(y, 0)| = 0` to `g = 0` `σ`-almost everywhere near `x`. -/
theorem ae_boundaryMeasure_of_lintegral_baseSet_eq_zero {c : LipschitzChart n}
    {x : Ambient (n + 1)} (hc : c.Fits (Ω : Set (Ambient (n + 1))) x)
    {g : Ambient (n + 1) → ℝ≥0∞} (hg : Measurable g)
    (h0 : ∫⁻ y in c.baseSet x, g (c.chartCoord (y, 0)) = 0) :
    ∀ᵐ z ∂boundaryMeasure (Ω : Set (Ambient (n + 1))), z ∈ ball x (c.radius / 2) → g z = 0 := by
  refine ae_boundaryMeasure_of_ae_baseSet hc ?_
  exact (lintegral_eq_zero_iff (hg.comp (c.continuous_chartCoord.comp
    (continuous_id.prodMk continuous_const)).measurable)).1 h0

/-- If `I ≤ ε C` for every `ε > 0` and `C < ⊤`, then `I = 0`. -/
theorem eq_zero_of_forall_le_ofReal_mul {I C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∀ ε : ℝ, 0 < ε → I ≤ ENNReal.ofReal ε * C) : I = 0 := by
  refine le_antisymm ?_ bot_le
  have ht : Tendsto (fun ε : ℝ => ENNReal.ofReal ε * C) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const h0 (Or.inr hC)
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact h ε hε

/-- Tietze: a function continuous on `closure Ω` agrees there with a continuous function. -/
theorem exists_continuous_eqOn_closure {s : Set (Ambient (n + 1))} {f : Ambient (n + 1) → ℝ}
    (hf : ContinuousOn f (closure s)) :
    ∃ F : Ambient (n + 1) → ℝ, Continuous F ∧ ∀ z ∈ closure s, F z = f z := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (Y := ℝ) isClosed_closure
    ⟨(closure s).restrict f, hf.restrict⟩
  refine ⟨g, g.continuous, fun z hz => ?_⟩
  exact congrArg (fun k : C(closure s, ℝ) => k ⟨z, hz⟩) hg

/-- Volume of the strip: `|S_h| = h |Y|`. -/
theorem volume_strip {c : LipschitzChart n} {x : Ambient (n + 1)} {h : ℝ} (hh : 0 ≤ h) :
    volume (c.strip x h) = ENNReal.ofReal h * volume (c.baseSet x) := by
  have := lintegral_strip_base (c := c) (x := x) (g := fun _ => (1 : ℝ≥0∞)) measurable_const hh
  simpa using this

/-! ### Traces of functions continuous up to the boundary -/

set_option maxHeartbeats 4000000 in
-- long chains of estimates with `Lᵖ` coercions
/-- **The trace of a function continuous up to the boundary is its restriction** (Evans, §5.5,
Theorem 1(i); Evans and Gariepy, §4.3, Theorem 4.6(i)). -/
theorem lipschitzTrace_ae_eq_of_continuousOn
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) (hp : p ≠ ⊤)
    (u : W1p volume Ω p) {f : Ambient (n + 1) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (Ambient (n + 1)))))
    (huf : (TauCeti.W1p.value u : Ambient (n + 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))] f) :
    (lipschitzTrace hb hΩ p u : Ambient (n + 1) → ℝ)
      =ᵐ[boundaryMeasure (Ω : Set (Ambient (n + 1)))] f := by
  have hp1 : 1 ≤ p := Fact.out
  obtain ⟨F, hFc, hFf⟩ := exists_continuous_eqOn_closure hf
  have huF : (TauCeti.W1p.value u : Ambient (n + 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))] F := by
    filter_upwards [huf, ae_restrict_mem Ω.isOpen.measurableSet] with z hz hzΩ
    rw [hz, hFf z (subset_closure hzΩ)]
  have hmv : Measurable (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) :=
    (Lp.stronglyMeasurable _).measurable
  have hmT : Measurable ((lipschitzTrace hb hΩ p) u : Ambient (n + 1) → ℝ) := (Lp.stronglyMeasurable _).measurable
  have hfr : ∀ᵐ z ∂boundaryMeasure (Ω : Set (Ambient (n + 1))), z ∈ frontier (Ω : Set _) :=
    ae_restrict_mem isClosed_frontier.measurableSet
  refine ae_boundaryMeasure_of_local hb fun x hx => ?_
  obtain ⟨c, hc⟩ := hΩ x hx
  have hr : 0 < c.radius / 2 := half_pos c.radius_pos
  refine ⟨c.radius / 2, hr, ?_⟩
  set K := closure (Ω : Set (Ambient (n + 1))) ∩ closedBall x c.radius
  have hK : IsCompact K := (isCompact_closedBall x c.radius).inter_left isClosed_closure
  have hFK : UniformContinuousOn F K := hK.uniformContinuousOn_of_continuous hFc.continuousOn
  have hg : Measurable fun z => ‖(lipschitzTrace hb hΩ p) u z - F z‖ₑ := (hmT.sub hFc.measurable).enorm
  set I := ∫⁻ y in c.baseSet x, ‖(lipschitzTrace hb hΩ p) u (c.chartCoord (y, 0)) - F (c.chartCoord (y, 0))‖ₑ
  have hI : I = 0 := by
    refine eq_zero_of_forall_le_ofReal_mul
      (volume_baseSet_lt_top (c := c) (x := x)).ne fun ε hε => ?_
    obtain ⟨δ, hδ, hδF⟩ := Metric.uniformContinuousOn_iff.1 hFK ε hε
    have hh₀ : 0 < min (δ / 2) (c.radius / 2) := lt_min (half_pos hδ) hr
    have hlim : Tendsto (fun h => (∫⁻ w in c.strip x h, ‖TauCeti.W1p.gradient u w‖ₑ) +
        ENNReal.ofReal ε * volume (c.baseSet x)) (𝓝[>] 0)
        (𝓝 (0 + ENNReal.ofReal ε * volume (c.baseSet x))) :=
      (tendsto_lintegral_strip_gradient hc hp1 u).add tendsto_const_nhds
    rw [zero_add] at hlim
    refine le_of_mul_le_of_tendsto hh₀ (fun h h0 hh => ?_) hlim
    have hhr : h ≤ c.radius / 2 := hh.trans (min_le_right _ _)
    have hhδ : h < δ := hh.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
    have hSΩ := strip_subset hc hhr
    -- pointwise modulus of continuity on the strip
    have hmod : ∀ w ∈ c.strip x h, ‖F w - F (c.base w)‖ₑ ≤ ENNReal.ofReal ε := by
      rintro _ ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
      rw [base_chartCoord]
      have hw := hSΩ ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
      have hwK : c.chartCoord (y, s) ∈ K := ⟨subset_closure hw.1, ball_subset_closedBall hw.2⟩
      have hbK : c.chartCoord (y, 0) ∈ K :=
        ⟨frontier_subset_closure (chartCoord_zero_mem_frontier hc hy),
          ball_subset_closedBall (ball_subset_ball (half_le_self c.radius_pos.le) hy)⟩
      have hd : dist (c.chartCoord (y, s)) (c.chartCoord (y, 0)) < δ := by
        rw [c.dist_chartCoord, sub_zero, abs_of_pos hs.1]
        linarith [hs.2]
      have := hδF _ hwK _ hbK hd
      rw [← ofReal_norm, ← dist_eq_norm]
      exact ENNReal.ofReal_le_ofReal this.le
    calc ENNReal.ofReal h * I
        = ∫⁻ w in c.strip x h, ‖(lipschitzTrace hb hΩ p) u (c.base w) - F (c.base w)‖ₑ :=
          (lintegral_strip_base hg h0.le).symm
      _ ≤ ∫⁻ w in c.strip x h, (‖TauCeti.W1p.value u w - (lipschitzTrace hb hΩ p) u (c.base w)‖ₑ +
            ‖F w - F (c.base w)‖ₑ) := by
          refine lintegral_mono_ae ?_
          have hae := ae_restrict_of_ae_restrict_of_subset (hSΩ.trans inter_subset_left) huF
          filter_upwards [hae] with w hw
          calc ‖(lipschitzTrace hb hΩ p) u (c.base w) - F (c.base w)‖ₑ
              ≤ ‖(lipschitzTrace hb hΩ p) u (c.base w) - TauCeti.W1p.value u w‖ₑ +
                  ‖TauCeti.W1p.value u w - F (c.base w)‖ₑ :=
                enorm_sub_le_enorm_sub_add_enorm_sub _ _ _
            _ = _ := by rw [enorm_sub_rev, hw]
      _ = (∫⁻ w in c.strip x h, ‖TauCeti.W1p.value u w - (lipschitzTrace hb hΩ p) u (c.base w)‖ₑ) +
            ∫⁻ w in c.strip x h, ‖F w - F (c.base w)‖ₑ :=
          lintegral_add_left ((hmv.sub (hmT.comp continuous_base.measurable)).enorm) _
      _ ≤ ENNReal.ofReal h * (∫⁻ w in c.strip x h, ‖TauCeti.W1p.gradient u w‖ₑ) +
            ENNReal.ofReal ε * volume (c.strip x h) := by
          refine add_le_add (lintegral_strip_sub_trace_le hb hΩ hp hc h0.le hhr u) ?_
          calc ∫⁻ w in c.strip x h, ‖F w - F (c.base w)‖ₑ
              ≤ ∫⁻ _ in c.strip x h, ENNReal.ofReal ε :=
                setLIntegral_mono' (measurableSet_strip h) hmod
            _ = ENNReal.ofReal ε * volume (c.strip x h) := setLIntegral_const _ _
      _ = ENNReal.ofReal h * ((∫⁻ w in c.strip x h, ‖TauCeti.W1p.gradient u w‖ₑ) +
            ENNReal.ofReal ε * volume (c.baseSet x)) := by
          rw [volume_strip (c := c) (x := x) h0.le, mul_add]
          ring
  have h0 := ae_boundaryMeasure_of_lintegral_baseSet_eq_zero hc hg hI
  filter_upwards [h0, hfr] with z hz hzf hzB
  have := hz hzB
  rw [enorm_eq_zero, sub_eq_zero] at this
  rw [this, hFf z (frontier_subset_closure hzf)]

/-- **`lipschitzTrace` is a trace operator** (Evans, §5.5, Theorem 1). -/
theorem isBoundaryTrace_lipschitzTrace
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) (hp : p ≠ ⊤) :
    IsBoundaryTrace Ω p (lipschitzTrace hb hΩ p) :=
  fun u _ hf huf => lipschitzTrace_ae_eq_of_continuousOn hb hΩ hp u hf huf

/-! ### Composition with Lipschitz functions -/

set_option maxHeartbeats 4000000 in
-- long chains of estimates with `Lᵖ` coercions
/-- **The trace commutes with Lipschitz functions**: if `v = θ ∘ u` almost everywhere in `Ω`, with
`θ` Lipschitz, then `Tv = θ ∘ Tu` on `∂Ω`. -/
theorem lipschitzTrace_comp_ae_eq
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) (hp : p ≠ ⊤)
    {θ : ℝ → ℝ} {L : ℝ≥0} (hθ : LipschitzWith L θ) (u v : W1p volume Ω p)
    (hv : (TauCeti.W1p.value v : Ambient (n + 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))] fun z => θ (TauCeti.W1p.value u z)) :
    (lipschitzTrace hb hΩ p v : Ambient (n + 1) → ℝ)
      =ᵐ[boundaryMeasure (Ω : Set (Ambient (n + 1)))]
        fun z => θ (lipschitzTrace hb hΩ p u z) := by
  have hp1 : 1 ≤ p := Fact.out
  have hmv : Measurable (TauCeti.W1p.value v : Ambient (n + 1) → ℝ) :=
    (Lp.stronglyMeasurable _).measurable
  have hmTu : Measurable ((lipschitzTrace hb hΩ p) u : Ambient (n + 1) → ℝ) := (Lp.stronglyMeasurable _).measurable
  have hmTv : Measurable ((lipschitzTrace hb hΩ p) v : Ambient (n + 1) → ℝ) := (Lp.stronglyMeasurable _).measurable
  have hmu : Measurable (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) :=
    (Lp.stronglyMeasurable _).measurable
  refine ae_boundaryMeasure_of_local hb fun x hx => ?_
  obtain ⟨c, hc⟩ := hΩ x hx
  have hr : 0 < c.radius / 2 := half_pos c.radius_pos
  refine ⟨c.radius / 2, hr, ?_⟩
  have hg : Measurable fun z => ‖(lipschitzTrace hb hΩ p) v z - θ ((lipschitzTrace hb hΩ p) u z)‖ₑ :=
    (hmTv.sub (hθ.continuous.measurable.comp hmTu)).enorm
  set I := ∫⁻ y in c.baseSet x, ‖(lipschitzTrace hb hΩ p) v (c.chartCoord (y, 0)) - θ ((lipschitzTrace hb hΩ p) u (c.chartCoord (y, 0)))‖ₑ
  have hI : I = 0 := by
    have hlim : Tendsto (fun h => (∫⁻ w in c.strip x h, ‖TauCeti.W1p.gradient v w‖ₑ) +
        (L : ℝ≥0∞) * ∫⁻ w in c.strip x h, ‖TauCeti.W1p.gradient u w‖ₑ) (𝓝[>] 0)
        (𝓝 (0 + (L : ℝ≥0∞) * 0)) :=
      (tendsto_lintegral_strip_gradient hc hp1 v).add
        (ENNReal.Tendsto.const_mul (tendsto_lintegral_strip_gradient hc hp1 u)
          (Or.inr ENNReal.coe_ne_top))
    rw [mul_zero, zero_add] at hlim
    refine le_antisymm (le_of_mul_le_of_tendsto hr (fun h h0 hh => ?_) hlim) bot_le
    have hSΩ := strip_subset hc hh
    calc ENNReal.ofReal h * I
        = ∫⁻ w in c.strip x h, ‖(lipschitzTrace hb hΩ p) v (c.base w) - θ ((lipschitzTrace hb hΩ p) u (c.base w))‖ₑ :=
          (lintegral_strip_base hg h0.le).symm
      _ ≤ ∫⁻ w in c.strip x h, (‖TauCeti.W1p.value v w - (lipschitzTrace hb hΩ p) v (c.base w)‖ₑ +
            (L : ℝ≥0∞) * ‖TauCeti.W1p.value u w - (lipschitzTrace hb hΩ p) u (c.base w)‖ₑ) := by
          refine lintegral_mono_ae ?_
          have hae := ae_restrict_of_ae_restrict_of_subset (hSΩ.trans inter_subset_left) hv
          filter_upwards [hae] with w hw
          calc ‖(lipschitzTrace hb hΩ p) v (c.base w) - θ ((lipschitzTrace hb hΩ p) u (c.base w))‖ₑ
              ≤ ‖(lipschitzTrace hb hΩ p) v (c.base w) - TauCeti.W1p.value v w‖ₑ +
                  ‖TauCeti.W1p.value v w - θ ((lipschitzTrace hb hΩ p) u (c.base w))‖ₑ :=
                enorm_sub_le_enorm_sub_add_enorm_sub _ _ _
            _ ≤ _ := by
                rw [enorm_sub_rev, hw]
                refine add_le_add_right ?_ _
                have := hθ.edist_le_mul (TauCeti.W1p.value u w) ((lipschitzTrace hb hΩ p) u (c.base w))
                rwa [edist_eq_enorm_sub, edist_eq_enorm_sub] at this
      _ = (∫⁻ w in c.strip x h, ‖TauCeti.W1p.value v w - (lipschitzTrace hb hΩ p) v (c.base w)‖ₑ) +
            (L : ℝ≥0∞) * ∫⁻ w in c.strip x h, ‖TauCeti.W1p.value u w - (lipschitzTrace hb hΩ p) u (c.base w)‖ₑ := by
          rw [lintegral_add_left (f := fun w =>
              ‖TauCeti.W1p.value v w - (lipschitzTrace hb hΩ p) v (c.base w)‖ₑ)
              ((hmv.sub (hmTv.comp continuous_base.measurable)).enorm),
            lintegral_const_mul (f := fun w =>
              ‖TauCeti.W1p.value u w - (lipschitzTrace hb hΩ p) u (c.base w)‖ₑ) _
              ((hmu.sub (hmTu.comp continuous_base.measurable)).enorm)]
      _ ≤ ENNReal.ofReal h * (∫⁻ w in c.strip x h, ‖TauCeti.W1p.gradient v w‖ₑ) +
            (L : ℝ≥0∞) * (ENNReal.ofReal h * ∫⁻ w in c.strip x h,
              ‖TauCeti.W1p.gradient u w‖ₑ) :=
          add_le_add (lintegral_strip_sub_trace_le hb hΩ hp hc h0.le hh v)
            (mul_le_mul_right (lintegral_strip_sub_trace_le hb hΩ hp hc h0.le hh u) _)
      _ = ENNReal.ofReal h * ((∫⁻ w in c.strip x h, ‖TauCeti.W1p.gradient v w‖ₑ) +
            (L : ℝ≥0∞) * ∫⁻ w in c.strip x h, ‖TauCeti.W1p.gradient u w‖ₑ) := by ring
  have h0 := ae_boundaryMeasure_of_lintegral_baseSet_eq_zero hc hg hI
  filter_upwards [h0] with z hz hzB
  have := hz hzB
  rwa [enorm_eq_zero, sub_eq_zero] at this

/-! ### The trace is bounded by the essential supremum -/

set_option maxHeartbeats 4000000 in
-- long chains of estimates with `Lᵖ` coercions
/-- **`ess sup_{∂Ω} Tu ≤ ess sup_Ω u`**: if `u ≤ m` almost everywhere in `Ω`, then `Tu ≤ m`
`σ`-almost everywhere on `∂Ω`. -/
theorem lipschitzTrace_le_of_ae_le
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) (hp : p ≠ ⊤)
    (u : W1p volume Ω p) {m : ℝ}
    (hu : ∀ᵐ z ∂volume.restrict (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u z ≤ m) :
    ∀ᵐ z ∂boundaryMeasure (Ω : Set (Ambient (n + 1))), lipschitzTrace hb hΩ p u z ≤ m := by
  have hp1 : 1 ≤ p := Fact.out
  have hmTu : Measurable ((lipschitzTrace hb hΩ p) u : Ambient (n + 1) → ℝ) := (Lp.stronglyMeasurable _).measurable
  have hmu : Measurable (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) :=
    (Lp.stronglyMeasurable _).measurable
  refine ae_boundaryMeasure_of_local hb fun x hx => ?_
  obtain ⟨c, hc⟩ := hΩ x hx
  have hr : 0 < c.radius / 2 := half_pos c.radius_pos
  refine ⟨c.radius / 2, hr, ?_⟩
  have hg : Measurable fun z => ENNReal.ofReal ((lipschitzTrace hb hΩ p) u z - m) :=
    ENNReal.measurable_ofReal.comp (hmTu.sub measurable_const)
  set I := ∫⁻ y in c.baseSet x, ENNReal.ofReal ((lipschitzTrace hb hΩ p) u (c.chartCoord (y, 0)) - m)
  have hI : I = 0 := by
    refine le_antisymm (le_of_mul_le_of_tendsto hr (fun h h0 hh => ?_)
      (tendsto_lintegral_strip_gradient hc hp1 u)) bot_le
    have hSΩ := strip_subset hc hh
    calc ENNReal.ofReal h * I
        = ∫⁻ w in c.strip x h, ENNReal.ofReal ((lipschitzTrace hb hΩ p) u (c.base w) - m) :=
          (lintegral_strip_base hg h0.le).symm
      _ ≤ ∫⁻ w in c.strip x h, ‖TauCeti.W1p.value u w - (lipschitzTrace hb hΩ p) u (c.base w)‖ₑ := by
          refine lintegral_mono_ae ?_
          have hae := ae_restrict_of_ae_restrict_of_subset (hSΩ.trans inter_subset_left) hu
          filter_upwards [hae] with w hw
          rw [← ofReal_norm, Real.norm_eq_abs, abs_sub_comm]
          refine ENNReal.ofReal_le_ofReal ?_
          have := le_abs_self ((lipschitzTrace hb hΩ p) u (c.base w) - TauCeti.W1p.value u w)
          linarith
      _ ≤ ENNReal.ofReal h * ∫⁻ w in c.strip x h, ‖TauCeti.W1p.gradient u w‖ₑ :=
          lintegral_strip_sub_trace_le hb hΩ hp hc h0.le hh u
  have h0 := ae_boundaryMeasure_of_lintegral_baseSet_eq_zero hc hg hI
  filter_upwards [h0] with z hz hzB
  have := hz hzB
  rw [ENNReal.ofReal_eq_zero] at this
  linarith

/-! ### Products with Lipschitz functions -/

/-- `∫_{S_h} |u| → 0` as `h → 0⁺`. -/
theorem tendsto_lintegral_strip_value {c : LipschitzChart n} {x : Ambient (n + 1)}
    (hc : c.Fits (Ω : Set (Ambient (n + 1))) x) (u : W1p volume Ω p) :
    Tendsto (fun h => ∫⁻ w in c.strip x h, ‖TauCeti.W1p.value u w‖ₑ) (𝓝[>] 0) (𝓝 0) := by
  have hp1 : 1 ≤ p := Fact.out
  refine tendsto_lintegral_strip hc ((Lp.stronglyMeasurable _).measurable.enorm) ?_
  have hS := strip_subset hc (le_refl (c.radius / 2))
  set S := c.strip x (c.radius / 2)
  have h1 := lintegral_enorm_le_of_measure_lt_top (μ := volume.restrict (Ω : Set _)) hp1
    (S := S) (Lp.aestronglyMeasurable (TauCeti.W1p.value u))
  rw [Measure.restrict_restrict (measurableSet_strip _), inter_eq_left.2
    (hS.trans inter_subset_left)] at h1
  refine (h1.trans_lt ?_).ne
  refine ENNReal.mul_lt_top ?_ (Lp.eLpNorm_lt_top _)
  rw [Measure.restrict_apply (measurableSet_strip _), inter_eq_left.2 (hS.trans inter_subset_left)]
  exact ENNReal.rpow_lt_top_of_nonneg (one_sub_one_div_toReal_nonneg hp1)
    (volume_strip_lt_top hc le_rfl).ne

set_option maxHeartbeats 4000000 in
-- long chains of estimates with `Lᵖ` coercions
/-- **The trace of a product**: if `v = ζ u` almost everywhere in `Ω`, with `ζ` bounded and
Lipschitz, then `Tv = ζ Tu` on `∂Ω`. -/
theorem lipschitzTrace_mul_ae_eq
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) (hp : p ≠ ⊤)
    {ζ : Ambient (n + 1) → ℝ} {L : ℝ≥0} (hζ : LipschitzWith L ζ) {M : ℝ}
    (hζM : ∀ z, |ζ z| ≤ M) (u v : W1p volume Ω p)
    (hv : (TauCeti.W1p.value v : Ambient (n + 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))] fun z => ζ z * TauCeti.W1p.value u z) :
    (lipschitzTrace hb hΩ p v : Ambient (n + 1) → ℝ)
      =ᵐ[boundaryMeasure (Ω : Set (Ambient (n + 1)))]
        fun z => ζ z * lipschitzTrace hb hΩ p u z := by
  have hp1 : 1 ≤ p := Fact.out
  have hmv : Measurable (TauCeti.W1p.value v : Ambient (n + 1) → ℝ) :=
    (Lp.stronglyMeasurable _).measurable
  have hmu : Measurable (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) :=
    (Lp.stronglyMeasurable _).measurable
  have hmTu : Measurable ((lipschitzTrace hb hΩ p) u : Ambient (n + 1) → ℝ) := (Lp.stronglyMeasurable _).measurable
  have hmTv : Measurable ((lipschitzTrace hb hΩ p) v : Ambient (n + 1) → ℝ) := (Lp.stronglyMeasurable _).measurable
  have hζm : Measurable ζ := hζ.continuous.measurable
  have hMenorm : ∀ z, ‖ζ z‖ₑ ≤ ENNReal.ofReal M := fun z => by
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (hζM z)
  refine ae_boundaryMeasure_of_local hb fun x hx => ?_
  obtain ⟨c, hc⟩ := hΩ x hx
  have hr : 0 < c.radius / 2 := half_pos c.radius_pos
  refine ⟨c.radius / 2, hr, ?_⟩
  have hg : Measurable fun z => ‖(lipschitzTrace hb hΩ p) v z - ζ z * (lipschitzTrace hb hΩ p) u z‖ₑ := (hmTv.sub (hζm.mul hmTu)).enorm
  set I := ∫⁻ y in c.baseSet x,
    ‖(lipschitzTrace hb hΩ p) v (c.chartCoord (y, 0)) - ζ (c.chartCoord (y, 0)) * (lipschitzTrace hb hΩ p) u (c.chartCoord (y, 0))‖ₑ
  have hI : I = 0 := by
    have hlim : Tendsto (fun h => (∫⁻ w in c.strip x h, ‖TauCeti.W1p.gradient v w‖ₑ) +
        (L : ℝ≥0∞) * (∫⁻ w in c.strip x h, ‖TauCeti.W1p.value u w‖ₑ) +
        ENNReal.ofReal M * ∫⁻ w in c.strip x h, ‖TauCeti.W1p.gradient u w‖ₑ) (𝓝[>] 0)
        (𝓝 (0 + (L : ℝ≥0∞) * 0 + ENNReal.ofReal M * 0)) :=
      ((tendsto_lintegral_strip_gradient hc hp1 v).add
        (ENNReal.Tendsto.const_mul (tendsto_lintegral_strip_value hc u)
          (Or.inr ENNReal.coe_ne_top))).add
        (ENNReal.Tendsto.const_mul (tendsto_lintegral_strip_gradient hc hp1 u)
          (Or.inr ENNReal.ofReal_ne_top))
    simp only [mul_zero, add_zero] at hlim
    refine le_antisymm (le_of_mul_le_of_tendsto hr (fun h h0 hh => ?_) hlim) bot_le
    have hSΩ := strip_subset hc hh
    have hSm := measurableSet_strip (c := c) (x := x) h
    have mA : Measurable fun w => ‖TauCeti.W1p.value v w - (lipschitzTrace hb hΩ p) v (c.base w)‖ₑ :=
      (hmv.sub (hmTv.comp continuous_base.measurable)).enorm
    have mB : Measurable fun w => (L : ℝ≥0∞) * (ENNReal.ofReal h * ‖TauCeti.W1p.value u w‖ₑ) :=
      (hmu.enorm.const_mul _).const_mul _
    calc ENNReal.ofReal h * I
        = ∫⁻ w in c.strip x h, ‖(lipschitzTrace hb hΩ p) v (c.base w) - ζ (c.base w) * (lipschitzTrace hb hΩ p) u (c.base w)‖ₑ :=
          (lintegral_strip_base hg h0.le).symm
      _ ≤ ∫⁻ w in c.strip x h, (‖TauCeti.W1p.value v w - (lipschitzTrace hb hΩ p) v (c.base w)‖ₑ +
            (L : ℝ≥0∞) * (ENNReal.ofReal h * ‖TauCeti.W1p.value u w‖ₑ) +
            ENNReal.ofReal M * ‖TauCeti.W1p.value u w - (lipschitzTrace hb hΩ p) u (c.base w)‖ₑ) := by
          refine lintegral_mono_ae ?_
          have hae := ae_restrict_of_ae_restrict_of_subset (hSΩ.trans inter_subset_left) hv
          filter_upwards [hae, ae_restrict_mem hSm] with w hw hwS
          set b := c.base w
          have hdist : dist w b ≤ h := by
            obtain ⟨⟨y, s⟩, ⟨-, hs⟩, rfl⟩ := hwS
            simp only [b, base_chartCoord]
            rw [c.dist_chartCoord, sub_zero, abs_of_pos hs.1]
            exact hs.2
          have hζd : ‖ζ w - ζ b‖ₑ ≤ (L : ℝ≥0∞) * ENNReal.ofReal h := by
            have := hζ.edist_le_mul w b
            rw [edist_eq_enorm_sub, edist_dist] at this
            exact this.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal hdist) _)
          calc ‖(lipschitzTrace hb hΩ p) v b - ζ b * (lipschitzTrace hb hΩ p) u b‖ₑ
              ≤ ‖(lipschitzTrace hb hΩ p) v b - TauCeti.W1p.value v w‖ₑ +
                  ‖(ζ w - ζ b) * TauCeti.W1p.value u w‖ₑ +
                  ‖ζ b * (TauCeti.W1p.value u w - (lipschitzTrace hb hΩ p) u b)‖ₑ := by
                have : (lipschitzTrace hb hΩ p) v b - ζ b * (lipschitzTrace hb hΩ p) u b = ((lipschitzTrace hb hΩ p) v b - TauCeti.W1p.value v w) +
                    (ζ w - ζ b) * TauCeti.W1p.value u w +
                    ζ b * (TauCeti.W1p.value u w - (lipschitzTrace hb hΩ p) u b) := by
                  rw [hw]
                  ring
                rw [this]
                exact (enorm_add_le _ _).trans (add_le_add_left (enorm_add_le _ _) _)
            _ ≤ _ := by
                rw [enorm_sub_rev ((lipschitzTrace hb hΩ p) v b), enorm_mul, enorm_mul]
                refine add_le_add (add_le_add_right ?_ _) (mul_le_mul_left (hMenorm b) _)
                calc ‖ζ w - ζ b‖ₑ * ‖TauCeti.W1p.value u w‖ₑ
                    ≤ (L : ℝ≥0∞) * ENNReal.ofReal h * ‖TauCeti.W1p.value u w‖ₑ :=
                      mul_le_mul_left hζd _
                  _ = _ := by ring
      _ = (∫⁻ w in c.strip x h, ‖TauCeti.W1p.value v w - (lipschitzTrace hb hΩ p) v (c.base w)‖ₑ) +
            (L : ℝ≥0∞) * (ENNReal.ofReal h * ∫⁻ w in c.strip x h, ‖TauCeti.W1p.value u w‖ₑ) +
            ENNReal.ofReal M * ∫⁻ w in c.strip x h, ‖TauCeti.W1p.value u w - (lipschitzTrace hb hΩ p) u (c.base w)‖ₑ :=
          by
          rw [lintegral_add_left (f := fun w =>
              ‖TauCeti.W1p.value v w - (lipschitzTrace hb hΩ p) v (c.base w)‖ₑ +
                (L : ℝ≥0∞) * (ENNReal.ofReal h * ‖TauCeti.W1p.value u w‖ₑ)) (mA.add mB),
            lintegral_add_left (f := fun w =>
              ‖TauCeti.W1p.value v w - (lipschitzTrace hb hΩ p) v (c.base w)‖ₑ) mA,
            lintegral_const_mul (f := fun w => ENNReal.ofReal h * ‖TauCeti.W1p.value u w‖ₑ) _
              (hmu.enorm.const_mul _),
            lintegral_const_mul (f := fun w => ‖TauCeti.W1p.value u w‖ₑ) _ hmu.enorm,
            lintegral_const_mul (f := fun w =>
              ‖TauCeti.W1p.value u w - (lipschitzTrace hb hΩ p) u (c.base w)‖ₑ) _
              ((hmu.sub (hmTu.comp continuous_base.measurable)).enorm)]
      _ ≤ ENNReal.ofReal h * (∫⁻ w in c.strip x h, ‖TauCeti.W1p.gradient v w‖ₑ) +
            (L : ℝ≥0∞) * (ENNReal.ofReal h * ∫⁻ w in c.strip x h, ‖TauCeti.W1p.value u w‖ₑ) +
            ENNReal.ofReal M * (ENNReal.ofReal h *
              ∫⁻ w in c.strip x h, ‖TauCeti.W1p.gradient u w‖ₑ) :=
          add_le_add (add_le_add_left (lintegral_strip_sub_trace_le hb hΩ hp hc h0.le hh v) _)
            (mul_le_mul_right (lintegral_strip_sub_trace_le hb hΩ hp hc h0.le hh u) _)
      _ = ENNReal.ofReal h * ((∫⁻ w in c.strip x h, ‖TauCeti.W1p.gradient v w‖ₑ) +
            (L : ℝ≥0∞) * (∫⁻ w in c.strip x h, ‖TauCeti.W1p.value u w‖ₑ) +
            ENNReal.ofReal M * ∫⁻ w in c.strip x h, ‖TauCeti.W1p.gradient u w‖ₑ) := by ring
  have h0 := ae_boundaryMeasure_of_lintegral_baseSet_eq_zero hc hg hI
  filter_upwards [h0] with z hz hzB
  have := hz hzB
  rwa [enorm_eq_zero, sub_eq_zero] at this

end AnalysisBase.Sobolev
