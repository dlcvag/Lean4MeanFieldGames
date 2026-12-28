/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.LipschitzTraceZero
import AnalysisBase.Sobolev.BoundaryInequality

/-!
# Inequalities on a portion of the boundary and the trace

For a bounded open set `Ω ⊆ ℝ^(n+1)` with Lipschitz boundary, `1 ≤ p < ∞`, `u ∈ W^{1,p}(Ω)`, a level
`k` and an open set `B`, the Sobolev reading `BoundaryLEOn u k B` of "`u ≤ k` on `∂Ω ∩ B`"
(`ζ (u - k)⁺ ∈ W^{1,p}_0(Ω)` for every nonnegative test function `ζ` supported in `B`) holds if and
only if `Tu ≤ k` almost everywhere on `∂Ω ∩ B` for the surface measure. Kinderlehrer and
Stampacchia, *An Introduction to Variational Inequalities and Their Applications*, Chapter II,
Definition 5.1, use a different reading (limits of Lipschitz functions `≥ 0` on the set), whose
equivalence with this one is not proved here.

Both directions rest on `T(ζ (u - k)⁺) = ζ (Tu - k)⁺` (`lipschitzTrace_mul_ae_eq`,
`lipschitzTrace_comp_ae_eq`) and on `W^{1,p}_0(Ω) = ker T`
(`mem_w1p0Submodule_iff_lipschitzTrace_eq_zero`).

## Main results

* `boundaryLEOn_iff_lipschitzTrace`, `boundaryLE_iff_lipschitzTrace`.
-/

noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace
open scoped ENNReal NNReal ContDiff Topology Gradient

namespace AnalysisBase.Sobolev

open AnalysisBase.Domains

variable {n : ℕ} {Ω : Opens (Ambient (n + 1))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- `(u - k)⁺` as an element of `W^{1,p}(Ω)`, for bounded `Ω` (constants are in `Lᵖ(Ω)`). -/
theorem exists_posPart_sub (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1)))) (hp : p ≠ ⊤)
    (u : W1p volume Ω p) (k : ℝ) :
    ∃ v : W1p volume Ω p, (TauCeti.W1p.value v : Ambient (n + 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))]
        fun z => max (TauCeti.W1p.value u z - k) 0 := by
  haveI : IsFiniteMeasure (volume.restrict (Ω : Set (Ambient (n + 1)))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hmem : MemLp (fun z => max (TauCeti.W1p.value u z - k) 0) p
      (volume.restrict (Ω : Set (Ambient (n + 1)))) := by
    have h1 : MemLp (fun z => TauCeti.W1p.value u z - k) p
        (volume.restrict (Ω : Set (Ambient (n + 1)))) :=
      (Lp.memLp _).sub (memLp_const k)
    refine h1.mono (h1.aestronglyMeasurable.sup aestronglyMeasurable_const)
      (Eventually.of_forall fun z => ?_)
    simp only [Real.norm_eq_abs]
    simpa using abs_max_sub_max_le_abs (TauCeti.W1p.value u z - k) 0 0
  exact ⟨w1p_posPartAboveOfMemLp hp k u hmem, w1p_value_posPartAboveOfMemLp_ae hp k u hmem⟩

/-- **The trace of `ζ (u - k)⁺`** is `ζ (Tu - k)⁺`, for `ζ` smooth with compact support. -/
theorem lipschitzTrace_mul_posPart_ae_eq
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) (hp : p ≠ ⊤)
    (u : W1p volume Ω p) (k : ℝ) {ζ : Ambient (n + 1) → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) (w : W1p volume Ω p)
    (hw : (TauCeti.W1p.value w : Ambient (n + 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))]
        fun z => ζ z * max (TauCeti.W1p.value u z - k) 0) :
    (lipschitzTrace hb hΩ p w : Ambient (n + 1) → ℝ)
      =ᵐ[boundaryMeasure (Ω : Set (Ambient (n + 1)))]
        fun z => ζ z * max (lipschitzTrace hb hΩ p u z - k) 0 := by
  obtain ⟨v, hv⟩ := exists_posPart_sub hb hp u k
  have hθ : LipschitzWith 1 fun t : ℝ => max (t - k) 0 := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    exact (abs_max_sub_max_le_abs (a - k) (b - k) 0).trans_eq (congrArg abs (by ring))
  have hTv := lipschitzTrace_comp_ae_eq hb hΩ hp hθ u v hv
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hζc hζ (by simp)
  obtain ⟨M, hM⟩ := hζ.continuous.bounded_above_of_compact_support hζc
  have hwv : (TauCeti.W1p.value w : Ambient (n + 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))]
        fun z => ζ z * TauCeti.W1p.value v z := by
    filter_upwards [hw, hv] with z h1 h2
    rw [h1, h2]
  have hTw := lipschitzTrace_mul_ae_eq hb hΩ hp hL (M := M) (fun z => by
    simpa [Real.norm_eq_abs] using hM z) v w hwv
  filter_upwards [hTw, hTv] with z h1 h2
  rw [h1, h2]

/-- A `W^{1,p}(Ω)` element with value `ζ (u - k)⁺`, `ζ` smooth with compact support. -/
theorem exists_value_eq_mul_posPart (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hp : p ≠ ⊤) (u : W1p volume Ω p) (k : ℝ) {ζ : Ambient (n + 1) → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) :
    ∃ w : W1p volume Ω p, (TauCeti.W1p.value w : Ambient (n + 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))]
        fun z => ζ z * max (TauCeti.W1p.value u z - k) 0 := by
  obtain ⟨v, hv⟩ := exists_posPart_sub hb hp u k
  obtain ⟨M1, hM1⟩ := hζ.continuous.bounded_above_of_compact_support hζc
  obtain ⟨M2, hM2⟩ := (hζ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hζc.fderiv (𝕜 := ℝ))
  set M := max (max M1 M2) 0
  have hM : 0 ≤ M := le_max_right _ _
  have hζM : ∀ z ∈ Ω, |ζ z| ≤ M := fun z _ => by
    have := hM1 z
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hgM : ∀ z ∈ Ω, ‖∇ ζ z‖ ≤ M := fun z _ => by
    rw [gradient, LinearIsometryEquiv.norm_map]
    exact (hM2 z).trans ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨w1p_contDiffSMul ζ hζ hM hζM hgM v, ?_⟩
  filter_upwards [w1p_value_contDiffSMul_ae hζ hM hζM hgM v, hv] with z h1 h2
  rw [h1, smul_eq_mul, h2]

/-- **Inequality on a portion of the boundary and the trace**: `u ≤ k` on `∂Ω ∩ B` in the sense of
`W^{1,p}(Ω)` if and only if `Tu ≤ k`
`σ`-almost everywhere on `∂Ω ∩ B`. -/
theorem boundaryLEOn_iff_lipschitzTrace
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) (hp : p ≠ ⊤)
    (u : W1p volume Ω p) (k : ℝ) (B : Opens (Ambient (n + 1))) :
    BoundaryLEOn u k B ↔
      ∀ᵐ z ∂boundaryMeasure (Ω : Set (Ambient (n + 1))),
        z ∈ (B : Set (Ambient (n + 1))) → lipschitzTrace hb hΩ p u z ≤ k := by
  constructor
  · intro h
    -- for each point of `B`, a bump function positive near it, supported in `B`
    have hloc : ∀ z0 : (B : Set (Ambient (n + 1))), ∃ ρ > 0,
        ∀ᵐ z ∂boundaryMeasure (Ω : Set (Ambient (n + 1))),
          z ∈ ball (z0 : Ambient (n + 1)) ρ → lipschitzTrace hb hΩ p u z ≤ k := by
      rintro ⟨z0, hz0⟩
      obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.1 B.isOpen z0 hz0
      let f : ContDiffBump z0 := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
      have hfB : tsupport f ⊆ B := by
        rw [f.tsupport_eq]
        exact (closedBall_subset_ball (show ε / 2 < ε by linarith)).trans hεB
      obtain ⟨w, hw0, hw⟩ := h f f.contDiff f.hasCompactSupport hfB (fun z => f.nonneg)
      have hT0 : lipschitzTrace hb hΩ p w = 0 :=
        lipschitzTrace_eq_zero_of_mem_w1p0Submodule hb hΩ hp hw0
      have hTw := lipschitzTrace_mul_posPart_ae_eq hb hΩ hp u k f.contDiff f.hasCompactSupport
        w hw
      refine ⟨ε / 2, by positivity, ?_⟩
      filter_upwards [hTw, Lp.coeFn_zero ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1)))),
        show (lipschitzTrace hb hΩ p w : Ambient (n + 1) → ℝ) =ᵐ[_] 0 by
          rw [hT0]; exact Lp.coeFn_zero _ _ _] with z h1 h2 h3 hz
      have hpos : 0 < f z := f.pos_of_mem_ball hz
      have : f z * max (lipschitzTrace hb hΩ p u z - k) 0 = 0 := by
        rw [← h1, h3]
        rfl
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hpos.ne'
      · have := le_of_eq h
        rw [max_le_iff] at this
        linarith [this.1]
    choose ρ hρ hρae using hloc
    obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun z0 : (B : Set (Ambient (n + 1))) => ball (z0 : Ambient (n + 1)) (ρ z0))
      (fun _ => isOpen_ball)
    have hall : ∀ᵐ z ∂boundaryMeasure (Ω : Set (Ambient (n + 1))), ∀ z0 ∈ T,
        z ∈ ball (z0 : Ambient (n + 1)) (ρ z0) → lipschitzTrace hb hΩ p u z ≤ k :=
      (ae_ball_iff hTc).2 fun z0 _ => hρae z0
    filter_upwards [hall] with z hz hzB
    have hmem : z ∈ ⋃ z0 : (B : Set (Ambient (n + 1))), ball (z0 : Ambient (n + 1)) (ρ z0) :=
      mem_iUnion.2 ⟨⟨z, hzB⟩, mem_ball_self (hρ ⟨z, hzB⟩)⟩
    rw [← hTU] at hmem
    obtain ⟨z0, hz0T, hzb⟩ := mem_iUnion₂.1 hmem
    exact hz z0 hz0T hzb
  · intro h ζ hζ hζc hts hnn
    obtain ⟨w, hw⟩ := exists_value_eq_mul_posPart hb hp u k hζ hζc
    refine ⟨w, ?_, hw⟩
    refine mem_w1p0Submodule_of_lipschitzTrace_eq_zero hb hΩ hp ?_
    have hTw := lipschitzTrace_mul_posPart_ae_eq hb hΩ hp u k hζ hζc w hw
    refine Lp.ext ?_
    filter_upwards [hTw, h, Lp.coeFn_zero ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1))))]
      with z h1 h2 h3
    rw [h1, h3]
    by_cases hz : ζ z = 0
    · rw [hz, zero_mul]
      rfl
    · have hzB : z ∈ (B : Set (Ambient (n + 1))) := hts (subset_tsupport _ hz)
      rw [max_eq_right (by linarith [h2 hzB]), mul_zero]
      rfl

/-- On the whole boundary: `BoundaryLE u k` if and only if `Tu ≤ k` `σ`-almost everywhere. -/
theorem boundaryLE_iff_lipschitzTrace
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) (hp : p ≠ ⊤)
    (u : W1p volume Ω p) (k : ℝ) :
    BoundaryLE u k ↔
      ∀ᵐ z ∂boundaryMeasure (Ω : Set (Ambient (n + 1))), lipschitzTrace hb hΩ p u z ≤ k := by
  rw [← boundaryLEOn_univ_iff hb, boundaryLEOn_iff_lipschitzTrace hb hΩ hp]
  simp

end AnalysisBase.Sobolev
