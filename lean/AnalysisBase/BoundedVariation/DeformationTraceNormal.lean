/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.OuterNormal
import AnalysisBase.Sobolev.LipschitzTraceInequality

/-! # Outer unit normals agree with the chart normals

On a bounded open set with Lipschitz boundary, a field `ν` with `IsOuterUnitNormal Ω ν` (the
divergence theorem for every compactly supported `C¹` field) agrees almost everywhere on the
boundary with the outward normal `c.outwardNormal` of every chart `c` fitting `Ω`, on the chart
ball. This lets the Gauss–Green formula for the trace be stated with any outer unit normal.

* `IsOuterUnitNormal.ae_eq_outwardNormal`: `ν = c.outwardNormal` almost everywhere on the chart
  ball.
-/

set_option autoImplicit false

open MeasureTheory Set Metric AnalysisBase.Domains AnalysisBase.Sobolev
open scoped ENNReal ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

variable {n : ℕ}

/-- **An outer unit normal agrees with the normal of a fitting chart** almost everywhere on the
part of the boundary in the chart ball. -/
theorem IsOuterUnitNormal.ae_eq_outwardNormal {Ω : Set (Ambient (n + 1))} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hL : HasLipschitzBoundary Ω)
    {ν : Ambient (n + 1) → Ambient (n + 1)} (hν : IsOuterUnitNormal Ω ν)
    {c : LipschitzChart n} {x₀ : Ambient (n + 1)} (hfit : c.Fits Ω x₀) :
    ∀ᵐ x ∂boundaryMeasure Ω, x ∈ ball x₀ c.radius → ν x = c.outwardNormal x := by
  obtain ⟨ν₀, hν₀, hnorm⟩ := exists_isOutwardNormal (Ω := ⟨Ω, hΩ⟩) hb hL
  have hν₀' : IsOutwardNormal Ω ν₀ := hν₀
  have hfin := isFiniteMeasure_boundaryMeasure hΩ hb hL
  set σ := boundaryMeasure Ω with hσ
  have hcomp : ∀ᵐ x ∂σ, x ∈ ball x₀ c.radius → ν₀ x = c.outwardNormal x := hν₀.2 c x₀ hfit
  have hcoord : ∀ i : Fin (n + 1), ∀ᵐ x ∂σ, ν x i = ν₀ x i := by
    intro i
    have hbd : ∀ (μ : Ambient (n + 1) → Ambient (n + 1)), Measurable μ →
        (∀ᵐ x ∂σ, ‖μ x‖ = 1) → Integrable (fun x => μ x i) σ := fun μ hm hn => by
      refine Integrable.of_bound (C := 1)
        ((EuclideanSpace.proj i : Ambient (n + 1) →L[ℝ] ℝ).continuous.measurable.comp hm
          |>.aestronglyMeasurable) ?_
      filter_upwards [hn] with x hx
      rw [← hx]
      simpa using PiLp.norm_apply_le (μ x) i
    have h1 := hbd ν hν.1 hν.2.1
    have h2 := hbd ν₀ hν₀.1 (Filter.Eventually.of_forall hnorm)
    refine ae_eq_of_integral_contDiff_smul_eq (μ := σ) h1.locallyIntegrable h2.locallyIntegrable
      fun g hg hgc => ?_
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
    -- the divergence theorem for `ν`
    have hφ : ContDiff ℝ 1 (fun x => g x • (EuclideanSpace.single i (1 : ℝ) : Ambient (n + 1))) :=
      hg1.smul contDiff_const
    have hφc : HasCompactSupport
        (fun x => g x • (EuclideanSpace.single i (1 : ℝ) : Ambient (n + 1))) :=
      hgc.smul_right
    obtain ⟨-, hdiv⟩ := hν.2.2 _ hφ hφc
    have hdivg : ∀ x, euclidDiv
        (fun x => g x • (EuclideanSpace.single i (1 : ℝ) : Ambient (n + 1))) x =
        fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) := by
      intro x
      unfold euclidDiv
      rw [Finset.sum_eq_single i]
      · congr 1
        simp
      · intro j _ hj
        simp [hj]
      · simp
    simp only [hdivg] at hdiv
    have e1 : ∀ x, ⟪g x • (EuclideanSpace.single i (1 : ℝ) : Ambient (n + 1)), ν x⟫ =
        g x • ν x i := fun x => by
      simp [real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp only [e1] at hdiv
    -- the divergence theorem for `ν₀`
    have h3 := integral_fderiv_apply_eq_integral_boundaryMeasure
      (Ω := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (Ambient (n + 1)))) hb hL hν₀' hg1
      (EuclideanSpace.single i (1 : ℝ))
    simp only [TopologicalSpace.Opens.coe_mk] at h3
    have e2 : ∀ x, g x * ⟪ν₀ x, EuclideanSpace.single i (1 : ℝ)⟫ = g x • ν₀ x i := fun x => by
      simp [EuclideanSpace.inner_single_right]
    simp only [e2] at h3
    rw [← hdiv, h3]
  filter_upwards [ae_all_iff.2 hcoord, hcomp] with x hx hx2 hxb
  rw [← hx2 hxb]
  exact PiLp.ext hx

end AnalysisBase.BoundedVariation
