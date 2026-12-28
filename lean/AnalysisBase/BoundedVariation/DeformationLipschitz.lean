/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Deformation
import AnalysisBase.Spec.Domains.OuterNormal
import AnalysisBase.Spec.Domains.LipschitzBoundary
import AnalysisBase.BoundedVariation.DeformationCompactEmbedding
import AnalysisBase.BoundedVariation.DeformationTraceStrict
import AnalysisBase.BoundedVariation.DeformationZeroExtend
import AnalysisBase.BoundedVariation.DeformationStraussWhole
import AnalysisBase.BoundedVariation.DeformationPoincareKornL1

/-!
# Bounded deformation on bounded Lipschitz domains

The three results of the challenge. The compact embedding `BD(Ω) ↪ L¹(Ω)` (Temam and Strang,
*Functions of bounded deformation*, 1980) is proved in `DeformationCompactEmbedding`, which the
Poincaré–Korn inequality in the BD norm uses, and is available here.

* `AnalysisBase.BoundedVariation.bd_compact_embedding`: the compact embedding, from
  `DeformationCompactEmbedding`.
* `AnalysisBase.BoundedVariation.bd_poincare_korn`: the Poincaré–Korn inequality in
  `L^{(n+1)/n}`, from the inequality in the BD norm, the extension by zero
  (`ZeroExtend.exists_zeroExtend_bound`) and Strauss's inequality on the whole space
  (`StraussWhole.bd_strauss_whole`).
* `AnalysisBase.BoundedVariation.bd_trace_theorem`: the trace theorem (Temam and Strang, 1980,
  Theorem 1.1, and continuity for strict convergence, Anzellotti and Giaquinta, 1980), with the
  trace `bdTrace Ω`: assembled from `bdTrace_theorem_partial`, `bdTrace_surjective` and
  `bdTrace_tendsto_of_strict`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

variable {n : ℕ}

/-- **Poincaré–Korn inequality.** On a bounded connected Lipschitz domain in `ℝ^{n+1}`, a field
of bounded deformation is within `C |ε(u)|(Ω)` of a rigid displacement in `L^{(n+1)/n}(Ω)`.
For `n = 0` the exponent `(n + 1) / n` is `1 / 0 = ∞` in `ℝ≥0∞`. -/
theorem bd_poincare_korn {Ω : Set (E (n + 1))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (hL : HasLipschitzBoundary Ω) :
    ∃ C : ℝ≥0, ∀ u : E (n + 1) → E (n + 1), MemBD Ω u →
      ∃ r : E (n + 1) → E (n + 1), IsRigidMotion r ∧
        eLpNorm (u - r) ((n + 1 : ℝ≥0∞) / n) (volume.restrict Ω) ≤
          C * deformationVariation Ω u := by
  obtain ⟨CE, hCEtop, hCE⟩ := ZeroExtend.exists_zeroExtend_bound hΩ hb hL
  obtain ⟨CS, hCStop, hCS⟩ := StraussWhole.bd_strauss_whole n
  obtain ⟨CP, hCP⟩ := bd_poincare_korn_bdNorm hΩ hb hc hL
  refine ⟨(CS * CE).toNNReal * CP, fun u hu => ?_⟩
  obtain ⟨r, hr, hle⟩ := hCP u hu
  refine ⟨r, hr, ?_⟩
  have hrBD := memBD_rigid_of_isBounded hb hr
  have hw : MemBD Ω (u - r) := by
    refine ⟨hu.1.sub hrBD.1, ?_⟩
    have h := deformationVariation_sub_le hu.1 hrBD.1
    rw [deformationVariation_rigid hr, add_zero] at h
    exact lt_of_le_of_lt h hu.2
  obtain ⟨hwu, hwv⟩ := hCE (u - r) hw
  have hsupp : Bornology.IsBounded (Function.support (Ω.indicator (u - r))) :=
    hb.subset (Set.support_indicator_subset)
  have hS := hCS _ hwu hsupp
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet.nullMeasurableSet]
  calc eLpNorm (Ω.indicator (u - r)) ((n + 1 : ℝ≥0∞) / n) volume
      ≤ CS * deformationVariation univ (Ω.indicator (u - r)) := hS
    _ ≤ CS * (CE * bdNorm Ω (u - r)) := by gcongr
    _ ≤ CS * (CE * (CP * deformationVariation Ω u)) := by gcongr
    _ = (((CS * CE).toNNReal * CP : ℝ≥0) : ℝ≥0∞) * deformationVariation Ω u := by
        rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (ENNReal.mul_ne_top hCStop.ne hCEtop.ne)]
        ring

/-- **The trace theorem.** On a bounded Lipschitz domain with outer unit normal `ν` there is a
trace `γ` from BD onto `L¹(∂Ω, H^{n})`: bounded by the BD norm, equal to the boundary values of
fields continuous on `closure Ω`, satisfying the Gauss–Green formula
`∫_Ω (uᵢ ∂ⱼφ + uⱼ ∂ᵢφ)/2 + ∫ φ dεᵢⱼ = ∫_∂Ω φ (γuᵢ νⱼ + γuⱼ νᵢ)/2 dH^{n}`,
and continuous for strict convergence. -/
theorem bd_trace_theorem {Ω : Set (E (n + 1))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hL : HasLipschitzBoundary Ω) {ν : E (n + 1) → E (n + 1)} (hν : IsOuterUnitNormal Ω ν) :
    ∃ γ : (E (n + 1) → E (n + 1)) → E (n + 1) → E (n + 1),
      (∀ u : E (n + 1) → E (n + 1), MemBD Ω u →
        Integrable (γ u) (Sobolev.boundaryMeasure Ω)) ∧
      (∃ C : ℝ≥0, ∀ u : E (n + 1) → E (n + 1), MemBD Ω u →
        eLpNorm (γ u) 1 (Sobolev.boundaryMeasure Ω) ≤ C * bdNorm Ω u) ∧
      (∀ g : E (n + 1) → E (n + 1), Integrable g (Sobolev.boundaryMeasure Ω) →
        ∃ u : E (n + 1) → E (n + 1), MemBD Ω u ∧ γ u =ᵐ[Sobolev.boundaryMeasure Ω] g) ∧
      (∀ u : E (n + 1) → E (n + 1), MemBD Ω u → ContinuousOn u (closure Ω) →
        γ u =ᵐ[Sobolev.boundaryMeasure Ω] u) ∧
      (∀ (u : E (n + 1) → E (n + 1))
        (ε : Fin (n + 1) → Fin (n + 1) → SignedMeasure (E (n + 1))),
        HasBDDerivative Ω u ε → ∀ φ : E (n + 1) → ℝ, ContDiff ℝ 1 φ →
        HasCompactSupport φ → ∀ i j : Fin (n + 1),
          (∫ x in Ω, (u x i * coordDeriv φ j x + u x j * coordDeriv φ i x) / 2) +
              (∫ᵛ x, φ x ∂• ε i j) =
            ∫ x, φ x * ((γ u x i * ν x j + γ u x j * ν x i) / 2) ∂Sobolev.boundaryMeasure Ω) ∧
      (∀ (u : ℕ → E (n + 1) → E (n + 1)) (v : E (n + 1) → E (n + 1)),
        (∀ k, MemBD Ω (u k)) → MemBD Ω v →
        Tendsto (fun k => eLpNorm (u k - v) 1 (volume.restrict Ω)) atTop (𝓝 0) →
        Tendsto (fun k => deformationVariation Ω (u k)) atTop
          (𝓝 (deformationVariation Ω v)) →
        Tendsto (fun k => eLpNorm (γ (u k) - γ v) 1 (Sobolev.boundaryMeasure Ω)) atTop
          (𝓝 0)) := by
  obtain ⟨h1, h2, h4, h5⟩ := bdTrace_theorem_partial hΩ hb hL hν
  exact ⟨bdTrace Ω, h1, h2, bdTrace_surjective hΩ hb hL, h4, h5,
    fun u v hu hv hc hs => bdTrace_tendsto_of_strict hΩ hb hL hu hv hc hs⟩

end AnalysisBase.BoundedVariation
