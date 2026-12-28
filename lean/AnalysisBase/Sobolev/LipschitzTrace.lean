/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.LipschitzTraceInequality
import AnalysisBase.Sobolev.LipschitzExtension
import AnalysisBase.Sobolev.BoxSobolevTrace

/-!
# The trace operator on a bounded Lipschitz domain

Let `Ω ⊆ ℝ^(n+1)` be a bounded open set with Lipschitz boundary, `σ = H^n ⌞ ∂Ω` its surface
measure (`boundaryMeasure`) and `1 ≤ p < ⊤`. Restriction to `∂Ω` of smooth compactly supported
functions extends to a bounded linear operator `T : W^{1,p}(Ω) → Lᵖ(∂Ω, σ)` (Evans, *Partial
Differential Equations*, 2nd ed., §5.5, Theorem 1, Step 4; Evans and Gariepy, *Measure Theory and
Fine Properties of Functions*, revised ed., §4.3, Theorem 4.6, proof, Step 4): the trace inequality
of `LipschitzTraceInequality` bounds the restriction on a dense subspace
(`dense_contDiff_hasCompactSupport_of_hasLipschitzBoundary`).

## Main definitions and results

* `testToW1p Ω p`: test functions on `ℝ^(n+1)`, restricted to `Ω`, as elements of `W^{1,p}(Ω)`.
* `boundaryRestrict`: their restrictions to `∂Ω`, as elements of `Lᵖ(σ)`.
* `lipschitzTrace hΩo hb hΩ p hp`: the trace operator.
* `lipschitzTrace_testToW1p`: the trace of a test function is its restriction.
* `IsBoundaryTrace.eq_lipschitzTrace`: a trace operator in the sense of `IsBoundaryTrace` is
  `lipschitzTrace`.
-/

noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace
open scoped ENNReal NNReal ContDiff Distributions Gradient

namespace AnalysisBase.Sobolev

open AnalysisBase.Domains

variable {n : ℕ}

/-! ### Test functions in `W^{1,p}(Ω)` and on `∂Ω` -/

section TestFunctions

variable (Ω : Opens (Ambient (n + 1))) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Test functions on `ℝ^(n+1)`, restricted to `Ω`, as elements of `W^{1,p}(Ω)`. -/
def testToW1p : 𝓓((⊤ : Opens (Ambient (n + 1))), ℝ) →ₗ[ℝ] W1p volume Ω p :=
  (w1p_restrictL (le_top : Ω ≤ ⊤)).toLinearMap ∘ₗ TauCeti.W1p.ofTestFunctionₗ volume ⊤ p

variable {Ω p}

theorem value_testToW1p_ae (φ : 𝓓((⊤ : Opens (Ambient (n + 1))), ℝ)) :
    (TauCeti.W1p.value (testToW1p Ω p φ) : Ambient (n + 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))] (φ : Ambient (n + 1) → ℝ) := by
  have e1 := w1p_value_restrictL_ae (le_top : Ω ≤ ⊤)
    (TauCeti.W1p.ofTestFunctionₗ (volume : Measure (Ambient (n + 1))) ⊤ p φ)
  have e2 := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 (le_top : Ω ≤ ⊤))
    (TauCeti.testFunctionLp_apply_ae (mu := (volume : Measure (Ambient (n + 1)))) (Omega := ⊤) p φ)
  rw [TauCeti.W1p.value_ofTestFunctionₗ] at e1
  filter_upwards [e1, e2] with y a b
  exact a.trans b

theorem gradient_testToW1p_ae (φ : 𝓓((⊤ : Opens (Ambient (n + 1))), ℝ)) :
    (TauCeti.W1p.gradient (testToW1p Ω p φ) : Ambient (n + 1) → Ambient (n + 1))
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))] ∇ (φ : Ambient (n + 1) → ℝ) := by
  have e1 := w1p_gradient_restrictL_ae (le_top : Ω ≤ ⊤)
    (TauCeti.W1p.ofTestFunctionₗ (volume : Measure (Ambient (n + 1))) ⊤ p φ)
  have e2 := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 (le_top : Ω ≤ ⊤))
    (TauCeti.gradientTestFunctionLp_apply_ae (mu := (volume : Measure (Ambient (n + 1))))
      (Omega := ⊤) p φ)
  rw [TauCeti.W1p.gradient_ofTestFunctionₗ] at e1
  filter_upwards [e1, e2] with y a b
  exact a.trans b

/-- Restrictions of test functions are dense in `W^{1,p}(Ω)`, `p < ⊤`, for bounded Lipschitz `Ω`
(the proof of `dense_contDiff_hasCompactSupport_of_hasLipschitzBoundary`). -/
theorem denseRange_testToW1p (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) (hp : p ≠ ⊤) :
    DenseRange (testToW1p Ω p) := by
  obtain ⟨R, hR0⟩ := hb.subset_ball (0 : Ambient (n + 1))
  have hR : closure (Ω : Set (Ambient (n + 1))) ⊆ Metric.ball (0 : Ambient (n + 1)) (R + 1) :=
    (closure_mono hR0).trans (Metric.closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_ball (by linarith)))
  obtain ⟨ext, hext⟩ := exists_extensionL_of_hasLipschitzBoundary hb hΩ
    (Metric.isOpen_ball (x := (0 : Ambient (n + 1))) (ε := R + 1)) hR p
  intro u
  have hu : w1p_restrictL (le_top : Ω ≤ ⊤) (ext u) = u := (hext u).1
  have hmem : ext u ∈ closure (Set.range (TauCeti.W1p.ofTestFunctionₗ (volume :
      Measure (Ambient (n + 1))) ⊤ p)) := TauCeti.W1p.denseRange_ofTestFunctionₗ_top hp (ext u)
  have h1 := image_closure_subset_closure_image
    (w1p_restrictL (le_top : Ω ≤ ⊤) (mu := (volume : Measure (Ambient (n + 1))))
      (p := p)).continuous ⟨_, hmem, rfl⟩
  rw [hu] at h1
  refine closure_mono ?_ h1
  rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
  exact ⟨φ, rfl⟩

end TestFunctions

section Restrict

variable {Ω : Set (Ambient (n + 1))} {p : ℝ≥0∞}

theorem memLp_testFunction_boundaryMeasure [IsFiniteMeasure (boundaryMeasure Ω)]
    (φ : 𝓓((⊤ : Opens (Ambient (n + 1))), ℝ)) :
    MemLp (φ : Ambient (n + 1) → ℝ) p (boundaryMeasure Ω) := by
  obtain ⟨M, hM⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  exact MemLp.of_bound φ.continuous.aestronglyMeasurable M (Eventually.of_forall hM)

variable (Ω p) in
/-- Restriction of test functions to `∂Ω`, as elements of `Lᵖ(σ)`. -/
def boundaryRestrict [IsFiniteMeasure (boundaryMeasure Ω)] [Fact (1 ≤ p)] :
    𝓓((⊤ : Opens (Ambient (n + 1))), ℝ) →ₗ[ℝ] Lp ℝ p (boundaryMeasure Ω) where
  toFun φ := (memLp_testFunction_boundaryMeasure φ).toLp _
  map_add' φ ψ := by
    rw [← MemLp.toLp_add]
    rfl
  map_smul' c φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    rfl

theorem boundaryRestrict_ae [IsFiniteMeasure (boundaryMeasure Ω)] [Fact (1 ≤ p)]
    (φ : 𝓓((⊤ : Opens (Ambient (n + 1))), ℝ)) :
    (boundaryRestrict Ω p φ : Ambient (n + 1) → ℝ) =ᵐ[boundaryMeasure Ω]
      (φ : Ambient (n + 1) → ℝ) :=
  (memLp_testFunction_boundaryMeasure φ).coeFn_toLp

end Restrict

/-! ### The bound on test functions -/

/-- For `1 ≤ r` and `X, Y ∈ [0, ∞]`, `(X + Y)^(1/r) ≤ X^(1/r) + Y^(1/r)`. -/
theorem rpow_inv_add_le {r : ℝ} (hr : 1 ≤ r) (X Y : ℝ≥0∞) :
    (X + Y) ^ r⁻¹ ≤ X ^ r⁻¹ + Y ^ r⁻¹ := by
  have hr0 : 0 < r := by linarith
  have h := ENNReal.rpow_add_rpow_le_add (X ^ r⁻¹) (Y ^ r⁻¹) hr
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, inv_mul_cancel₀ hr0.ne', ENNReal.rpow_one,
    ENNReal.rpow_one, one_div] at h

variable {Ω : Opens (Ambient (n + 1))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The trace bound on test functions**: there is `K` with
`‖φ|_{∂Ω}‖_{Lᵖ(σ)} ≤ K ‖φ‖_{W^{1,p}(Ω)}`. -/
theorem exists_norm_boundaryRestrict_le (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) (hp : p ≠ ⊤)
    [IsFiniteMeasure (boundaryMeasure (Ω : Set (Ambient (n + 1))))] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ φ : 𝓓((⊤ : Opens (Ambient (n + 1))), ℝ),
      ‖boundaryRestrict (Ω : Set (Ambient (n + 1))) p φ‖ ≤ K * ‖testToW1p Ω p φ‖ := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set r := p.toReal with hr
  have hr1 : 1 ≤ r := by
    rw [hr, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hp ‹_›
  have hr0 : 0 < r := by linarith
  obtain ⟨C, hC, hle⟩ := exists_lintegral_boundaryMeasure_le Ω.isOpen hb hΩ hr1
  refine ⟨2 * (C ^ r⁻¹).toReal, by positivity, fun φ => ?_⟩
  set u := testToW1p Ω p φ
  have hφ1 : ContDiff ℝ 1 (φ : Ambient (n + 1) → ℝ) := φ.contDiff.of_le (by simp)
  -- The `Lᵖ(Ω)` norms of `φ` and `Dφ` are those of the value and gradient of `u`.
  have hv : eLpNorm (TauCeti.W1p.value u) p (volume.restrict (Ω : Set (Ambient (n + 1)))) =
      (∫⁻ z in (Ω : Set (Ambient (n + 1))), ‖(φ : Ambient (n + 1) → ℝ) z‖ₑ ^ r) ^ r⁻¹ := by
    rw [eLpNorm_congr_ae (value_testToW1p_ae φ), eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp
      φ.continuous.aestronglyMeasurable, one_div]
  have hg : eLpNorm (TauCeti.W1p.gradient u) p (volume.restrict (Ω : Set (Ambient (n + 1)))) =
      (∫⁻ z in (Ω : Set (Ambient (n + 1))),
        ‖fderiv ℝ (φ : Ambient (n + 1) → ℝ) z‖ₑ ^ r) ^ r⁻¹ := by
    rw [eLpNorm_congr_ae (gradient_testToW1p_ae φ), eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp
      (TauCeti.continuous_gradient_testFunction φ).aestronglyMeasurable,
      one_div]
    congr 2
    funext z
    rw [gradient, ← ofReal_norm, ← ofReal_norm, LinearIsometryEquiv.norm_map]
  have hσ : eLpNorm (φ : Ambient (n + 1) → ℝ) p (boundaryMeasure (Ω : Set (Ambient (n + 1)))) ≤
      C ^ r⁻¹ * (eLpNorm (TauCeti.W1p.value u) p (volume.restrict (Ω : Set (Ambient (n + 1)))) +
        eLpNorm (TauCeti.W1p.gradient u) p (volume.restrict (Ω : Set (Ambient (n + 1))))) := by
    rw [hv, hg, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp φ.continuous.aestronglyMeasurable,
      one_div]
    calc (∫⁻ z, ‖(φ : Ambient (n + 1) → ℝ) z‖ₑ ^ r
            ∂boundaryMeasure (Ω : Set (Ambient (n + 1)))) ^ r⁻¹
        ≤ (C * ∫⁻ z in (Ω : Set (Ambient (n + 1))), sobolevDensity φ r z) ^ r⁻¹ :=
          ENNReal.rpow_le_rpow (hle _ hφ1) (inv_nonneg.2 hr0.le)
      _ = C ^ r⁻¹ * ((∫⁻ z in (Ω : Set (Ambient (n + 1))), ‖(φ : Ambient (n + 1) → ℝ) z‖ₑ ^ r) +
            ∫⁻ z in (Ω : Set (Ambient (n + 1))),
              ‖fderiv ℝ (φ : Ambient (n + 1) → ℝ) z‖ₑ ^ r) ^ r⁻¹ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr0.le)]
          simp only [sobolevDensity]
          rw [lintegral_add_left (hφ1.continuous.measurable.enorm.pow_const r)]
      _ ≤ _ := mul_le_mul_right (rpow_inv_add_le hr1 _ _) _
  have hfin : C ^ r⁻¹ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hr0.le) hC
  rw [boundaryRestrict, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
  calc (eLpNorm (φ : Ambient (n + 1) → ℝ) p (boundaryMeasure (Ω : Set (Ambient (n + 1))))).toReal
      ≤ (C ^ r⁻¹ * (‖TauCeti.W1p.value u‖ₑ + ‖TauCeti.W1p.gradient u‖ₑ)).toReal := by
        refine ENNReal.toReal_mono (ENNReal.mul_ne_top hfin (ENNReal.add_ne_top.2
          ⟨enorm_ne_top, enorm_ne_top⟩)) ?_
        rw [Lp.enorm_def, Lp.enorm_def]
        exact hσ
    _ = (C ^ r⁻¹).toReal * (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_add enorm_ne_top enorm_ne_top, toReal_enorm,
          toReal_enorm]
    _ ≤ (C ^ r⁻¹).toReal * (‖u‖ + ‖u‖) := by
        gcongr
        · exact TauCeti.W1p.norm_value_le u
        · exact TauCeti.W1p.norm_gradient_le u
    _ = 2 * (C ^ r⁻¹).toReal * ‖u‖ := by ring

/-! ### The trace operator -/

/-- **The trace operator** `T : W^{1,p}(Ω) → Lᵖ(∂Ω, σ)` of a bounded open set with Lipschitz
boundary, `1 ≤ p < ⊤` (Evans, §5.5, Theorem 1): the continuous extension of restriction to `∂Ω`
from the dense subspace of restrictions of test functions. -/
def lipschitzTrace (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1)))) :=
  haveI := isFiniteMeasure_boundaryMeasure Ω.isOpen hb hΩ
  (boundaryRestrict (Ω : Set (Ambient (n + 1))) p).extendOfNorm (testToW1p Ω p)

theorem lipschitzTrace_def (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    [IsFiniteMeasure (boundaryMeasure (Ω : Set (Ambient (n + 1))))] :
    lipschitzTrace hb hΩ p =
      (boundaryRestrict (Ω : Set (Ambient (n + 1))) p).extendOfNorm (testToW1p Ω p) :=
  rfl

/-- The trace of (the restriction of) a test function is its restriction to `∂Ω`. -/
theorem lipschitzTrace_testToW1p (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) (hp : p ≠ ⊤)
    (φ : 𝓓((⊤ : Opens (Ambient (n + 1))), ℝ)) :
    (lipschitzTrace hb hΩ p (testToW1p Ω p φ) : Ambient (n + 1) → ℝ)
      =ᵐ[boundaryMeasure (Ω : Set (Ambient (n + 1)))] (φ : Ambient (n + 1) → ℝ) := by
  haveI := isFiniteMeasure_boundaryMeasure Ω.isOpen hb hΩ
  obtain ⟨K, -, hK⟩ := exists_norm_boundaryRestrict_le hb hΩ hp (Ω := Ω)
  have h : lipschitzTrace hb hΩ p (testToW1p Ω p φ) = boundaryRestrict _ p φ := by
    rw [lipschitzTrace_def]
    exact LinearMap.extendOfNorm_eq (f := boundaryRestrict (Ω : Set (Ambient (n + 1))) p)
      (e := testToW1p Ω p) (denseRange_testToW1p hb hΩ hp) ⟨K, hK⟩ φ
  rw [h]
  exact boundaryRestrict_ae φ

/-- **The trace inequality**: `‖T u‖_{Lᵖ(∂Ω)} ≤ C ‖u‖_{W^{1,p}(Ω)}` (Evans, §5.5, Theorem 1(ii)),
with `C` independent of `u`. -/
theorem exists_norm_lipschitzTrace_le (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p volume Ω p, ‖lipschitzTrace hb hΩ p u‖ ≤ C * ‖u‖ :=
  ⟨‖lipschitzTrace hb hΩ p‖, norm_nonneg _, fun u => (lipschitzTrace hb hΩ p).le_opNorm u⟩

/-- **Uniqueness of the trace**: a continuous linear operator equal on test functions to their
restriction to `∂Ω` is `lipschitzTrace`. -/
theorem eq_lipschitzTrace_of_testToW1p (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) (hp : p ≠ ⊤)
    (T : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1)))))
    (hT : ∀ φ : 𝓓((⊤ : Opens (Ambient (n + 1))), ℝ),
      (T (testToW1p Ω p φ) : Ambient (n + 1) → ℝ)
        =ᵐ[boundaryMeasure (Ω : Set (Ambient (n + 1)))] (φ : Ambient (n + 1) → ℝ)) :
    T = lipschitzTrace hb hΩ p := by
  refine ContinuousLinearMap.ext fun u => ?_
  refine (denseRange_testToW1p hb hΩ hp).induction_on u
    (isClosed_eq T.continuous (lipschitzTrace hb hΩ p).continuous) fun φ => ?_
  exact Lp.ext ((hT φ).trans (lipschitzTrace_testToW1p hb hΩ hp φ).symm)

/-- A trace operator in the sense of `IsBoundaryTrace` is `lipschitzTrace`. -/
theorem IsBoundaryTrace.eq_lipschitzTrace (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) (hp : p ≠ ⊤)
    {T : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    (hT : IsBoundaryTrace Ω p T) : T = lipschitzTrace hb hΩ p :=
  eq_lipschitzTrace_of_testToW1p hb hΩ hp T fun φ =>
    hT _ _ φ.continuous.continuousOn (value_testToW1p_ae φ)

end AnalysisBase.Sobolev
