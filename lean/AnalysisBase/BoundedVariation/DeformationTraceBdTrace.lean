/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceGlobal
import AnalysisBase.BoundedVariation.DeformationStrainMass
import AnalysisBase.BoundedVariation.DeformationStructure
import AnalysisBase.Domains.OuterNormal

/-! # The trace operator on fields of bounded deformation

Temam and Strang, *Functions of bounded deformation* (1980), Theorem 1.1: the trace
`bdTrace Ω u` of a field of bounded deformation on a bounded open set with Lipschitz boundary.

* `IsBoundaryTrace Ω u ε Γ`: `Γ` is an integrable Borel field on `∂Ω` with
  `∫_Ω ½ (uᵢ ∂ⱼΦ + uⱼ ∂ᵢΦ) + ∫ Φ dεᵢⱼ = ∫ Φ ½ (Γᵢ νⱼ + Γⱼ νᵢ) dS` for every smooth `Φ` with
  compact support and every outer unit normal `ν`.
* `IsBoundaryTrace.ae_eq`: the boundary trace is unique almost everywhere.
* `bdTrace Ω u`: a boundary trace of `u` if there is one, and `0` otherwise.
* `bdTrace_spec`: for `u` of bounded deformation, `bdTrace Ω u` is a boundary trace, for every
  representation of the strain.
* `exists_bdTrace_bound`: `‖bdTrace Ω u‖_{L¹(∂Ω)} ≤ C ‖u‖_{BD}`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function AnalysisBase.Domains
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {n : ℕ}

/-- `Γ` is a boundary trace of `u`, which has symmetric gradient `ε`: an integrable Borel field
satisfying the Gauss–Green formula for smooth tests and every outer unit normal. -/
def IsBoundaryTrace (Ω : Set (E (n + 1))) (u : E (n + 1) → E (n + 1))
    (ε : Fin (n + 1) → Fin (n + 1) → SignedMeasure (E (n + 1))) (Γ : E (n + 1) → E (n + 1)) :
    Prop :=
  Measurable Γ ∧ Integrable Γ (Sobolev.boundaryMeasure Ω) ∧
    ∀ {ν : E (n + 1) → E (n + 1)}, IsOuterUnitNormal Ω ν →
      ∀ {Φ : E (n + 1) → ℝ}, ContDiff ℝ ∞ Φ → HasCompactSupport Φ → ∀ i j : Fin (n + 1),
        strainPairing Ω u ε i j Φ =
          ∫ x, Φ x * ((Γ x i * ν x j + Γ x j * ν x i) / 2) ∂Sobolev.boundaryMeasure Ω

/-- **The boundary trace is unique** almost everywhere. -/
theorem IsBoundaryTrace.ae_eq {Ω : Set (E (n + 1))} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hL : HasLipschitzBoundary Ω) {u : E (n + 1) → E (n + 1)}
    {ε : Fin (n + 1) → Fin (n + 1) → SignedMeasure (E (n + 1))} {Γ Γ' : E (n + 1) → E (n + 1)}
    (h : IsBoundaryTrace Ω u ε Γ) (h' : IsBoundaryTrace Ω u ε Γ') :
    Γ =ᵐ[Sobolev.boundaryMeasure Ω] Γ' := by
  obtain ⟨ν, hν⟩ := exists_isOuterUnitNormal_of_lipschitz hΩ hb hL
  have hfin := Sobolev.isFiniteMeasure_boundaryMeasure hΩ hb hL
  set σ := Sobolev.boundaryMeasure Ω with hσ
  have hco : ∀ (h : E (n + 1) → E (n + 1)), Measurable h → ∀ k : Fin (n + 1),
      Measurable fun x => h x k := fun h hh k =>
    (EuclideanSpace.proj k : E (n + 1) →L[ℝ] ℝ).continuous.measurable.comp hh
  -- the symmetrized difference vanishes
  have hsym : ∀ i j : Fin (n + 1), ∀ᵐ x ∂σ,
      ((Γ x - Γ' x) i * ν x j + (Γ x - Γ' x) j * ν x i) / 2 = 0 := by
    intro i j
    have hint : ∀ Γ₁ : E (n + 1) → E (n + 1), Measurable Γ₁ → Integrable Γ₁ σ →
        Integrable (fun x => (Γ₁ x i * ν x j + Γ₁ x j * ν x i) / 2) σ := fun Γ₁ hm hi => by
      have := integrable_boundary_pairing (σ := σ) (Φ := fun _ => 1) hm hi hν.1 hν.2.1
        continuous_const (B := 1) (fun x => by simp) i j
      simpa using this
    have hDi : Integrable (fun x => ((Γ x - Γ' x) i * ν x j + (Γ x - Γ' x) j * ν x i) / 2) σ :=
      ((hint Γ h.1 h.2.1).sub (hint Γ' h'.1 h'.2.1)).congr
        (Eventually.of_forall fun x => by simp only [Pi.sub_apply, PiLp.sub_apply]; ring)
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := σ) hDi.locallyIntegrable
      fun Φ hΦ hΦc => ?_
    have e1 := h.2.2 hν hΦ hΦc i j
    have e2 := h'.2.2 hν hΦ hΦc i j
    obtain ⟨BΦ, hBΦ⟩ := hΦ.continuous.norm.bounded_above_of_compact_support hΦc.norm
    have hBΦ' : ∀ x, ‖Φ x‖ ≤ BΦ := fun x => by simpa using hBΦ x
    have i1 := integrable_boundary_pairing h.1 h.2.1 hν.1 hν.2.1 hΦ.continuous hBΦ' i j
    have i2 := integrable_boundary_pairing h'.1 h'.2.1 hν.1 hν.2.1 hΦ.continuous hBΦ' i j
    have : ∫ x, Φ x • (((Γ x - Γ' x) i * ν x j + (Γ x - Γ' x) j * ν x i) / 2) ∂σ =
        (∫ x, Φ x * ((Γ x i * ν x j + Γ x j * ν x i) / 2) ∂σ) -
          ∫ x, Φ x * ((Γ' x i * ν x j + Γ' x j * ν x i) / 2) ∂σ := by
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [smul_eq_mul, PiLp.sub_apply]
      ring
    simp only at this ⊢
    rw [this, ← e1, ← e2, sub_self]
  have hall : ∀ᵐ x ∂σ, ∀ i j : Fin (n + 1),
      ((Γ x - Γ' x) i * ν x j + (Γ x - Γ' x) j * ν x i) / 2 = 0 := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    exact hsym i j
  filter_upwards [hall, hν.2.1] with x hx hxn
  set D := Γ x - Γ' x with hD
  have hD' : ∀ i j, D i * ν x j + D j * ν x i = 0 := fun i j => by
    have := hx i j
    linarith
  have hdiag : ∀ j, D j * ν x j = 0 := fun j => by
    have := hD' j j
    linarith
  have hsq : ∑ j, ν x j * ν x j = 1 := by
    have : ‖ν x‖ ^ 2 = ∑ j, ν x j * ν x j := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ => by simp [sq]
    rw [← this, hxn]; norm_num
  have hDz : ∀ i, D i = 0 := fun i => by
    have h1 : D i = ∑ j, D i * (ν x j * ν x j) := by
      rw [← Finset.mul_sum, hsq, mul_one]
    have h2 : ∀ j, D i * (ν x j * ν x j) = - (ν x i * (D j * ν x j)) := fun j => by
      have h3 : D i * ν x j = - (D j * ν x i) := by linarith [hD' i j]
      calc D i * (ν x j * ν x j) = (D i * ν x j) * ν x j := by ring
        _ = -(D j * ν x i) * ν x j := by rw [h3]
        _ = -(ν x i * (D j * ν x j)) := by ring
    rw [h1]
    simp only [h2, hdiag, mul_zero, neg_zero, Finset.sum_const_zero]
  have : D = 0 := PiLp.ext hDz
  exact sub_eq_zero.1 this

/-- A field with a representing strain has a boundary trace. -/
theorem exists_isBoundaryTrace {Ω : Set (E (n + 1))} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hL : HasLipschitzBoundary Ω) {u : E (n + 1) → E (n + 1)}
    {ε : Fin (n + 1) → Fin (n + 1) → SignedMeasure (E (n + 1))} (hε : HasBDDerivative Ω u ε) :
    ∃ Γ, IsBoundaryTrace Ω u ε Γ := by
  obtain ⟨C⟩ := exists_boundaryCover hb hL
  obtain ⟨K, hK0, hK⟩ := exists_global_trace hΩ hb hL C
  obtain ⟨Γ, hm, -, hi, -, hg⟩ := hK hε
  exact ⟨Γ, hm, hi, fun hν Φ hΦ hΦc i j => hg hν hΦ hΦc i j⟩

open Classical in
/-- **The trace** of a field on `Ω`: a boundary trace of `u` if there is one (for some
representing strain), and `0` otherwise. -/
def bdTrace (Ω : Set (E (n + 1))) (u : E (n + 1) → E (n + 1)) : E (n + 1) → E (n + 1) :=
  if h : ∃ (ε : Fin (n + 1) → Fin (n + 1) → SignedMeasure (E (n + 1))) (Γ : E (n + 1) → E (n + 1)),
      HasBDDerivative Ω u ε ∧ IsBoundaryTrace Ω u ε Γ then h.choose_spec.choose else 0

/-- **The trace of a field of bounded deformation is a boundary trace**, for every representation
of the strain. -/
theorem bdTrace_spec {Ω : Set (E (n + 1))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hL : HasLipschitzBoundary Ω) {u : E (n + 1) → E (n + 1)}
    {ε : Fin (n + 1) → Fin (n + 1) → SignedMeasure (E (n + 1))} (hε : HasBDDerivative Ω u ε) :
    IsBoundaryTrace Ω u ε (bdTrace Ω u) := by
  have h : ∃ (ε : Fin (n + 1) → Fin (n + 1) → SignedMeasure (E (n + 1)))
      (Γ : E (n + 1) → E (n + 1)), HasBDDerivative Ω u ε ∧ IsBoundaryTrace Ω u ε Γ := by
    obtain ⟨Γ, hΓ⟩ := exists_isBoundaryTrace hΩ hb hL hε
    exact ⟨ε, Γ, hε, hΓ⟩
  unfold bdTrace
  simp only [h, dite_true]
  obtain ⟨hε₀, hΓ₀⟩ := h.choose_spec.choose_spec
  have := HasBDDerivative.unique hΩ hε hε₀
  rw [this]
  exact hΓ₀

/-- The trace is an integrable Borel field. -/
theorem integrable_bdTrace {Ω : Set (E (n + 1))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hL : HasLipschitzBoundary Ω) {u : E (n + 1) → E (n + 1)} (hu : MemBD Ω u) :
    Integrable (bdTrace Ω u) (Sobolev.boundaryMeasure Ω) := by
  obtain ⟨ε, hε⟩ := (memBD_iff_exists_hasBDDerivative hΩ).1 hu
  exact (bdTrace_spec hΩ hb hL hε).2.1

/-- **The bound (1.15).** `‖γ u‖_{L¹(∂Ω)} ≤ C ‖u‖_{BD}`. -/
theorem exists_bdTrace_bound {Ω : Set (E (n + 1))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hL : HasLipschitzBoundary Ω) :
    ∃ C : ℝ≥0, ∀ u : E (n + 1) → E (n + 1), MemBD Ω u →
      eLpNorm (bdTrace Ω u) 1 (Sobolev.boundaryMeasure Ω) ≤ C * bdNorm Ω u := by
  obtain ⟨Cv⟩ := exists_boundaryCover hb hL
  obtain ⟨K, hK0, hK⟩ := exists_global_trace hΩ hb hL Cv
  set M : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2 with hM
  have hM1 : (0 : ℝ) ≤ M := by positivity
  have hKM : 0 ≤ K * max 1 M := by positivity
  set Cn : ℝ≥0 := ⟨K * max 1 M, hKM⟩ with hCn
  refine ⟨Cn, fun u hu => ?_⟩
  obtain ⟨ε, hε⟩ := (memBD_iff_exists_hasBDDerivative hΩ).1 hu
  obtain ⟨Γ, hΓm, hΓb, hΓi, -, hΓg⟩ := hK hε
  have hae : bdTrace Ω u =ᵐ[Sobolev.boundaryMeasure Ω] Γ :=
    IsBoundaryTrace.ae_eq hΩ hb hL (bdTrace_spec hΩ hb hL hε) ⟨hΓm, hΓi, fun hν Φ hΦ hΦc i j =>
      hΓg hν hΦ hΦc i j⟩
  rw [eLpNorm_congr_ae hae, eLpNorm_one_eq_lintegral_enorm hΓm.aestronglyMeasurable]
  have h1 : ∫⁻ x, ‖Γ x‖ₑ ∂Sobolev.boundaryMeasure Ω =
      ∫⁻ x, ENNReal.ofReal ‖Γ x‖ ∂Sobolev.boundaryMeasure Ω :=
    lintegral_congr fun x => (ofReal_norm (Γ x)).symm
  rw [h1]
  refine hΓb.trans ?_
  set J := ∫ x in Ω, ‖u x‖ with hJ
  have hJ0 : 0 ≤ J := setIntegral_nonneg hΩ.measurableSet fun _ _ => norm_nonneg _
  have hS0 := strainMass_nonneg ε
  have hSle := hε.strainMass_le hΩ
  have hdV : deformationVariation Ω u ≠ ⊤ := hu.2.ne
  have hJe : ENNReal.ofReal J = eLpNorm u 1 (volume.restrict Ω) := by
    rw [eLpNorm_one_eq_lintegral_enorm hu.1.aestronglyMeasurable]
    exact ofReal_integral_norm_eq_lintegral_enorm hu.1
  have hSe : ENNReal.ofReal (strainMass ε) ≤ ENNReal.ofReal M * deformationVariation Ω u := by
    refine (ENNReal.ofReal_le_ofReal hSle).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hdV]
  calc ENNReal.ofReal (K * (J + strainMass ε))
      = ENNReal.ofReal K * (ENNReal.ofReal J + ENNReal.ofReal (strainMass ε)) := by
        rw [ENNReal.ofReal_mul hK0, ENNReal.ofReal_add hJ0 hS0]
    _ ≤ ENNReal.ofReal K * (eLpNorm u 1 (volume.restrict Ω) +
          ENNReal.ofReal M * deformationVariation Ω u) := by
        rw [hJe]; gcongr
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal (max 1 M) * (eLpNorm u 1 (volume.restrict Ω) +
          deformationVariation Ω u)) := by
        gcongr
        calc eLpNorm u 1 (volume.restrict Ω) + ENNReal.ofReal M * deformationVariation Ω u
            ≤ ENNReal.ofReal (max 1 M) * eLpNorm u 1 (volume.restrict Ω) +
              ENNReal.ofReal (max 1 M) * deformationVariation Ω u := by
              gcongr
              · calc eLpNorm u 1 (volume.restrict Ω) = 1 * eLpNorm u 1 (volume.restrict Ω) :=
                      (one_mul _).symm
                  _ ≤ _ := by
                      gcongr
                      rw [← ENNReal.ofReal_one]
                      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
              · exact le_max_right _ _
          _ = _ := by rw [mul_add]
    _ = ENNReal.ofReal (K * max 1 M) * bdNorm Ω u := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hK0]
        rfl
    _ = (Cn : ℝ≥0∞) * bdNorm Ω u := by
        rw [ENNReal.ofReal_eq_coe_nnreal hKM]
        rfl

/-- **Agreement with continuous fields (1.5).** If `u` has bounded deformation and is continuous on
the closure of `Ω`, its trace is its boundary value. -/
theorem bdTrace_ae_eq_of_continuousOn {Ω : Set (E (n + 1))} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hL : HasLipschitzBoundary Ω) {u : E (n + 1) → E (n + 1)}
    (hu : MemBD Ω u) (hcont : ContinuousOn u (closure Ω)) :
    bdTrace Ω u =ᵐ[Sobolev.boundaryMeasure Ω] u := by
  obtain ⟨Cv⟩ := exists_boundaryCover hb hL
  obtain ⟨K, hK0, hK⟩ := exists_global_trace hΩ hb hL Cv
  obtain ⟨ε, hε⟩ := (memBD_iff_exists_hasBDDerivative hΩ).1 hu
  obtain ⟨Γ, hΓm, -, hΓi, hagree, hΓg⟩ := hK hε
  have hae : bdTrace Ω u =ᵐ[Sobolev.boundaryMeasure Ω] Γ :=
    IsBoundaryTrace.ae_eq hΩ hb hL (bdTrace_spec hΩ hb hL hε) ⟨hΓm, hΓi, fun hν Φ hΦ hΦc i j =>
      hΓg hν hΦ hΦc i j⟩
  exact hae.trans (hagree hcont)

end

end AnalysisBase.BoundedVariation
