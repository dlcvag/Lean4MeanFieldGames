/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.SignedPositivity
import AnalysisBase.BoundedVariation.CylinderTimeGreen
import AnalysisBase.BoundedVariation.CylinderMeasureLimit
import AnalysisBase.Domains.TorusMeasureDetermination
import AnalysisBase.Sobolev.TorusSeparating

/-!
# Positivity of a time measure from nonnegative `C¹` tests

A finite signed measure `σ` on `ℝ × 𝕋ᵈ`, carried by the open cylinder `(0,T) × 𝕋ᵈ`, with
`∫ φ dσ ≥ 0` for every periodic `C¹` test `φ ≥ 0` vanishing at both time faces, is nonnegative.
This is how nonnegativity passes to a weak-* limit of time measures, which are tested only against
such `C¹` functions.

The proof has three steps.
1. `exists_c1Test_uniform_approx`: a continuous function on the closed cylinder is a uniform limit
   of periodic `C¹` tests (Stone–Weierstrass).
2. For a bounded continuous `ψ ≥ 0`, approximate `√ψ` by a test `φ₀`, cut `φ₀` off near the time
   faces by `cutoff T ε` and square: `(cutoff T ε · φ₀)²` is an admissible nonnegative test. Let
   `ε → 0` by dominated convergence, then `φ₀ → √ψ`.
3. `AnalysisBase.Lp.signedMeasure_nonneg_of_integral_nonneg`.

* `AnalysisBase.Sobolev.CylinderPositivity.signedMeasure_nonneg_of_test_nonneg`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
  AnalysisBase.BoundedVariation
open scoped ENNReal Topology BoundedContinuousFunction

namespace AnalysisBase.Sobolev.CylinderPositivity

noncomputable section

private def addTest {d : ℕ} (φ ψ : C1PeriodicTest d) : C1PeriodicTest d where
  toFun p := φ p + ψ p
  contDiff := φ.contDiff.add ψ.contDiff
  periodic t k x := by
    have h1 := φ.periodic t k x
    have h2 := ψ.periodic t k x
    simp only at h1 h2 ⊢
    rw [h1, h2]

private def mulTest {d : ℕ} (φ ψ : C1PeriodicTest d) : C1PeriodicTest d where
  toFun p := φ p * ψ p
  contDiff := φ.contDiff.mul ψ.contDiff
  periodic t k x := by
    have h1 := φ.periodic t k x
    have h2 := ψ.periodic t k x
    simp only at h1 h2 ⊢
    rw [h1, h2]

/-- A constant periodic `C¹` test. -/
def constTest (d : ℕ) (c : ℝ) : C1PeriodicTest d where
  toFun _ := c
  contDiff := contDiff_const
  periodic _ _ _ := rfl

/-- **Uniform approximation on the closed cylinder.** A continuous function on `[0,T] × 𝕋ᵈ` is a
uniform limit of periodic `C¹` tests. -/
theorem exists_c1Test_uniform_approx {d : ℕ} {T : ℝ} {ρ : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hρ : ContinuousOn ρ (Icc 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))) {η : ℝ}
    (hη : 0 < η) :
    ∃ φ : C1PeriodicTest d, ∀ z ∈ Icc 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))),
      |φ.toCylinder z - ρ z| ≤ η := by
  let S : Set (ℝ × UnitAddTorus (Fin d)) := Icc 0 T ×ˢ univ
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_univ)
  let f : C(S, ℝ) := ⟨fun x => ρ x.1, hρ.restrict⟩
  let A : Subalgebra ℝ C(S, ℝ) :=
    { carrier := {g | ∃ φ : C1PeriodicTest d, ∀ x : S, g x = φ.toCylinder x.1}
      mul_mem' := by
        rintro _ _ ⟨φ, hφ⟩ ⟨ψ, hψ⟩
        exact ⟨mulTest φ ψ, fun x => by simp [hφ, hψ, mulTest, C1PeriodicTest.toCylinder]⟩
      add_mem' := by
        rintro _ _ ⟨φ, hφ⟩ ⟨ψ, hψ⟩
        exact ⟨addTest φ ψ, fun x => by simp [hφ, hψ, addTest, C1PeriodicTest.toCylinder]⟩
      algebraMap_mem' := fun c =>
        ⟨constTest d c, fun x => by simp [constTest, C1PeriodicTest.toCylinder]⟩ }
  let toS : C1PeriodicTest d → C(S, ℝ) := fun φ =>
    ⟨fun x => φ.toCylinder x.1, (continuous_toCylinder φ).comp continuous_subtype_val⟩
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    by_cases ht : x.1.1 = y.1.1
    · have hx2 : x.1.2 ≠ y.1.2 := fun h => hxy (Subtype.ext (Prod.ext ht h))
      obtain ⟨θ, hθ⟩ := exists_smoothPeriodic_separating hx2
      let φ := C1PeriodicTest.separated (fun _ => (1 : ℝ)) contDiff_const θ
      refine ⟨_, ⟨toS φ, ⟨φ, fun x => rfl⟩, rfl⟩, ?_⟩
      change φ.toCylinder x.1 ≠ φ.toCylinder y.1
      simpa [φ] using hθ
    · refine ⟨_, ⟨toS (C1PeriodicTest.time d), ⟨C1PeriodicTest.time d, fun x => rfl⟩, rfl⟩, ?_⟩
      change (C1PeriodicTest.time d).toCylinder x.1 ≠ (C1PeriodicTest.time d).toCylinder y.1
      exact ht
  have hclos : f ∈ A.topologicalClosure := by
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep]
    trivial
  have hclos' : f ∈ closure (A : Set C(S, ℝ)) := hclos
  rw [Metric.mem_closure_iff] at hclos'
  obtain ⟨g, ⟨φ, hφ⟩, hd⟩ := hclos' η hη
  refine ⟨φ, fun z hz => ?_⟩
  have h1 := ContinuousMap.dist_apply_le_dist (f := f) (g := g) ⟨z, hz⟩
  rw [hφ ⟨z, hz⟩, Real.dist_eq] at h1
  have h2 : |φ.toCylinder z - ρ z| = |ρ z - φ.toCylinder z| := abs_sub_comm _ _
  rw [h2]
  exact h1.trans hd.le

/-- The square of a periodic `C¹` test. -/
def sqTest {d : ℕ} (φ : C1PeriodicTest d) : C1PeriodicTest d where
  toFun p := φ p ^ 2
  contDiff := φ.contDiff.pow 2
  periodic t k x := by
    have h1 := φ.periodic t k x
    simp only at h1 ⊢
    rw [h1]

theorem sqTest_toCylinder {d : ℕ} (φ : C1PeriodicTest d) (z : ℝ × UnitAddTorus (Fin d)) :
    (sqTest φ).toCylinder z = φ.toCylinder z ^ 2 := rfl

/-- **Nonnegativity against bounded continuous tests.** -/
theorem integral_nonneg_of_continuous_nonneg {d : ℕ} {T : ℝ} (hT : 0 < T)
    (σ : SignedMeasure (ℝ × UnitAddTorus (Fin d)))
    (hsupp : σ.variation (openCylinder d T)ᶜ = 0)
    (h : ∀ φ : C1PeriodicTest d, φ.InteriorTime T → (∀ z, 0 ≤ φ.toCylinder z) →
      0 ≤ ∫ᵛ z, φ.toCylinder z ∂•σ)
    (ψ : (ℝ × UnitAddTorus (Fin d)) →ᵇ ℝ) (hψ : ∀ z, 0 ≤ ψ z) : 0 ≤ ∫ᵛ z, ψ z ∂•σ := by
  by_contra hneg
  push Not at hneg
  set c : ℝ := -(∫ᵛ z, ψ z ∂•σ) with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  set C : ℝ := σ.variation.real univ with hC
  have hC0 : 0 ≤ C := measureReal_nonneg
  set M : ℝ := Real.sqrt ‖ψ‖ with hM
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  set K : ℝ := (2 * M + 1) * (C + 1) with hK
  have hKpos : 0 < K := by positivity
  set η : ℝ := min 1 (c / (2 * K)) with hη
  have hηpos : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ c / (2 * K) := min_le_right _ _
  -- approximate `√ψ` by a test
  have hS : ContinuousOn (fun z => Real.sqrt (ψ z))
      (Icc 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))) :=
    (Real.continuous_sqrt.comp ψ.continuous).continuousOn
  obtain ⟨φ₀, hφ₀⟩ := exists_c1Test_uniform_approx hS hηpos
  obtain ⟨M₀, hM₀⟩ := exists_bound_toCylinder φ₀ T
  have hae_open : ∀ᵐ z ∂σ.variation, z ∈ openCylinder d T := by
    have := measure_eq_zero_iff_ae_notMem.mp hsupp
    filter_upwards [this] with z hz using not_not.mp hz
  -- the cutoff squares are admissible tests
  have hint : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 ≤ ∫ᵛ z, (cutoff T ε z.1 * φ₀.toCylinder z) ^ 2 ∂•σ := by
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 (T / 2) := Ioo_mem_nhdsGT (by linarith)
    filter_upwards [hev] with ε hε
    have hint_t : (sqTest (cutTest φ₀ (cutoff T ε) (contDiff_cutoff T ε))).InteriorTime T := by
      constructor
      · intro x
        show (cutoff T ε 0 * φ₀ (0, x)) ^ 2 = 0
        rw [cutoff_zero hε.1 (by linarith [hε.2])]; simp
      · intro x
        show (cutoff T ε T * φ₀ (T, x)) ^ 2 = 0
        rw [cutoff_top hε.1 (by linarith [hε.2])]; simp
    have := h _ hint_t (fun z => by rw [sqTest_toCylinder]; positivity)
    simpa [sqTest_toCylinder, cutTest_toCylinder] using this
  have hlim : Tendsto (fun ε : ℝ => ∫ᵛ z, (cutoff T ε z.1 * φ₀.toCylinder z) ^ 2 ∂•σ)
      (𝓝[>] 0) (𝓝 (∫ᵛ z, φ₀.toCylinder z ^ 2 ∂•σ)) := by
    refine VectorMeasure.tendsto_integral_filter_of_dominated_convergence (fun _ => M₀ ^ 2)
      (Eventually.of_forall fun ε => ?_) (Eventually.of_forall fun ε => ?_)
      (integrable_const _) ?_
    · exact (((contDiff_cutoff T ε).continuous.comp continuous_fst).mul
        (continuous_toCylinder φ₀)).pow 2 |>.aestronglyMeasurable
    · filter_upwards [hae_open] with z hz
      have h1 := abs_cutoff_le T ε z.1
      have h2 := hM₀ z ⟨hz.1.1.le, hz.1.2.le⟩
      rw [Real.norm_eq_abs] at h2
      rw [Real.norm_eq_abs, abs_pow, abs_mul]
      have h4 : |cutoff T ε z.1| * |φ₀.toCylinder z| ≤ M₀ := by
        calc _ ≤ 1 * M₀ := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = M₀ := one_mul _
      have h5 : 0 ≤ |cutoff T ε z.1| * |φ₀.toCylinder z| := by positivity
      exact pow_le_pow_left₀ h5 h4 2
    · filter_upwards [hae_open] with z hz
      have := eventually_cutoff_eq_one (T := T) hz.1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [this] with ε hε
      rw [hε]; simp
  have h0 : 0 ≤ ∫ᵛ z, φ₀.toCylinder z ^ 2 ∂•σ := ge_of_tendsto hlim hint
  -- compare with `ψ`
  have hcmp : |(∫ᵛ z, φ₀.toCylinder z ^ 2 ∂•σ) - ∫ᵛ z, ψ z ∂•σ| ≤ η * (2 * M + η) * C := by
    have hi1 : σ.Integrable (fun z => φ₀.toCylinder z ^ 2) := by
      refine Integrable.of_bound ((continuous_toCylinder φ₀).pow 2).aestronglyMeasurable (M₀ ^ 2) ?_
      filter_upwards [hae_open] with z hz
      have h2 := hM₀ z ⟨hz.1.1.le, hz.1.2.le⟩
      rw [Real.norm_eq_abs, abs_pow]
      rw [Real.norm_eq_abs] at h2
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hi2 : σ.Integrable (fun z => ψ z) := ψ.integrable _
    rw [← VectorMeasure.integral_fun_sub hi1 hi2]
    refine AnalysisBase.Lp.abs_signed_integral_le_of_ae_le σ ?_
    filter_upwards [hae_open] with z hz
    have hz' : z ∈ Icc 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))) :=
      ⟨⟨hz.1.1.le, hz.1.2.le⟩, mem_univ _⟩
    have h1 := hφ₀ z hz'
    have hs0 : 0 ≤ Real.sqrt (ψ z) := Real.sqrt_nonneg _
    have hsM : Real.sqrt (ψ z) ≤ M := by
      rw [hM]
      exact Real.sqrt_le_sqrt (by simpa using ψ.norm_coe_le_norm z |>.trans' (le_abs_self _))
    have hsq : ψ z = Real.sqrt (ψ z) ^ 2 := (Real.sq_sqrt (hψ z)).symm
    set s := Real.sqrt (ψ z)
    set a := φ₀.toCylinder z
    have : |a ^ 2 - ψ z| = |a - s| * |a + s| := by
      rw [hsq, ← abs_mul]; ring_nf
    rw [this]
    have h2 : |a + s| ≤ 2 * M + η := by
      have : a + s = (a - s) + 2 * s := by ring
      rw [this]
      calc |(a - s) + 2 * s| ≤ |a - s| + |2 * s| := abs_add_le _ _
        _ ≤ η + 2 * M := by
          rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * s)]
          linarith
        _ = 2 * M + η := by ring
    exact mul_le_mul h1 h2 (abs_nonneg _) hηpos.le
  have h5 : η * (2 * M + η) * C < c := by
    have : η * (2 * M + η) * C ≤ η * K := by
      rw [hK]
      have : 2 * M + η ≤ 2 * M + 1 := by linarith
      calc η * (2 * M + η) * C ≤ η * (2 * M + 1) * C := by gcongr
        _ ≤ η * ((2 * M + 1) * (C + 1)) := by
          nlinarith [mul_nonneg hηpos.le (by positivity : (0:ℝ) ≤ 2 * M + 1)]
    have h6 : η * K ≤ c / 2 := by
      calc η * K ≤ c / (2 * K) * K := by gcongr
        _ = c / 2 := by field_simp
    linarith
  have := (abs_le.mp hcmp).2
  rw [hc] at hcpos
  linarith [(abs_le.mp hcmp).1]

/-- **Positivity of a time measure from nonnegative `C¹` tests.** -/
theorem signedMeasure_nonneg_of_test_nonneg {d : ℕ} {T : ℝ} (hT : 0 < T)
    (σ : SignedMeasure (ℝ × UnitAddTorus (Fin d)))
    (hsupp : σ.variation (openCylinder d T)ᶜ = 0)
    (h : ∀ φ : C1PeriodicTest d, φ.InteriorTime T → (∀ z, 0 ≤ φ.toCylinder z) →
      0 ≤ ∫ᵛ z, φ.toCylinder z ∂•σ) : 0 ≤ σ :=
  AnalysisBase.Lp.signedMeasure_nonneg_of_integral_nonneg σ fun ψ hψ =>
    integral_nonneg_of_continuous_nonneg hT σ hsupp h ψ hψ

end

end AnalysisBase.Sobolev.CylinderPositivity
