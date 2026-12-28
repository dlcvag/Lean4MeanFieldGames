/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoIsometry
import AnalysisBase.Stochastic.ItoIntegralSplit

/-! # The product rule in expectation

Groundwork for Øksendal, *Stochastic Differential Equations*, Section 6.2 (Lemmas 6.2.6 and 6.2.7
and Theorem 6.2.8), where second moments of the state, of the innovation process and of the
estimate are differentiated in time.

Let `Yⁱ_s = yⁱ + ∫_0^s uⁱ_r dr + Mⁱ_s`, `i = 1, 2`, where the `uⁱ` are square integrable on
`[0, T] × Ω` and `u¹_s` is orthogonal in `L²(P)` to the later increment `M²_T - M²_s`, and `u²_s` to
`M¹_T - M¹_s`. Then
`E[Y¹_T Y²_T] = E[y¹ y²] + ∫_0^T E[u¹_s Y²_s] ds + ∫_0^T E[u²_s Y¹_s] ds + E[M¹_T M²_T]`.
For Itô processes this is what Itô's formula for a product gives after taking expectations. The
proof here uses Fubini's theorem only, so the `Mⁱ` need be neither martingales nor continuous: the
orthogonality replaces `M²_T` by `M²_s` in `E[∫_0^T u¹_s M²_T ds]`, and the square
`(∫_0^T u¹)(∫_0^T u²)` is split into the two triangles `r ≤ s` and `s ≤ r`.

## Main results

* `AnalysisBase.Stochastic.integral_mul_eq_of_ae_eq_add_integral_add`: the product rule in
  expectation.
* `AnalysisBase.Stochastic.integrable_integral_mul_of_ae_eq_add_integral_add`: the time integrals
  in it are integrals of integrable functions. -/

open MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-! ### Integrals over the triangle `r ≤ s` -/

/-- For `s ≤ T`, an integral over `[0, s]` is the integral over `{r ≤ s}` for Lebesgue measure on
`[0, T]`. -/
private lemma integral_timeVolume_zero_eq_setIntegral_Iic {s T : ℝ≥0} (hs : s ≤ T) (f : ℝ≥0 → ℝ) :
    ∫ r, f r ∂(timeVolume 0 s) = ∫ r in Iic s, f r ∂(timeVolume 0 T) := by
  rw [timeVolume_eq_restrict le_rfl hs, ← bot_eq_zero, Icc_bot]

/-- **Integrating up to a variable time**: if `F(x, r)` is integrable for `ν ⊗ μ` and `τ` is
measurable, then `x ↦ ∫_{r ≤ τ(x)} F(x, r) dμ(r)` is integrable for `ν`, and its integral is the
integral of `F` over `{(x, r) | r ≤ τ(x)}`. -/
private lemma integral_setIntegral_Iic {X : Type*} {mX : MeasurableSpace X} {ν : Measure X}
    [SFinite ν] {μ : Measure ℝ≥0} [SFinite μ] {τ : X → ℝ≥0} (hτ : Measurable τ)
    {F : X × ℝ≥0 → ℝ} (hF : Integrable F (ν.prod μ)) :
    Integrable (fun x ↦ ∫ r in Iic (τ x), F (x, r) ∂μ) ν ∧
      ∫ x, ∫ r in Iic (τ x), F (x, r) ∂μ ∂ν =
        ∫ z in {z : X × ℝ≥0 | z.2 ≤ τ z.1}, F z ∂(ν.prod μ) := by
  have hS : MeasurableSet {z : X × ℝ≥0 | z.2 ≤ τ z.1} :=
    measurableSet_le measurable_snd (hτ.comp measurable_fst)
  have heq : ∀ x, ∫ r in Iic (τ x), F (x, r) ∂μ =
      ∫ r, {z : X × ℝ≥0 | z.2 ≤ τ z.1}.indicator F (x, r) ∂μ := fun x ↦ by
    rw [← integral_indicator measurableSet_Iic]
    rfl
  simp_rw [heq]
  exact ⟨(hF.indicator hS).integral_prod_left, by
    rw [← integral_prod _ (hF.indicator hS), integral_indicator hS]⟩

/-- **The square is the union of two triangles**: if `μ` has no atoms and `φ`, `ψ` are integrable,
then `(∫ φ) (∫ ψ) = ∫ φ(s) (∫_{r ≤ s} ψ(r) dr) ds + ∫ ψ(s) (∫_{r ≤ s} φ(r) dr) ds`, where `dr` and
`ds` stand for `μ`. -/
private lemma integral_mul_integral_eq_add_triangles {μ : Measure ℝ≥0} [SFinite μ]
    (hμ : ∀ x, μ {x} = 0) {φ ψ : ℝ≥0 → ℝ} (hφ : Integrable φ μ) (hψ : Integrable ψ μ) :
    (∫ s, φ s ∂μ) * ∫ s, ψ s ∂μ =
      ∫ s, φ s * ∫ r in Iic s, ψ r ∂μ ∂μ + ∫ s, ψ s * ∫ r in Iic s, φ r ∂μ ∂μ := by
  have hF : Integrable (fun z : ℝ≥0 × ℝ≥0 ↦ φ z.1 * ψ z.2) (μ.prod μ) := hφ.mul_prod hψ
  have hS : MeasurableSet {z : ℝ≥0 × ℝ≥0 | z.2 ≤ z.1} :=
    measurableSet_le measurable_snd measurable_fst
  rw [← integral_prod_mul, ← integral_add_compl hS hF]
  congr 1
  · refine (integral_setIntegral_Iic measurable_id hF).2.symm.trans ?_
    simp only [id, integral_const_mul]
  · rw [← integral_indicator hS.compl, integral_prod_symm _ (hF.indicator hS.compl)]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    calc ∫ r, {z : ℝ≥0 × ℝ≥0 | z.2 ≤ z.1}ᶜ.indicator (fun z ↦ φ z.1 * ψ z.2) (r, s) ∂μ
        = ∫ r, (Iio s).indicator (fun r ↦ ψ s * φ r) r ∂μ := by
          congr with r
          simp [indicator, mul_comm]
      _ = ψ s * ∫ r in Iic s, φ r ∂μ := by
          rw [integral_indicator measurableSet_Iio, setIntegral_congr_set (Iio_ae_eq_Iic' (hμ s)),
            integral_const_mul]

/-- **The product rule on one path**: for `φ`, `ψ` integrable for a measure `μ` with no atoms, put
`Φ(s) = a + ∫_{r ≤ s} φ + b` and `Ψ(s) = c + ∫_{r ≤ s} ψ + d`. Then
`(a + ∫ φ + b) (c + ∫ ψ + d) = a c + ∫ φ Ψ + ∫ ψ Φ + b d + (a d + c b)`. -/
private lemma add_integral_add_mul_eq {μ : Measure ℝ≥0} [SFinite μ] (hμ : ∀ x, μ {x} = 0)
    {φ ψ : ℝ≥0 → ℝ} (hφ : Integrable φ μ) (hψ : Integrable ψ μ) (a b c d : ℝ) :
    (a + ∫ s, φ s ∂μ + b) * (c + ∫ s, ψ s ∂μ + d) =
      a * c + ∫ s, φ s * (c + ∫ r in Iic s, ψ r ∂μ + d) ∂μ +
        ∫ s, ψ s * (a + ∫ r in Iic s, φ r ∂μ + b) ∂μ + b * d + (a * d + c * b) := by
  -- `∫ f (p + ∫_{r ≤ s} g + q) = (∫ f) (p + q) + ∫ f ∫_{r ≤ s} g`
  have key : ∀ {f g : ℝ≥0 → ℝ}, Integrable f μ → Integrable g μ → ∀ p q : ℝ,
      ∫ s, f s * (p + ∫ r in Iic s, g r ∂μ + q) ∂μ =
        (∫ s, f s ∂μ) * (p + q) + ∫ s, f s * ∫ r in Iic s, g r ∂μ ∂μ := by
    intro f g hf hg p q
    have hfg : Integrable (fun s ↦ f s * ∫ r in Iic s, g r ∂μ) μ := by
      simpa only [id, integral_const_mul] using
        (integral_setIntegral_Iic measurable_id (hf.mul_prod hg)).1
    rw [← integral_mul_const, ← integral_add (hf.mul_const _) hfg]
    congr with s
    ring
  rw [key hφ hψ, key hψ hφ]
  linear_combination integral_mul_integral_eq_add_triangles hμ hφ hψ

/-! ### The process `u_s (y + ∫_0^s v_r dr + m)` -/

/-- **Integrability on the product**: for `u`, `v` square integrable for `μ ⊗ P`, with `μ` a finite
measure on the time axis, and `y, m ∈ L²(P)`, the process `u_s (y + ∫_{r ≤ s} v_r dμ(r) + m)` is
integrable for `μ ⊗ P`. -/
private lemma integrable_mul_add_setIntegral_Iic_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {μ : Measure ℝ≥0} [IsFiniteMeasure μ] {u v : ℝ≥0 → Ω → ℝ}
    (hu : MemLp (Function.uncurry u) 2 (μ.prod P)) (hv : MemLp (Function.uncurry v) 2 (μ.prod P))
    {y m : Ω → ℝ} (hy : MemLp y 2 P) (hm : MemLp m 2 P) :
    Integrable (fun z : ℝ≥0 × Ω ↦ u z.1 z.2 * (y z.2 + ∫ r in Iic z.1, v r z.2 ∂μ + m z.2))
      (μ.prod P) := by
  -- `((s, ω), r) ↦ u_s(ω)` and `((s, ω), r) ↦ v_r(ω)` are square integrable
  have hu' : MemLp (fun z : (ℝ≥0 × Ω) × ℝ≥0 ↦ u z.1.1 z.1.2) 2 ((μ.prod P).prod μ) :=
    hu.comp_fst μ
  have hv' : MemLp (fun z : (ℝ≥0 × Ω) × ℝ≥0 ↦ v z.2 z.1.2) 2 ((μ.prod P).prod μ) :=
    (hv.comp_snd μ).comp_measurePreserving
      (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc μ P μ))
  -- so their product is integrable, also over the triangle `r ≤ s`
  have huv : Integrable (fun z : ℝ≥0 × Ω ↦ u z.1 z.2 * ∫ r in Iic z.1, v r z.2 ∂μ) (μ.prod P) := by
    simpa only [Pi.mul_apply, integral_const_mul] using
      (integral_setIntegral_Iic measurable_fst (hu'.integrable_mul hv')).1
  refine (((hu.integrable_mul (hy.comp_snd μ)).add huv).add
    (hu.integrable_mul (hm.comp_snd μ))).congr (ae_of_all _ fun z ↦ ?_)
  simp only [Pi.add_apply, Pi.mul_apply, Function.uncurry]
  ring

/-- **The final value `M_T` replaces `M_s`**: with the notation and hypotheses of
`integrable_integral_mul_of_ae_eq_add_integral_add`,
`E[u_s Y_s] = E[u_s (y + ∫_0^s v_r dr + M_T)]` for almost every `s ≤ T`, since `u_s` is orthogonal
to `M_T - M_s`. -/
private lemma ae_integral_mul_eq_integral_mul_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0} {u v M Y : ℝ≥0 → Ω → ℝ} {y : Ω → ℝ}
    (hum : Measurable (Function.uncurry u))
    (hu : MemLp (Function.uncurry u) 2 ((timeVolume 0 T).prod P))
    (hv : MemLp (Function.uncurry v) 2 ((timeVolume 0 T).prod P))
    (hy : MemLp y 2 P) (hM : ∀ s ≤ T, MemLp (M s) 2 P)
    (hY : ∀ s ≤ T, Y s =ᵐ[P] fun ω ↦ y ω + ∫ r, v r ω ∂(timeVolume 0 s) + M s ω)
    (huM : ∀ᵐ s ∂(timeVolume 0 T), ∫ ω, u s ω * (M T ω - M s ω) ∂P = 0) :
    ∀ᵐ s ∂(timeVolume 0 T), ∫ ω, u s ω * Y s ω ∂P =
      ∫ ω, u s ω * (y ω + ∫ r in Iic s, v r ω ∂(timeVolume 0 T) + M T ω) ∂P := by
  filter_upwards [huM, (ae_restrict_mem measurableSet_Icc : ∀ᵐ s ∂(timeVolume 0 T), s ∈ Icc 0 T),
    hu.integrable_sq.prod_right_ae,
    (integrable_mul_add_setIntegral_Iic_add hu hv hy (hM T le_rfl)).prod_right_ae]
    with s h0 hs husq hG
  have hus : MemLp (u s) 2 P := (memLp_two_iff_integrable_sq
    (hum.comp measurable_prodMk_left).aestronglyMeasurable).2 husq
  have hinc : Integrable (fun ω ↦ u s ω * (M T ω - M s ω)) P :=
    hus.integrable_mul ((hM T le_rfl).sub (hM s hs.2))
  have hae : (fun ω ↦ u s ω * Y s ω) =ᵐ[P] fun ω ↦
      u s ω * (y ω + ∫ r in Iic s, v r ω ∂(timeVolume 0 T) + M T ω) -
        u s ω * (M T ω - M s ω) := by
    filter_upwards [hY s hs.2] with ω hω
    rw [hω, integral_timeVolume_zero_eq_setIntegral_Iic hs.2]
    ring
  rw [integral_congr_ae hae, integral_sub hG hinc, h0, sub_zero]

/-- **Fubini's theorem for `∫_0^T E[u_s Y_s] ds`**: with the notation and hypotheses of
`integrable_integral_mul_of_ae_eq_add_integral_add`, the random variable
`I = ∫_0^T u_s (y + ∫_0^s v_r dr + M_T) ds` is integrable, and `∫_0^T E[u_s Y_s] ds = E[I]`. -/
private lemma integral_integral_mul_eq_integral_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0} {u v M Y : ℝ≥0 → Ω → ℝ} {y : Ω → ℝ}
    (hum : Measurable (Function.uncurry u))
    (hu : MemLp (Function.uncurry u) 2 ((timeVolume 0 T).prod P))
    (hv : MemLp (Function.uncurry v) 2 ((timeVolume 0 T).prod P))
    (hy : MemLp y 2 P) (hM : ∀ s ≤ T, MemLp (M s) 2 P)
    (hY : ∀ s ≤ T, Y s =ᵐ[P] fun ω ↦ y ω + ∫ r, v r ω ∂(timeVolume 0 s) + M s ω)
    (huM : ∀ᵐ s ∂(timeVolume 0 T), ∫ ω, u s ω * (M T ω - M s ω) ∂P = 0) :
    Integrable (fun ω ↦ ∫ s, u s ω *
        (y ω + ∫ r in Iic s, v r ω ∂(timeVolume 0 T) + M T ω) ∂(timeVolume 0 T)) P ∧
      ∫ s, ∫ ω, u s ω * Y s ω ∂P ∂(timeVolume 0 T) =
        ∫ ω, ∫ s, u s ω *
          (y ω + ∫ r in Iic s, v r ω ∂(timeVolume 0 T) + M T ω) ∂(timeVolume 0 T) ∂P := by
  have hG := integrable_mul_add_setIntegral_Iic_add hu hv hy (hM T le_rfl)
  refine ⟨hG.integral_prod_right, ?_⟩
  rw [integral_congr_ae (ae_integral_mul_eq_integral_mul_add hum hu hv hy hM hY huM)]
  exact integral_integral_swap hG

/-- In the product rule in expectation (`integral_mul_eq_of_ae_eq_add_integral_add`), the function
`s ↦ E[u_s Y_s]` is integrable on `[0, T]`, where `Y_s = y + ∫_0^s v_r dr + M_s` almost surely for
each `s ≤ T`, `u` and `v` are square integrable on `[0, T] × Ω`, and `u_s` is orthogonal to
`M_T - M_s` for almost every `s ≤ T`. -/
theorem integrable_integral_mul_of_ae_eq_add_integral_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0} {u v M Y : ℝ≥0 → Ω → ℝ} {y : Ω → ℝ}
    (hum : Measurable (Function.uncurry u))
    (hu : MemLp (Function.uncurry u) 2 ((timeVolume 0 T).prod P))
    (hv : MemLp (Function.uncurry v) 2 ((timeVolume 0 T).prod P))
    (hy : MemLp y 2 P) (hM : ∀ s ≤ T, MemLp (M s) 2 P)
    (hY : ∀ s ≤ T, Y s =ᵐ[P] fun ω ↦ y ω + ∫ r, v r ω ∂(timeVolume 0 s) + M s ω)
    (huM : ∀ᵐ s ∂(timeVolume 0 T), ∫ ω, u s ω * (M T ω - M s ω) ∂P = 0) :
    Integrable (fun s ↦ ∫ ω, u s ω * Y s ω ∂P) (timeVolume 0 T) := by
  refine (integrable_mul_add_setIntegral_Iic_add hu hv hy (hM T le_rfl)).integral_prod_left.congr ?_
  filter_upwards [ae_integral_mul_eq_integral_mul_add hum hu hv hy hM hY huM] with s hs
  exact hs.symm

/-- **The product rule in expectation** (Øksendal's Itô formula for `Y¹ Y²`, after taking
expectations, as in the proofs of Lemma 6.2.5 (ii), Lemma 6.2.6 and (6.2.24)): let
`Yⁱ_s = yⁱ + ∫_0^s uⁱ_r dr + Mⁱ_s` almost surely for each `s ≤ T`, `i = 1, 2`, with `uⁱ` square
integrable on `[0, T] × Ω` and `yⁱ, Mⁱ_s ∈ L²(P)`. If `u¹_s` is orthogonal to `M²_T - M²_s` and
`u²_s` to `M¹_T - M¹_s` for almost every `s ≤ T`, `y¹` is orthogonal to `M²_T`, and `y²` to `M¹_T`,
then
`E[Y¹_T Y²_T] = E[y¹ y²] + ∫_0^T E[u¹_s Y²_s] ds + ∫_0^T E[u²_s Y¹_s] ds + E[M¹_T M²_T]`. -/
theorem integral_mul_eq_of_ae_eq_add_integral_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0} {u₁ u₂ M₁ M₂ Y₁ Y₂ : ℝ≥0 → Ω → ℝ}
    {y₁ y₂ : Ω → ℝ} (hu₁m : Measurable (Function.uncurry u₁))
    (hu₁ : MemLp (Function.uncurry u₁) 2 ((timeVolume 0 T).prod P))
    (hu₂m : Measurable (Function.uncurry u₂))
    (hu₂ : MemLp (Function.uncurry u₂) 2 ((timeVolume 0 T).prod P))
    (hy₁ : MemLp y₁ 2 P) (hy₂ : MemLp y₂ 2 P)
    (hM₁ : ∀ s ≤ T, MemLp (M₁ s) 2 P) (hM₂ : ∀ s ≤ T, MemLp (M₂ s) 2 P)
    (hY₁ : ∀ s ≤ T, Y₁ s =ᵐ[P] fun ω ↦ y₁ ω + ∫ r, u₁ r ω ∂(timeVolume 0 s) + M₁ s ω)
    (hY₂ : ∀ s ≤ T, Y₂ s =ᵐ[P] fun ω ↦ y₂ ω + ∫ r, u₂ r ω ∂(timeVolume 0 s) + M₂ s ω)
    (h₁₂ : ∀ᵐ s ∂(timeVolume 0 T), ∫ ω, u₁ s ω * (M₂ T ω - M₂ s ω) ∂P = 0)
    (h₂₁ : ∀ᵐ s ∂(timeVolume 0 T), ∫ ω, u₂ s ω * (M₁ T ω - M₁ s ω) ∂P = 0)
    (hy₁M₂ : ∫ ω, y₁ ω * M₂ T ω ∂P = 0) (hy₂M₁ : ∫ ω, y₂ ω * M₁ T ω ∂P = 0) :
    ∫ ω, Y₁ T ω * Y₂ T ω ∂P = ∫ ω, y₁ ω * y₂ ω ∂P +
      ∫ s, ∫ ω, u₁ s ω * Y₂ s ω ∂P ∂(timeVolume 0 T) +
      ∫ s, ∫ ω, u₂ s ω * Y₁ s ω ∂P ∂(timeVolume 0 T) +
      ∫ ω, M₁ T ω * M₂ T ω ∂P := by
  -- the time integrals are the expectations of `Iⁱ = ∫_0^T uⁱ_s (yʲ + ∫_0^s uʲ_r dr + Mʲ_T) ds`,
  -- where `j ≠ i`
  obtain ⟨hI₁, hE₁⟩ := integral_integral_mul_eq_integral_integral hu₁m hu₁ hu₂ hy₂ hM₂ hY₂ h₁₂
  obtain ⟨hI₂, hE₂⟩ := integral_integral_mul_eq_integral_integral hu₂m hu₂ hu₁ hy₁ hM₁ hY₁ h₂₁
  -- `Y¹_T Y²_T = y¹ y² + I¹ + I² + M¹_T M²_T + (y¹ M²_T + y² M¹_T)` almost surely
  have hpath : (fun ω ↦ Y₁ T ω * Y₂ T ω) =ᵐ[P] fun ω ↦ y₁ ω * y₂ ω +
      ∫ s, u₁ s ω * (y₂ ω + ∫ r in Iic s, u₂ r ω ∂(timeVolume 0 T) + M₂ T ω) ∂(timeVolume 0 T) +
      ∫ s, u₂ s ω * (y₁ ω + ∫ r in Iic s, u₁ r ω ∂(timeVolume 0 T) + M₁ T ω) ∂(timeVolume 0 T) +
      M₁ T ω * M₂ T ω + (y₁ ω * M₂ T ω + y₂ ω * M₁ T ω) := by
    filter_upwards [hY₁ T le_rfl, hY₂ T le_rfl, (hu₁.integrable one_le_two).prod_left_ae,
      (hu₂.integrable one_le_two).prod_left_ae] with ω h₁ h₂ hφ hψ
    rw [h₁, h₂]
    exact add_integral_add_mul_eq (timeVolume_singleton 0 T) hφ hψ _ _ _ _
  have hyy : Integrable (fun ω ↦ y₁ ω * y₂ ω) P := hy₁.integrable_mul hy₂
  have hMM : Integrable (fun ω ↦ M₁ T ω * M₂ T ω) P :=
    (hM₁ T le_rfl).integrable_mul (hM₂ T le_rfl)
  have hyM : Integrable (fun ω ↦ y₁ ω * M₂ T ω) P := hy₁.integrable_mul (hM₂ T le_rfl)
  have hMy : Integrable (fun ω ↦ y₂ ω * M₁ T ω) P := hy₂.integrable_mul (hM₁ T le_rfl)
  -- take expectations: the last two terms vanish
  rw [integral_congr_ae hpath, hE₁, hE₂, integral_add (by fun_prop) (by fun_prop),
    integral_add (by fun_prop) hMM, integral_add (by fun_prop) hI₂, integral_add hyy hI₁,
    integral_add hyM hMy, hy₁M₂, hy₂M₁, add_zero, add_zero]

end AnalysisBase.Stochastic
