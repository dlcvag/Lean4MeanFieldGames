/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegral
import AnalysisBase.Stochastic.AugmentedFiltration
import AnalysisBase.Stochastic.ItoContinuousVersion
import AnalysisBase.Stochastic.ItoDensity
import AnalysisBase.Stochastic.ItoExponentialDensity
import AnalysisBase.Stochastic.ItoExponentialRepresentation
import AnalysisBase.Stochastic.ItoIntegralProperties
import AnalysisBase.Stochastic.ItoRepresentationClosed
import AnalysisBase.Stochastic.SDEPicardConvergence

/-!
# The Itô and martingale representation theorems (Øksendal, Section 4.3)

For a real Brownian motion `B` and the filtration `ℱ` of Øksendal's Definition 3.1.2, generated
by `B` and the measurable `P`-null sets:

* `itoIntegral_representation_unique`: the process of the Itô representation
  `F = E[F] + ∫_0^T f dB` (Theorem 4.3.3) is unique almost everywhere on `[0, T] × Ω`;
* `martingale_representation_unique`: the process of the martingale representation
  `M_t = E[M_0] + ∫_0^t g dB` (Theorem 4.3.4) is unique almost everywhere on each `[0, t] × Ω`.

Both follow from `ae_eq_of_itoIntegral_eq`: two processes of `V(0, T)` with the same Itô integral
agree almost everywhere, by the Itô isometry.

`exists_martingale_representation_of_forall` derives the martingale representation from the Itô
representation, as Øksendal does: the representations of the `M_N`, `N ∈ ℕ`, agree on `[0, N]`,
and glue to one process.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- **The Itô integral is injective on `V(0, T)`**: if two processes `f₁, f₂ ∈ V(0, T)` have the
same Itô integral `∫_0^T f dB` for a real Brownian motion `B` for `ℱ`, then `f₁ = f₂` almost
everywhere on `[0, T] × Ω`, by the Itô isometry (Øksendal, Corollary 3.1.7). -/
theorem ae_eq_of_itoIntegral_eq {ℱ : Filtration ℝ≥0 mΩ} (hB : IsFilteredPreBrownianReal B ℱ P)
    {T : ℝ≥0} {f₁ f₂ : ℝ≥0 → Ω → ℝ}
    (hf₁m : Measurable (Function.uncurry f₁)) (hf₁a : Adapted ℱ f₁)
    (hf₁ : MemLp (Function.uncurry f₁) 2 ((timeVolume 0 T).prod P))
    (hf₂m : Measurable (Function.uncurry f₂)) (hf₂a : Adapted ℱ f₂)
    (hf₂ : MemLp (Function.uncurry f₂) 2 ((timeVolume 0 T).prod P))
    (h : itoIntegral B ℱ P 0 T f₁ = itoIntegral B ℱ P 0 T f₂) :
    Function.uncurry f₁ =ᵐ[(timeVolume 0 T).prod P] Function.uncurry f₂ := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  set g : ℝ≥0 → Ω → ℝ := fun t ω ↦ -1 * f₂ t ω + f₁ t ω with hg_def
  have hlin := itoIntegral_const_mul_add hB (S := 0) hf₂m hf₂a hf₂ hf₁m hf₁a hf₁ (-1)
  have hzero : itoIntegral B ℱ P 0 T g = 0 := by
    rw [hg_def, hlin, h]
    simp
  have hgm : Measurable (Function.uncurry g) :=
    (hf₂m.const_mul (-1)).add hf₁m
  have hga : Adapted ℱ g := fun t ↦ ((hf₂a t).const_mul (-1)).add (hf₁a t)
  have hgL : MemLp (Function.uncurry g) 2 ((timeVolume 0 T).prod P) := by
    have : Function.uncurry g = (fun z ↦ -1 * Function.uncurry f₂ z) + Function.uncurry f₁ := by
      ext ⟨t, ω⟩; simp [hg_def]
    rw [this]
    exact (hf₂.const_mul (-1)).add hf₁
  have hiso := integral_sq_itoIntegral hB hgm hga hgL
  have hlhs : ∫ ω, (itoIntegral B ℱ P 0 T g ω) ^ 2 ∂P = 0 := by
    rw [hzero]
    have h0 : (fun ω ↦ ((0 : Lp ℝ 2 P) : Ω → ℝ) ω ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
      rw [hω]
      simp
    rw [integral_congr_ae h0, integral_zero]
  have hint : Integrable (fun z : ℝ≥0 × Ω ↦ Function.uncurry g z ^ 2)
      ((timeVolume 0 T).prod P) :=
    hgL.integrable_sq
  have hprod : ∫ z, Function.uncurry g z ^ 2 ∂((timeVolume 0 T).prod P) = 0 := by
    rw [integral_prod_symm _ hint]
    simpa [Function.uncurry] using hiso.symm.trans hlhs
  have hsq : (fun z ↦ Function.uncurry g z ^ 2) =ᵐ[(timeVolume 0 T).prod P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z ↦ sq_nonneg _) hint).mp hprod
  filter_upwards [hsq] with z hz
  have : Function.uncurry g z = 0 := by simpa using hz
  simp only [hg_def, Function.uncurry] at this ⊢
  linarith

/-- On `[0, t] × Ω` with `t ≤ n`, the part where the time is at most `k` carries at most the
product measure of `[0, min k n] × Ω`. -/
lemma timeVolume_prod_restrict_Iic_le [SFinite P] (t : ℝ≥0) {k n : ℝ≥0}
    (htn : t ≤ n) :
    ((timeVolume 0 t).prod P).restrict (Set.Iic k ×ˢ Set.univ) ≤
      (timeVolume 0 (min k n)).prod P := by
  rw [← Measure.restrict_prod_eq_prod_univ]
  refine Measure.prod_mono ?_ le_rfl
  rw [timeVolume, timeVolume, Measure.restrict_restrict measurableSet_Iic]
  refine Measure.restrict_mono ?_ le_rfl
  intro s hs
  exact ⟨hs.2.1, le_min hs.1 (hs.2.2.trans htn)⟩

/-- **The martingale representation from the Itô representation** (Øksendal, proof of
Theorem 4.3.4): if every `ℱ_T`-measurable `F ∈ L²(P)` is `E[F] + ∫_0^T f dB` for some
`f ∈ V(0, T)`, then every martingale `M` with `M_t ∈ L²(P)` for all `t` is
`M_t = E[M_0] + ∫_0^t g dB` for one process `g` in `V(0, t)` for every `t`.

The representations of the `M_N`, `N ∈ ℕ`, agree on `[0, N]` by the martingale property and
the uniqueness of the integrand, so they glue to one process. -/
theorem exists_martingale_representation_of_forall {ℱ : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownianReal B ℱ P)
    (hrep : ∀ (T : ℝ≥0) (F : Ω → ℝ), Measurable[ℱ T] F → MemLp F 2 P →
      ∃ f : ℝ≥0 → Ω → ℝ, Measurable (Function.uncurry f) ∧ Adapted ℱ f ∧
        MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P) ∧
        F =ᵐ[P] fun ω ↦ (∫ ω', F ω' ∂P) + itoIntegral B ℱ P 0 T f ω)
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hM2 : ∀ t, MemLp (M t) 2 P) :
    ∃ g : ℝ≥0 → Ω → ℝ, Measurable (Function.uncurry g) ∧ Adapted ℱ g ∧
      (∀ t, MemLp (Function.uncurry g) 2 ((timeVolume 0 t).prod P)) ∧
      ∀ t, M t =ᵐ[P] fun ω ↦ (∫ ω', M 0 ω' ∂P) + itoIntegral B ℱ P 0 t g ω := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  choose f hfm hfa hfL hfrep using fun n : ℕ ↦
    hrep (n : ℝ≥0) (M n) (hM.stronglyAdapted n).measurable (hM2 n)
  -- The mean of a martingale is constant.
  have hc : ∀ s, ∫ ω, M s ω ∂P = ∫ ω, M 0 ω ∂P := fun s ↦ calc
    ∫ ω, M s ω ∂P = ∫ ω, (P[M s | ℱ 0]) ω ∂P := (integral_condExp (ℱ.le 0)).symm
    _ = ∫ ω, M 0 ω ∂P := integral_congr_ae (hM.condExp_ae_eq (zero_le : (0 : ℝ≥0) ≤ s))
  -- The representation of `M_n` on `[0, n]` represents `M_t` on `[0, t]` for `t ≤ n`.
  have hstep : ∀ (n : ℕ) (t : ℝ≥0), t ≤ n →
      M t =ᵐ[P] fun ω ↦ (∫ ω', M 0 ω' ∂P) + itoIntegral B ℱ P 0 t (f n) ω := by
    intro n t htn
    have hint : Integrable (itoIntegral B ℱ P 0 (n : ℝ≥0) (f n)) P :=
      (Lp.memLp _).integrable one_le_two
    have h1 : P[M n | ℱ t] =ᵐ[P] M t := hM.condExp_ae_eq htn
    have h2 : P[M n | ℱ t] =ᵐ[P]
        P[(fun _ ↦ ∫ ω', M 0 ω' ∂P) + ⇑(itoIntegral B ℱ P 0 (n : ℝ≥0) (f n)) | ℱ t] := by
      refine condExp_congr_ae ?_
      filter_upwards [hfrep n] with ω hω
      rw [hω, hc]
      rfl
    have h3 := condExp_add (integrable_const (∫ ω', M 0 ω' ∂P)) hint (ℱ t)
    rw [condExp_const (ℱ.le t)] at h3
    filter_upwards [h1, h2, h3, condExp_itoIntegral hB (hfm n) (hfa n) htn (hfL n)]
      with ω h1 h2 h3 h4
    rw [← h1, h2, h3, Pi.add_apply, h4]
  -- Two of the representations agree on their common interval.
  have hcons : ∀ k n : ℕ, Function.uncurry (f k)
      =ᵐ[(timeVolume 0 (min (k : ℝ≥0) (n : ℝ≥0))).prod P] Function.uncurry (f n) := by
    intro k n
    refine ae_eq_of_itoIntegral_eq hB (hfm k) (hfa k)
      ((hfL k).mono_measure (timeVolume_prod_le le_rfl (min_le_left _ _))) (hfm n) (hfa n)
      ((hfL n).mono_measure (timeVolume_prod_le le_rfl (min_le_right _ _))) (Lp.ext ?_)
    filter_upwards [hstep k _ (min_le_left _ _), hstep n _ (min_le_right _ _)] with ω h1 h2
    linarith
  -- The glued process: on `(n - 1, n]` it is the representation of `M_n`.
  set g : ℝ≥0 → Ω → ℝ := fun s ω ↦ f ⌈s⌉₊ s ω with hg_def
  have hgf : ∀ (t : ℝ≥0) (n : ℕ), t ≤ n →
      Function.uncurry g =ᵐ[(timeVolume 0 t).prod P] Function.uncurry (f n) := by
    intro t n htn
    have hk : ∀ k : ℕ, ∀ᵐ z ∂((timeVolume 0 t).prod P),
        z.1 ≤ (k : ℝ≥0) → f k z.1 z.2 = f n z.1 z.2 := by
      intro k
      have h1 : ∀ᵐ z ∂(((timeVolume 0 t).prod P).restrict (Set.Iic (k : ℝ≥0) ×ˢ Set.univ)),
          Function.uncurry (f k) z = Function.uncurry (f n) z :=
        (hcons k n).filter_mono (ae_mono (timeVolume_prod_restrict_Iic_le t htn))
      rw [ae_restrict_iff' (measurableSet_Iic.prod MeasurableSet.univ)] at h1
      filter_upwards [h1] with z hz hzk
      exact hz ⟨hzk, Set.mem_univ _⟩
    rw [← ae_all_iff] at hk
    filter_upwards [hk] with z hz
    exact hz ⌈z.1⌉₊ (Nat.le_ceil z.1)
  refine ⟨g, ?_, fun t ↦ hfa ⌈t⌉₊ t, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hΦ : Measurable fun p : (ℝ≥0 × Ω) × ℕ ↦ Function.uncurry (f p.2) p.1 :=
      measurable_from_prod_countable_left fun k ↦ hfm k
    exact hΦ.comp (measurable_id.prodMk (Nat.measurable_ceil.comp measurable_fst))
  · exact ((hfL ⌈t⌉₊).mono_measure (timeVolume_prod_le le_rfl (Nat.le_ceil t))).ae_eq
      (hgf t _ (Nat.le_ceil t)).symm
  · rw [itoIntegral_congr_ae (hgf t ⌈t⌉₊ (Nat.le_ceil t))]
    exact hstep ⌈t⌉₊ t (Nat.le_ceil t)

end

/-- **The Itô representation theorem** (Øksendal, Theorem 4.3.3, existence, `n = 1`): for a
real Brownian motion `B`, jointly measurable with almost every path continuous, and the
filtration `ℱ` of Definition 3.1.2, generated by `B` and the measurable `P`-null sets, every
`ℱ_T`-measurable `F` with `E[F²] < ∞` is `F = E[F] + ∫_0^T f(t, ω) dB_t` almost surely, for some
`f ∈ V(0, T)`.

As in the book: the sums `∑ c_j exp(∑ aᵢ B_{tᵢ})` are dense (Lemma 4.3.2), each is
`c + ∫_0^T f dB` by Itô's formula, and such variables form a closed set by the Itô isometry. -/
theorem exists_itoIntegral_representation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, StronglyMeasurable (B t)) (hBj : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {ℱ : Filtration ℝ≥0 mΩ}
    (hℱ : ∀ t, ℱ t = Filtration.natural B hBm t ⊔
      MeasurableSpace.generateFrom {s | MeasurableSet s ∧ P s = 0})
    {T : ℝ≥0} {F : Ω → ℝ} (hFm : Measurable[ℱ T] F) (hF : MemLp F 2 P) :
    ∃ f : ℝ≥0 → Ω → ℝ, Measurable (Function.uncurry f) ∧ Adapted ℱ f ∧
      MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P) ∧
      F =ᵐ[P] fun ω ↦ (∫ ω', F ω' ∂P) + itoIntegral B ℱ P 0 T f ω := by
  have hB' : IsFilteredPreBrownianReal B ℱ P :=
    (isFilteredPreBrownianReal_natural hB hBm).of_sup_null hℱ
  refine exists_itoIntegral_representation_of_forall_approx hB' hF fun ε hε ↦ ?_
  obtain ⟨n, c, s, hs, hsε⟩ := exists_sum_exp_cylinder_eLpNorm_sub_lt hB hBm hℱ hFm hF hε
  have hrep : ∀ j, ∃ (c : ℝ) (f : ℝ≥0 → Ω → ℝ), Measurable (Function.uncurry f) ∧
      Adapted ℱ f ∧ MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P) ∧
      s j =ᵐ[P] fun ω ↦ c + itoIntegral B ℱ P 0 T f ω := by
    intro j
    obtain ⟨k, a, t, ht, hsj⟩ := hs j
    rw [hsj]
    exact exists_itoIntegral_representation_exp_sum hB' hBj hBc a t ht
  obtain ⟨c', f, hfm, hfa, hf, hcf⟩ := exists_itoIntegral_representation_sum hB' c s hrep
  refine ⟨c', f, hfm, hfa, hf, ?_⟩
  have hae : (fun ω ↦ F ω - (c' + itoIntegral B ℱ P 0 T f ω)) =ᵐ[P]
      fun ω ↦ F ω - ∑ j, c j * s j ω := by
    filter_upwards [hcf] with ω hω
    rw [hω]
  rwa [eLpNorm_congr_ae hae]

/-- **The Itô representation is unique** (Øksendal, Theorem 4.3.3, uniqueness, `n = 1`): if
`F = E[F] + ∫_0^T f₁ dB = E[F] + ∫_0^T f₂ dB` almost surely, with `f₁, f₂ ∈ V(0, T)` for the
filtration `ℱ` of Definition 3.1.2, then `f₁ = f₂` almost everywhere on `[0, T] × Ω`. -/
theorem itoIntegral_representation_unique {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, StronglyMeasurable (B t)) {ℱ : Filtration ℝ≥0 mΩ}
    (hℱ : ∀ t, ℱ t = Filtration.natural B hBm t ⊔
      MeasurableSpace.generateFrom {s | MeasurableSet s ∧ P s = 0})
    {T : ℝ≥0} {F : Ω → ℝ} {f₁ f₂ : ℝ≥0 → Ω → ℝ}
    (hf₁m : Measurable (Function.uncurry f₁)) (hf₁a : Adapted ℱ f₁)
    (hf₁ : MemLp (Function.uncurry f₁) 2 ((timeVolume 0 T).prod P))
    (hf₂m : Measurable (Function.uncurry f₂)) (hf₂a : Adapted ℱ f₂)
    (hf₂ : MemLp (Function.uncurry f₂) 2 ((timeVolume 0 T).prod P))
    (h₁ : F =ᵐ[P] fun ω ↦ (∫ ω', F ω' ∂P) + itoIntegral B ℱ P 0 T f₁ ω)
    (h₂ : F =ᵐ[P] fun ω ↦ (∫ ω', F ω' ∂P) + itoIntegral B ℱ P 0 T f₂ ω) :
    Function.uncurry f₁ =ᵐ[(timeVolume 0 T).prod P] Function.uncurry f₂ := by
  have hB' : IsFilteredPreBrownianReal B ℱ P :=
    (isFilteredPreBrownianReal_natural hB hBm).of_sup_null hℱ
  refine ae_eq_of_itoIntegral_eq hB' hf₁m hf₁a hf₁ hf₂m hf₂a hf₂ (Lp.ext ?_)
  filter_upwards [h₁, h₂] with ω hω₁ hω₂
  linarith

/-- **The martingale representation theorem** (Øksendal, Theorem 4.3.4, existence, `n = 1`):
for a real Brownian motion `B`, jointly measurable with almost every path continuous, and the
filtration `ℱ` of Definition 3.1.2, every martingale `M` for `ℱ` with `E[M_t²] < ∞` for all
`t ≥ 0` is `M_t = E[M_0] + ∫_0^t g(s, ω) dB_s` almost surely, for each `t ≥ 0`, for one process
`g` that is in `V(0, t)` for every `t ≥ 0`. -/
theorem exists_martingale_representation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, StronglyMeasurable (B t)) (hBj : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {ℱ : Filtration ℝ≥0 mΩ}
    (hℱ : ∀ t, ℱ t = Filtration.natural B hBm t ⊔
      MeasurableSpace.generateFrom {s | MeasurableSet s ∧ P s = 0})
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hM2 : ∀ t, MemLp (M t) 2 P) :
    ∃ g : ℝ≥0 → Ω → ℝ, Measurable (Function.uncurry g) ∧ Adapted ℱ g ∧
      (∀ t, MemLp (Function.uncurry g) 2 ((timeVolume 0 t).prod P)) ∧
      ∀ t, M t =ᵐ[P] fun ω ↦ (∫ ω', M 0 ω' ∂P) + itoIntegral B ℱ P 0 t g ω :=
  exists_martingale_representation_of_forall
    ((isFilteredPreBrownianReal_natural hB hBm).of_sup_null hℱ)
    (fun _ _ hFm hF ↦ exists_itoIntegral_representation hB hBm hBj hBc hℱ hFm hF) hM hM2

/-- **The martingale representation is unique** (Øksendal, Theorem 4.3.4, uniqueness, `n = 1`):
if `M_t = E[M_0] + ∫_0^t g₁ dB = E[M_0] + ∫_0^t g₂ dB` almost surely for each `t ≥ 0`, with
`g₁, g₂` in `V(0, t)` for every `t` for the filtration `ℱ` of Definition 3.1.2, then `g₁ = g₂`
almost everywhere on `[0, t] × Ω`, for every `t ≥ 0`. -/
theorem martingale_representation_unique {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, StronglyMeasurable (B t)) {ℱ : Filtration ℝ≥0 mΩ}
    (hℱ : ∀ t, ℱ t = Filtration.natural B hBm t ⊔
      MeasurableSpace.generateFrom {s | MeasurableSet s ∧ P s = 0})
    {M : ℝ≥0 → Ω → ℝ} {g₁ g₂ : ℝ≥0 → Ω → ℝ}
    (hg₁m : Measurable (Function.uncurry g₁)) (hg₁a : Adapted ℱ g₁)
    (hg₁ : ∀ t, MemLp (Function.uncurry g₁) 2 ((timeVolume 0 t).prod P))
    (hg₂m : Measurable (Function.uncurry g₂)) (hg₂a : Adapted ℱ g₂)
    (hg₂ : ∀ t, MemLp (Function.uncurry g₂) 2 ((timeVolume 0 t).prod P))
    (h₁ : ∀ t, M t =ᵐ[P] fun ω ↦ (∫ ω', M 0 ω' ∂P) + itoIntegral B ℱ P 0 t g₁ ω)
    (h₂ : ∀ t, M t =ᵐ[P] fun ω ↦ (∫ ω', M 0 ω' ∂P) + itoIntegral B ℱ P 0 t g₂ ω) :
    ∀ t, Function.uncurry g₁ =ᵐ[(timeVolume 0 t).prod P] Function.uncurry g₂ := by
  have hB' : IsFilteredPreBrownianReal B ℱ P :=
    (isFilteredPreBrownianReal_natural hB hBm).of_sup_null hℱ
  intro t
  refine ae_eq_of_itoIntegral_eq hB' hg₁m hg₁a (hg₁ t) hg₂m hg₂a (hg₂ t) (Lp.ext ?_)
  filter_upwards [h₁ t, h₂ t] with ω hω₁ hω₂
  linarith

end AnalysisBase.Stochastic
