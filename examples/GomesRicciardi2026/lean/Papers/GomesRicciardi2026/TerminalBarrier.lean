/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.LateralHolderCorollaries
import Papers.GomesRicciardi2026.UniquenessMain
import Papers.GomesRicciardi2026.UniquenessLateral

/-!
# A barrier below the terminal datum (Cardaliaguet, Prop. 3.4, inequality (25), adapted)

No new definition of the paper's statements.

* `C1Cyl.der_add`, `C1Cyl.der_smul`: the derivative of `C¹(Q̄_T)` elements is linear.
* `exists_barrier`: for every constant `c` there is `ψ ∈ C¹(Q̄_T)` with `ψ(T,·) = u_T` and
  `-ψ_t + H(x,∇ψ) ≤ -c` in the open cylinder (`ψ(t,x) = u_T(x) - K (T - t)`).
* `timeDerivAC_withDensityᵥ`: the density of the time measure of a `C¹` function is `v_t`.
* `exists_f_zero_ge`: `f(·,·,0) ≥ -C` on the open cylinder.
* `exists_clipped_minimizer`: a minimizer of `𝒦` whose source is at least `f(·,·,0)`, as in
  `exists_weak_solution_of_minimizer` (clipping changes neither the value nor the minimality).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex Papers.GomesRicciardi2026
open AnalysisBase.FunctionalAnalysis

namespace GomesRicciardiChallenge

section Barrier

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {H : Point (n + 1) → Point (n + 1) → ℝ}
  {Hp : Point (n + 1) → Point (n + 1) → Point (n + 1)} {f : ℝ → Point (n + 1) → ℝ → ℝ}
  {m0 : Point (n + 1) → ℝ} {j : SpaceTime (n + 1) → ℝ} {uT : Point (n + 1) → ℝ} {q r C Cd : ℝ}

theorem C1Cyl.der_add (v w : C1Cyl a b T) (z : SpaceTime (n + 1)) :
    (v + w).der z = v.der z + w.der z := by
  by_cases hz : z ∈ closedCylinder a b T <;> simp [C1Cyl.der, extendDeriv, hz]

theorem C1Cyl.der_smul (c : ℝ) (v : C1Cyl a b T) (z : SpaceTime (n + 1)) :
    (c • v).der z = c • v.der z := by
  by_cases hz : z ∈ closedCylinder a b T <;> simp [C1Cyl.der, extendDeriv, hz]

/-- **The barrier** `ψ(t,x) = u_T(x) - K (T - t)`: an element of `C¹(Q̄_T)` with `ψ(T,·) = u_T`
and `-ψ_t + H(x,∇ψ) ≤ -c` in the open cylinder. -/
theorem exists_barrier (hp : Hypothesis a b T H Hp f m0 j uT q r C) (c : ℝ) :
    ∃ ψ : C1Cyl a b T, ψ ∈ termSet a b T uT ∧
      ∀ z ∈ cylinder a b T, -(ψ.dt z) + H z.2 (ψ.grad z) ≤ -c := by
  obtain ⟨x₀, hv, hdt, -⟩ := exists_terminalDatum hp
  obtain ⟨B, hB⟩ := x₀.H_grad_bound hp
  have hg : ContDiff ℝ 1 (fun z : SpaceTime (n + 1) => z.1 - T) :=
    contDiff_fst.sub contDiff_const
  set ℓ : C1Cyl a b T := C1Cyl.ofContDiff a b T (fun z => z.1 - T) hg with hℓ
  have hℓder : ∀ z ∈ closedCylinder a b T,
      ℓ.der z = ContinuousLinearMap.fst ℝ ℝ (Point (n + 1)) := by
    intro z hz
    rw [hℓ, C1Cyl.ofContDiff_der hg hz]
    exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).sub_const T).fderiv
  set K : ℝ := B + c with hK
  refine ⟨x₀ + K • ℓ, ?_, fun z hz => ?_⟩
  · intro x hx
    have hzc : ((T, x) : SpaceTime (n + 1)) ∈ closedCylinder a b T := ⟨⟨(by
      have := hp.time_pos; exact this.le), le_rfl⟩, hx⟩
    rw [C1Cyl.val_add, C1Cyl.val_smul, hv _ hzc, hℓ, C1Cyl.ofContDiff_val hg hzc]
    simp
  · have hzc : z ∈ closedCylinder a b T := cylinder_subset_closedCylinder a b T hz
    have e1 : (x₀ + K • ℓ).dt z = K := by
      simp only [C1Cyl.dt, C1Cyl.der_add, C1Cyl.der_smul, hℓder z hzc]
      simpa [C1Cyl.dt] using congrArg (fun t => t + K * 1) (hdt z hzc)
    have e2 : (x₀ + K • ℓ).grad z = x₀.grad z := by
      funext i
      simp [C1Cyl.grad, C1Cyl.der_add, C1Cyl.der_smul, hℓder z hzc]
    rw [e1, e2]
    have := (abs_le.1 (hB z hz)).2
    linarith

/-- The density of the time measure `v_t dz` of an integrable `v_t` is `v_t` (almost everywhere on
the cylinder). -/
theorem timeDerivAC_withDensityᵥ {h : SpaceTime (n + 1) → ℝ}
    (hint : Integrable h (cylMeasure a b T)) :
    timeDerivAC ((cylMeasure a b T).withDensityᵥ h) =ᵐ[cylMeasure a b T] h := by
  have hi : Integrable ((cylinder a b T).indicator h) (volume : Measure (SpaceTime (n + 1))) :=
    (integrable_indicator_iff (measurableSet_cylinder a b T)).2 hint
  have heq : (cylMeasure a b T).withDensityᵥ h =
      (0 : SignedMeasure (SpaceTime (n + 1))) +
        (volume : Measure (SpaceTime (n + 1))).withDensityᵥ ((cylinder a b T).indicator h) := by
    refine VectorMeasure.ext fun A hA => ?_
    rw [withDensityᵥ_apply hint hA, add_apply, zero_apply,
      withDensityᵥ_apply hi hA, zero_add, setIntegral_indicator (measurableSet_cylinder a b T),
      Measure.restrict_restrict hA, Set.inter_comm]
  have key := SignedMeasure.eq_rnDeriv (μ := (volume : Measure (SpaceTime (n + 1)))) 0 _ hi
    (VectorMeasure.MutuallySingular.zero_left) heq
  have key' : ∀ᵐ z ∂(cylMeasure a b T), (cylinder a b T).indicator h z =
      timeDerivAC ((cylMeasure a b T).withDensityᵥ h) z := ae_restrict_of_ae key
  filter_upwards [key', ae_restrict_mem (measurableSet_cylinder a b T)] with z hz hzc
  rw [← hz, indicator_of_mem hzc]

/-- **The vacuum value of `f` is bounded below**: `f(t,x,0) ≥ -C` on the open cylinder. -/
theorem f_zero_ge (hp : Hypothesis a b T H Hp f m0 j uT q r C) {t : ℝ} {x : Point (n + 1)}
    (ht : t ∈ Icc 0 T) (hx : x ∈ boxOpen a b) : -C ≤ f t x 0 := by
  refine ge_of_tendsto (hp.f_vacuum t ht x hx) ?_
  filter_upwards [self_mem_nhdsWithin] with m hm
  have h1 := (hp.f_growth t ht x hx m hm).1
  have h2 : 0 ≤ C⁻¹ * m ^ (q - 1) :=
    mul_nonneg (inv_nonneg.2 hp.C_pos.le) (Real.rpow_nonneg (le_of_lt hm) _)
  linarith

/-- **A minimizer of `𝒦` with source at least `f(·,·,0)`** (the clipping of
`exists_weak_solution_of_minimizer`, which changes neither the value nor the minimality). -/
theorem exists_clipped_minimizer (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) (hHe : HypothesisEven a b H)
    (hHold : HypothesisHolder a b H q r) :
    ∃ d : RelaxedData (n + 1), d.IsAdmissible a b T H uT q r ∧
      relaxedValue a b T f H m0 j uT q r = ((relaxedK a b T f m0 j d : ℝ) : EReal) ∧
      ∀ᵐ z ∂(cylMeasure a b T), f z.1 z.2 0 ≤ d.α z := by
  classical
  set μ := cylMeasure a b T with hμ
  have hT := hp.time_pos
  have hq := hp.q_gt
  have hcyl : ∀ᵐ z ∂μ, z ∈ cylinder a b T := ae_restrict_mem (measurableSet_cylinder a b T)
  have huT : Integrable uT (boxMeasure a b) := by
    have h1 : IntegrableOn uT (boxClosed a b) volume :=
      (hp.uT_c1.continuousOn).integrableOn_compact (isCompact_boxClosed a b)
    exact h1.mono_set (boxOpen_subset a b)
  obtain ⟨V, d₀, hd₀, hK₀, hrv, -⟩ := exists_relaxed_minimizer_unconditional hp hpos hHe hHold
  have hH₀ : Integrable (fun z => H z.2 (d₀.g z)) μ := H_integrable hp hd₀.grad_mem
  obtain ⟨-, hA₀⟩ := ae_form_of_hj hT hq hd₀ hH₀
  set d : RelaxedData (n + 1) := d₀.withAlpha (fun z => max (d₀.α z) (f z.1 z.2 0)) with hd'
  have hdd : d.IsAdmissible a b T H uT q r :=
    withAlpha_admissible hT hq hd₀ hH₀ (memLp_max_f0 hp hd₀.alpha_mem)
      (hA₀.mono fun z h => h.trans (le_max_left _ _)) huT
  have hKd : relaxedK a b T f m0 j d = relaxedK a b T f m0 j d₀ := by
    have : (∫ z, Fstar f z.1 z.2 (d.α z) ∂μ) = ∫ z, Fstar f z.1 z.2 (d₀.α z) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hcyl] with z hz
      exact Fstar_max_eq hp (Ioo_subset_Icc_self hz.1) hz.2 _
    simp only [relaxedK, hd', RelaxedData.withAlpha] at this ⊢
    rw [this]
  refine ⟨d, hdd, ?_, Eventually.of_forall fun z => le_max_right _ _⟩
  rw [hrv, hKd, hK₀]

end Barrier

end GomesRicciardiChallenge
end
