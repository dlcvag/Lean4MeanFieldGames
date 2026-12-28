/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.OptimalRateLegendre
import PDEBase.HamiltonJacobi.OptimalRateScalar
import PDEBase.HamiltonJacobi.OptimalRateRoots
import PDEBase.HamiltonJacobi.OptimalRateQ
import PDEBase.HamiltonJacobi.OptimalRateCase2
import PDEBase.HamiltonJacobi.OptimalRateDiverge
import PDEBase.HamiltonJacobi.OptimalRateDeriv
import PDEBase.Control.BackwardCharacteristics
import PDEBase.HamiltonJacobi.CellProblemExistence
import PDEBase.HamiltonJacobi.CorrectorExamples.OneDimLift
import PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex

/-!
# One-dimensional Tonelli Hamiltonians: the effective Hamiltonian on the two branches

Helper file for `PDEBase.HamiltonJacobi.OptimalRate` (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-convextorus.tex`, lines 1228–1306). For a periodic coercive Tonelli
Hamiltonian `H` on `ℝ¹` with `h = scalarize H` and `c₀ = c0 h`, this file proves

* `PDEBase.HamiltonJacobi.effectiveHamiltonian_ge_c0`: `c₀ ≤ H̄`;
* `PDEBase.HamiltonJacobi.effectiveHamiltonian_Qplus`, `effectiveHamiltonian_Qminus`:
  `H̄(∫₀¹ rootPlus h y c dy) = c` for `c > c₀`, and the same for `rootMinus`;
* `PDEBase.HamiltonJacobi.cases_of_effectiveHamiltonian`: if `H̄(p) > c₀` then `p` is one of the
  two means.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory intervalIntegral
open scoped RealInnerProductSpace Interval

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains

/-- A continuous `1`-periodic `g` of mean zero with `h(x, p₀ + g x) = c` everywhere is the
derivative of a periodic classical solution of the cell problem at `p`, so `c` is a cell
constant. -/
theorem isCellConstant_of_scalar {H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
    {p : EuclideanSpace ℝ (Fin 1)} {c : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hg_per : Function.Periodic g 1) (hg0 : ∫ t in (0 : ℝ)..1, g t = 0)
    (hpde : ∀ x, scalarize H x (p 0 + g x) = c) : IsCellConstant H p c := by
  set v : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..y, g t with hv
  have hvd : ∀ y, HasDerivAt v (g y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 y)
      (hg.stronglyMeasurableAtFilter volume (𝓝 y)) hg.continuousAt
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun y => (hvd y).continuousAt
  have hv_per : Function.Periodic v 1 := fun y => by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) 0 1) (hg.intervalIntegrable (μ := volume) 1 (y + 1))
    have htr : ∫ x in (1 : ℝ)..(y + 1), g x = ∫ x in (0 : ℝ)..y, g x := by
      have h1 := intervalIntegral.integral_comp_add_right g (1 : ℝ) (a := (0 : ℝ)) (b := y)
      have h2 : (fun x => g (x + 1)) = g := funext hg_per
      rw [h2] at h1
      simpa using h1.symm
    simp only [hv]
    rw [← hadd, hg0, zero_add, htr]
  have hv_c1 : ContDiff ℝ 1 v := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun y => (hvd y).differentiableAt, by
      have : deriv v = g := funext fun y => (hvd y).deriv
      rw [this]; exact hg⟩
  have hderiv : ∀ y, deriv v y = g y := fun y => (hvd y).deriv
  refine ⟨OneDim.lift1D v, hv_cont.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous,
    ?_, ?_⟩
  · intro k x
    simp only [OneDim.lift1D]
    have := (hv_per.int_mul (k 0)) (x 0)
    simpa using this
  · unfold IsCellSolution
    have hfun : (fun (y : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) q => H y (p + q) - c) =
        fun (y : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) q =>
          (fun (x _r s : ℝ) => scalarize H x (p 0 + s) - c) (y 0) 0 (q 0) := by
      funext y _ q
      simp only [scalarize]
      have h1 : y = e (y 0) := eq_e y
      have h2 : p + q = e (p 0 + q 0) := by
        ext i; fin_cases i; simp [e, e1]
      rw [h2]
      conv_lhs => rw [h1]
    rw [hfun]
    refine OneDim.isStaticViscositySolution_lift1D_of_contDiff
      (F := fun (x _r s : ℝ) => scalarize H x (p 0 + s) - c) hv_c1 ?_
    intro y
    simp only [hderiv]
    rw [hpde y]; ring

/-- `H̄(∫₀¹ rootPlus h y c dy) = c` for `c > c₀`. -/
theorem effectiveHamiltonian_Qplus {θ : ℝ}
    {H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ) {c : ℝ}
    (hc : c0 (scalarize H) < c) :
    effectiveHamiltonian hH (e (Qplus (scalarize H) c)) = c := by
  have hh := tonelli1_scalarize hH hT
  have hcont := hh.continuous_rootPlus_slice hc
  refine effectiveHamiltonian_eq_of_isCellConstant hH _
    (isCellConstant_of_scalar (g := fun x => rootPlus (scalarize H) x c - Qplus (scalarize H) c)
      (hcont.sub continuous_const) ?_ ?_ ?_)
  · intro x
    simp only [hh.rootPlus_periodic]
  · rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1)
      intervalIntegrable_const]
    simp [Qplus]
  · intro x
    rw [e_apply]
    have := (hh.rootPlus_spec (hh.minVal_lt_of_c0_lt hc x).le).1
    simpa using this

/-- `H̄(∫₀¹ rootMinus h y c dy) = c` for `c > c₀`. -/
theorem effectiveHamiltonian_Qminus {θ : ℝ}
    {H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ) {c : ℝ}
    (hc : c0 (scalarize H) < c) :
    effectiveHamiltonian hH (e (Qminus (scalarize H) c)) = c := by
  have hh := tonelli1_scalarize hH hT
  have hr := hh.reflect
  have hc' : c0 (fun y q => scalarize H y (-q)) < c := by rwa [hh.c0_reflect]
  have hcont : Continuous (fun x => rootMinus (scalarize H) x c) := by
    have := (hr.continuous_rootPlus_slice hc').neg
    simpa [rootMinus] using this
  refine effectiveHamiltonian_eq_of_isCellConstant hH _
    (isCellConstant_of_scalar (g := fun x => rootMinus (scalarize H) x c - Qminus (scalarize H) c)
      (hcont.sub continuous_const) ?_ ?_ ?_)
  · intro x
    simp only [hh.rootMinus_periodic]
  · rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1)
      intervalIntegrable_const]
    simp [Qminus]
  · intro x
    rw [e_apply]
    have := (hh.rootMinus_spec (hh.minVal_lt_of_c0_lt hc x).le).1
    simpa using this

/-- `c₀ = max_y min_q H(y, q) ≤ H̄(p)` for every `p` (the infimum-supremum formula of
Theorem 4.13 and `H(y, q) ≥ min_q H(y, q)`). -/
theorem effectiveHamiltonian_ge_c0 {θ : ℝ}
    {H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ)
    (p : EuclideanSpace ℝ (Fin 1)) : c0 (scalarize H) ≤ effectiveHamiltonian hH p := by
  have hh := tonelli1_scalarize hH hT
  refine (hH.isGLB_effectiveHamiltonian (hT.convexOn hH) p).2 ?_
  rintro c ⟨φ, -, -, hφ⟩
  refine ciSup_le fun y => ?_
  have h1 := hφ (e y)
  have h2 : p + gradient φ (e y) = e ((p + gradient φ (e y)) 0) := eq_e _
  calc minVal (scalarize H) y ≤ scalarize H y ((p + gradient φ (e y)) 0) :=
        hh.minVal_le y _
    _ = H (e y) (p + gradient φ (e y)) := by
        simp only [scalarize]; rw [← h2]
    _ ≤ c := h1

section Existence

variable {n : ℕ} {θ : ℝ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}

/-- **Existence of a backward characteristic in the form of `IsBackwardCharacteristic`**
(Tran, Theorem 6.11): for `H` periodic, coercive and Tonelli, a continuous periodic cell solution
`v` at `p` (with its constant `H̄(p)`) and every `x` there is a backward characteristic `ξ` of `v`
with `ξ 0 = x`. It is `PDEBase.Control.exists_backward_characteristic` for the Lagrangian
`L = hamOfTonelli H`, translated from `derivWithin ξ (Iic 0)` to `deriv ξ`. -/
theorem exists_isBackwardCharacteristic (hH : IsPeriodicCoerciveHamiltonian H)
    (hT : IsTonelliHamiltonian H θ) {p : EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : Continuous v) (hvp : IsPeriodic v)
    (hcell : IsCellSolution H p (effectiveHamiltonian hH p) v) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n),
      IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ := by
  have hHT : PDEBase.Control.IsPeriodicTonelli H θ := hT.isPeriodicTonelli hH
  have hLT := isPeriodicTonelli_hamOfTonelli hHT
  have hHH := hamOfTonelli_hamOfTonelli hHT
  have lag := lagrangianOfHamiltonian_eq_hamOfTonelli hHT
  have hcell' : IsCellSolution (PDEBase.Control.hamOfTonelli (PDEBase.Control.hamOfTonelli H)) p
      (effectiveHamiltonian hH p) v := by rw [hHH]; exact hcell
  obtain ⟨ξ, hx, hcd, hcal⟩ :=
    PDEBase.Control.exists_backward_characteristic hLT p hv hvp hcell' x
  refine ⟨ξ, hcd, hx, ?_, ?_⟩
  · intro t ht
    refine ⟨PDEBase.Control.hamOfTonelli H (ξ t) (deriv ξ t), ?_⟩
    rintro _ ⟨q, rfl⟩
    have := PDEBase.Control.inner_sub_le_hamOfTonelli hHT (ξ t) (deriv ξ t) q
    rwa [real_inner_comm] at this
  · intro t₁ t₂ h12 h10
    have hne : ∀ᵐ s : ℝ, s ≠ 0 := by
      simpa using (Set.countable_singleton (0 : ℝ)).ae_notMem MeasureTheory.volume
    have hdw : ∀ s : ℝ, s < 0 → derivWithin ξ (Iic 0) s = deriv ξ s := fun s hs =>
      derivWithin_of_mem_nhds (Iic_mem_nhds hs)
    have hae : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ι t₂ t₁ →
        derivWithin ξ (Iic 0) s = deriv ξ s := by
      filter_upwards [hne] with s hs hmem
      rw [uIoc_of_le h12.le] at hmem
      exact hdw s (lt_of_le_of_ne (hmem.2.trans h10) hs)
    have hsub : Icc t₂ t₁ ⊆ Iic 0 := fun s hs => hs.2.trans h10
    have hdc : ContinuousOn (derivWithin ξ (Iic 0)) (Iic 0) :=
      hcd.continuousOn_derivWithin (uniqueDiffOn_Iic 0) le_rfl
    have hpair : ContinuousOn (fun s => (ξ s, derivWithin ξ (Iic 0) s)) (Icc t₂ t₁) :=
      (hcd.continuousOn.mono hsub).prodMk (hdc.mono hsub)
    have hcont : ContinuousOn (fun s => PDEBase.Control.hamOfTonelli H (ξ s)
        (derivWithin ξ (Iic 0) s)) (Icc t₂ t₁) :=
      ((PDEBase.Control.continuous_hamOfTonelli hHT).comp_continuousOn hpair :)
    have hint : IntervalIntegrable (fun s => PDEBase.Control.hamOfTonelli H (ξ s)
        (derivWithin ξ (Iic 0) s)) volume t₂ t₁ :=
      (hcont.mono (by rw [uIcc_of_le h12.le])).intervalIntegrable
    have hae' : (fun s => PDEBase.Control.hamOfTonelli H (ξ s) (derivWithin ξ (Iic 0) s)) =ᵐ[
        volume.restrict (Ι t₂ t₁)] fun s =>
          PDEBase.Control.hamOfTonelli H (ξ s) (deriv ξ s) := by
      filter_upwards [(ae_restrict_iff' measurableSet_uIoc).2 hae] with s hs
      rw [hs]
    rw [lag]
    refine ⟨hint.congr_ae hae', ?_⟩
    rw [hcal t₂ t₁ h12 h10]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with s hs hs'
    rw [hs hs']

end Existence

/-- **The values of `p` with `H̄(p) > c₀`** (Tran, Lemma 6.23, Case 2): if `c₀ < H̄(p)`, then `p` is
the mean `Qplus h c` or `Qminus h c` of the right or left root, with `c = H̄(p)`. -/
theorem cases_of_effectiveHamiltonian {θ : ℝ}
    {H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ)
    (p : EuclideanSpace ℝ (Fin 1)) (hc : c0 (scalarize H) < effectiveHamiltonian hH p) :
    p 0 = Qplus (scalarize H) (effectiveHamiltonian hH p) ∨
      p 0 = Qminus (scalarize H) (effectiveHamiltonian hH p) := by
  obtain ⟨v, hv, hvp, hcell⟩ := isCellConstant_effectiveHamiltonian hH p
  obtain ⟨ξ, hξ⟩ := exists_isBackwardCharacteristic hH hT hv hvp hcell 0
  rcases case2_of_backwardCharacteristic hH hT hv hvp hcell hξ hc with
    ⟨g, -, -, hp, -⟩ | ⟨g, -, -, hp, -⟩
  · exact Or.inl hp
  · exact Or.inr hp

/-- **The scalar data of Lemma 6.23**: for `H` periodic, coercive and Tonelli on `ℝ¹`, the
function `q ↦ H̄(q e₁)`, the level `c₀`, the branches `Qplus`, `Qminus` of its inverse and their
derivatives form an `OneDimData`, from which the differentiability of `H̄` follows. -/
theorem oneDimData_of_tonelli {θ : ℝ}
    {H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ) :
    OneDimData (fun q => effectiveHamiltonian hH (e q)) (c0 (scalarize H))
      (Qplus (scalarize H)) (Qminus (scalarize H))
      (fun c => ∫ y in (0 : ℝ)..1, (deriv (scalarize H y) (rootPlus (scalarize H) y c))⁻¹)
      (fun c => ∫ y in (0 : ℝ)..1, (deriv (scalarize H y) (rootMinus (scalarize H) y c))⁻¹)
      (Qplus0 (scalarize H)) (-(Qplus0 (fun y q => scalarize H y (-q)))) := by
  have hh := tonelli1_scalarize hH hT
  have hr := hh.reflect
  have hcc := hh.c0_reflect
  have hconv := hH.convexOn_effectiveHamiltonian (hT.convexOn hH)
  have hmin : ∀ c, Qminus (scalarize H) c = -Qplus (fun y q => scalarize H y (-q)) c :=
    fun c => Tonelli1.Qminus_eq_neg_Qplus_reflect c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hconv.comp_linearMap
      (LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin 1)) e1)
  · exact hH.continuous_effectiveHamiltonian.comp (contDiff_e (m := 1)).continuous
  · intro q; exact effectiveHamiltonian_ge_c0 hH hT (e q)
  · intro c hc; exact effectiveHamiltonian_Qplus hH hT hc
  · intro c hc; exact effectiveHamiltonian_Qminus hH hT hc
  · intro c hc; exact hh.Qminus_lt_Qplus hc
  · exact hh.tendsto_Qplus_nhdsGT
  · have := hr.tendsto_Qplus_nhdsGT.neg
    rw [hcc] at this
    have hfun : Qminus (scalarize H) = fun c => -Qplus (fun y q => scalarize H y (-q)) c :=
      funext hmin
    rw [hfun]
    exact this
  · intro q hq
    have := cases_of_effectiveHamiltonian hH hT (e q) hq
    simpa using this
  · intro M
    exact hh.exists_quotient_Qplus M
  · intro M
    obtain ⟨δ, hδ, hM⟩ := hr.exists_quotient_Qplus M
    rw [hcc] at hM
    refine ⟨δ, hδ, fun c hc1 hc2 => ?_⟩
    have := hM c hc1 hc2
    rw [hmin]
    linarith
  · intro c hc; exact hh.hasDerivAt_Qplus hc
  · intro c hc; exact hh.hasDerivAt_Qminus hc
  · intro c hc; exact hh.integral_inv_deriv_rootPlus_pos hc
  · intro c hc; exact hh.integral_inv_deriv_rootMinus_neg hc

end PDEBase.HamiltonJacobi
