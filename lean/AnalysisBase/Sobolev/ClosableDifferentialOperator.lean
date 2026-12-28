/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.BoxIntegrationByParts

/-!
# Closability of constant-coefficient differential operators in `L^p`

This module proves Theorem 4.7.2 of A. Friedman, *Foundations of Modern Analysis* (Dover, 1982,
printed p. 146): any linear partial differential operator with constant coefficients
`P(D) = ∑ α ∈ S, a α D^α` of order `≤ m`, defined on functions of class `C^m` on an open set
`Ω ⊆ ℝ^n` whose derivatives up to order `m` lie in `L^p(Ω)` (`1 ≤ p < ∞`), is closable in `L^p(Ω)`.

We provide:
1. Compactly supported integration by parts on an open set `Ω ⊆ EuclideanSpace ℝ (Fin n)`,
   first-order (`integral_partialDeriv_mul_of_hasCompactSupport`) and general-order
   (`integral_constCoeffDiffOp_mul_of_hasCompactSupport`).
2. Sequential closability in `L^p(Ω)` (`1 ≤ p < ∞`): if `u_k → 0` and `P(D) u_k → v` in `L^p(Ω)`,
   then `v = 0` a.e. on `Ω` — both for first-order operators (`firstOrderDiffOp_closable_lp`) and
   general constant-coefficient operators (`constCoeffDiffOp_closable_lp`).
3. The operator-theoretic statement via Mathlib's `LinearPMap.IsClosable`
   (`constCoeffDiffOpPMap_isClosable`) on Friedman's domain `Ĉ^m(Ω)` inside
   `Lp ℝ p (volume.restrict Ω)`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Finset
open scoped ContDiff

namespace AnalysisBase.Sobolev

/-! ## 1. Iterated coordinate partial derivatives and constant-coefficient operators -/

/-- Iterated coordinate partial derivative along a list of coordinate indices
`α : List (Fin n)` on `EuclideanSpace ℝ (Fin n)`:
`iterPartialDeriv [] u = u` and
`iterPartialDeriv (i :: α) u x = fderiv ℝ (iterPartialDeriv α u) x (EuclideanSpace.single i 1)`. -/
noncomputable def iterPartialDeriv {n : ℕ} :
    List (Fin n) → (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ
  | [], u => u
  | i :: α, u => fun x => fderiv ℝ (iterPartialDeriv α u) x (EuclideanSpace.single i 1)

/-- Constant-coefficient linear differential operator `P(D) u = ∑ α ∈ S, a α * D^α u`
on `EuclideanSpace ℝ (Fin n)` (Friedman, §4.7, eq. (4.7.2)–(4.7.3), p. 146). -/
noncomputable def constCoeffDiffOp {n : ℕ} (S : Finset (List (Fin n)))
    (a : List (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ α ∈ S, a α * iterPartialDeriv α u x

/-! ## 2. Regularity, support, and linearity helpers for `iterPartialDeriv` -/

private theorem contDiffOn_iterPartialDeriv {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {m : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ m u Ω) :
    ∀ α : List (Fin n), α.length ≤ m →
      ContDiffOn ℝ (m - α.length : ℕ) (iterPartialDeriv α u) Ω
  | [], _ => by simpa [iterPartialDeriv] using hu
  | i :: α, hlen => by
    have hα : α.length ≤ m := Nat.le_of_succ_le hlen
    have ih := contDiffOn_iterPartialDeriv hΩ hu α hα
    have hstep : ((m - (i :: α).length : ℕ) : WithTop ℕ∞) + 1 ≤
        ((m - α.length : ℕ) : WithTop ℕ∞) := by
      have hnat : m - (i :: α).length + 1 ≤ m - α.length := by
        simp only [List.length_cons] at hlen ⊢
        omega
      exact_mod_cast hnat
    have hfderiv : ContDiffOn ℝ (m - (i :: α).length : ℕ)
        (fderiv ℝ (iterPartialDeriv α u)) Ω :=
      ih.fderiv_of_isOpen hΩ hstep
    exact hfderiv.clm_apply contDiffOn_const

private theorem contDiff_iterPartialDeriv_smooth {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    ∀ α : List (Fin n), ContDiff ℝ ∞ (iterPartialDeriv α φ)
  | [] => hφ
  | i :: α => by
    have ih := contDiff_iterPartialDeriv_smooth hφ α
    have hfderiv : ContDiff ℝ ∞ (fderiv ℝ (iterPartialDeriv α φ)) :=
      ih.fderiv_right (by simp)
    exact hfderiv.clm_apply contDiff_const

private theorem tsupport_partialDeriv_subset {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (i : Fin n) :
    tsupport (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) ⊆ tsupport φ := by
  refine closure_minimal ?_ isClosed_closure
  intro x hx
  by_contra hnot
  have hev : φ =ᶠ[𝓝 x] 0 := by
    have hopen : IsOpen (tsupport φ)ᶜ := isClosed_closure.isOpen_compl
    filter_upwards [hopen.mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hf0 : fderiv ℝ φ x = 0 := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq hev
    exact h.fderiv
  simp [Function.mem_support, hf0] at hx

private theorem tsupport_iterPartialDeriv_subset {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ} :
    ∀ α : List (Fin n), tsupport (iterPartialDeriv α φ) ⊆ tsupport φ
  | [] => Subset.rfl
  | i :: α => (tsupport_partialDeriv_subset i).trans (tsupport_iterPartialDeriv_subset α)

private theorem hasCompactSupport_iterPartialDeriv {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsupp : HasCompactSupport φ) (α : List (Fin n)) :
    HasCompactSupport (iterPartialDeriv α φ) :=
  hsupp.of_isClosed_subset isClosed_closure (tsupport_iterPartialDeriv_subset α)

private theorem iterPartialDeriv_congr_on_open {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {u v : EuclideanSpace ℝ (Fin n) → ℝ} (huv : EqOn u v Ω) :
    ∀ α : List (Fin n), EqOn (iterPartialDeriv α u) (iterPartialDeriv α v) Ω
  | [] => huv
  | i :: α => by
    intro x hx
    have ih := iterPartialDeriv_congr_on_open hΩ huv α
    have hev : iterPartialDeriv α u =ᶠ[𝓝 x] iterPartialDeriv α v := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact ih hy
    simp only [iterPartialDeriv, hev.fderiv_eq]

private theorem iterPartialDeriv_zero {n : ℕ} :
    ∀ α : List (Fin n), iterPartialDeriv α (0 : EuclideanSpace ℝ (Fin n) → ℝ) = 0
  | [] => rfl
  | i :: α => by
    ext x
    simp [iterPartialDeriv, iterPartialDeriv_zero α]

private theorem iterPartialDeriv_add {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {m : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ m u Ω) (hv : ContDiffOn ℝ m v Ω) :
    ∀ α : List (Fin n), α.length ≤ m →
      EqOn (iterPartialDeriv α (u + v)) (iterPartialDeriv α u + iterPartialDeriv α v) Ω
  | [], _ => fun _ _ => rfl
  | i :: α, hlen => by
    intro x hx
    have hα : α.length ≤ m := Nat.le_of_succ_le hlen
    have ih := iterPartialDeriv_add hΩ hu hv α hα
    have hev : iterPartialDeriv α (u + v) =ᶠ[𝓝 x]
        iterPartialDeriv α u + iterPartialDeriv α v := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact ih hy
    have h1 : ((m - α.length : ℕ) : WithTop ℕ∞) ≠ 0 := by
      have hnat : m - α.length ≠ 0 := by simp only [List.length_cons] at hlen; omega
      exact_mod_cast hnat
    have hdu : DifferentiableAt ℝ (iterPartialDeriv α u) x :=
      ((contDiffOn_iterPartialDeriv hΩ hu α hα).contDiffAt (hΩ.mem_nhds hx)).differentiableAt h1
    have hdv : DifferentiableAt ℝ (iterPartialDeriv α v) x :=
      ((contDiffOn_iterPartialDeriv hΩ hv α hα).contDiffAt (hΩ.mem_nhds hx)).differentiableAt h1
    simp only [iterPartialDeriv, Pi.add_apply, hev.fderiv_eq, fderiv_add hdu hdv, add_apply]

private theorem iterPartialDeriv_smul {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {m : ℕ} (c : ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ m u Ω) :
    ∀ α : List (Fin n), α.length ≤ m →
      EqOn (iterPartialDeriv α (c • u)) (c • iterPartialDeriv α u) Ω
  | [], _ => fun _ _ => rfl
  | i :: α, hlen => by
    intro x hx
    have hα : α.length ≤ m := Nat.le_of_succ_le hlen
    have ih := iterPartialDeriv_smul hΩ c hu α hα
    have hev : iterPartialDeriv α (c • u) =ᶠ[𝓝 x] c • iterPartialDeriv α u := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact ih hy
    have h1 : ((m - α.length : ℕ) : WithTop ℕ∞) ≠ 0 := by
      have hnat : m - α.length ≠ 0 := by simp only [List.length_cons] at hlen; omega
      exact_mod_cast hnat
    have hdu : DifferentiableAt ℝ (iterPartialDeriv α u) x :=
      ((contDiffOn_iterPartialDeriv hΩ hu α hα).contDiffAt (hΩ.mem_nhds hx)).differentiableAt h1
    simp only [iterPartialDeriv, Pi.smul_apply, smul_eq_mul, hev.fderiv_eq,
      fderiv_const_smul hdu, smul_apply]

/-! ## 3. Integration by parts against compactly supported smooth test functions -/

/-- The integral over `ℝ^n` of any coordinate partial derivative of a compactly supported `C¹`
function vanishes. -/
private theorem integral_partialDeriv_eq_zero_of_hasCompactSupport {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ 1 w) (hsupp : HasCompactSupport w)
    (i : Fin n) :
    ∫ x : EuclideanSpace ℝ (Fin n), fderiv ℝ w x (EuclideanSpace.single i 1) = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let eqv := (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
    let w' : (Fin (m + 1) → ℝ) → ℝ := w ∘ eqv
    have hw' : ContDiff ℝ 1 w' := hw.comp eqv.toContinuousLinearMap.contDiff
    have hpres : MeasurePreserving (WithLp.toLp 2 : (Fin (m + 1) → ℝ) →
        EuclideanSpace ℝ (Fin (m + 1))) volume volume :=
      PiLp.volume_preserving_toLp (Fin (m + 1))
    have hfderiv_eq : ∀ y : Fin (m + 1) → ℝ,
        fderiv ℝ w (WithLp.toLp 2 y) (EuclideanSpace.single i 1) =
          fderiv ℝ w' y (Pi.single i 1) := by
      intro y
      have hcomp : HasFDerivAt w'
          ((fderiv ℝ w (eqv y)).comp eqv.toContinuousLinearMap) y :=
        (hw.differentiable (by norm_num) (eqv y)).hasFDerivAt.comp y
          eqv.toContinuousLinearMap.hasFDerivAt
      rw [hcomp.fderiv]
      simp only [ContinuousLinearMap.comp_apply]
      have heq_y : eqv y = WithLp.toLp 2 y := rfl
      have heq_s : eqv.toContinuousLinearMap (Pi.single i 1) = EuclideanSpace.single i 1 := by
        ext j
        simp [eqv, EuclideanSpace.single]
      rw [heq_y, heq_s]
    have hint_eq : (∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          fderiv ℝ w x (EuclideanSpace.single i 1)) =
        ∫ y : Fin (m + 1) → ℝ, fderiv ℝ w' y (Pi.single i 1) := by
      rw [← hpres.integral_comp (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).measurableEmbedding]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => hfderiv_eq y)
    rw [hint_eq]
    have hsupp' : HasCompactSupport w' := by
      have hts : tsupport w' = eqv.toHomeomorph ⁻¹' tsupport w := by
        exact (eqv.toHomeomorph.preimage_closure (Function.support w)).symm
      rw [HasCompactSupport, hts]
      exact eqv.toHomeomorph.isClosedEmbedding.isCompact_preimage hsupp
    obtain ⟨R, hR⟩ := hsupp'.isBounded.subset_closedBall (0 : Fin (m + 1) → ℝ)
    let M : ℝ := max R 0 + 1
    let a : Fin (m + 1) → ℝ := fun _ => -M
    let b : Fin (m + 1) → ℝ := fun _ => M
    have hle : a ≤ b := fun _ => by dsimp [a, b, M]; linarith [le_max_right R 0]
    have hts_int : ∀ y ∈ tsupport w', ∀ j : Fin (m + 1), a j < y j ∧ y j < b j := by
      intro y hy j
      have hball : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp (hR hy)
      have hj_le : |y j| ≤ R := by
        have h1 : ‖y j‖ ≤ ‖y‖ := norm_le_pi_norm y j
        rw [Real.norm_eq_abs] at h1
        exact h1.trans hball
      have habs := abs_le.mp hj_le
      dsimp [a, b, M]
      constructor <;> linarith [le_max_left R 0]
    have hderiv_zero_out : ∀ y, y ∉ Icc a b → fderiv ℝ w' y (Pi.single i 1) = 0 := by
      intro y hy
      have hnot : y ∉ tsupport w' := fun h =>
        hy ⟨fun j => (hts_int y h j).1.le, fun j => (hts_int y h j).2.le⟩
      have hev : w' =ᶠ[𝓝 y] 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      have hf0 : fderiv ℝ w' y = 0 :=
        ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq hev).fderiv
      simp [hf0]
    have hset_eq : (∫ y : Fin (m + 1) → ℝ, fderiv ℝ w' y (Pi.single i 1)) =
        ∫ y in Icc a b, fderiv ℝ w' y (Pi.single i 1) := by
      rw [← setIntegral_univ, ← integral_indicator measurableSet_Icc,
        ← integral_indicator MeasurableSet.univ]
      congr 1
      ext y
      by_cases hy : y ∈ Icc a b
      · simp [hy]
      · simp [hy, hderiv_zero_out y hy]
    rw [hset_eq]
    have hbdry : ∀ y ∈ frontier (Icc a b), w' y = 0 := by
      intro y hy
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hint_y : y ∈ interior (Icc a b) := by
        rw [← pi_univ_Icc, interior_pi_set finite_univ]
        intro j _
        dsimp only
        rw [interior_Icc]
        exact hts_int y hmem j
      exact hy.2 hint_y
    have hibp := AnalysisBase.Domains.box_integration_by_parts_zero_boundary hle
      (fun _ _ => hw'.contDiffAt) (fun _ _ => contDiffAt_const (c := (1 : ℝ))) hbdry i
    have hlhs : (∫ y in Icc a b, w' y * fderiv ℝ (fun _ => (1 : ℝ)) y (Pi.single i 1)) = 0 := by
      simp [fderiv_const_apply]
    have hrhs : (∫ y in Icc a b, (1 : ℝ) * fderiv ℝ w' y (Pi.single i 1)) =
        ∫ y in Icc a b, fderiv ℝ w' y (Pi.single i 1) := by
      simp
    rw [hlhs, hrhs] at hibp
    linarith

/-- **First-order integration by parts against a compactly supported test function** on an open
set `Ω ⊆ EuclideanSpace ℝ (Fin n)`: if `u` is `C¹` on `Ω` and `φ ∈ C_c^∞(Ω)`, then
`∫ x in Ω, (∂ᵢ u)(x) * φ(x) = - ∫ x in Ω, u(x) * (∂ᵢ φ)(x)`. -/
theorem integral_partialDeriv_mul_of_hasCompactSupport {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 1 u Ω) (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ω) (i : Fin n) :
    (∫ x in Ω, fderiv ℝ u x (EuclideanSpace.single i 1) * φ x) =
      -(∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x => u x * φ x
  have hw_c1 : ContDiff ℝ 1 w := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ω
    · exact ((hu.contDiffAt (hΩ.mem_nhds hx)).mul (hφ.contDiffAt.of_le (by simp)))
    · have hnot : x ∉ tsupport φ := fun h => hx (hsub h)
      have hev : w =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
        simp [w, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hw_supp : HasCompactSupport w := hsupp.mul_left
  have hw_deriv : ∀ x : EuclideanSpace ℝ (Fin n),
      fderiv ℝ w x (EuclideanSpace.single i 1) =
        fderiv ℝ u x (EuclideanSpace.single i 1) * φ x +
          u x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    intro x
    by_cases hx : x ∈ Ω
    · have hdu : DifferentiableAt ℝ u x :=
        (hu.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
      have hdφ : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
      change fderiv ℝ (fun y => u y * φ y) x (EuclideanSpace.single i 1) = _
      rw [fderiv_fun_mul hdu hdφ]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    · have hnot : x ∉ tsupport φ := fun h => hx (hsub h)
      have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hevφ : φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hevw : w =ᶠ[𝓝 x] 0 := by
        filter_upwards [hevφ] with y hy
        simp [w, hy]
      have hdφ0 : fderiv ℝ φ x = 0 :=
        ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hevφ).fderiv
      have hdw0 : fderiv ℝ w x = 0 :=
        ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hevw).fderiv
      simp [hφ0, hdφ0, hdw0]
  have hint1 : Integrable (fun x => fderiv ℝ u x (EuclideanSpace.single i 1) * φ x) := by
    have hcont : Continuous (fun x => fderiv ℝ u x (EuclideanSpace.single i 1) * φ x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ Ω
      · exact ((((hu.contDiffAt (hΩ.mem_nhds hx)).continuousAt_fderiv (by norm_num)).clm_apply
          continuousAt_const).mul hφ.continuous.continuousAt)
      · have hnot : x ∉ tsupport φ := fun h => hx (hsub h)
        have hev : (fun y => fderiv ℝ u y (EuclideanSpace.single i 1) * φ y) =ᶠ[𝓝 x] 0 := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
        exact continuousAt_const.congr hev.symm
    exact hcont.integrable_of_hasCompactSupport hsupp.mul_left
  have hint2 : Integrable (fun x => u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
    have hsupp_dφ : HasCompactSupport (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
      hsupp.of_isClosed_subset isClosed_closure (tsupport_partialDeriv_subset i)
    have hcont : Continuous (fun x => u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ Ω
      · exact ((hu.contDiffAt (hΩ.mem_nhds hx)).continuousAt.mul
          ((hφ.continuous_fderiv (by simp)).continuousAt.clm_apply continuousAt_const))
      · have hnot : x ∉ tsupport φ := fun h => hx (hsub h)
        have hev : (fun y => u y * fderiv ℝ φ y (EuclideanSpace.single i 1)) =ᶠ[𝓝 x] 0 := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
          have hnot' : y ∉ tsupport (fun z => fderiv ℝ φ z (EuclideanSpace.single i 1)) :=
            fun h => hy (tsupport_partialDeriv_subset i h)
          simp [image_eq_zero_of_notMem_tsupport hnot']
        exact continuousAt_const.congr hev.symm
    exact hcont.integrable_of_hasCompactSupport hsupp_dφ.mul_left
  have hzero := integral_partialDeriv_eq_zero_of_hasCompactSupport hw_c1 hw_supp i
  have hsum : (∫ x, fderiv ℝ u x (EuclideanSpace.single i 1) * φ x) +
      ∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) = 0 := by
    rw [← integral_add hint1 hint2]
    simpa only [hw_deriv] using hzero
  have hres1 : (∫ x in Ω, fderiv ℝ u x (EuclideanSpace.single i 1) * φ x) =
      ∫ x, fderiv ℝ u x (EuclideanSpace.single i 1) * φ x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hnot : x ∉ tsupport φ := fun h => hx (hsub h)
    simp [image_eq_zero_of_notMem_tsupport hnot]
  have hres2 : (∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      ∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hnot : x ∉ tsupport (fun z => fderiv ℝ φ z (EuclideanSpace.single i 1)) :=
      fun h => hx (hsub (tsupport_partialDeriv_subset i h))
    simp [image_eq_zero_of_notMem_tsupport hnot]
  rw [hres1, hres2]
  linarith

private theorem iterPartialDeriv_append {n : ℕ} (α β : List (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    iterPartialDeriv (β ++ α) φ = iterPartialDeriv β (iterPartialDeriv α φ) := by
  induction β with
  | nil => rfl
  | cons i β ih =>
    ext x
    simp only [List.cons_append, iterPartialDeriv, ih]

/-- Iterated integration by parts for a single monomial `D^α` against `φ ∈ C_c^∞(Ω)`. -/
private theorem integral_iterPartialDeriv_mul_of_hasCompactSupport {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {m : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ m u Ω) :
    ∀ (α : List (Fin n)), α.length ≤ m →
      ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ ∞ φ →
        HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∫ x in Ω, iterPartialDeriv α u x * φ x) =
          (-1 : ℝ) ^ α.length * ∫ x in Ω, u x * iterPartialDeriv α.reverse φ x
  | [], _, φ, _, _, _ => by simp [iterPartialDeriv]
  | i :: α, hlen, φ, hφ, hsupp, hsub => by
    have hα : α.length ≤ m := Nat.le_of_succ_le hlen
    have huα : ContDiffOn ℝ 1 (iterPartialDeriv α u) Ω := by
      refine (contDiffOn_iterPartialDeriv hΩ hu α hα).of_le ?_
      norm_cast
      simp only [List.length_cons] at hlen
      omega
    have h1 := integral_partialDeriv_mul_of_hasCompactSupport hΩ huα hφ hsupp hsub i
    let φ₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)
    have hφ₁ : ContDiff ℝ ∞ φ₁ := (hφ.fderiv_right (by simp)).clm_apply contDiff_const
    have hsupp₁ : HasCompactSupport φ₁ :=
      hsupp.of_isClosed_subset isClosed_closure (tsupport_partialDeriv_subset i)
    have hsub₁ : tsupport φ₁ ⊆ Ω := (tsupport_partialDeriv_subset i).trans hsub
    have ih := integral_iterPartialDeriv_mul_of_hasCompactSupport hΩ hu α hα φ₁ hφ₁ hsupp₁ hsub₁
    have hrev : iterPartialDeriv (i :: α).reverse φ = iterPartialDeriv α.reverse φ₁ := by
      rw [List.reverse_cons, iterPartialDeriv_append]
      rfl
    change (∫ x in Ω, fderiv ℝ (iterPartialDeriv α u) x (EuclideanSpace.single i 1) * φ x) = _
    rw [h1, ih, hrev, List.length_cons, pow_succ']
    ring

/-- **General-order integration by parts** for a constant-coefficient operator `P(D)` against
`φ ∈ C_c^∞(Ω)` (Friedman, §4.7, proof of Theorem 4.7.2, p. 146). -/
theorem integral_constCoeffDiffOp_mul_of_hasCompactSupport {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {m : ℕ}
    (S : Finset (List (Fin n))) (hS : ∀ α ∈ S, α.length ≤ m)
    (a : List (Fin n) → ℝ) {u φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ m u Ω) (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ω) :
    (∫ x in Ω, constCoeffDiffOp S a u x * φ x) =
      ∫ x in Ω, u x * (∑ α ∈ S, (-1 : ℝ) ^ α.length * a α * iterPartialDeriv α.reverse φ x) := by
  have hint_lhs : ∀ α ∈ S, IntegrableOn (fun x => a α * iterPartialDeriv α u x * φ x) Ω := by
    intro α hα
    have huα : ContDiffOn ℝ (m - α.length : ℕ) (iterPartialDeriv α u) Ω :=
      contDiffOn_iterPartialDeriv hΩ hu α (hS α hα)
    have hcont : Continuous (fun x => a α * iterPartialDeriv α u x * φ x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ Ω
      · exact ((continuousAt_const.mul (huα.contDiffAt (hΩ.mem_nhds hx)).continuousAt).mul
          hφ.continuous.continuousAt)
      · have hnot : x ∉ tsupport φ := fun h => hx (hsub h)
        have hev : (fun y => a α * iterPartialDeriv α u y * φ y) =ᶠ[𝓝 x] 0 := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
        exact continuousAt_const.congr hev.symm
    exact (hcont.integrable_of_hasCompactSupport hsupp.mul_left).integrableOn
  have hint_rhs : ∀ α ∈ S,
      IntegrableOn (fun x => u x * ((-1 : ℝ) ^ α.length * a α * iterPartialDeriv α.reverse φ x))
        Ω := by
    intro α _
    have hφ' := contDiff_iterPartialDeriv_smooth hφ α.reverse
    have hsupp' := hasCompactSupport_iterPartialDeriv hsupp α.reverse
    have hsub' := (tsupport_iterPartialDeriv_subset α.reverse).trans hsub
    have hcont : Continuous (fun x =>
        u x * ((-1 : ℝ) ^ α.length * a α * iterPartialDeriv α.reverse φ x)) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ Ω
      · exact ((hu.contDiffAt (hΩ.mem_nhds hx)).continuousAt.mul
          (continuousAt_const.mul hφ'.continuous.continuousAt))
      · have hnot : x ∉ tsupport (iterPartialDeriv α.reverse φ) := fun h => hx (hsub' h)
        have hev : (fun y => u y * ((-1 : ℝ) ^ α.length * a α * iterPartialDeriv α.reverse φ y))
            =ᶠ[𝓝 x] 0 := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
        exact continuousAt_const.congr hev.symm
    exact (hcont.integrable_of_hasCompactSupport (hsupp'.mul_left.mul_left)).integrableOn
  have hlhs_eq : (∫ x in Ω, constCoeffDiffOp S a u x * φ x) =
      ∑ α ∈ S, ∫ x in Ω, a α * iterPartialDeriv α u x * φ x := by
    simp_rw [constCoeffDiffOp, Finset.sum_mul]
    exact integral_finsetSum S hint_lhs
  have hrhs_eq : (∫ x in Ω,
        u x * (∑ α ∈ S, (-1 : ℝ) ^ α.length * a α * iterPartialDeriv α.reverse φ x)) =
      ∑ α ∈ S, ∫ x in Ω, u x * ((-1 : ℝ) ^ α.length * a α * iterPartialDeriv α.reverse φ x) := by
    simp_rw [Finset.mul_sum]
    exact integral_finsetSum S hint_rhs
  rw [hlhs_eq, hrhs_eq]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hibp := integral_iterPartialDeriv_mul_of_hasCompactSupport hΩ hu α (hS α hα) φ hφ hsupp hsub
  have h1 : (∫ x in Ω, a α * iterPartialDeriv α u x * φ x) =
      a α * ∫ x in Ω, iterPartialDeriv α u x * φ x := by
    rw [← integral_const_mul]
    congr 1; ext x; ring
  have h2 : (∫ x in Ω, u x * ((-1 : ℝ) ^ α.length * a α * iterPartialDeriv α.reverse φ x)) =
      ((-1 : ℝ) ^ α.length * a α) * ∫ x in Ω, u x * iterPartialDeriv α.reverse φ x := by
    rw [← integral_const_mul]
    congr 1; ext x; ring
  rw [h1, h2, hibp]
  ring

/-! ## 4. Continuity of pairing with compactly supported continuous functions in `L^p(Ω)` -/

/-- If `f_k → 0` in `L^p(Ω)` (`1 ≤ p < ∞`) and `ψ` is continuous with compact support in `Ω`,
then `∫ x in Ω, f_k x * ψ x → 0`. -/
private theorem tendsto_integral_mul_zero_of_tendsto_eLpNorm {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {p : ENNReal} (hp1 : 1 ≤ p)
    (hptop : p ≠ ⊤)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas : ∀ k, AEStronglyMeasurable (f k) (volume.restrict Ω))
    (hf_lim : Tendsto (fun k => eLpNorm (f k) p (volume.restrict Ω)) atTop (𝓝 0))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ Ω) :
    Tendsto (fun k => ∫ x in Ω, f k x * ψ x) atTop (𝓝 0) := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := tsupport ψ
  have hK_fin : volume K < ⊤ := hψ_supp.measure_lt_top
  have : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK_fin⟩
  obtain ⟨M, hM_bound⟩ := hψ_cont.bounded_above_of_compact_support hψ_supp
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right _ _
  have hψ_le : ∀ x, |ψ x| ≤ M' := fun x => (hM_bound x).trans (le_max_left _ _)
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hp_real : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hptop hp1
  let C : ℝ := M' * ((volume.restrict K Set.univ) ^ (1 / (1 : ℝ) - 1 / p.toReal)).toReal
  have hC_nn : 0 ≤ C := mul_nonneg hM'_nn ENNReal.toReal_nonneg
  have hfin_ev : ∀ᶠ k in atTop, eLpNorm (f k) p (volume.restrict Ω) ≠ ⊤ := by
    filter_upwards [hf_lim.eventually (Iio_mem_nhds ENNReal.zero_lt_top)] with k hk
    exact hk.ne
  have hbound : ∀ᶠ k in atTop,
      ‖∫ x in Ω, f k x * ψ x‖ ≤ C * (eLpNorm (f k) p (volume.restrict Ω)).toReal := by
    filter_upwards [hfin_ev] with k htop
    have hres : (∫ x in Ω, f k x * ψ x) = ∫ x in K, f k x * ψ x := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hΩ.measurableSet.nullMeasurableSet
        hψ_sub ?_
      filter_upwards with x hx
      simp [image_eq_zero_of_notMem_tsupport hx.2]
    rw [hres]
    have hfk_K_meas : AEStronglyMeasurable (f k) (volume.restrict K) :=
      (hf_meas k).mono_measure (Measure.restrict_mono hψ_sub le_rfl)
    have hfk_e1 : eLpNorm (f k) 1 (volume.restrict K) ≤
        eLpNorm (f k) p (volume.restrict K) *
          (volume.restrict K Set.univ) ^ (1 / (1 : ℝ) - 1 / p.toReal) := by
      rw [eLpNorm_eq_eLpNorm' one_ne_zero ENNReal.one_ne_top hfk_K_meas,
        eLpNorm_eq_eLpNorm' hp0 hptop hfk_K_meas]
      simpa only [ENNReal.toReal_one] using
        eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ zero_lt_one hp_real hfk_K_meas
    have hfk_ep_mono : eLpNorm (f k) p (volume.restrict K) ≤
        eLpNorm (f k) p (volume.restrict Ω) :=
      eLpNorm_mono_measure (f k) (Measure.restrict_mono hψ_sub le_rfl)
    have hvol_lt : (volume.restrict K Set.univ) ^ (1 / (1 : ℝ) - 1 / p.toReal) ≠ ⊤ := by
      have hexp : 0 ≤ 1 / (1 : ℝ) - 1 / p.toReal := by
        rw [sub_nonneg, one_div, one_div]
        exact inv_anti₀ zero_lt_one hp_real
      exact (ENNReal.rpow_lt_top_of_nonneg hexp (by
        rw [Measure.restrict_apply_univ]; exact hK_fin.ne)).ne
    have hfk_K_ne : eLpNorm (f k) p (volume.restrict K) ≠ ⊤ :=
      ne_top_of_le_ne_top htop hfk_ep_mono
    have hfk_e1_lt : eLpNorm (f k) 1 (volume.restrict K) < ⊤ :=
      lt_of_le_of_lt hfk_e1 (ENNReal.mul_lt_top hfk_K_ne.lt_top hvol_lt.lt_top)
    have hfk_mem1 : MemLp (f k) 1 (volume.restrict K) := memLp_iff.mpr hfk_e1_lt
    have hfk_int : Integrable (f k) (volume.restrict K) :=
      memLp_one_iff_integrable.mp hfk_mem1
    have hnorm_le : ‖∫ x in K, f k x * ψ x‖ ≤ ∫ x in K, ‖f k x * ψ x‖ :=
      norm_integral_le_integral_norm _
    have hpt_le : ∫ x in K, ‖f k x * ψ x‖ ≤ ∫ x in K, M' * ‖f k x‖ := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (hfk_int.norm.const_mul M') (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [norm_mul, Real.norm_eq_abs (ψ x), mul_comm]
      exact mul_le_mul_of_nonneg_right (hψ_le x) (norm_nonneg _)
    have hlint : ∫ x in K, ‖f k x‖ = (eLpNorm (f k) 1 (volume.restrict K)).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm hfk_K_meas,
        integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          hfk_K_meas.norm]
      congr 1
      refine lintegral_congr fun x => ?_
      rw [ofReal_norm]
    have htoReal : (eLpNorm (f k) 1 (volume.restrict K)).toReal ≤
        (eLpNorm (f k) p (volume.restrict Ω)).toReal *
          ((volume.restrict K Set.univ) ^ (1 / (1 : ℝ) - 1 / p.toReal)).toReal := by
      rw [← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top htop hvol_lt)
        (hfk_e1.trans (mul_le_mul_of_nonneg_right hfk_ep_mono zero_le))
    calc ‖∫ x in K, f k x * ψ x‖
        ≤ ∫ x in K, M' * ‖f k x‖ := hnorm_le.trans hpt_le
      _ = M' * ∫ x in K, ‖f k x‖ := integral_const_mul M' _
      _ = M' * (eLpNorm (f k) 1 (volume.restrict K)).toReal := by rw [hlint]
      _ ≤ M' * ((eLpNorm (f k) p (volume.restrict Ω)).toReal *
            ((volume.restrict K Set.univ) ^ (1 / (1 : ℝ) - 1 / p.toReal)).toReal) :=
          mul_le_mul_of_nonneg_left htoReal hM'_nn
      _ = C * (eLpNorm (f k) p (volume.restrict Ω)).toReal := by ring
  have hlim_real : Tendsto (fun k => C * (eLpNorm (f k) p (volume.restrict Ω)).toReal)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => (eLpNorm (f k) p (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hf_lim
    simpa only [mul_zero] using h1.const_mul C
  exact squeeze_zero_norm' hbound hlim_real

/-! ## 5. Theorem 4.7.2 (Friedman, p. 146): sequential closability in `L^p(Ω)` -/

/-- **Friedman, Theorem 4.7.2 (printed p. 146), sequential closability in `L^p(Ω)`**:
let `Ω ⊆ EuclideanSpace ℝ (Fin n)` be open, `1 ≤ p < ∞`, and `P(D) = ∑ α ∈ S, a α D^α` be a
constant-coefficient differential operator of order `≤ m`. If `u_k` are `C^m` on `Ω` with
`u_k → 0` and `P(D) u_k → v` in `L^p(Ω)`, where `v ∈ L^p(Ω)`, then `v = 0` a.e. on `Ω`. -/
theorem constCoeffDiffOp_closable_lp {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {p : ENNReal} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {m : ℕ} (S : Finset (List (Fin n))) (hS : ∀ α ∈ S, α.length ≤ m)
    (a : List (Fin n) → ℝ)
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_c : ∀ k, ContDiffOn ℝ m (u k) Ω)
    (hu_lp : ∀ k, MemLp (u k) p (volume.restrict Ω))
    (hPu_lp : ∀ k, MemLp (constCoeffDiffOp S a (u k)) p (volume.restrict Ω))
    (hv_lp : MemLp v p (volume.restrict Ω))
    (hu_lim : Tendsto (fun k => eLpNorm (u k) p (volume.restrict Ω)) atTop (𝓝 0))
    (hPu_lim : Tendsto (fun k => eLpNorm (constCoeffDiffOp S a (u k) - v) p (volume.restrict Ω))
      atTop (𝓝 0)) :
    ∀ᵐ x ∂volume, x ∈ Ω → v x = 0 := by
  have hv_loc : LocallyIntegrableOn v Ω volume := by
    intro x hx
    obtain ⟨K, hK_cpt, hK_nhds, hK_sub⟩ := exists_compact_subset hΩ hx
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK_cpt.measure_lt_top⟩
    have hv_K : IntegrableOn v K :=
      memLp_one_iff_integrable.mp
        ((hv_lp.mono_measure (Measure.restrict_mono hK_sub le_rfl)).mono_exponent hp1)
    exact ⟨K, nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hK_nhds), hv_K⟩
  refine hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hv_loc ?_
  intro φ hφ hsupp hsub
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => ∑ α ∈ S, (-1 : ℝ) ^ α.length * a α * iterPartialDeriv α.reverse φ x
  have hψ_cont : Continuous ψ :=
    continuous_finsetSum S fun α _ =>
      continuous_const.mul (contDiff_iterPartialDeriv_smooth hφ α.reverse).continuous
  have hψ_ts : tsupport ψ ⊆ tsupport φ := by
    refine closure_minimal ?_ isClosed_closure
    intro x hx
    by_contra hnot
    have hzero : ψ x = 0 := by
      refine Finset.sum_eq_zero fun α _ => ?_
      have hnot' : x ∉ tsupport (iterPartialDeriv α.reverse φ) :=
        fun h => hnot (tsupport_iterPartialDeriv_subset α.reverse h)
      simp [image_eq_zero_of_notMem_tsupport hnot']
    exact hx hzero
  have hψ_supp : HasCompactSupport ψ :=
    hsupp.of_isClosed_subset isClosed_closure hψ_ts
  have hψ_sub : tsupport ψ ⊆ Ω := hψ_ts.trans hsub
  have hlim_rhs : Tendsto (fun k => ∫ x in Ω, u k x * ψ x) atTop (𝓝 0) :=
    tendsto_integral_mul_zero_of_tendsto_eLpNorm hΩ hp1 hptop
      (fun k => (hu_lp k).aestronglyMeasurable) hu_lim hψ_cont hψ_supp hψ_sub
  have hlim_diff : Tendsto (fun k => ∫ x in Ω, (constCoeffDiffOp S a (u k) x - v x) * φ x)
      atTop (𝓝 0) :=
    tendsto_integral_mul_zero_of_tendsto_eLpNorm hΩ hp1 hptop
      (fun k => ((hPu_lp k).sub hv_lp).aestronglyMeasurable) hPu_lim hφ.continuous hsupp hsub
  have hvφ_int : IntegrableOn (fun x => v x * φ x) Ω := by
    have hK_fin : volume (tsupport φ) < ⊤ := hsupp.measure_lt_top
    have : IsFiniteMeasure (volume.restrict (tsupport φ)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK_fin⟩
    have hv_K : IntegrableOn v (tsupport φ) :=
      memLp_one_iff_integrable.mp
        ((hv_lp.mono_measure (Measure.restrict_mono hsub le_rfl)).mono_exponent hp1)
    obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hsupp
    have hvφ_K : IntegrableOn (fun x => v x * φ x) (tsupport φ) := by
      refine (hv_K.norm.const_mul (max M 0)).mono'
        (hv_K.aestronglyMeasurable.mul hφ.continuous.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_eq_abs (φ x), mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left _ _)) (norm_nonneg _)
    rw [← integrable_indicator_iff hΩ.measurableSet]
    have hvφ_ind : Integrable ((tsupport φ).indicator fun x => v x * φ x) volume :=
      (integrable_indicator_iff isClosed_closure.measurableSet).mpr hvφ_K
    refine hvφ_ind.congr (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · simp [hx, hsub hx]
    · by_cases hxΩ : x ∈ Ω
      · simp [hx, hxΩ, image_eq_zero_of_notMem_tsupport hx]
      · simp [hx, hxΩ]
  have hPuφ_int : ∀ k, IntegrableOn (fun x => constCoeffDiffOp S a (u k) x * φ x) Ω := by
    intro k
    have hPu_contOn : ContinuousOn (constCoeffDiffOp S a (u k)) Ω := by
      unfold constCoeffDiffOp
      exact continuousOn_finsetSum S fun α hα =>
        continuousOn_const.mul (contDiffOn_iterPartialDeriv hΩ (hu_c k) α (hS α hα)).continuousOn
    have hcont : Continuous (fun x => constCoeffDiffOp S a (u k) x * φ x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ Ω
      · exact (hPu_contOn.continuousAt (hΩ.mem_nhds hx)).mul hφ.continuous.continuousAt
      · have hnot : x ∉ tsupport φ := fun h => hx (hsub h)
        have hev : (fun y => constCoeffDiffOp S a (u k) y * φ y) =ᶠ[𝓝 x] 0 := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
        exact continuousAt_const.congr hev.symm
    exact (hcont.integrable_of_hasCompactSupport hsupp.mul_left).integrableOn
  have heq_k : ∀ k, (∫ x in Ω, (constCoeffDiffOp S a (u k) x - v x) * φ x) =
      (∫ x in Ω, u k x * ψ x) - ∫ x in Ω, v x * φ x := by
    intro k
    have hsplit : (fun x => (constCoeffDiffOp S a (u k) x - v x) * φ x) =
        fun x => constCoeffDiffOp S a (u k) x * φ x - v x * φ x := by
      ext x; ring
    rw [hsplit, integral_sub (hPuφ_int k) hvφ_int,
      integral_constCoeffDiffOp_mul_of_hasCompactSupport hΩ S hS a (hu_c k) hφ hsupp hsub]
  have hlim_sub : Tendsto (fun k => (∫ x in Ω, u k x * ψ x) - ∫ x in Ω, v x * φ x)
      atTop (𝓝 (0 - ∫ x in Ω, v x * φ x)) :=
    hlim_rhs.sub tendsto_const_nhds
  simp_rw [heq_k] at hlim_diff
  have hzero_int : ∫ x in Ω, v x * φ x = 0 := by
    have huniq := tendsto_nhds_unique hlim_diff hlim_sub
    linarith
  have hfull : (∫ x, φ x • v x) = ∫ x in Ω, v x * φ x := by
    symm
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · congr 1; ext x; simp [smul_eq_mul, mul_comm]
    · intro x hx
      have hnot : x ∉ tsupport φ := fun h => hx (hsub h)
      simp [image_eq_zero_of_notMem_tsupport hnot]
  rw [hfull, hzero_int]

/-- **First-order special case of Friedman, Theorem 4.7.2 (p. 146)**:
a first-order constant-coefficient operator `L u = ∑ i, a i * ∂ᵢ u + c * u` on an open set
`Ω ⊆ EuclideanSpace ℝ (Fin n)` is closable in `L^p(Ω)` (`1 ≤ p < ∞`). -/
theorem firstOrderDiffOp_closable_lp {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {p : ENNReal} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    (a : Fin n → ℝ) (c : ℝ)
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_c : ∀ k, ContDiffOn ℝ 1 (u k) Ω)
    (hu_lp : ∀ k, MemLp (u k) p (volume.restrict Ω))
    (hLu_lp : ∀ k, MemLp (fun x =>
      (∑ i : Fin n, a i * fderiv ℝ (u k) x (EuclideanSpace.single i 1)) + c * u k x)
      p (volume.restrict Ω))
    (hv_lp : MemLp v p (volume.restrict Ω))
    (hu_lim : Tendsto (fun k => eLpNorm (u k) p (volume.restrict Ω)) atTop (𝓝 0))
    (hLu_lim : Tendsto (fun k => eLpNorm (fun x =>
      ((∑ i : Fin n, a i * fderiv ℝ (u k) x (EuclideanSpace.single i 1)) + c * u k x) - v x)
      p (volume.restrict Ω)) atTop (𝓝 0)) :
    ∀ᵐ x ∂volume, x ∈ Ω → v x = 0 := by
  let S : Finset (List (Fin n)) := insert [] (Finset.univ.image fun i : Fin n => [i])
  let coeff : List (Fin n) → ℝ := fun α =>
    match α with
    | [] => c
    | [i] => a i
    | _ => 0
  have hS : ∀ α ∈ S, α.length ≤ 1 := by
    intro α hα
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hα
    rcases hα with rfl | ⟨i, rfl⟩ <;> simp
  have hop_eq : ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      constCoeffDiffOp S coeff w x =
        (∑ i : Fin n, a i * fderiv ℝ w x (EuclideanSpace.single i 1)) + c * w x := by
    intro w x
    unfold constCoeffDiffOp
    have hnotmem : ([] : List (Fin n)) ∉ Finset.univ.image (fun i : Fin n => [i]) := by
      simp
    rw [Finset.sum_insert hnotmem, Finset.sum_image (fun i _ j _ h => by simpa using h)]
    simp only [coeff, iterPartialDeriv]
    ring
  refine constCoeffDiffOp_closable_lp hΩ hp1 hptop S hS coeff hu_c hu_lp ?_ hv_lp hu_lim ?_
  · intro k
    have hfun : constCoeffDiffOp S coeff (u k) =
        fun x => (∑ i : Fin n, a i * fderiv ℝ (u k) x (EuclideanSpace.single i 1)) + c * u k x :=
      funext (hop_eq (u k))
    rw [hfun]
    exact hLu_lp k
  · have hfun : (fun k => eLpNorm (constCoeffDiffOp S coeff (u k) - v) p (volume.restrict Ω)) =
        fun k => eLpNorm (fun x =>
          ((∑ i : Fin n, a i * fderiv ℝ (u k) x (EuclideanSpace.single i 1)) + c * u k x) - v x)
          p (volume.restrict Ω) := by
      ext k
      congr 1
      ext x
      simp [Pi.sub_apply, hop_eq]
    rw [hfun]
    exact hLu_lim

/-! ## 6. `LinearPMap.IsClosable` formulation on Friedman's domain `Ĉ^m(Ω)` -/

/-- Two continuous functions on an open set `Ω ⊆ ℝ^n` that agree a.e. on `Ω` agree everywhere
on `Ω`. -/
private theorem eqOn_of_continuousOn_of_ae_eq_restrict {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u Ω) (hv : ContinuousOn v Ω)
    (hae : u =ᵐ[volume.restrict Ω] v) :
    EqOn u v Ω := by
  intro x hx
  by_contra hne
  have hopen_ne : IsOpen ({y ∈ Ω | u y ≠ v y}) := by
    have hcont : ContinuousOn (fun y => u y - v y) Ω := hu.sub hv
    have hpre := hcont.isOpen_inter_preimage hΩ
      (isOpen_ne_fun (continuous_id : Continuous (fun r : ℝ => r))
        (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))))
    convert hpre using 1
    ext y
    simp [sub_eq_zero]
  have hne_set : ({y ∈ Ω | u y ≠ v y}).Nonempty := ⟨x, hx, hne⟩
  have hpos : 0 < volume ({y ∈ Ω | u y ≠ v y}) := hopen_ne.measure_pos volume hne_set
  have hzero : volume ({y ∈ Ω | u y ≠ v y}) = 0 := by
    have hae' : ∀ᵐ y ∂volume, y ∈ Ω → u y = v y := (ae_restrict_iff' hΩ.measurableSet).mp hae
    have hsub : {y ∈ Ω | u y ≠ v y} ⊆ {y | ¬(y ∈ Ω → u y = v y)} := by
      intro y hy h; exact hy.2 (h hy.1)
    exact measure_mono_null hsub hae'
  exact hpos.ne' hzero

/-- Friedman's domain `Ĉ^m(Ω)` as a subspace of `Lp ℝ p (volume.restrict Ω)`
(Friedman, §4.7, eq. (4.7.4), p. 146): classes in `L^p(Ω)` represented by a `C^m(Ω)` function
whose derivatives `D^α u` for all `|α| ≤ m` lie in `L^p(Ω)`. -/
noncomputable def cmHatSubmodule {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (p : ENNReal) [Fact (1 ≤ p)] (m : ℕ) : Submodule ℝ (Lp ℝ p (volume.restrict Ω)) where
  carrier := {f | ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiffOn ℝ m u Ω ∧
    (∀ α : List (Fin n), α.length ≤ m → MemLp (iterPartialDeriv α u) p (volume.restrict Ω)) ∧
    (f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u}
  zero_mem' := by
    refine ⟨0, contDiffOn_const, fun α _ => ?_, Lp.coeFn_zero ℝ p (volume.restrict Ω)⟩
    rw [iterPartialDeriv_zero]
    exact MemLp.zero
  add_mem' := by
    rintro f g ⟨u, hu_c, hu_lp, hfu⟩ ⟨v, hv_c, hv_lp, hgv⟩
    refine ⟨u + v, hu_c.add hv_c, fun α hα => ?_, ?_⟩
    · have hae : iterPartialDeriv α (u + v) =ᵐ[volume.restrict Ω]
          iterPartialDeriv α u + iterPartialDeriv α v :=
        (ae_restrict_iff' hΩ.measurableSet).mpr
          (Filter.Eventually.of_forall fun x hx => iterPartialDeriv_add hΩ hu_c hv_c α hα hx)
      exact ((hu_lp α hα).add (hv_lp α hα)).ae_eq hae.symm
    · exact (Lp.coeFn_add f g).trans (hfu.add hgv)
  smul_mem' := by
    rintro c f ⟨u, hu_c, hu_lp, hfu⟩
    refine ⟨c • u, contDiffOn_const.smul hu_c, fun α hα => ?_, ?_⟩
    · have hae : iterPartialDeriv α (c • u) =ᵐ[volume.restrict Ω] c • iterPartialDeriv α u :=
        (ae_restrict_iff' hΩ.measurableSet).mpr
          (Filter.Eventually.of_forall fun x hx => iterPartialDeriv_smul hΩ c hu_c α hα hx)
      exact ((hu_lp α hα).const_smul c).ae_eq hae.symm
    · exact (Lp.coeFn_smul c f).trans (hfu.const_smul c)

private theorem memLp_constCoeffDiffOp {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {p : ENNReal} {m : ℕ} (S : Finset (List (Fin n))) (hS : ∀ α ∈ S, α.length ≤ m)
    (a : List (Fin n) → ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_lp : ∀ α : List (Fin n), α.length ≤ m →
      MemLp (iterPartialDeriv α u) p (volume.restrict Ω)) :
    MemLp (constCoeffDiffOp S a u) p (volume.restrict Ω) := by
  unfold constCoeffDiffOp
  exact memLp_finsetSum S fun α hα => (hu_lp α (hS α hα)).const_mul (a α)

private noncomputable def cmHatApply {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (p : ENNReal) [Fact (1 ≤ p)] (m : ℕ)
    (S : Finset (List (Fin n))) (hS : ∀ α ∈ S, α.length ≤ m) (a : List (Fin n) → ℝ)
    (f : cmHatSubmodule hΩ p m) : Lp ℝ p (volume.restrict Ω) :=
  (memLp_constCoeffDiffOp S hS a f.2.choose_spec.2.1).toLp (constCoeffDiffOp S a f.2.choose)

private theorem cmHatApply_add {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (p : ENNReal) [Fact (1 ≤ p)] (m : ℕ)
    (S : Finset (List (Fin n))) (hS : ∀ α ∈ S, α.length ≤ m) (a : List (Fin n) → ℝ)
    (f g : cmHatSubmodule hΩ p m) :
    cmHatApply hΩ p m S hS a (f + g) =
      cmHatApply hΩ p m S hS a f + cmHatApply hΩ p m S hS a g := by
  let u := f.2.choose
  let v := g.2.choose
  let w := (f + g).2.choose
  have hu := f.2.choose_spec
  have hv := g.2.choose_spec
  have hw := (f + g).2.choose_spec
  have hae_fg : w =ᵐ[volume.restrict Ω] u + v :=
    hw.2.2.symm.trans ((Lp.coeFn_add (f : Lp ℝ p (volume.restrict Ω)) g).trans
      (hu.2.2.add hv.2.2))
  have heq_on : EqOn w (u + v) Ω :=
    eqOn_of_continuousOn_of_ae_eq_restrict hΩ hw.1.continuousOn
      (hu.1.continuousOn.add hv.1.continuousOn) hae_fg
  apply Lp.ext
  have h1 : (cmHatApply hΩ p m S hS a (f + g) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
      constCoeffDiffOp S a w := MemLp.coeFn_toLp (memLp_constCoeffDiffOp S hS a hw.2.1)
  have h2 : (cmHatApply hΩ p m S hS a f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
      constCoeffDiffOp S a u := MemLp.coeFn_toLp (memLp_constCoeffDiffOp S hS a hu.2.1)
  have h3 : (cmHatApply hΩ p m S hS a g : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
      constCoeffDiffOp S a v := MemLp.coeFn_toLp (memLp_constCoeffDiffOp S hS a hv.2.1)
  refine h1.trans (Filter.EventuallyEq.trans ?_ ((Lp.coeFn_add _ _).trans (h2.add h3)).symm)
  refine (ae_restrict_iff' hΩ.measurableSet).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  simp only [constCoeffDiffOp, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [iterPartialDeriv_congr_on_open hΩ heq_on α hx,
    iterPartialDeriv_add hΩ hu.1 hv.1 α (hS α hα) hx]
  simp only [Pi.add_apply]
  ring

private theorem cmHatApply_smul {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (p : ENNReal) [Fact (1 ≤ p)] (m : ℕ)
    (S : Finset (List (Fin n))) (hS : ∀ α ∈ S, α.length ≤ m) (a : List (Fin n) → ℝ)
    (c : ℝ) (f : cmHatSubmodule hΩ p m) :
    cmHatApply hΩ p m S hS a (c • f) = c • cmHatApply hΩ p m S hS a f := by
  let u := f.2.choose
  let w := (c • f).2.choose
  have hu := f.2.choose_spec
  have hw := (c • f).2.choose_spec
  have hae_cf : w =ᵐ[volume.restrict Ω] c • u :=
    hw.2.2.symm.trans ((Lp.coeFn_smul c (f : Lp ℝ p (volume.restrict Ω))).trans
      (hu.2.2.const_smul c))
  have heq_on : EqOn w (c • u) Ω :=
    eqOn_of_continuousOn_of_ae_eq_restrict hΩ hw.1.continuousOn
      (continuousOn_const.smul hu.1.continuousOn) hae_cf
  apply Lp.ext
  have h1 : (cmHatApply hΩ p m S hS a (c • f) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
      constCoeffDiffOp S a w := MemLp.coeFn_toLp (memLp_constCoeffDiffOp S hS a hw.2.1)
  have h2 : (cmHatApply hΩ p m S hS a f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
      constCoeffDiffOp S a u := MemLp.coeFn_toLp (memLp_constCoeffDiffOp S hS a hu.2.1)
  refine h1.trans (Filter.EventuallyEq.trans ?_
    ((Lp.coeFn_smul c _).trans (h2.const_smul c)).symm)
  refine (ae_restrict_iff' hΩ.measurableSet).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  simp only [constCoeffDiffOp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [iterPartialDeriv_congr_on_open hΩ heq_on α hx,
    iterPartialDeriv_smul hΩ c hu.1 α (hS α hα) hx]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Constant-coefficient differential operator `P(D)` as a `LinearPMap` on
`Lp ℝ p (volume.restrict Ω)` with domain `cmHatSubmodule hΩ p m` (Friedman's `Ĉ^m(Ω)`, p. 146). -/
noncomputable def constCoeffDiffOpPMap {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (p : ENNReal) [Fact (1 ≤ p)] (m : ℕ)
    (S : Finset (List (Fin n))) (hS : ∀ α ∈ S, α.length ≤ m)
    (a : List (Fin n) → ℝ) :
    Lp ℝ p (volume.restrict Ω) →ₗ.[ℝ] Lp ℝ p (volume.restrict Ω) where
  domain := cmHatSubmodule hΩ p m
  toFun :=
    { toFun := cmHatApply hΩ p m S hS a
      map_add' := cmHatApply_add hΩ p m S hS a
      map_smul' := cmHatApply_smul hΩ p m S hS a }

/-- **Friedman, Theorem 4.7.2 (printed p. 146), `LinearPMap.IsClosable` form**:
for any open `Ω ⊆ EuclideanSpace ℝ (Fin n)` and `1 ≤ p < ∞`, the constant-coefficient
differential operator `P(D)` with domain `Ĉ^m(Ω)` is closable as a `LinearPMap` on
`Lp ℝ p (volume.restrict Ω)`. -/
theorem constCoeffDiffOpPMap_isClosable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {p : ENNReal} [hp : Fact (1 ≤ p)] (hptop : p ≠ ⊤) (m : ℕ)
    (S : Finset (List (Fin n))) (hS : ∀ α ∈ S, α.length ≤ m) (a : List (Fin n) → ℝ) :
    (constCoeffDiffOpPMap hΩ p m S hS a).IsClosable := by
  let T := constCoeffDiffOpPMap hΩ p m S hS a
  refine ⟨T.graph.topologicalClosure.toLinearPMap, ?_⟩
  symm
  rw [Submodule.toLinearPMap_graph_eq]
  intro y hy hy0
  -- `y` lies in `T.graph.topologicalClosure` with `y.1 = 0`.
  have hmem : y ∈ closure
      (T.graph : Set (Lp ℝ p (volume.restrict Ω) × Lp ℝ p (volume.restrict Ω))) := hy
  rw [mem_closure_iff_seq_limit] at hmem
  obtain ⟨z, hz_mem, hz_lim⟩ := hmem
  have hlim1 : Tendsto (fun k => (z k).1) atTop (𝓝 (0 : Lp ℝ p (volume.restrict Ω))) := by
    rw [← hy0]
    exact continuous_fst.continuousAt.tendsto.comp hz_lim
  have hlim2 : Tendsto (fun k => (z k).2) atTop (𝓝 y.2) :=
    continuous_snd.continuousAt.tendsto.comp hz_lim
  have hmem_k : ∀ k, ∃ w : T.domain, (w : Lp ℝ p (volume.restrict Ω)) = (z k).1 ∧ T w = (z k).2 :=
    fun k => (LinearPMap.mem_graph_iff T).mp (hz_mem k)
  have hdom : ∀ k, (z k).1 ∈ cmHatSubmodule hΩ p m := fun k =>
    (hmem_k k).choose_spec.1 ▸ (hmem_k k).choose.2
  let u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k => (hdom k).choose
  have hu_c : ∀ k, ContDiffOn ℝ m (u k) Ω := fun k => (hdom k).choose_spec.1
  have hu_lp_all : ∀ k, ∀ α : List (Fin n), α.length ≤ m →
      MemLp (iterPartialDeriv α (u k)) p (volume.restrict Ω) := fun k => (hdom k).choose_spec.2.1
  have hu_lp : ∀ k, MemLp (u k) p (volume.restrict Ω) := fun k =>
    hu_lp_all k [] (Nat.zero_le m)
  have hu_ae : ∀ k, ((z k).1 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u k :=
    fun k => (hdom k).choose_spec.2.2
  have hPu_lp : ∀ k, MemLp (constCoeffDiffOp S a (u k)) p (volume.restrict Ω) :=
    fun k => memLp_constCoeffDiffOp S hS a (hu_lp_all k)
  have hPu_ae : ∀ k, ((z k).2 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
      constCoeffDiffOp S a (u k) := by
    intro k
    have hwk : (⟨(z k).1, hdom k⟩ : T.domain) = (hmem_k k).choose :=
      Subtype.ext (hmem_k k).choose_spec.1.symm
    have hzk : (z k).2 = T ⟨(z k).1, hdom k⟩ := by
      rw [hwk]; exact (hmem_k k).choose_spec.2.symm
    rw [hzk]
    exact MemLp.coeFn_toLp (hPu_lp k)
  have hu_lim : Tendsto (fun k => eLpNorm (u k) p (volume.restrict Ω)) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun k => ‖(z k).1‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using hlim1.norm
    have heq : ∀ k, eLpNorm (u k) p (volume.restrict Ω) = ENNReal.ofReal ‖(z k).1‖ := by
      intro k
      rw [← eLpNorm_congr_ae (hu_ae k), Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    simp_rw [heq]
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
  have hPu_lim : Tendsto (fun k =>
      eLpNorm (constCoeffDiffOp S a (u k) - (y.2 : EuclideanSpace ℝ (Fin n) → ℝ)) p
        (volume.restrict Ω)) atTop (𝓝 0) := by
    have hsub_lim : Tendsto (fun k => (z k).2 - y.2) atTop (𝓝 0) := by
      simpa only [sub_self] using hlim2.sub (tendsto_const_nhds (x := y.2))
    have hnorm : Tendsto (fun k => ‖(z k).2 - y.2‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using hsub_lim.norm
    have heq : ∀ k,
        eLpNorm (constCoeffDiffOp S a (u k) - (y.2 : EuclideanSpace ℝ (Fin n) → ℝ)) p
          (volume.restrict Ω) = ENNReal.ofReal ‖(z k).2 - y.2‖ := by
      intro k
      have hae_sub : ((z k).2 - y.2 : Lp ℝ p (volume.restrict Ω)) =ᵐ[volume.restrict Ω]
          constCoeffDiffOp S a (u k) - (y.2 : EuclideanSpace ℝ (Fin n) → ℝ) :=
        (Lp.coeFn_sub (z k).2 y.2).trans ((hPu_ae k).sub Filter.EventuallyEq.rfl)
      rw [← eLpNorm_congr_ae hae_sub, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    simp_rw [heq]
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
  have hv_zero := constCoeffDiffOp_closable_lp hΩ hp.out hptop S hS a hu_c hu_lp hPu_lp
    (Lp.memLp y.2) hu_lim hPu_lim
  apply Lp.ext
  have hv_ae : (y.2 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] 0 :=
    (ae_restrict_iff' hΩ.measurableSet).mpr hv_zero
  exact hv_ae.trans (Lp.coeFn_zero ℝ p (volume.restrict Ω)).symm

end AnalysisBase.Sobolev
