/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.ViscosityOpen

/-!
# Strict-touching form of the time-dependent viscosity definition

Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Definition 1.5 and Remark 1.6
(`chapter1-HJ.tex`, lines 316–344): the library's definition of viscosity sub- and supersolutions
tests with `C¹` functions at non-strict local extrema of `u - φ`; the book tests with `C¹`
functions `φ` that equal `u` at the point and have a strict extremum there. On an open time set the
two are equivalent.

## Main results

* `PDEBase.HamiltonJacobi.isViscositySubsolution_iff_strictLocalMax`
* `PDEBase.HamiltonJacobi.isViscositySupersolution_iff_strictLocalMin`
* `PDEBase.HamiltonJacobi.isViscositySolution_iff_strictLocal`
-/

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- The quadratic `(t, x) ↦ (t - t₀)² + ‖x - x₀‖²` is smooth, positive away from `(t₀, x₀)`, and has
zero derivative there. -/
private lemma contDiff_spacetime_sq {d : ℕ} (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1 - t₀) ^ 2 + ‖p.2 - x₀‖ ^ 2) := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1 - t₀) ^ 2) :=
    (contDiff_fst.sub contDiff_const).pow 2
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin d) => ‖p.2 - x₀‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const)
  exact (h1.add h2).of_le (by simp)

private lemma spacetime_sq_pos {d : ℕ} {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hpne : p ∈ ({(t₀, x₀)} : Set _)ᶜ) :
    0 < (p.1 - t₀) ^ 2 + ‖p.2 - x₀‖ ^ 2 := by
  by_cases h1 : p.1 = t₀
  · have h2 : p.2 ≠ x₀ := fun h2 => hpne (by rw [Set.mem_singleton_iff]; exact Prod.ext h1 h2)
    have : 0 < ‖p.2 - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h2)
    have := sq_nonneg (p.1 - t₀)
    positivity
  · have : 0 < (p.1 - t₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
    positivity

private lemma hasFDerivAt_spacetime_sq {d : ℕ} (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1 - t₀) ^ 2 + ‖p.2 - x₀‖ ^ 2)
      (0 : ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (t₀, x₀) := by
  have h1 : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1 - t₀) ^ 2)
      (0 : ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (t₀, x₀) := by
    have := (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin d))
      (p := (t₀, x₀))).sub_const t₀).pow 2)
    simpa using this
  have h2 : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) => ‖p.2 - x₀‖ ^ 2)
      (0 : ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (t₀, x₀) := by
    have h := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin d))
      (p := (t₀, x₀))).sub_const x₀).norm_sq
    simpa using h
  have h := h1.add h2
  rw [add_zero] at h
  exact h



/-- **Strict-touching test for subsolutions** (Tran, Definition 1.5(a), `chapter1-HJ.tex`,
lines 316–331, with Remark 1.6).

On an open time set `I`, `u` is a viscosity subsolution in the sense of the library (non-strict
local maxima of `u - φ`, `φ ∈ C¹`) if and only if the subsolution inequality holds for every
`φ ∈ C¹` such that `u (t₀, x₀) = φ (t₀, x₀)` and `u - φ` has a strict local maximum at
`(t₀, x₀)`, written `∀ᶠ p in 𝓝[≠] (t₀, x₀), u p - φ p < u (t₀, x₀) - φ (t₀, x₀)`. The inequality
uses the gradient of the test function, as in `IsViscositySubsolution`. -/
theorem isViscositySubsolution_iff_strictLocalMax {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsViscositySubsolution I H u ↔
      ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 1 φ →
        ∀ t₀ ∈ I, ∀ x₀ : EuclideanSpace ℝ (Fin d),
          u (t₀, x₀) = φ (t₀, x₀) →
          (∀ᶠ p in 𝓝[≠] (t₀, x₀), u p - φ p < u (t₀, x₀) - φ (t₀, x₀)) →
            fderiv ℝ φ (t₀, x₀) (1, 0) +
              H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
                (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) ≤ 0 := by
  rw [isViscositySubsolution_iff_isLocalMax hI]
  constructor
  · intro h φ hφ t₀ ht₀ x₀ _ hstrict
    refine h φ hφ t₀ ht₀ x₀ ?_
    rw [IsLocalMax, IsMaxFilter]
    rw [eventually_nhdsWithin_iff] at hstrict
    filter_upwards [hstrict] with p hp
    by_cases hpz : p = (t₀, x₀)
    · rw [hpz]
    · exact (hp hpz).le
  · intro h φ hφ t₀ ht₀ x₀ hmax
    let c : ℝ := u (t₀, x₀) - φ (t₀, x₀)
    let ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p => φ p + c + ((p.1 - t₀) ^ 2 + ‖p.2 - x₀‖ ^ 2)
    have hψ : ContDiff ℝ 1 ψ := (hφ.add contDiff_const).add (contDiff_spacetime_sq t₀ x₀)
    have hfd : fderiv ℝ ψ (t₀, x₀) = fderiv ℝ φ (t₀, x₀) := by
      have h1 := ((hφ.differentiable one_ne_zero (t₀, x₀)).hasFDerivAt.add_const c).add
        (hasFDerivAt_spacetime_sq t₀ x₀)
      rw [add_zero] at h1
      exact h1.fderiv
    have key : ∀ p, u p - ψ p = (u p - φ p) - c - ((p.1 - t₀) ^ 2 + ‖p.2 - x₀‖ ^ 2) :=
      fun p => by simp only [ψ]; ring
    have hψ0 : u (t₀, x₀) - ψ (t₀, x₀) = 0 := by simp [key, c]
    have hstrict : ∀ᶠ p in 𝓝[≠] (t₀, x₀), u p - ψ p < u (t₀, x₀) - ψ (t₀, x₀) := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hmax] with p hp hpne
      have hpos := spacetime_sq_pos hpne
      have hp' : u p - φ p ≤ c := hp
      rw [hψ0, key]
      linarith
    have := h ψ hψ t₀ ht₀ x₀ (by linarith) hstrict
    rwa [hfd] at this

/-- **Strict-touching test for supersolutions** (Tran, Definition 1.5(b), `chapter1-HJ.tex`,
lines 316–331): the mirror image of `isViscositySubsolution_iff_strictLocalMax`, with strict local
minima of `u - φ`. -/
theorem isViscositySupersolution_iff_strictLocalMin {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsViscositySupersolution I H u ↔
      ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 1 φ →
        ∀ t₀ ∈ I, ∀ x₀ : EuclideanSpace ℝ (Fin d),
          u (t₀, x₀) = φ (t₀, x₀) →
          (∀ᶠ p in 𝓝[≠] (t₀, x₀), u (t₀, x₀) - φ (t₀, x₀) < u p - φ p) →
            0 ≤ fderiv ℝ φ (t₀, x₀) (1, 0) +
              H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
                (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) := by
  rw [isViscositySupersolution_iff_isLocalMin hI]
  constructor
  · intro h φ hφ t₀ ht₀ x₀ _ hstrict
    refine h φ hφ t₀ ht₀ x₀ ?_
    rw [IsLocalMin, IsMinFilter]
    rw [eventually_nhdsWithin_iff] at hstrict
    filter_upwards [hstrict] with p hp
    by_cases hpz : p = (t₀, x₀)
    · rw [hpz]
    · exact (hp hpz).le
  · intro h φ hφ t₀ ht₀ x₀ hmin
    let c : ℝ := u (t₀, x₀) - φ (t₀, x₀)
    let ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p => φ p + c - ((p.1 - t₀) ^ 2 + ‖p.2 - x₀‖ ^ 2)
    have hψ : ContDiff ℝ 1 ψ := (hφ.add contDiff_const).sub (contDiff_spacetime_sq t₀ x₀)
    have hfd : fderiv ℝ ψ (t₀, x₀) = fderiv ℝ φ (t₀, x₀) := by
      have h1 := ((hφ.differentiable one_ne_zero (t₀, x₀)).hasFDerivAt.add_const c).sub
        (hasFDerivAt_spacetime_sq t₀ x₀)
      rw [sub_zero] at h1
      exact h1.fderiv
    have key : ∀ p, u p - ψ p = (u p - φ p) - c + ((p.1 - t₀) ^ 2 + ‖p.2 - x₀‖ ^ 2) :=
      fun p => by simp only [ψ]; ring
    have hψ0 : u (t₀, x₀) - ψ (t₀, x₀) = 0 := by simp [key, c]
    have hstrict : ∀ᶠ p in 𝓝[≠] (t₀, x₀), u (t₀, x₀) - ψ (t₀, x₀) < u p - ψ p := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hmin] with p hp hpne
      have hpos := spacetime_sq_pos hpne
      have hp' : c ≤ u p - φ p := hp
      rw [hψ0, key]
      linarith
    have := h ψ hψ t₀ ht₀ x₀ (by linarith) hstrict
    rwa [hfd] at this

/-- **Strict-touching test for solutions** (Tran, Definition 1.5(c)): a viscosity solution on an
open time set is exactly a function satisfying both strict-touching tests. -/
theorem isViscositySolution_iff_strictLocal {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsViscositySolution I H u ↔
      (∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 1 φ →
        ∀ t₀ ∈ I, ∀ x₀ : EuclideanSpace ℝ (Fin d),
          u (t₀, x₀) = φ (t₀, x₀) →
          (∀ᶠ p in 𝓝[≠] (t₀, x₀), u p - φ p < u (t₀, x₀) - φ (t₀, x₀)) →
            fderiv ℝ φ (t₀, x₀) (1, 0) +
              H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
                (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) ≤ 0) ∧
      (∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 1 φ →
        ∀ t₀ ∈ I, ∀ x₀ : EuclideanSpace ℝ (Fin d),
          u (t₀, x₀) = φ (t₀, x₀) →
          (∀ᶠ p in 𝓝[≠] (t₀, x₀), u (t₀, x₀) - φ (t₀, x₀) < u p - φ p) →
            0 ≤ fderiv ℝ φ (t₀, x₀) (1, 0) +
              H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
                (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))))) :=
  and_congr (isViscositySubsolution_iff_strictLocalMax hI)
    (isViscositySupersolution_iff_strictLocalMin hI)

end PDEBase.HamiltonJacobi

end
