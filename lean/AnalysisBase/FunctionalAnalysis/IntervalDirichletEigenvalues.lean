/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.SineBasis

/-!
# Eigenvalues and Eigenfunctions of the 1D Dirichlet Laplacian on `(0, 1)`

This file formalizes the eigenvalue characterization for the model constant-coefficient Dirichlet
problem `-u'' = λ u` on `(0, 1)` with `u(0) = u(1) = 0`:
* Each normalized sine function `e_k(x) = √2 sin(k π x)` (`k : ℕ+`) is smooth (`C^∞`), vanishes at
  `0` and `1`, and satisfies `-e_k'' = (k π)² e_k`.
* Conversely, every `C²` solution of `-u'' = λ u` on `(0, 1)` with `u(0) = u(1) = 0` that is not
  identically zero on `(0, 1)` has `λ = (k π)²` for some `k : ℕ+` and is a nonzero scalar multiple
  of `e_k` on `[0, 1]`.

Together with `AnalysisBase.FunctionalAnalysis.SineBasis`, this gives the complete spectral
decomposition in the model constant-coefficient case of Brezis, *Functional Analysis, Sobolev
Spaces and Partial Differential Equations* (2011), Section 8.5, Theorem 8.22 (printed p. 231),
which in the book is stated for the general variable-coefficient Sturm–Liouville operator.

## Main results

* `AnalysisBase.FunctionalAnalysis.sineBasisFun_is_eigenfunction`
* `AnalysisBase.FunctionalAnalysis.interval_dirichlet_eigenfunction_eq`
* `AnalysisBase.FunctionalAnalysis.interval_dirichlet_spectral_decomposition`
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace AnalysisBase.FunctionalAnalysis

private lemma hasDerivAt_sineBasisFun (k : ℕ+) (x : ℝ) :
    HasDerivAt (sineBasisFun k)
      (Real.sqrt 2 * ((k : ℝ) * Real.pi) * Real.cos ((k : ℝ) * Real.pi * x)) x := by
  unfold sineBasisFun
  have h1 : HasDerivAt (fun t : ℝ => (k : ℝ) * Real.pi * t) ((k : ℝ) * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul ((k : ℝ) * Real.pi)
  have h2 : HasDerivAt (fun t : ℝ => Real.sqrt 2 * Real.sin ((k : ℝ) * Real.pi * t))
      (Real.sqrt 2 * (Real.cos ((k : ℝ) * Real.pi * x) * ((k : ℝ) * Real.pi))) x :=
    ((Real.hasDerivAt_sin ((k : ℝ) * Real.pi * x)).comp x h1).const_mul (Real.sqrt 2)
  convert h2 using 1
  ring

private lemma hasDerivAt_deriv_sineBasisFun (k : ℕ+) (x : ℝ) :
    HasDerivAt (deriv (sineBasisFun k))
      (-(((k : ℝ) * Real.pi) ^ 2 * sineBasisFun k x)) x := by
  have hdeq : deriv (sineBasisFun k) =
      fun t => Real.sqrt 2 * ((k : ℝ) * Real.pi) * Real.cos ((k : ℝ) * Real.pi * t) :=
    funext fun t => (hasDerivAt_sineBasisFun k t).deriv
  rw [hdeq]
  have h1 : HasDerivAt (fun t : ℝ => (k : ℝ) * Real.pi * t) ((k : ℝ) * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul ((k : ℝ) * Real.pi)
  have h2 : HasDerivAt (fun t : ℝ => Real.sqrt 2 * ((k : ℝ) * Real.pi) *
      Real.cos ((k : ℝ) * Real.pi * t))
      (Real.sqrt 2 * ((k : ℝ) * Real.pi) *
        (-Real.sin ((k : ℝ) * Real.pi * x) * ((k : ℝ) * Real.pi))) x :=
    ((Real.hasDerivAt_cos ((k : ℝ) * Real.pi * x)).comp x h1).const_mul
      (Real.sqrt 2 * ((k : ℝ) * Real.pi))
  convert h2 using 1
  unfold sineBasisFun
  ring

/-- Each Dirichlet sine function `e_k(x) = √2 sin(k π x)` (`k : ℕ+`) is `C^∞`, vanishes at `0`
and `1`, and solves the eigenvalue equation `-e_k''(x) = (k π)² e_k(x)` for all `x ∈ ℝ`.

Part of the model constant-coefficient case of Brezis, *Functional Analysis, Sobolev Spaces and
Partial Differential Equations* (2011), Section 8.5, Theorem 8.22 (printed p. 231), which in the
book is stated for variable-coefficient Sturm–Liouville operators. -/
theorem sineBasisFun_is_eigenfunction (k : ℕ+) :
    ContDiff ℝ ∞ (sineBasisFun k) ∧
      sineBasisFun k 0 = 0 ∧
      sineBasisFun k 1 = 0 ∧
      ∀ x : ℝ, -deriv (deriv (sineBasisFun k)) x =
        ((k : ℝ) * Real.pi) ^ 2 * sineBasisFun k x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold sineBasisFun
    exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  · simp [sineBasisFun]
  · simp [sineBasisFun, Real.sin_nat_mul_pi]
  · intro x
    rw [(hasDerivAt_deriv_sineBasisFun k x).deriv, neg_neg]

private lemma eq_at_zero_of_deriv_eq_zero_Ioo {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, deriv f x = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x = f 0 := fun x hx => by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hx_pos
      hf.continuous.continuousOn (fun y _ => (hf y).hasDerivAt)
    have hc_Ioo : c ∈ Ioo (0 : ℝ) 1 := ⟨hc.1, lt_of_lt_of_le hc.2 hx.2⟩
    rw [hderiv c hc_Ioo] at hslope
    have hsub : f x - f 0 = 0 := by
      have := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hx_pos.ne')
      exact this
    linarith

/-- Every `C²` solution of `-u'' = λ u` on `(0, 1)` with `u(0) = u(1) = 0` that is not
identically zero on `(0, 1)` has `λ = (k π)²` for some `k : ℕ+`, and equals a nonzero scalar
multiple of `sineBasisFun k` on `[0, 1]`.

Part of the model constant-coefficient case of Brezis, *Functional Analysis, Sobolev Spaces and
Partial Differential Equations* (2011), Section 8.5, Theorem 8.22 (printed p. 231), which in the
book is stated for variable-coefficient Sturm–Liouville operators. -/
theorem interval_dirichlet_eigenfunction_eq {u : ℝ → ℝ} {lam : ℝ}
    (hu : ContDiff ℝ 2 u) (hu0 : u 0 = 0) (hu1 : u 1 = 0)
    (heq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, -deriv (deriv u) x = lam * u x)
    (hne : ∃ x ∈ Set.Ioo (0 : ℝ) 1, u x ≠ 0) :
    ∃ k : ℕ+, lam = ((k : ℝ) * Real.pi) ^ 2 ∧
      ∃ c : ℝ, c ≠ 0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, u x = c * sineBasisFun k x := by
  have hu2 : ContDiff ℝ (((1 : ℕ∞) : WithTop ℕ∞) + 1) u := by
    simpa [one_add_one_eq_two] using hu
  have hu_diff : Differentiable ℝ u := (contDiff_succ_iff_deriv.mp hu2).1
  have hdu_c1 : ContDiff ℝ 1 (deriv u) := (contDiff_succ_iff_deriv.mp hu2).2.2
  have hdu_diff : Differentiable ℝ (deriv u) := hdu_c1.differentiable one_ne_zero
  have hdu_cont : Continuous (deriv u) := hdu_c1.continuous
  -- First rule out lam ≤ 0 via monotonicity of g(x) = u(x) * u'(x)
  by_cases hlam : lam ≤ 0
  · exfalso
    let g : ℝ → ℝ := fun x => u x * deriv u x
    have hg_deriv : ∀ x : ℝ, HasDerivAt g ((deriv u x) ^ 2 + u x * deriv (deriv u) x) x :=
      fun x => by
        have h := (hu_diff x).hasDerivAt.mul (hdu_diff x).hasDerivAt
        convert h using 1
        ring
    have hg_nonneg : ∀ x ∈ interior (Icc (0 : ℝ) 1), 0 ≤ deriv g x := fun x hx => by
      rw [interior_Icc] at hx
      rw [(hg_deriv x).deriv]
      have hddu : deriv (deriv u) x = -lam * u x := by linarith [heq x hx]
      rw [hddu]
      have h1 : 0 ≤ (deriv u x) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ -lam * (u x) ^ 2 := mul_nonneg (neg_nonneg.mpr hlam) (sq_nonneg _)
      nlinarith
    have hg_mono : MonotoneOn g (Icc (0 : ℝ) 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (hu.continuous.mul hdu_cont).continuousOn
        (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
        hg_nonneg
    have hg_zero : ∀ x ∈ Icc (0 : ℝ) 1, g x = 0 := fun x hx => by
      have h0 : g 0 = 0 := by simp [g, hu0]
      have h1 : g 1 = 0 := by simp [g, hu1]
      have hle1 : g 0 ≤ g x := hg_mono (left_mem_Icc.mpr zero_le_one) hx hx.1
      have hle2 : g x ≤ g 1 := hg_mono hx (right_mem_Icc.mpr zero_le_one) hx.2
      linarith
    have hdu_zero : ∀ x ∈ interior (Icc (0 : ℝ) 1), deriv u x = 0 := fun x hx => by
      rw [interior_Icc] at hx
      have hloc : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact hg_zero y (Ioo_subset_Icc_self hy)
      have hdg0 : deriv g x = 0 := by
        rw [hloc.deriv_eq, deriv_const]
      rw [(hg_deriv x).deriv] at hdg0
      have hddu : deriv (deriv u) x = -lam * u x := by linarith [heq x hx]
      rw [hddu] at hdg0
      have h2 : 0 ≤ -lam * (u x) ^ 2 := mul_nonneg (neg_nonneg.mpr hlam) (sq_nonneg _)
      have hsq : (deriv u x) ^ 2 = 0 := by nlinarith [sq_nonneg (deriv u x)]
      exact sq_eq_zero_iff.mp hsq
    have hu_const : ∀ x ∈ Icc (0 : ℝ) 1, u x = u 0 :=
      eq_at_zero_of_deriv_eq_zero_Ioo hu_diff fun y hy => hdu_zero y (by rwa [interior_Icc])
    obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hne
    exact hx₀_ne ((hu_const x₀ (Ioo_subset_Icc_self hx₀_mem)).trans hu0)
  -- Case lam > 0: energy uniqueness for w(x) = u(x) - (u'(0) / r) * sin(r * x)
  · push Not at hlam
    let r : ℝ := Real.sqrt lam
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hlam
    have hr_sq : r ^ 2 = lam := Real.sq_sqrt hlam.le
    let a : ℝ := deriv u 0 / r
    let w : ℝ → ℝ := fun x => u x - a * Real.sin (r * x)
    have hw_deriv : ∀ x : ℝ, HasDerivAt w (deriv u x - a * r * Real.cos (r * x)) x := fun x => by
      have h1 : HasDerivAt (fun t : ℝ => r * t) r x := by
        simpa using (hasDerivAt_id x).const_mul r
      have h2 : HasDerivAt (fun t : ℝ => a * Real.sin (r * t)) (a * (Real.cos (r * x) * r)) x :=
        ((Real.hasDerivAt_sin (r * x)).comp x h1).const_mul a
      convert (hu_diff x).hasDerivAt.sub h2 using 1
      ring
    have hdw_eq : deriv w = fun x => deriv u x - a * r * Real.cos (r * x) :=
      funext fun x => (hw_deriv x).deriv
    have hdw_deriv : ∀ x : ℝ,
        HasDerivAt (deriv w) (deriv (deriv u) x + a * r ^ 2 * Real.sin (r * x)) x := fun x => by
      rw [hdw_eq]
      have h1 : HasDerivAt (fun t : ℝ => r * t) r x := by
        simpa using (hasDerivAt_id x).const_mul r
      have h2 : HasDerivAt (fun t : ℝ => a * r * Real.cos (r * t))
          (a * r * (-Real.sin (r * x) * r)) x :=
        ((Real.hasDerivAt_cos (r * x)).comp x h1).const_mul (a * r)
      convert (hdu_diff x).hasDerivAt.sub h2 using 1
      ring
    let E : ℝ → ℝ := fun x => (deriv w x) ^ 2 + r ^ 2 * (w x) ^ 2
    have hE_deriv : ∀ x : ℝ,
        HasDerivAt E (2 * deriv w x * (deriv (deriv w) x + r ^ 2 * w x)) x := fun x => by
      have h1 := (hdw_deriv x).pow 2
      have h2 := ((hw_deriv x).pow 2).const_mul (r ^ 2)
      rw [← (hdw_deriv x).deriv] at h1
      rw [← (hw_deriv x).deriv] at h2
      convert h1.add h2 using 1
      ring
    have hE_deriv_zero : ∀ x ∈ Ioo (0 : ℝ) 1, deriv E x = 0 := fun x hx => by
      rw [(hE_deriv x).deriv, (hdw_deriv x).deriv]
      have hddu : deriv (deriv u) x = -r ^ 2 * u x := by
        rw [hr_sq]
        linarith [heq x hx]
      have hzero : deriv (deriv u) x + a * r ^ 2 * Real.sin (r * x) + r ^ 2 * w x = 0 := by
        dsimp only [w]
        rw [hddu]
        ring
      rw [hzero, mul_zero]
    have hE_diff : Differentiable ℝ E := fun x => (hE_deriv x).differentiableAt
    have hE_const : ∀ x ∈ Icc (0 : ℝ) 1, E x = E 0 :=
      eq_at_zero_of_deriv_eq_zero_Ioo hE_diff hE_deriv_zero
    have hE0 : E 0 = 0 := by
      dsimp only [E]
      rw [hdw_eq]
      dsimp only
      have hw0 : w 0 = 0 := by simp [w, hu0]
      have hdw0 : deriv u 0 - a * r * Real.cos (r * 0) = 0 := by
        simp only [mul_zero, Real.cos_zero, mul_one, a]
        field_simp [hr_pos.ne']
        ring
      rw [hw0, hdw0]
      ring
    have hu_eq : ∀ x ∈ Icc (0 : ℝ) 1, u x = a * Real.sin (r * x) := fun x hx => by
      have hEx : (deriv w x) ^ 2 + r ^ 2 * (w x) ^ 2 = 0 := (hE_const x hx).trans hE0
      have hw_sq : (w x) ^ 2 = 0 := by
        have h1 : 0 ≤ (deriv w x) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ r ^ 2 * (w x) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
        have hmul : r ^ 2 * (w x) ^ 2 = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hr_pos.ne')
      have hwx : w x = 0 := sq_eq_zero_iff.mp hw_sq
      dsimp only [w] at hwx
      linarith
    have ha_ne : a ≠ 0 := by
      intro ha0
      obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hne
      have := hu_eq x₀ (Ioo_subset_Icc_self hx₀_mem)
      rw [ha0, zero_mul] at this
      exact hx₀_ne this
    have hsin_r : Real.sin r = 0 := by
      have h1 := hu_eq 1 (right_mem_Icc.mpr zero_le_one)
      rw [hu1, mul_one] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left ha_ne
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin_r
    have hm_pos : 0 < m := by
      have hm_real : (0 : ℝ) < (m : ℝ) := by
        have hpi : 0 < Real.pi := Real.pi_pos
        nlinarith
      exact_mod_cast hm_real
    let k : ℕ+ := ⟨m.toNat, by omega⟩
    have hkm : (k : ℝ) = (m : ℝ) := by
      have h1 : (k : ℤ) = m := by
        simp only [k, PNat.mk_coe]
        omega
      exact_mod_cast h1
    have hr_eq : r = (k : ℝ) * Real.pi := by rw [hkm, ← hm]
    refine ⟨k, ?_, a / Real.sqrt 2, div_ne_zero ha_ne (Real.sqrt_ne_zero'.mpr (by norm_num)), ?_⟩
    · rw [← hr_sq, hr_eq]
    · intro x hx
      rw [hu_eq x hx, hr_eq, sineBasisFun]
      have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      field_simp [hsq]

/-- **Model-case spectral decomposition of the Dirichlet Laplacian on `(0, 1)`** (Brezis,
*Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Section 8.5,
Theorem 8.22, printed p. 231, specialized to the constant-coefficient operator `-u'' = λ u`
with `u(0) = u(1) = 0`; the book's Theorem 8.22 is stated for variable-coefficient
Sturm–Liouville operators):

1. `sineHilbertBasis` is a Hilbert basis of `L²(0, 1)` with `k`-th element represented by
   `sineBasisFun k(x) = √2 sin(k π x)`.
2. Each `sineBasisFun k` is `C^∞`, vanishes at `0` and `1`, and satisfies
   `-e_k'' = (k π)² e_k`.
3. Every `C²` solution of `-u'' = λ u` on `(0, 1)` with `u(0) = u(1) = 0` that is not
   identically zero on `(0, 1)` has `λ = (k π)²` for some `k : ℕ+` and is a nonzero scalar
   multiple of `sineBasisFun k` on `[0, 1]`. -/
theorem interval_dirichlet_spectral_decomposition :
    Orthonormal ℝ sineBasisLp ∧
      (Submodule.span ℝ (Set.range sineBasisLp)).topologicalClosure = ⊤ ∧
      (∀ k : ℕ+,
        ContDiff ℝ ∞ (sineBasisFun k) ∧
          sineBasisFun k 0 = 0 ∧
          sineBasisFun k 1 = 0 ∧
          ∀ x : ℝ, -deriv (deriv (sineBasisFun k)) x =
            ((k : ℝ) * Real.pi) ^ 2 * sineBasisFun k x) ∧
      (∀ {u : ℝ → ℝ} {lam : ℝ},
        ContDiff ℝ 2 u → u 0 = 0 → u 1 = 0 →
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, -deriv (deriv u) x = lam * u x) →
        (∃ x ∈ Set.Ioo (0 : ℝ) 1, u x ≠ 0) →
        ∃ k : ℕ+, lam = ((k : ℝ) * Real.pi) ^ 2 ∧
          ∃ c : ℝ, c ≠ 0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, u x = c * sineBasisFun k x) :=
  ⟨orthonormal_sineBasisLp, dense_span_sineBasisLp, sineBasisFun_is_eigenfunction,
    fun hu hu0 hu1 heq hne => interval_dirichlet_eigenfunction_eq hu hu0 hu1 heq hne⟩

end AnalysisBase.FunctionalAnalysis
