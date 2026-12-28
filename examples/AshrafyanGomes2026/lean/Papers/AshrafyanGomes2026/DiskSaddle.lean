/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.SmoothClasses
import Papers.AshrafyanGomes2026.KernelDisk
import Papers.AshrafyanGomes2026.Disk

/-! # Section 6.4: the saddle flow on a disk is not a minimizer

The comparison of lines 2540–2606 of `main_lipschitz_final.tex`. Every competitor
`ψ_t = κxy + t xy (R² - x² - y²)` "is smooth and has trace `j̄`", so lies in the admissible class
`𝒜` of the lifting `κxy`: `ψ_t - κxy = -2t xy q₀` with `q₀ = (x² + y² - R²)/2`, and a smooth
multiple of `q₀` is in `W^{1,1}_0` of the disk, by the cutoffs `χ((n+1) q₀)` of
`memW110_diskGenerator` (`memW110_mul_diskGenerator`). Then `J[ψ_{t_c}] = (53/36) κR² <
2κR² = J[ψ₀]`, so `ψ₀` minimizes neither `J` on `𝒜` nor, since `𝒥 = J` on `𝒜`, `𝒥` on `ℬ`. -/

noncomputable section

namespace CrowdCollision

open Real Set MeasureTheory Filter Topology Metric
open scoped ENNReal ContDiff

namespace Examples

variable {c : ℝ × ℝ} {R : ℝ}

/-- **A smooth multiple of `q₀` is in `W^{1,1}_0` of the disk.** The cutoffs are
`ηₙ = χ((n+1) q₀)`, with `χ` the cutoff of `memW110_diskGenerator`; `f q₀ ∇ηₙ =
f ∇q₀ ((n+1) q₀ χ'((n+1) q₀))` is bounded, since `s χ'(s)` is. -/
theorem memW110_mul_diskGenerator (hR : 0 < R) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    MemW110 (euclDisk c R) (fun p => f p * diskGenerator c R p) := by
  set D := euclDisk c R
  set q := diskGenerator c R
  have hq := contDiff_diskGenerator c R
  have hqd : Differentiable ℝ q := hq.differentiable (by simp)
  have hcd : Differentiable ℝ cutoff := contDiff_cutoff.differentiable (by simp)
  obtain ⟨C, hC⟩ := exists_bound_mul_deriv_cutoff
  set η : ℕ → ℝ × ℝ → ℝ := fun n p => cutoff (((n : ℝ) + 1) * q p) with hηdef
  have hη : ∀ n, IsTestFn D (η n) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set K := {x : ℝ × ℝ | q x ≤ -1 / ((n : ℝ) + 1)}
    have hKc : IsClosed K := isClosed_le hq.continuous continuous_const
    have hKD : K ⊆ D := fun x hx => diskGenerator_neg_iff.mp
      (lt_of_le_of_lt hx (by rw [neg_div]; exact neg_neg_of_pos (by positivity)))
    have hsupp : tsupport (η n) ⊆ K := by
      refine closure_minimal (fun x hx => ?_) hKc
      by_contra hxK
      apply hx
      simp only [η, K, mem_ofPred_eq, not_le] at hxK ⊢
      rw [div_lt_iff₀ hn] at hxK
      exact cutoff_eq_zero (by nlinarith)
    refine ⟨contDiff_cutoff.comp (contDiff_const.mul hq), ?_, hsupp.trans hKD⟩
    exact isCompact_of_isClosed_isBounded (isClosed_tsupport _)
      ((isBounded_euclDisk hR).subset (hsupp.trans hKD))
  -- the derivatives of `ηₙ`
  have hdη : ∀ (n : ℕ) (p v : ℝ × ℝ), fderiv ℝ (η n) p v =
      (deriv cutoff (((n : ℝ) + 1) * q p) * ((n : ℝ) + 1)) * fderiv ℝ q p v := by
    intro n p v
    have hh : HasDerivAt (fun s => cutoff (((n : ℝ) + 1) * s))
        (deriv cutoff (((n : ℝ) + 1) * q p) * ((n : ℝ) + 1)) (q p) :=
      (hcd _).hasDerivAt.comp (q p) ((hasDerivAt_id (q p)).const_mul ((n : ℝ) + 1)) |>.congr_deriv
        (by simp)
    exact fderiv_comp_apply (h := fun s => cutoff (((n : ℝ) + 1) * s)) hh (hqd p) v
  -- bounds on the closed disk
  have hK : IsCompact (closedBall c R) := isCompact_closedBall c R
  obtain ⟨Mf, hMf⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  have cdx : Continuous (dx q) := (Relaxed.contDiff_dx hq).continuous
  have cdy : Continuous (dy q) := (Relaxed.contDiff_dy hq).continuous
  obtain ⟨Mx, hMx⟩ := hK.exists_bound_of_continuousOn cdx.continuousOn
  obtain ⟨My, hMy⟩ := hK.exists_bound_of_continuousOn cdy.continuousOn
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hbound : ∀ (n : ℕ) (p : ℝ × ℝ) (w : ℝ × ℝ → ℝ) (M : ℝ), (∀ x ∈ closedBall c R, ‖w x‖ ≤ M) →
      p ∈ D → |f p * q p * ((deriv cutoff (((n : ℝ) + 1) * q p) * ((n : ℝ) + 1)) * w p)| ≤
        Mf * M * C := by
    intro n p w M hM hp
    have hpK : p ∈ closedBall c R := euclDisk_subset_closedBall hR hp
    have e : f p * q p * ((deriv cutoff (((n : ℝ) + 1) * q p) * ((n : ℝ) + 1)) * w p) =
        f p * w p * ((((n : ℝ) + 1) * q p) * deriv cutoff (((n : ℝ) + 1) * q p)) := by ring
    rw [e, abs_mul, abs_mul]
    have h1 : |f p| ≤ Mf := by simpa using hMf p hpK
    have h2 : |w p| ≤ M := by simpa using hM p hpK
    have h3 := hC (((n : ℝ) + 1) * q p)
    have h0 : 0 ≤ Mf := (abs_nonneg _).trans h1
    exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) h0) h3 (abs_nonneg _)
      (mul_nonneg h0 ((abs_nonneg _).trans h2))
  refine memW110_of_cutoffs (isOpen_euclDisk c R) (isBounded_euclDisk hR) (hf.mul hq) hη
    (fun n p => ⟨cutoff_nonneg _, cutoff_le_one _⟩) ?_ (B := max (Mf * Mx * C) (Mf * My * C))
    (fun n p hp => ⟨?_, ?_⟩)
  · intro p hp
    have hneg : q p < 0 := diskGenerator_neg_iff.mpr hp
    obtain ⟨N, hN⟩ := exists_nat_gt (-4 / q p)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hlt : ((n : ℝ) + 1) * q p < -2 := by
      have h1 : -4 / q p < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [div_lt_iff_of_neg hneg] at h1
      linarith
    have hopen : IsOpen {x : ℝ × ℝ | ((n : ℝ) + 1) * q x < -2} :=
      isOpen_lt (continuous_const.mul hq.continuous) continuous_const
    filter_upwards [hopen.mem_nhds hlt] with x hx
    exact cutoff_eq_one (le_of_lt hx)
  · have := hbound n p (dx q) Mx hMx hp
    simp only [dx] at this ⊢
    rw [hdη]
    exact (le_of_eq_of_le (by ring_nf) this).trans (le_max_left _ _)
  · have := hbound n p (dy q) My hMy hp
    simp only [dy] at this ⊢
    rw [hdη]
    exact (le_of_eq_of_le (by ring_nf) this).trans (le_max_right _ _)

theorem disk_eq_euclDisk (R : ℝ) : disk R = euclDisk 0 R := by
  ext p
  simp [disk, euclDisk]

theorem contDiff_diskFamily (κ R t : ℝ) : ContDiff ℝ ∞ (diskFamily κ R t) := by
  unfold diskFamily
  fun_prop

end Examples

open Examples

/-- Section 6.4, lines 2544–2547: every `ψ_t` is admissible for the lifting `κxy`, so it has the
prescribed trace, and its energy `J[ψ_t]` in `𝒜` is the integral of the pointwise intensity. -/
theorem diskFamily_mem_classA (κ t : ℝ) {R : ℝ} (hR : 0 < R) :
    diskFamily κ R t ∈ classA (disk R) (fun p => κ * p.1 * p.2) ∧
    energyA (disk R) (diskFamily κ R t) = denseEnergy (disk R) (diskFamily κ R t) := by
  rw [disk_eq_euclDisk]
  have hb := isBounded_euclDisk (c := 0) hR
  have hd := hasTD2Density_of_contDiff hb (contDiff_diskFamily κ R t)
  refine ⟨⟨memW11_of_contDiff hb (contDiff_diskFamily κ R t), ⟨_, _, hd⟩, ?_⟩,
    energyA_eq_denseEnergy (isOpen_euclDisk 0 R) hd⟩
  have e : (fun p : ℝ × ℝ => diskFamily κ R t p - κ * p.1 * p.2) =
      fun p => (-2 * t * p.1 * p.2) * diskGenerator 0 R p := by
    funext p
    simp only [diskFamily, diskGenerator, Prod.fst_zero, Prod.snd_zero, sub_zero]
    ring
  rw [e]
  exact memW110_mul_diskGenerator hR (by fun_prop)

/-- Section 6.4, lines 2583–2606: the saddle flow `ψ₀ = κxy` minimizes neither `J` on `𝒜` nor
`𝒥` on `ℬ`, since `J[ψ_{t_c}] < J[ψ₀]`, and `min_ℬ 𝒥 = inf_𝒜 J ≤ (53/36) κR²`. -/
theorem diskSaddle_not_minimizer {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    energyA (disk R) (diskFamily κ R (3 * κ / (4 * R ^ 2))) <
      energyA (disk R) (diskFamily κ R 0) ∧
    ¬ (∀ χ ∈ classA (disk R) (fun p => κ * p.1 * p.2),
      energyA (disk R) (diskFamily κ R 0) ≤ energyA (disk R) χ) ∧
    ¬ (∀ χ ∈ classB (disk R) (fun p => κ * p.1 * p.2),
      energyB (disk R) (diskFamily κ R 0) ≤ energyB (disk R) χ) ∧
    ⨅ ψ ∈ classB (disk R) (fun p => κ * p.1 * p.2), energyB (disk R) ψ ≤
      ENNReal.ofReal (53 / 36 * κ * R ^ 2) := by
  set tc := 3 * κ / (4 * R ^ 2)
  obtain ⟨hA0, hE0⟩ := diskFamily_mem_classA κ 0 hR
  obtain ⟨hAc, hEc⟩ := diskFamily_mem_classA κ tc hR
  have hΩ : IsOpen (disk R) := isOpen_disk R
  have e0 : energyA (disk R) (diskFamily κ R 0) = 2 * κ * R ^ 2 := by
    rw [hE0, denseEnergy_diskFamily_zero hκ hR]
  have ec : energyA (disk R) (diskFamily κ R tc) = 53 / 36 * κ * R ^ 2 := by
    rw [hEc, (denseEnergy_diskFamily_tc hκ hR).1]
  have hlt : energyA (disk R) (diskFamily κ R tc) < energyA (disk R) (diskFamily κ R 0) := by
    rw [e0, ec]
    have : 0 < κ * R ^ 2 := by positivity
    linarith
  have hBc := Relaxed.classA_subset_classB hΩ hAc
  have hEBc : energyB (disk R) (diskFamily κ R tc) = ENNReal.ofReal (53 / 36 * κ * R ^ 2) := by
    rw [energyB_eq_energyA hΩ hAc, ec]
  refine ⟨hlt, fun h => (h _ hAc).not_gt hlt, fun h => ?_, ?_⟩
  · have h1 := h _ hBc
    rw [energyB_eq_energyA hΩ hA0, energyB_eq_energyA hΩ hAc,
      ENNReal.ofReal_le_ofReal_iff (by rw [ec]; positivity)] at h1
    exact h1.not_gt hlt
  · rw [← hEBc]
    exact iInf₂_le _ hBc

end CrowdCollision
