/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.DiskSaddle
import Papers.AshrafyanGomes2026.SectorCharts
import Papers.AshrafyanGomes2026.RelaxedExistence
import Papers.AshrafyanGomes2026.RelaxedEnergy
import Papers.AshrafyanGomes2026.RelaxedIdentity
import Papers.AshrafyanGomes2026.KernelProjection

/-! # Section 6.4: the minimum on the disk is attained, and the competitors lie in `ker P₀`

Two claims of Section 6.4 of `main_lipschitz_final.tex` about the saddle flow on the disk
`B_R(0)` with the lifting `κxy`:

* `diskSaddle_min_attained` (lines 2598–2605): the disk with this lifting satisfies Assumptions
  A2–A3, so Theorem 5.4 gives a minimizer of `𝒥` on `ℬ`, and the competitor `ψ_{t_c}` bounds the
  minimum by `(53/36) κR²`.
* `kernelProj_diskFamily` (line 2617): `P₀ψ_t = 0` for every competitor.

The disk has Lipschitz boundary through the circle charts of `CircleCharts`, it is convex, hence
connected and simply connected, and `κxy` lies in `𝒜` by `diskFamily_mem_classA` with `t = 0`.
-/

noncomputable section

namespace CrowdCollision

open Real Set MeasureTheory Filter Topology Metric Coerc Examples
open scoped ENNReal NNReal

namespace DiskMin

/-- A point of the boundary of the disk lies on the circle of radius `R`. -/
theorem normSq_of_mem_frontier {R : ℝ} {x : ℝ × ℝ} (hx : x ∈ frontier (disk R)) :
    x.1 ^ 2 + x.2 ^ 2 = R ^ 2 := by
  have hcl : closure (disk R) ⊆ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} :=
    closure_minimal (fun p hp => show p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 from le_of_lt hp)
      (isClosed_le (by fun_prop) continuous_const)
  have h1 : x.1 ^ 2 + x.2 ^ 2 ≤ R ^ 2 := hcl (frontier_subset_closure hx)
  have h2 : x ∉ disk R := fun h => (isOpen_disk R).frontier_eq ▸ hx |>.2 ((isOpen_disk R)
    |>.interior_eq.symm ▸ h)
  have h2' : ¬ x.1 ^ 2 + x.2 ^ 2 < R ^ 2 := h2
  linarith [not_lt.1 h2']

/-- The disk has Lipschitz boundary: at each boundary point, a chart along the circle. -/
theorem hasLipschitzBoundary_disk {R : ℝ} (hR : 0 < R) : HasLipschitzBoundary (disk R) := by
  intro x hx
  have hn := normSq_of_mem_frontier hx
  set c := -x.1 / R
  set s := -x.2 / R
  have hR2 : R ^ 2 ≠ 0 := by positivity
  have hc : c ^ 2 + s ^ 2 = 1 := by
    simp only [c, s, div_pow, neg_sq]
    rw [← add_div, hn, div_self hR2]
  have hp : c * x.1 + s * x.2 = -R := by
    simp only [c, s]
    field_simp
    linear_combination -hn
  have hq : -s * x.1 + c * x.2 = 0 := by
    simp only [c, s]
    field_simp
    ring
  have hrad : (R / 2) ^ 2 + 2 * |-s * x.1 + c * x.2| * (R / 2) ≤
      (c * x.1 + s * x.2) ^ 2 / 2 := by
    rw [hp, hq, abs_zero]; nlinarith
  obtain ⟨e, φ, L, δ, hL, hδ, hfit, -⟩ := arc_chart (isOpen_disk R) hc x (Or.inr rfl)
    (by rw [hp]; linarith) (by positivity) hrad (half_pos hR) le_rfl fun y hy => by
      obtain ⟨hA, hB⟩ := chart_bounds hc (half_pos hR) hy
      rw [← normSq_lt_iff_circleGraph hc x y (by rw [hp]; linarith) hrad hA hB, hn]
      rfl
  exact ⟨e, φ, L, δ, hL, hδ, hfit⟩

/-- The disk of positive radius is the preimage of the Euclidean ball of the plane. -/
theorem disk_eq_preimage {R : ℝ} (hR : 0 < R) : disk R = toPlane ⁻¹' ball (0 : Plane) R := by
  ext p
  simp only [disk, Set.mem_ofPred_eq, mem_preimage, mem_ball, dist_zero_right, norm_plane,
    toPlane_apply_zero, toPlane_apply_one]
  exact (Real.sqrt_lt' hR).symm

/-- The disk of positive radius is convex. -/
theorem convex_disk {R : ℝ} (hR : 0 < R) : Convex ℝ (disk R) := by
  rw [disk_eq_preimage hR, show (toPlane : ℝ × ℝ → Plane) = toPlaneLE.toLinearMap from rfl]
  exact (convex_ball (0 : Plane) R).linear_preimage _

theorem zero_mem_disk {R : ℝ} (hR : 0 < R) : (0 : ℝ × ℝ) ∈ disk R := by
  have h : (0 : ℝ) < R ^ 2 := by positivity
  change (0 : ℝ × ℝ).1 ^ 2 + (0 : ℝ × ℝ).2 ^ 2 < R ^ 2
  simpa using h

/-- Assumptions A2–A3 hold on the disk with the lifting `κxy`. -/
theorem denseAssumptions_disk (κ : ℝ) {R : ℝ} (hR : 0 < R) :
    DenseAssumptions (disk R) (fun p => κ * p.1 * p.2) := by
  have hne : (disk R).Nonempty := ⟨0, zero_mem_disk hR⟩
  have hcv := convex_disk hR
  have : ContractibleSpace (disk R) := hcv.contractibleSpace hne
  have hlift : (fun p : ℝ × ℝ => κ * p.1 * p.2) = diskFamily κ R 0 := by
    funext p; simp [diskFamily]
  refine ⟨isOpen_disk R, ?_, hcv.isConnected hne, inferInstance, hasLipschitzBoundary_disk hR, ?_⟩
  · rw [disk_eq_euclDisk]; exact isBounded_euclDisk hR
  · have h := (diskFamily_mem_classA κ 0 hR).1
    rw [← hlift] at h
    exact h

theorem diskGenerator_zero_eq (R : ℝ) : diskGenerator 0 R = diskKernel R := by
  funext p
  simp [diskGenerator, diskKernel]

end DiskMin

open DiskMin

/-- Section 6.4, lines 2598–2605: the disk with the lifting `κxy` satisfies Assumptions A2–A3, so
by Theorem 5.4 the minimum of `𝒥` on `ℬ` is attained, and by the competitor `ψ_{t_c}` it is at
most `(53/36) κR²`. -/
theorem diskSaddle_min_attained {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    DenseAssumptions (disk R) (fun p => κ * p.1 * p.2) ∧
    ∃ ψ ∈ classB (disk R) (fun p => κ * p.1 * p.2),
      (∀ χ ∈ classB (disk R) (fun p => κ * p.1 * p.2),
        energyB (disk R) ψ ≤ energyB (disk R) χ) ∧
      energyB (disk R) ψ ≤ ENNReal.ofReal (53 / 36 * κ * R ^ 2) := by
  have hA := denseAssumptions_disk κ hR
  refine ⟨hA, ?_⟩
  obtain ⟨ψ, hψ, hmin⟩ := relaxed_existence hA
  refine ⟨ψ, hψ, hmin, ?_⟩
  obtain ⟨hAc, hEc⟩ := diskFamily_mem_classA κ (3 * κ / (4 * R ^ 2)) hR
  have hBc := Relaxed.classA_subset_classB (isOpen_disk R) hAc
  refine (hmin _ hBc).trans (le_of_eq ?_)
  rw [energyB_eq_energyA (isOpen_disk R) hAc, hEc, (denseEnergy_diskFamily_tc hκ hR).1]

/-- Section 6.4, line 2617: every competitor lies in `ker P₀`, `P₀ψ_t = 0`. -/
theorem kernelProj_diskFamily (κ t : ℝ) {R : ℝ} (hR : 0 < R) :
    kernelProj (disk R) (diskFamily κ R t) = 0 := by
  rcases kernelProj_cases (disk R) with ⟨hnd, -⟩ | ⟨c, R', hR', hD, hP⟩
  · exact absurd ⟨0, R, hR, disk_eq_euclDisk R⟩ hnd
  · rw [hP]
    have h0 : (diskProj c R' (diskFamily κ R t)) = fun _ => 0 :=
      (diskProj_zero_iff hR' _).2 (by
        have hq : diskGenerator c R' ∈ zeroTraceKernel (euclDisk c R') :=
          (mem_zeroTraceKernel_euclDisk_iff c hR' _).2 ⟨1, by simp⟩
        rw [← hD, disk_eq_euclDisk] at hq
        obtain ⟨s, hs⟩ := (mem_zeroTraceKernel_euclDisk_iff 0 hR _).1 hq
        rw [← hD, disk_eq_euclDisk]
        calc ∫ x in euclDisk 0 R, diskFamily κ R t x * diskGenerator c R' x
            = ∫ x in euclDisk 0 R, s * (diskFamily κ R t x * diskKernel R x) := by
              refine integral_congr_ae (hs.mono fun p hp => ?_)
              change diskFamily κ R t p * diskGenerator c R' p =
                s * (diskFamily κ R t p * diskKernel R p)
              rw [hp, diskGenerator_zero_eq]; ring
          _ = 0 := by
              rw [integral_const_mul, ← disk_eq_euclDisk,
                integral_diskFamily_mul_diskKernel, mul_zero])
    rw [h0]; rfl

end CrowdCollision
