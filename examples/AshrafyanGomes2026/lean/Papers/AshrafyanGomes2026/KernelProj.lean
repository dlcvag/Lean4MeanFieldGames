/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.PlaneBridge
import Papers.AshrafyanGomes2026.KernelGeometry
import Papers.AshrafyanGomes2026.Normalization
import Papers.AshrafyanGomes2026.KernelDisk

/-!
# The projection `P₀` on a Lipschitz domain

`kernelProj Ω` is `diskProj c R` when `Ω` is a disk `B_R(c)` and `0` otherwise (equation
`eq:dense_kernel_projection`, line 948). This file collects what Propositions 4.4 and 5.2 use:
the projection is linear, `u - P₀u ∈ W^{1,1}_0` when `u` is, `TD²` does not see `P₀`, `P₀`
kills `u - P₀u`, and `P₀` is continuous for `L¹` convergence. It also proves that a Lipschitz
boundary satisfies the exterior condition `frontier Ω ⊆ closure (interior Ωᶜ)` that Proposition 4.2
uses, and the consequence for Proposition 4.4: `z ∈ 𝒦₀` with `P₀z = 0` vanishes a.e.
-/

noncomputable section

namespace CrowdCollision

namespace Coerc

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

variable {Ω : Set (ℝ × ℝ)}

/-! ### A Lipschitz boundary has exterior points -/

theorem frontier_subset_closure_interior_compl (hΩ : IsOpen Ω) (h : HasLipschitzBoundary Ω) :
    frontier Ω ⊆ closure (interior Ωᶜ) := by
  intro x hx
  obtain ⟨e, φ, L, r, hL, hr, hfit⟩ := h x hx
  have hxΩ : x ∉ Ω := by
    rw [hΩ.frontier_eq] at hx
    exact hx.2
  set y₀ : Plane := e (toPlane x) with hy₀
  have hab : y₀ 0 ≤ φ (y₀ 1) := by
    by_contra hlt
    rw [not_le] at hlt
    have hmem : y₀ ∈ e '' (toPlane '' Ω ∩ Metric.ball (toPlane x) r) := by
      rw [hfit]
      exact ⟨hlt, ⟨toPlane x, Metric.mem_ball_self hr, rfl⟩⟩
    obtain ⟨z, ⟨⟨w, hw, rfl⟩, _⟩, hz⟩ := hmem
    exact hxΩ (toPlane_injective (e.injective hz) ▸ hw)
  let v : Plane := EuclideanSpace.single 0 1
  let G : ℝ → ℝ × ℝ := fun t => toPlaneCE.symm (e.symm (y₀ - t • v))
  have hGc : Continuous G :=
    toPlaneCE.symm.continuous.comp
      (e.symm.continuous.comp (continuous_const.sub (continuous_id.smul continuous_const)))
  have hG0 : G 0 = x := by
    simp only [G, zero_smul, sub_zero, hy₀, AffineIsometryEquiv.symm_apply_apply]
    exact toPlaneCE.symm_apply_apply x
  have hGt : Tendsto G (𝓝[>] 0) (𝓝 x) := by
    rw [← hG0]
    exact (hGc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hφc : Continuous φ := hL.continuous
  let V : Set Plane := {y | y 0 < φ (y 1)} ∩ Metric.ball y₀ r
  have hVo : IsOpen V := by
    refine IsOpen.inter ?_ Metric.isOpen_ball
    exact isOpen_lt (by fun_prop) (hφc.comp (by fun_prop))
  let W : Set (ℝ × ℝ) := toPlaneCE.symm '' (e.symm '' V)
  have hWo : IsOpen W :=
    toPlaneCE.symm.toHomeomorph.isOpenMap _ (e.symm.toHomeomorph.isOpenMap _ hVo)
  have hWΩ : W ⊆ Ωᶜ := by
    rintro w ⟨y', ⟨y, hy, rfl⟩, rfl⟩ hwΩ
    have hpl : toPlane (toPlaneCE.symm (e.symm y)) = e.symm y := toPlaneCE.apply_symm_apply _
    have hball : toPlane (toPlaneCE.symm (e.symm y)) ∈ Metric.ball (toPlane x) r := by
      rw [hpl, Metric.mem_ball]
      have := e.symm.dist_map y y₀
      rw [hy₀, AffineIsometryEquiv.symm_apply_apply] at this
      rw [this]
      exact hy.2
    have hmem : y ∈ e '' (toPlane '' Ω ∩ Metric.ball (toPlane x) r) :=
      ⟨toPlane (toPlaneCE.symm (e.symm y)), ⟨⟨_, hwΩ, rfl⟩, hball⟩, by
        rw [hpl]; exact e.apply_symm_apply y⟩
    rw [hfit] at hmem
    exact lt_asymm hy.1 (by exact hmem.1 : φ (y 1) < y 0)
  have hWi : W ⊆ interior Ωᶜ := interior_maximal hWΩ hWo
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), G t ∈ interior Ωᶜ := by
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    refine hWi ⟨_, ⟨y₀ - t • v, ⟨?_, ?_⟩, rfl⟩, rfl⟩
    · change (y₀ - t • v) 0 < φ ((y₀ - t • v) 1)
      have h0 : (y₀ - t • v) 0 = y₀ 0 - t := by simp [v]
      have h1 : (y₀ - t • v) 1 = y₀ 1 := by simp [v]
      rw [h0, h1]
      linarith [ht.1]
    · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul]
      simp [v, abs_of_pos ht.1, ht.2]
  exact mem_closure_of_tendsto hGt hev

/-! ### The projection -/

theorem kernelProj_cases (Ω : Set (ℝ × ℝ)) :
    ((¬ ∃ c R, 0 < R ∧ Ω = euclDisk c R) ∧ ∀ u, kernelProj Ω u = fun _ => 0) ∨
    ∃ c R, 0 < R ∧ Ω = euclDisk c R ∧ ∀ u, kernelProj Ω u = diskProj c R u := by
  by_cases h : ∃ cR : (ℝ × ℝ) × ℝ, 0 < cR.2 ∧ Ω = euclDisk cR.1 cR.2
  · right
    refine ⟨(Classical.choose h).1, (Classical.choose h).2, (Classical.choose_spec h).1,
      (Classical.choose_spec h).2, fun u => ?_⟩
    funext p
    simp only [kernelProj, h, dite_true]
  · left
    refine ⟨fun ⟨c, R, hR, hΩ⟩ => h ⟨(c, R), hR, hΩ⟩, fun u => ?_⟩
    funext p
    simp only [kernelProj, h, dite_false]

theorem diskProj_zero_iff {c : ℝ × ℝ} {R : ℝ} (hR : 0 < R) (u : ℝ × ℝ → ℝ) :
    diskProj c R u = (fun _ => 0) ↔
      ∫ x in euclDisk c R, u x * diskGenerator c R x = 0 := by
  have hN := integral_diskGenerator_sq_pos (c := c) hR
  constructor
  · intro h
    have h0 := congrFun h c
    rw [diskProj_eq] at h0
    have hq : diskGenerator c R c ≠ 0 := by
      have := diskGenerator_sq_pos hR (center_mem_euclDisk hR (c := c))
      intro h'
      rw [h'] at this
      simp at this
    have := (mul_eq_zero.1 h0).resolve_right hq
    unfold diskCoef at this
    exact (div_eq_zero_iff.1 this).resolve_right hN.ne'
  · intro h
    funext p
    rw [diskProj_eq]
    unfold diskCoef
    rw [h]
    simp

theorem kernelProj_sub_idem {u : ℝ × ℝ → ℝ} (hu : IntegrableOn u Ω) :
    kernelProj Ω (fun p => u p - kernelProj Ω u p) = fun _ => 0 := by
  rcases kernelProj_cases Ω with ⟨_, hP⟩ | ⟨c, R, hR, rfl, hP⟩
  · exact hP _
  · rw [hP]
    simp only [hP]
    exact (diskProj_zero_iff hR _).2 (integral_sub_diskProj_mul hR hu)

theorem kernelProj_mul {u : ℝ × ℝ → ℝ} (c : ℝ) :
    kernelProj Ω (fun p => c * u p) = fun p => c * kernelProj Ω u p := by
  rcases kernelProj_cases Ω with ⟨_, hP⟩ | ⟨c₀, R, hR, rfl, hP⟩
  · simp [hP]
  · simp only [hP]
    funext p
    simp only [diskProj_eq, diskCoef]
    have : (fun x => c * u x * diskGenerator c₀ R x) = fun x => c * (u x * diskGenerator c₀ R x) :=
      by funext x; ring
    rw [this, integral_const_mul]
    ring

theorem kernelProj_add {u v : ℝ × ℝ → ℝ} (hu : IntegrableOn u Ω) (hv : IntegrableOn v Ω) :
    kernelProj Ω (fun p => u p + v p) = fun p => kernelProj Ω u p + kernelProj Ω v p := by
  rcases kernelProj_cases Ω with ⟨_, hP⟩ | ⟨c, R, hR, rfl, hP⟩
  · simp [hP]
  · simp only [hP]
    funext p
    simp only [diskProj_eq, diskCoef]
    have : (fun x => (u x + v x) * diskGenerator c R x) =
        fun x => u x * diskGenerator c R x + v x * diskGenerator c R x := by
      funext x; ring
    rw [this, integral_add (integrableOn_mul_diskGenerator hR hu)
      (integrableOn_mul_diskGenerator hR hv)]
    ring

theorem memW11_sub_kernelProj {u : ℝ × ℝ → ℝ} (hu : MemW11 Ω u) :
    MemW11 Ω (fun p => u p - kernelProj Ω u p) := by
  rcases kernelProj_cases Ω with ⟨_, hP⟩ | ⟨c, R, hR, rfl, hP⟩
  · simpa [hP] using hu
  · simp only [hP]
    exact memW11_sub_diskProj hR hu

theorem memW110_sub_kernelProj {u : ℝ × ℝ → ℝ} (hu : MemW110 Ω u) :
    MemW110 Ω (fun p => u p - kernelProj Ω u p) := by
  rcases kernelProj_cases Ω with ⟨_, hP⟩ | ⟨c, R, hR, rfl, hP⟩
  · simpa [hP] using hu
  · simp only [hP]
    have := memW110_sub_diskProj (c := c) hR (ψb := fun _ => 0) (ψ := u) (by simpa using hu)
    simpa using this

theorem memW110_sub_kernelProj_lift {ψ ψb : ℝ × ℝ → ℝ}
    (htr : MemW110 Ω (fun p => ψ p - ψb p)) :
    MemW110 Ω (fun p => (ψ p - kernelProj Ω ψ p) - ψb p) := by
  rcases kernelProj_cases Ω with ⟨_, hP⟩ | ⟨c, R, hR, rfl, hP⟩
  · simpa [hP] using htr
  · simp only [hP]
    exact memW110_sub_diskProj hR htr

theorem pairing_sub_kernelProj {u : ℝ × ℝ → ℝ} (hu : IntegrableOn u Ω) :
    ∀ Φ₁ Φ₂, IsTestFn Ω Φ₁ → IsTestFn Ω Φ₂ →
      TD2Pairing Ω (fun p => u p - kernelProj Ω u p) Φ₁ Φ₂ = TD2Pairing Ω u Φ₁ Φ₂ := by
  rcases kernelProj_cases Ω with ⟨_, hP⟩ | ⟨c, R, hR, rfl, hP⟩
  · intro Φ₁ Φ₂ _ _
    simp [hP]
  · simp only [hP]
    exact pairing_sub_diskProj hR hu

/-- `P₀` is continuous for `L¹` convergence: if `P₀ zₙ = 0` and `zₙ → z` in `L¹` then `P₀ z = 0`. -/
theorem kernelProj_eq_zero_of_tendsto {z : ℕ → ℝ × ℝ → ℝ} {z₀ : ℝ × ℝ → ℝ}
    (hz : ∀ n, IntegrableOn (z n) Ω) (hz₀ : IntegrableOn z₀ Ω)
    (hl : Tendsto (fun n => ∫ p in Ω, |z n p - z₀ p|) atTop (𝓝 0))
    (hP : ∀ n, kernelProj Ω (z n) = fun _ => 0) : kernelProj Ω z₀ = fun _ => 0 := by
  rcases kernelProj_cases Ω with ⟨_, hP₀⟩ | ⟨c, R, hR, rfl, hP₀⟩
  · exact hP₀ _
  · simp only [hP₀] at hP ⊢
    have hP' : ∀ n, ∫ x in euclDisk c R, z n x * diskGenerator c R x = 0 := fun n =>
      (diskProj_zero_iff hR _).1 (hP n)
    refine (diskProj_zero_iff hR _).2 ?_
    have hbound : ∀ n, |∫ x in euclDisk c R, z₀ x * diskGenerator c R x| ≤
        (R ^ 2 / 2) * ∫ p in euclDisk c R, |z n p - z₀ p| := by
      intro n
      have i1 : IntegrableOn (fun x => (z₀ x - z n x) * diskGenerator c R x) (euclDisk c R) :=
        integrableOn_mul_diskGenerator hR (hz₀.sub (hz n))
      have e2 : ∫ x in euclDisk c R, z₀ x * diskGenerator c R x =
          ∫ x in euclDisk c R, (z₀ x - z n x) * diskGenerator c R x := by
        have : ∫ x in euclDisk c R, (z₀ x - z n x) * diskGenerator c R x =
            (∫ x in euclDisk c R, z₀ x * diskGenerator c R x) -
              ∫ x in euclDisk c R, z n x * diskGenerator c R x := by
          rw [← integral_sub (integrableOn_mul_diskGenerator hR hz₀)
            (integrableOn_mul_diskGenerator hR (hz n))]
          refine integral_congr_ae (Eventually.of_forall fun p => ?_)
          simp only; ring
        rw [this, hP' n, sub_zero]
      rw [e2]
      refine (abs_integral_le_integral_abs).trans ?_
      rw [← integral_const_mul]
      refine setIntegral_mono_on i1.abs (((hz n).sub hz₀).abs.const_mul _)
        (isOpen_euclDisk c R).measurableSet fun p hp => ?_
      rw [abs_mul, abs_sub_comm (z₀ p) (z n p)]
      calc |z n p - z₀ p| * |diskGenerator c R p| ≤ |z n p - z₀ p| * (R ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (abs_diskGenerator_le hp) (abs_nonneg _)
        _ = _ := by ring
    have hlim : Tendsto (fun n => (R ^ 2 / 2) * ∫ p in euclDisk c R, |z n p - z₀ p|) atTop
        (𝓝 ((R ^ 2 / 2) * 0)) := hl.const_mul _
    rw [mul_zero] at hlim
    have := ge_of_tendsto' hlim hbound
    exact abs_nonpos_iff.1 this

/-- **The kernel step of Proposition 4.4**: if `z ∈ 𝒦₀` and `P₀z = 0` then `z = 0` a.e.
(`z = P₀z = 0`, line 1021 of `main_lipschitz_final.tex`). -/
theorem zeroTraceKernel_proj_ae_eq_zero (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (hL : HasLipschitzBoundary Ω) {z : ℝ × ℝ → ℝ}
    (hz : z ∈ zeroTraceKernel Ω) (hP : kernelProj Ω z = fun _ => 0) :
    z =ᵐ[volume.restrict Ω] 0 := by
  rcases kernelProj_cases Ω with ⟨hnd, _⟩ | ⟨c, R, hR, rfl, hP₀⟩
  · exact zeroTraceKernel_ae_eq_zero hΩ hb hc (frontier_subset_closure_interior_compl hΩ hL)
      (fun c R hR h => hnd ⟨c, R, hR, h⟩) hz
  · obtain ⟨t, ht⟩ := (mem_zeroTraceKernel_euclDisk_iff c hR z).1 hz
    rw [hP₀ z] at hP
    have h0 := (diskProj_zero_iff hR z).1 hP
    have hint : ∫ x in euclDisk c R, z x * diskGenerator c R x =
        t * ∫ x in euclDisk c R, diskGenerator c R x ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ht] with p hp
      rw [hp]
      ring
    have htz : t = 0 := by
      have hN := integral_diskGenerator_sq_pos (c := c) hR
      rw [hint] at h0
      exact (mul_eq_zero.1 h0).resolve_right hN.ne'
    filter_upwards [ht] with p hp
    rw [hp, htz]
    simp

end Coerc

end CrowdCollision
