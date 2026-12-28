/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.CircleCharts
import Papers.AshrafyanGomes2026.SectorFlow

/-! # The geometry of the annular sector

For Proposition 6.1 of `main_lipschitz_final.tex`: the annular sector
`{r e(θ) : ρ < r < R, 0 < θ < α}`, `0 < ρ < R`, `0 < α < 2π`, described by the radius
`√(x² + y²)` and the angle branch `sectorAngle α` (`mem_annularSector_iff`); it is open and
bounded; its boundary points are `r e(t)` with `r ∈ {ρ, R}` or `t ∈ {0, α}`
(`frontier_annularSector`); and near a point of the closed sector the angle and the radius vary
little (`exists_ball_sectorAngle`, `abs_norm_sub_lt`). The sign of the angle near the rays is the
sign of a linear function (`angle_iff_zero`, `angle_iff_alpha`). -/

noncomputable section

namespace CrowdCollision

namespace Examples

open Real Set MeasureTheory Filter Topology Metric Coerc
open scoped ENNReal NNReal

variable {ρ R α : ℝ}

/-- The point `r e(t)`. -/
def polarPt (r t : ℝ) : ℝ × ℝ := (r * cos t, r * sin t)

@[simp] theorem polarPt_fst (r t : ℝ) : (polarPt r t).1 = r * cos t := rfl

@[simp] theorem polarPt_snd (r t : ℝ) : (polarPt r t).2 = r * sin t := rfl

theorem sq_add_sq_polarPt (r t : ℝ) : (r * cos t) ^ 2 + (r * sin t) ^ 2 = r ^ 2 := by
  linear_combination r ^ 2 * sin_sq_add_cos_sq t

theorem sqrt_polarPt {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : √((r * cos t) ^ 2 + (r * sin t) ^ 2) = r := by
  rw [sq_add_sq_polarPt, sqrt_sq hr]

/-- A nonzero point is `|p| e(θ)` for its angle branch `θ`. -/
theorem eq_polar_sectorAngle {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 ≠ 0) :
    p.1 = √(p.1 ^ 2 + p.2 ^ 2) * cos (sectorAngle α p) ∧
      p.2 = √(p.1 ^ 2 + p.2 ^ 2) * sin (sectorAngle α p) := by
  obtain ⟨hc, hs⟩ := cos_sin_sectorAngle α hp
  have hn : √(p.1 ^ 2 + p.2 ^ 2) ≠ 0 := by
    rw [Ne, sqrt_eq_zero (by positivity)]; exact hp
  rw [hc, hs]
  constructor <;> field_simp

theorem sectorAngle_range (α : ℝ) (p : ℝ × ℝ) :
    α / 2 - π < sectorAngle α p ∧ sectorAngle α p ≤ α / 2 + π := by
  rw [sectorAngle_eq]
  constructor
  · linarith [Complex.neg_pi_lt_arg (rot α p)]
  · linarith [Complex.arg_le_pi (rot α p)]

theorem mem_annularSector_iff (hρ : 0 < ρ) (hα' : α < 2 * π) {p : ℝ × ℝ} :
    p ∈ annularSector ρ R α ↔ ρ < √(p.1 ^ 2 + p.2 ^ 2) ∧ √(p.1 ^ 2 + p.2 ^ 2) < R ∧
      0 < sectorAngle α p ∧ sectorAngle α p < α := by
  constructor
  · rintro ⟨⟨r, t⟩, ⟨⟨hr1, hr2⟩, ⟨ht1, ht2⟩⟩, rfl⟩
    dsimp only
    rw [sqrt_polarPt (by linarith), sectorAngle_polar (by linarith)
      ⟨by linarith, by linarith [pi_pos]⟩]
    exact ⟨hr1, hr2, ht1, ht2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hp : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by
      intro h; rw [h, sqrt_zero] at h1; linarith
    obtain ⟨e1, e2⟩ := eq_polar_sectorAngle (α := α) hp
    exact ⟨(√(p.1 ^ 2 + p.2 ^ 2), sectorAngle α p), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩,
      Prod.ext e1.symm e2.symm⟩

theorem continuousAt_sectorAngle {p : ℝ × ℝ} (hp : p ∈ branchSet α) :
    ContinuousAt (sectorAngle α) p :=
  (contDiffAt_sectorAngle hp).continuousAt

theorem isOpen_annularSector (hρ : 0 < ρ) (hα' : α < 2 * π) :
    IsOpen (annularSector ρ R α) := by
  have hf : ContinuousOn (fun p : ℝ × ℝ => (√(p.1 ^ 2 + p.2 ^ 2), sectorAngle α p))
      (branchSet α) :=
    fun p hp =>
      ((by fun_prop : Continuous fun p : ℝ × ℝ => √(p.1 ^ 2 + p.2 ^ 2)).continuousAt.prodMk
        (continuousAt_sectorAngle hp)).continuousWithinAt
  have h := hf.isOpen_inter_preimage (isOpen_branchSet α) (isOpen_Ioo.prod isOpen_Ioo)
    (t := Ioo ρ R ×ˢ Ioo 0 α)
  convert h using 1
  ext p
  constructor
  · intro hp
    have := (mem_annularSector_iff hρ hα').mp hp
    exact ⟨sector_subset_branchSet hρ hα' hp, ⟨this.1, this.2.1⟩, ⟨this.2.2.1, this.2.2.2⟩⟩
  · rintro ⟨-, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact (mem_annularSector_iff hρ hα').mpr ⟨h1, h2, h3, h4⟩

theorem isBounded_annularSector (hρ : 0 < ρ) :
    Bornology.IsBounded (annularSector ρ R α) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨R, ?_⟩
  rintro _ ⟨⟨r, t⟩, ⟨⟨hr1, hr2⟩, -⟩, rfl⟩
  have hr : 0 ≤ r := by linarith
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr]
    nlinarith [abs_cos_le_one t, abs_nonneg (cos t)]
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr]
    nlinarith [abs_sin_le_one t, abs_nonneg (sin t)]

theorem closure_annularSector_subset (R α : ℝ) :
    closure (annularSector ρ R α) ⊆ (fun q : ℝ × ℝ => polarPt q.1 q.2) '' (Icc ρ R ×ˢ Icc 0 α) := by
  have hcont : Continuous fun q : ℝ × ℝ => polarPt q.1 q.2 := by unfold polarPt; fun_prop
  have hK : IsClosed ((fun q : ℝ × ℝ => polarPt q.1 q.2) '' (Icc ρ R ×ˢ Icc 0 α)) :=
    ((isCompact_Icc.prod isCompact_Icc).image hcont).isClosed
  exact closure_minimal (image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)) hK

/-- The boundary points of the annular sector. -/
theorem frontier_annularSector (hρ : 0 < ρ) (hα' : α < 2 * π) {x : ℝ × ℝ}
    (hx : x ∈ frontier (annularSector ρ R α)) :
    ∃ r t, x = polarPt r t ∧ ρ ≤ r ∧ r ≤ R ∧ 0 ≤ t ∧ t ≤ α ∧
      (r = ρ ∨ r = R ∨ t = 0 ∨ t = α) := by
  rw [(isOpen_annularSector hρ hα').frontier_eq] at hx
  obtain ⟨hxc, hxO⟩ := hx
  obtain ⟨⟨r, t⟩, ⟨⟨hr1, hr2⟩, ⟨ht1, ht2⟩⟩, rfl⟩ := closure_annularSector_subset R α hxc
  refine ⟨r, t, rfl, hr1, hr2, ht1, ht2, ?_⟩
  by_contra h
  simp only [not_or] at h
  exact hxO ⟨(r, t), ⟨⟨lt_of_le_of_ne hr1 (Ne.symm h.1), lt_of_le_of_ne hr2 h.2.1⟩,
    ⟨lt_of_le_of_ne ht1 (Ne.symm h.2.2.1), lt_of_le_of_ne ht2 h.2.2.2⟩⟩, rfl⟩

/-! ### Local estimates -/

theorem norm_plane (y : Plane) : ‖y‖ = √(y 0 ^ 2 + y 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, sq_abs]

theorem abs_norm_sub_lt {x : ℝ × ℝ} {δ : ℝ} {y : Plane} (hy : y ∈ ball (toPlane x) δ) :
    |√(y 0 ^ 2 + y 1 ^ 2) - √(x.1 ^ 2 + x.2 ^ 2)| < δ := by
  have h := abs_norm_sub_norm_le y (toPlane x)
  rw [norm_plane, norm_plane, ← dist_eq_norm] at h
  simp only [toPlane_apply_zero, toPlane_apply_one] at h
  exact lt_of_le_of_lt h hy

/-- Near a point of the closed sector the angle branch is close to its value there. -/
theorem exists_ball_sectorAngle (hα' : α < 2 * π) {r t ε : ℝ} (hr : 0 < r)
    (ht : t ∈ Icc 0 α) (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ ball (toPlane (polarPt r t)) δ, |sectorAngle α (y 0, y 1) - t| < ε := by
  have hmem : polarPt r t ∈ branchSet α :=
    polar_mem_branchSet hr (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, pi_pos])
  have hval : sectorAngle α (polarPt r t) = t :=
    sectorAngle_polar hr ⟨by linarith [ht.1, ht.2, pi_pos], by linarith [ht.1, ht.2, pi_pos]⟩
  have hf : ContinuousAt (fun y : Plane => (y 0, y 1)) (toPlane (polarPt r t)) :=
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.prodMk
      (EuclideanSpace.proj (1 : Fin 2)).continuous).continuousAt
  have hc := (continuousAt_sectorAngle hmem).comp_of_eq hf (by simp [polarPt])
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have := h hy
  simp only [Function.comp, toPlane_apply_zero, toPlane_apply_one, Prod.mk.eta, hval,
    Real.dist_eq] at this
  exact this

theorem chart_bounds {c s : ℝ} (hc : c ^ 2 + s ^ 2 = 1) {x : ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ)
    {y : Plane} (hy : y ∈ ball (toPlane x) δ) :
    |c * (y 0 - x.1) + s * (y 1 - x.2)| < δ ∧ |-s * (y 0 - x.1) + c * (y 1 - x.2)| < δ := by
  rw [mem_ball_toPlane hδ] at hy
  have e : (c * (y 0 - x.1) + s * (y 1 - x.2)) ^ 2 + (-s * (y 0 - x.1) + c * (y 1 - x.2)) ^ 2 =
      (y 0 - x.1) ^ 2 + (y 1 - x.2) ^ 2 := by
    linear_combination ((y 0 - x.1) ^ 2 + (y 1 - x.2) ^ 2) * hc
  exact ⟨abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (-s * (y 0 - x.1) + c * (y 1 - x.2))])
    hδ.le, abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (c * (y 0 - x.1) + s * (y 1 - x.2))])
    hδ.le⟩

/-- Near the ray `θ = 0`, the sector's angle condition is `y > 0`. -/
theorem angle_iff_zero {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 ≠ 0)
    (hθ : |sectorAngle α p| < min (α / 2) (π / 2)) :
    (0 < sectorAngle α p ∧ sectorAngle α p < α) ↔ 0 < p.2 := by
  set θ := sectorAngle α p
  have hn : 0 < √(p.1 ^ 2 + p.2 ^ 2) := sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hp.symm)
  have e2 := (eq_polar_sectorAngle (α := α) hp).2
  rw [abs_lt] at hθ
  have m1 := min_le_left (α / 2) (π / 2)
  have m2 := min_le_right (α / 2) (π / 2)
  have hpi := pi_pos
  rw [e2]
  constructor
  · rintro ⟨h1, -⟩
    exact mul_pos hn (sin_pos_of_pos_of_lt_pi h1 (by linarith))
  · intro h
    have hs : 0 < sin θ := pos_of_mul_pos_right h hn.le
    refine ⟨?_, by linarith⟩
    by_contra h'
    have := sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp h') (by linarith)
    linarith

/-- Near the ray `θ = α`, the sector's angle condition is `sin α x - cos α y > 0`. -/
theorem angle_iff_alpha {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 ≠ 0)
    (hθ : |sectorAngle α p - α| < min (α / 2) (π / 2)) :
    (0 < sectorAngle α p ∧ sectorAngle α p < α) ↔ 0 < sin α * p.1 - cos α * p.2 := by
  obtain ⟨e1, e2⟩ := eq_polar_sectorAngle (α := α) hp
  set θ := sectorAngle α p
  have hn : 0 < √(p.1 ^ 2 + p.2 ^ 2) := sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hp.symm)
  set n := √(p.1 ^ 2 + p.2 ^ 2)
  have e : sin α * p.1 - cos α * p.2 = n * sin (α - θ) := by
    rw [sin_sub, e1, e2]
    ring
  rw [abs_lt] at hθ
  have m1 := min_le_left (α / 2) (π / 2)
  have m2 := min_le_right (α / 2) (π / 2)
  have hpi := pi_pos
  rw [e]
  constructor
  · rintro ⟨-, h2⟩
    exact mul_pos hn (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  · intro h
    have hs : 0 < sin (α - θ) := pos_of_mul_pos_right h hn.le
    refine ⟨by linarith, ?_⟩
    by_contra h'
    have := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [not_lt.mp h'] : α - θ ≤ 0)
      (by linarith)
    linarith

/-- The natural boundary condition of `Z = sectorField α` at a point `z ≠ 0`, for a normal `ν`
that is parallel or orthogonal to `z`: `2Z₁ν₁ν₂ + Z₂(ν₁² - ν₂²) = (2/|z|²) (ν · z)(ν × z)`. -/
theorem sectorField_bc_of (α : ℝ) {z ν : Plane} (hz : z 0 ^ 2 + z 1 ^ 2 ≠ 0)
    (h : (ν 0 * z 0 + ν 1 * z 1) * (ν 0 * z 1 - ν 1 * z 0) = 0) :
    2 * (sectorField α (z 0, z 1)).1 * ν 0 * ν 1 +
      (sectorField α (z 0, z 1)).2 * (ν 0 ^ 2 - ν 1 ^ 2) = 0 := by
  rw [sectorField_eq α (p := (z 0, z 1)) hz]
  dsimp only
  have e : 2 * ((z 1 ^ 2 - z 0 ^ 2) / (z 0 ^ 2 + z 1 ^ 2)) * ν 0 * ν 1 +
      2 * z 0 * z 1 / (z 0 ^ 2 + z 1 ^ 2) * (ν 0 ^ 2 - ν 1 ^ 2) =
      2 * ((ν 0 * z 0 + ν 1 * z 1) * (ν 0 * z 1 - ν 1 * z 0)) / (z 0 ^ 2 + z 1 ^ 2) := by
    field_simp
    ring
  rw [e, h]
  simp

end Examples

end CrowdCollision
