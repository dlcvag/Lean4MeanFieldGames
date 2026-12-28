/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.SectorGeometry

/-! # Lipschitz charts of the annular sector

The hypotheses of Proposition 5.8 that the proof of Proposition 6.1 of
`main_lipschitz_final.tex` uses on the annular sector: the sector has Lipschitz boundary, and at
every boundary point but the four corners its outward normal is parallel (on the arcs) or
orthogonal (on the rays) to the position, as the paper says at lines 2271–2275. The charts:
* on the rays, flat charts (`goodChart_ray0`, `goodChart_rayα`);
* on the arcs, the circle graphs of `CircleCharts` (`goodChart_inner`, `goodChart_outer`);
* at the corners, the chart rotated by `(3/5, 4/5)` from the arc's normal towards the ray's,
  whose graph is the larger of a line and a circle graph (`corner_ρ0`, `corner_R0`, `corner_ρα`,
  `corner_Rα`). -/

noncomputable section

namespace CrowdCollision

namespace Examples

open Real Set MeasureTheory Filter Topology Metric Coerc
open scoped ENNReal NNReal

variable {ρ R α : ℝ}

/-- A fitting Lipschitz chart of `Ω` at `x` on whose boundary points the chart normal `ν` has
`(ν · z)(ν × z) = 0`. -/
def GoodChart (Ω : Set (ℝ × ℝ)) (x : ℝ × ℝ) : Prop :=
  ∃ (e : Plane ≃ᵃⁱ[ℝ] Plane) (φ : ℝ → ℝ) (L : ℝ≥0) (δ : ℝ), LipschitzWith L φ ∧ 0 < δ ∧
    e '' (toPlane '' Ω ∩ ball (toPlane x) δ) =
      {y : Plane | φ (y 1) < y 0} ∩ e '' ball (toPlane x) δ ∧
    ∀ z ∈ ball (toPlane x) δ, z ∈ frontier (toPlane '' Ω) →
      (chartNormal e φ z 0 * z 0 + chartNormal e φ z 1 * z 1) *
        (chartNormal e φ z 0 * z 1 - chartNormal e φ z 1 * z 0) = 0

/-- A flat chart through a line through the origin. -/
theorem flat_chart {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {c s δ : ℝ} (hc : c ^ 2 + s ^ 2 = 1)
    (x : ℝ × ℝ) (hx : c * x.1 + s * x.2 = 0) (hδ : 0 < δ)
    (hmem : ∀ y ∈ ball (toPlane x) δ,
      ((y 0, y 1) ∈ Ω ↔ 0 < c * (y 0 - x.1) + s * (y 1 - x.2))) :
    GoodChart Ω x := by
  have hfit := image_chartE_eq (Ω := Ω) (chartE c s hc x) (fun _ => 0) x δ fun y hy => by
    simp only [chartE_apply_zero]; exact hmem y hy
  refine ⟨chartE c s hc x, fun _ => 0, 0, δ, LipschitzWith.const 0, hδ, hfit, fun z hzb hzf => ?_⟩
  have hz := frontier_graph hΩ continuous_const hfit hzf hzb
  rw [chartNormal_dot_flat hc x hx z hz, zero_mul]

/-- A chart along a circle centred at the origin. -/
theorem arc_chart {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {c s σ d δ : ℝ} (hc : c ^ 2 + s ^ 2 = 1)
    (x : ℝ × ℝ) (hσ : σ = 1 ∨ σ = -1) (hp : c * x.1 + s * x.2 ≠ 0) (hd : 0 ≤ d)
    (hrad : d ^ 2 + 2 * |-s * x.1 + c * x.2| * d ≤ (c * x.1 + s * x.2) ^ 2 / 2)
    (hδ : 0 < δ) (hδd : δ ≤ d)
    (hmem : ∀ y ∈ ball (toPlane x) δ, ((y 0, y 1) ∈ Ω ↔
      circleGraph (c * x.1 + s * x.2) (-s * x.1 + c * x.2) σ d
        (-s * (y 0 - x.1) + c * (y 1 - x.2)) < c * (y 0 - x.1) + s * (y 1 - x.2))) :
    GoodChart Ω x := by
  have hσ1 : |σ| ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨L, hL⟩ := lipschitzWith_circleGraph (σ := σ) hp hσ1 hd hrad
  set φ := circleGraph (c * x.1 + s * x.2) (-s * x.1 + c * x.2) σ d
  have hfit := image_chartE_eq (Ω := Ω) (chartE c s hc x) φ x δ fun y hy => by
    simp only [chartE_apply_zero, chartE_apply_one]; exact hmem y hy
  refine ⟨chartE c s hc x, φ, L, δ, hL, hδ, hfit, fun z hzb hzf => ?_⟩
  have hz := frontier_graph hΩ hL.continuous hfit hzf hzb
  have hB : |chartE c s hc x z 1| < d := by
    rw [chartE_apply_one]; exact lt_of_lt_of_le (chart_bounds hc hδ hzb).2 hδd
  have hp2 : 0 < (c * x.1 + s * x.2) ^ 2 / 2 := by positivity
  have hr := half_le_radicand hrad hB.le
  rw [chartNormal_cross_circleGraph hc hσ2 x z hB (by linarith) hz, mul_zero]

theorem lipschitzWith_const_mul (k : ℝ) : LipschitzWith (Real.toNNReal |k|) (fun t : ℝ => k * t) :=
  LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.coe_toNNReal _ (abs_nonneg k), Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]

/-- A chart at a corner: above a line and above a circle graph. -/
theorem corner_chart {Ω : Set (ℝ × ℝ)} {c s σ k d δ : ℝ} (hc : c ^ 2 + s ^ 2 = 1)
    (x : ℝ × ℝ) (hσ : |σ| ≤ 1) (hp : c * x.1 + s * x.2 ≠ 0) (hd : 0 ≤ d)
    (hrad : d ^ 2 + 2 * |-s * x.1 + c * x.2| * d ≤ (c * x.1 + s * x.2) ^ 2 / 2) (hδ : 0 < δ)
    (hmem : ∀ y ∈ ball (toPlane x) δ, ((y 0, y 1) ∈ Ω ↔
      circleGraph (c * x.1 + s * x.2) (-s * x.1 + c * x.2) σ d
        (-s * (y 0 - x.1) + c * (y 1 - x.2)) < c * (y 0 - x.1) + s * (y 1 - x.2) ∧
      k * (-s * (y 0 - x.1) + c * (y 1 - x.2)) < c * (y 0 - x.1) + s * (y 1 - x.2))) :
    ∃ (e : Plane ≃ᵃⁱ[ℝ] Plane) (φ : ℝ → ℝ) (L : ℝ≥0) (r : ℝ),
      LipschitzWith L φ ∧ 0 < r ∧
        e '' (toPlane '' Ω ∩ ball (toPlane x) r) =
          {y : Plane | φ (y 1) < y 0} ∩ e '' ball (toPlane x) r := by
  obtain ⟨L, hL⟩ := lipschitzWith_circleGraph (σ := σ) hp hσ hd hrad
  refine ⟨chartE c s hc x,
    fun t => max (k * t) (circleGraph (c * x.1 + s * x.2) (-s * x.1 + c * x.2) σ d t), _, δ,
    (lipschitzWith_const_mul k).max hL, hδ,
    image_chartE_eq (Ω := Ω) (chartE c s hc x)
      (fun t => max (k * t) (circleGraph (c * x.1 + s * x.2) (-s * x.1 + c * x.2) σ d t)) x δ
      fun y hy => ?_⟩
  simp only [chartE_apply_zero, chartE_apply_one, max_lt_iff]
  rw [hmem y hy]
  exact and_comm

/-! ### The boundary cases -/

theorem sqrt_normSq_polarPt {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    √((polarPt r t).1 ^ 2 + (polarPt r t).2 ^ 2) = r := by
  simp only [polarPt_fst, polarPt_snd]; exact sqrt_polarPt hr t

theorem normSq_polarPt (r t : ℝ) : (polarPt r t).1 ^ 2 + (polarPt r t).2 ^ 2 = r ^ 2 := by
  simp only [polarPt_fst, polarPt_snd]; exact sq_add_sq_polarPt r t

/-- On the ray `θ = 0`, between the arcs. -/
theorem goodChart_ray0 (hρ : 0 < ρ) (hα : 0 < α) (hα' : α < 2 * π) {r : ℝ} (hr1 : ρ < r)
    (hr2 : r < R) : GoodChart (annularSector ρ R α) (polarPt r 0) := by
  obtain ⟨δθ, hδθ, hang⟩ :=
    exists_ball_sectorAngle (ε := min (α / 2) (π / 2)) (r := r) hα' (by linarith)
    ⟨le_rfl, hα.le⟩ (by positivity)
  set x := polarPt r 0
  have hx2 : x.2 = 0 := by simp [x]
  refine flat_chart (isOpen_annularSector hρ hα') (c := 0) (s := 1) (by norm_num) x
    (by rw [hx2]; ring) (δ := min δθ (min (r - ρ) (R - r)))
    (lt_min hδθ (lt_min (by linarith) (by linarith))) fun y hy => ?_
  have hyθ := hang y (ball_subset_ball (min_le_left _ _) hy)
  have hyn := abs_norm_sub_lt hy
  rw [sqrt_normSq_polarPt (by linarith), abs_lt] at hyn
  have m1 := min_le_right δθ (min (r - ρ) (R - r))
  have m2 := min_le_left (r - ρ) (R - r)
  have m3 := min_le_right (r - ρ) (R - r)
  have hN : (y 0) ^ 2 + (y 1) ^ 2 ≠ 0 := by
    intro h; rw [h, sqrt_zero] at hyn; linarith
  rw [sub_zero] at hyθ
  have hiff := angle_iff_zero (α := α) (p := (y 0, y 1)) hN hyθ
  rw [mem_annularSector_iff hρ hα', hiff, hx2]
  constructor
  · rintro ⟨-, -, h⟩; dsimp only at h; linarith
  · intro h; refine ⟨by dsimp only; linarith, by dsimp only; linarith, ?_⟩
    dsimp only; linarith

/-- On the ray `θ = α`, between the arcs. -/
theorem goodChart_rayα (hρ : 0 < ρ) (hα : 0 < α) (hα' : α < 2 * π) {r : ℝ} (hr1 : ρ < r)
    (hr2 : r < R) : GoodChart (annularSector ρ R α) (polarPt r α) := by
  obtain ⟨δθ, hδθ, hang⟩ :=
    exists_ball_sectorAngle (ε := min (α / 2) (π / 2)) (r := r) hα' (by linarith)
    ⟨hα.le, le_rfl⟩ (by positivity)
  set x := polarPt r α
  have hx : sin α * x.1 + -cos α * x.2 = 0 := by simp only [x, polarPt_fst, polarPt_snd]; ring
  refine flat_chart (isOpen_annularSector hρ hα') (c := sin α) (s := -cos α)
    (by rw [neg_sq]; exact sin_sq_add_cos_sq α) x hx (δ := min δθ (min (r - ρ) (R - r)))
    (lt_min hδθ (lt_min (by linarith) (by linarith))) fun y hy => ?_
  have hyθ := hang y (ball_subset_ball (min_le_left _ _) hy)
  have hyn := abs_norm_sub_lt hy
  rw [sqrt_normSq_polarPt (by linarith), abs_lt] at hyn
  have m1 := min_le_right δθ (min (r - ρ) (R - r))
  have m2 := min_le_left (r - ρ) (R - r)
  have m3 := min_le_right (r - ρ) (R - r)
  have hN : (y 0) ^ 2 + (y 1) ^ 2 ≠ 0 := by
    intro h; rw [h, sqrt_zero] at hyn; linarith
  have hiff := angle_iff_alpha (α := α) (p := (y 0, y 1)) hN hyθ
  have e : sin α * (y 0 - x.1) + -cos α * (y 1 - x.2) = sin α * y 0 - cos α * y 1 := by
    linear_combination -hx
  rw [mem_annularSector_iff hρ hα', hiff, e]
  constructor
  · rintro ⟨-, -, h⟩; exact h
  · intro h; exact ⟨by dsimp only; linarith, by dsimp only; linarith, h⟩

/-- On the inner arc, between the rays. -/
theorem goodChart_inner (hρ : 0 < ρ) (hρR : ρ < R) (hα' : α < 2 * π) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < α) : GoodChart (annularSector ρ R α) (polarPt ρ t) := by
  obtain ⟨δθ, hδθ, hang⟩ := exists_ball_sectorAngle (ε := min t (α - t)) hα' hρ
    ⟨ht0.le, ht1.le⟩ (lt_min ht0 (by linarith))
  set x := polarPt ρ t
  have hp : cos t * x.1 + sin t * x.2 = ρ := by
    simp only [x, polarPt_fst, polarPt_snd]; linear_combination ρ * cos_sq_add_sin_sq t
  have hq : -sin t * x.1 + cos t * x.2 = 0 := by simp only [x, polarPt_fst, polarPt_snd]; ring
  have hc : cos t ^ 2 + sin t ^ 2 = 1 := cos_sq_add_sin_sq t
  set δ := min δθ (min (R - ρ) (ρ / 2))
  have m1 := min_le_right δθ (min (R - ρ) (ρ / 2))
  have m2 := min_le_left (R - ρ) (ρ / 2)
  have m3 := min_le_right (R - ρ) (ρ / 2)
  have hrad : (ρ / 2) ^ 2 + 2 * |-sin t * x.1 + cos t * x.2| * (ρ / 2) ≤
      (cos t * x.1 + sin t * x.2) ^ 2 / 2 := by
    rw [hp, hq, abs_zero]; nlinarith
  refine arc_chart (isOpen_annularSector hρ hα') hc x (Or.inl rfl) (by rw [hp]; exact hρ.ne')
    (by positivity) hrad (lt_min hδθ (lt_min (by linarith) (by positivity))) (m1.trans m3)
    fun y hy => ?_
  have hyθ := hang y (ball_subset_ball (min_le_left _ _) hy)
  have hyn := abs_norm_sub_lt hy
  rw [sqrt_normSq_polarPt hρ.le, abs_lt] at hyn
  obtain ⟨hA, hB⟩ := chart_bounds hc (lt_min hδθ (lt_min (by linarith) (by positivity))) hy
  rw [abs_lt] at hyθ
  have m4 := min_le_left t (α - t)
  have m5 := min_le_right t (α - t)
  rw [← lt_normSq_iff_circleGraph hc x y (by rw [hp]) hrad (lt_of_lt_of_le hA (m1.trans m3))
    (lt_of_lt_of_le hB (m1.trans m3)), mem_annularSector_iff hρ hα', normSq_polarPt]
  dsimp only
  rw [← Real.lt_sqrt hρ.le]
  constructor
  · rintro ⟨h, -⟩; exact h
  · intro h; exact ⟨h, by linarith, by linarith, by linarith⟩

/-- On the outer arc, between the rays. -/
theorem goodChart_outer (hρ : 0 < ρ) (hρR : ρ < R) (hα' : α < 2 * π) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < α) : GoodChart (annularSector ρ R α) (polarPt R t) := by
  have hR : 0 < R := by linarith
  obtain ⟨δθ, hδθ, hang⟩ := exists_ball_sectorAngle (ε := min t (α - t)) hα' hR
    ⟨ht0.le, ht1.le⟩ (lt_min ht0 (by linarith))
  set x := polarPt R t
  have hp : -cos t * x.1 + -sin t * x.2 = -R := by
    simp only [x, polarPt_fst, polarPt_snd]; linear_combination -R * cos_sq_add_sin_sq t
  have hq : -(-sin t) * x.1 + -cos t * x.2 = 0 := by
    simp only [x, polarPt_fst, polarPt_snd]; ring
  have hc : (-cos t) ^ 2 + (-sin t) ^ 2 = 1 := by rw [neg_sq, neg_sq]; exact cos_sq_add_sin_sq t
  set δ := min δθ (min (R - ρ) (R / 2))
  have m1 := min_le_right δθ (min (R - ρ) (R / 2))
  have m2 := min_le_left (R - ρ) (R / 2)
  have m3 := min_le_right (R - ρ) (R / 2)
  have hrad : (R / 2) ^ 2 + 2 * |-(-sin t) * x.1 + -cos t * x.2| * (R / 2) ≤
      (-cos t * x.1 + -sin t * x.2) ^ 2 / 2 := by
    rw [hp, hq, abs_zero]; nlinarith
  refine arc_chart (isOpen_annularSector hρ hα') hc x (Or.inr rfl) (by rw [hp]; linarith)
    (by positivity) hrad (lt_min hδθ (lt_min (by linarith) (by positivity))) (m1.trans m3)
    fun y hy => ?_
  have hyθ := hang y (ball_subset_ball (min_le_left _ _) hy)
  have hyn := abs_norm_sub_lt hy
  rw [sqrt_normSq_polarPt hR.le, abs_lt] at hyn
  obtain ⟨hA, hB⟩ := chart_bounds hc (lt_min hδθ (lt_min (by linarith) (by positivity))) hy
  rw [abs_lt] at hyθ
  have m4 := min_le_left t (α - t)
  have m5 := min_le_right t (α - t)
  rw [← normSq_lt_iff_circleGraph hc x y (by rw [hp]; linarith) hrad
    (lt_of_lt_of_le hA (m1.trans m3)) (lt_of_lt_of_le hB (m1.trans m3)),
    mem_annularSector_iff hρ hα', normSq_polarPt]
  dsimp only
  rw [← Real.sqrt_lt' hR]
  constructor
  · rintro ⟨-, h, -⟩; exact h
  · intro h; exact ⟨by linarith, h, by linarith, by linarith⟩

/-- The corner `ρ e(0) = (ρ, 0)`. -/
theorem corner_ρ0 (hρ : 0 < ρ) (hρR : ρ < R) (hα : 0 < α) (hα' : α < 2 * π) :
    ∃ (e : Plane ≃ᵃⁱ[ℝ] Plane) (φ : ℝ → ℝ) (L : ℝ≥0) (r : ℝ),
      LipschitzWith L φ ∧ 0 < r ∧
        e '' (toPlane '' annularSector ρ R α ∩ ball (toPlane (polarPt ρ 0)) r) =
          {y : Plane | φ (y 1) < y 0} ∩ e '' ball (toPlane (polarPt ρ 0)) r := by
  have hR : 0 < R := by linarith
  obtain ⟨δθ, hδθ, hang⟩ :=
    exists_ball_sectorAngle (ε := min (α / 2) (π / 2)) (r := ρ) hα' (by linarith)
      ⟨le_rfl, hα.le⟩ (by positivity)
  set x := polarPt ρ 0
  have hc : ((3 : ℝ) / 5) ^ 2 + (4 / 5) ^ 2 = 1 := by norm_num
  have hp : (3 / 5) * x.1 + (4 / 5) * x.2 = 3 * ρ / 5 := by
    simp only [x, polarPt_fst, polarPt_snd, cos_zero, sin_zero]
    ring
  have hq : -(4 / 5) * x.1 + (3 / 5) * x.2 = -(4 * ρ / 5) := by
    simp only [x, polarPt_fst, polarPt_snd, cos_zero, sin_zero]
    ring
  set δ := min δθ (min (R - ρ) (ρ / 10))
  have m1 := min_le_right δθ (min (R - ρ) (ρ / 10))
  have m2 := min_le_left (R - ρ) (ρ / 10)
  have m3 := min_le_right (R - ρ) (ρ / 10)
  have hδ : 0 < δ := lt_min hδθ (lt_min (by linarith) (by positivity))
  have hrad : (ρ / 10) ^ 2 + 2 * |-(4 / 5) * x.1 + (3 / 5) * x.2| * (ρ / 10) ≤
      ((3 / 5) * x.1 + (4 / 5) * x.2) ^ 2 / 2 := by
    rw [hp, hq, abs_neg, abs_of_pos (by positivity)]; nlinarith
  refine corner_chart (k := -(3 / 4)) hc x (σ := 1) (by norm_num) (by rw [hp]; positivity)
    (by positivity) hrad hδ fun y hy => ?_
  have hyθ := hang y (ball_subset_ball (min_le_left _ _) hy)
  have hyn := abs_norm_sub_lt hy
  rw [sqrt_normSq_polarPt (by linarith), abs_lt] at hyn
  obtain ⟨hA, hB⟩ := chart_bounds hc hδ hy
  have hN : (y 0) ^ 2 + (y 1) ^ 2 ≠ 0 := by
    intro h; rw [h, sqrt_zero] at hyn; linarith
  rw [sub_zero] at hyθ
  have hiff := angle_iff_zero (α := α) (p := (y 0, y 1)) hN hyθ
  have e : y 1 = 4 / 5 * ((3 / 5) * (y 0 - x.1) + (4 / 5) * (y 1 - x.2)) + 3 / 5 *
      (-(4 / 5) * (y 0 - x.1) + (3 / 5) * (y 1 - x.2)) := by
    simp only [x, polarPt_fst, polarPt_snd, cos_zero, sin_zero]; ring
  rw
      [← lt_normSq_iff_circleGraph hc x y (by rw [hp]; linarith) hrad
      (lt_of_lt_of_le hA (m1.trans m3))
    (lt_of_lt_of_le hB (m1.trans m3)), mem_annularSector_iff hρ hα', normSq_polarPt, hiff]
  dsimp only
  rw [← Real.lt_sqrt hρ.le]
  constructor
  · rintro ⟨h1, -, h3⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, by linarith⟩

/-- The corner `R e(0) = (R, 0)`. -/
theorem corner_R0 (hρ : 0 < ρ) (hρR : ρ < R) (hα : 0 < α) (hα' : α < 2 * π) :
    ∃ (e : Plane ≃ᵃⁱ[ℝ] Plane) (φ : ℝ → ℝ) (L : ℝ≥0) (r : ℝ),
      LipschitzWith L φ ∧ 0 < r ∧
        e '' (toPlane '' annularSector ρ R α ∩ ball (toPlane (polarPt R 0)) r) =
          {y : Plane | φ (y 1) < y 0} ∩ e '' ball (toPlane (polarPt R 0)) r := by
  have hR : 0 < R := by linarith
  obtain ⟨δθ, hδθ, hang⟩ :=
    exists_ball_sectorAngle (ε := min (α / 2) (π / 2)) (r := R) hα' (by linarith)
      ⟨le_rfl, hα.le⟩ (by positivity)
  set x := polarPt R 0
  have hc : (-((3 : ℝ) / 5)) ^ 2 + (4 / 5) ^ 2 = 1 := by norm_num
  have hp : (-(3 / 5)) * x.1 + (4 / 5) * x.2 = -(3 * R / 5) := by
    simp only [x, polarPt_fst, polarPt_snd, cos_zero, sin_zero]
    ring
  have hq : -(4 / 5) * x.1 + (-(3 / 5)) * x.2 = -(4 * R / 5) := by
    simp only [x, polarPt_fst, polarPt_snd, cos_zero, sin_zero]
    ring
  set δ := min δθ (min (R - ρ) (R / 10))
  have m1 := min_le_right δθ (min (R - ρ) (R / 10))
  have m2 := min_le_left (R - ρ) (R / 10)
  have m3 := min_le_right (R - ρ) (R / 10)
  have hδ : 0 < δ := lt_min hδθ (lt_min (by linarith) (by positivity))
  have hrad : (R / 10) ^ 2 + 2 * |-(4 / 5) * x.1 + (-(3 / 5)) * x.2| * (R / 10) ≤
      ((-(3 / 5)) * x.1 + (4 / 5) * x.2) ^ 2 / 2 := by
    rw [hp, hq, abs_neg, abs_of_pos (by positivity)]; nlinarith
  refine corner_chart (k := 3 / 4) hc x (σ := -1) (by norm_num) (by rw [hp]; linarith)
    (by positivity) hrad hδ fun y hy => ?_
  have hyθ := hang y (ball_subset_ball (min_le_left _ _) hy)
  have hyn := abs_norm_sub_lt hy
  rw [sqrt_normSq_polarPt (by linarith), abs_lt] at hyn
  obtain ⟨hA, hB⟩ := chart_bounds hc hδ hy
  have hN : (y 0) ^ 2 + (y 1) ^ 2 ≠ 0 := by
    intro h; rw [h, sqrt_zero] at hyn; linarith
  rw [sub_zero] at hyθ
  have hiff := angle_iff_zero (α := α) (p := (y 0, y 1)) hN hyθ
  have e : y 1 = 4 / 5 * (-(3 / 5) * (y 0 - x.1) + (4 / 5) * (y 1 - x.2)) - 3 / 5 *
      (-(4 / 5) * (y 0 - x.1) + -(3 / 5) * (y 1 - x.2)) := by
    simp only [x, polarPt_fst, polarPt_snd, cos_zero, sin_zero]; ring
  rw
      [← normSq_lt_iff_circleGraph hc x y (by rw [hp]; linarith) hrad
      (lt_of_lt_of_le hA (m1.trans m3))
    (lt_of_lt_of_le hB (m1.trans m3)), mem_annularSector_iff hρ hα', normSq_polarPt, hiff]
  dsimp only
  rw [← Real.sqrt_lt' hR]
  constructor
  · rintro ⟨-, h2, h3⟩; exact ⟨h2, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1, by linarith⟩

/-- The corner `ρ e(α)`. -/
theorem corner_ρα (hρ : 0 < ρ) (hρR : ρ < R) (hα : 0 < α) (hα' : α < 2 * π) :
    ∃ (e : Plane ≃ᵃⁱ[ℝ] Plane) (φ : ℝ → ℝ) (L : ℝ≥0) (r : ℝ),
      LipschitzWith L φ ∧ 0 < r ∧
        e '' (toPlane '' annularSector ρ R α ∩ ball (toPlane (polarPt ρ α)) r) =
          {y : Plane | φ (y 1) < y 0} ∩ e '' ball (toPlane (polarPt ρ α)) r := by
  have hR : 0 < R := by linarith
  obtain ⟨δθ, hδθ, hang⟩ :=
    exists_ball_sectorAngle (ε := min (α / 2) (π / 2)) (r := ρ) hα' (by linarith)
      ⟨hα.le, le_rfl⟩ (by positivity)
  set x := polarPt ρ α
  have hc : (3 / 5 * cos α + 4 / 5 * sin α) ^ 2 + (3 / 5 * sin α - 4 / 5 * cos α) ^ 2 = 1 := by
    linear_combination sin_sq_add_cos_sq α
  have hp : (3 / 5 * cos α + 4 / 5 * sin α) * x.1 + (3 / 5 * sin α - 4 / 5 * cos α) * x.2 = 3 * ρ /
      5 := by
    simp only [x, polarPt_fst, polarPt_snd]
    linear_combination (3 * ρ / 5) * sin_sq_add_cos_sq α
  have hq : -(3 / 5 * sin α - 4 / 5 * cos α) * x.1 + (3 / 5 * cos α + 4 / 5 * sin α) * x.2 = 4 * ρ /
      5 := by
    simp only [x, polarPt_fst, polarPt_snd]
    linear_combination (4 * ρ / 5) * sin_sq_add_cos_sq α
  set δ := min δθ (min (R - ρ) (ρ / 10))
  have m1 := min_le_right δθ (min (R - ρ) (ρ / 10))
  have m2 := min_le_left (R - ρ) (ρ / 10)
  have m3 := min_le_right (R - ρ) (ρ / 10)
  have hδ : 0 < δ := lt_min hδθ (lt_min (by linarith) (by positivity))
  have hrad : (ρ / 10) ^ 2 + 2 * |-(3 / 5 * sin α - 4 / 5 * cos α) * x.1 +
      (3 / 5 * cos α + 4 / 5 * sin α) * x.2| * (ρ / 10) ≤
      ((3 / 5 * cos α + 4 / 5 * sin α) * x.1 + (3 / 5 * sin α - 4 / 5 * cos α) * x.2) ^ 2 / 2 := by
    rw [hp, hq, abs_of_pos (by positivity)]; nlinarith
  refine corner_chart (k := 3 / 4) hc x (σ := 1) (by norm_num) (by rw [hp]; positivity)
    (by positivity) hrad hδ fun y hy => ?_
  have hyθ := hang y (ball_subset_ball (min_le_left _ _) hy)
  have hyn := abs_norm_sub_lt hy
  rw [sqrt_normSq_polarPt (by linarith), abs_lt] at hyn
  obtain ⟨hA, hB⟩ := chart_bounds hc hδ hy
  have hN : (y 0) ^ 2 + (y 1) ^ 2 ≠ 0 := by
    intro h; rw [h, sqrt_zero] at hyn; linarith
  have hiff := angle_iff_alpha (α := α) (p := (y 0, y 1)) hN hyθ
  have e : sin α * y 0 - cos α * y 1 = 4 / 5 *
      ((3 / 5 * cos α + 4 / 5 * sin α) * (y 0 - x.1) + (3 / 5 * sin α - 4 / 5 * cos α) *
      (y 1 - x.2)) - 3 / 5 *
      (-(3 / 5 * sin α - 4 / 5 * cos α) * (y 0 - x.1) + (3 / 5 * cos α + 4 / 5 * sin α) *
      (y 1 - x.2)) := by
    simp only [x, polarPt_fst, polarPt_snd]; ring
  rw
      [← lt_normSq_iff_circleGraph hc x y (by rw [hp]; linarith) hrad
      (lt_of_lt_of_le hA (m1.trans m3))
    (lt_of_lt_of_le hB (m1.trans m3)), mem_annularSector_iff hρ hα', normSq_polarPt, hiff]
  dsimp only
  rw [← Real.lt_sqrt hρ.le]
  constructor
  · rintro ⟨h1, -, h3⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, by linarith⟩

/-- The corner `R e(α)`. -/
theorem corner_Rα (hρ : 0 < ρ) (hρR : ρ < R) (hα : 0 < α) (hα' : α < 2 * π) :
    ∃ (e : Plane ≃ᵃⁱ[ℝ] Plane) (φ : ℝ → ℝ) (L : ℝ≥0) (r : ℝ),
      LipschitzWith L φ ∧ 0 < r ∧
        e '' (toPlane '' annularSector ρ R α ∩ ball (toPlane (polarPt R α)) r) =
          {y : Plane | φ (y 1) < y 0} ∩ e '' ball (toPlane (polarPt R α)) r := by
  have hR : 0 < R := by linarith
  obtain ⟨δθ, hδθ, hang⟩ :=
    exists_ball_sectorAngle (ε := min (α / 2) (π / 2)) (r := R) hα' (by linarith)
      ⟨hα.le, le_rfl⟩ (by positivity)
  set x := polarPt R α
  have hc : (-(3 / 5) * cos α + 4 / 5 * sin α) ^ 2 + (-(3 / 5) * sin α - 4 / 5 * cos α) ^ 2 =
      1 := by linear_combination sin_sq_add_cos_sq α
  have hp : (-(3 / 5) * cos α + 4 / 5 * sin α) * x.1 + (-(3 / 5) * sin α - 4 / 5 * cos α) * x.2 =
      -(3 * R / 5) := by
    simp only [x, polarPt_fst, polarPt_snd]
    linear_combination (-(3 * R / 5)) * sin_sq_add_cos_sq α
  have hq : -(-(3 / 5) * sin α - 4 / 5 * cos α) * x.1 + (-(3 / 5) * cos α + 4 / 5 * sin α) * x.2 =
      4 * R / 5 := by
    simp only [x, polarPt_fst, polarPt_snd]
    linear_combination (4 * R / 5) * sin_sq_add_cos_sq α
  set δ := min δθ (min (R - ρ) (R / 10))
  have m1 := min_le_right δθ (min (R - ρ) (R / 10))
  have m2 := min_le_left (R - ρ) (R / 10)
  have m3 := min_le_right (R - ρ) (R / 10)
  have hδ : 0 < δ := lt_min hδθ (lt_min (by linarith) (by positivity))
  have hrad : (R / 10) ^ 2 + 2 * |-(-(3 / 5) * sin α - 4 / 5 * cos α) * x.1 +
      (-(3 / 5) * cos α + 4 / 5 * sin α) * x.2| * (R / 10) ≤
      ((-(3 / 5) * cos α + 4 / 5 * sin α) * x.1 + (-(3 / 5) * sin α - 4 / 5 * cos α) * x.2) ^ 2 /
          2 := by
    rw [hp, hq, abs_of_pos (by positivity)]; nlinarith
  refine corner_chart (k := -(3 / 4)) hc x (σ := -1) (by norm_num) (by rw [hp]; linarith)
    (by positivity) hrad hδ fun y hy => ?_
  have hyθ := hang y (ball_subset_ball (min_le_left _ _) hy)
  have hyn := abs_norm_sub_lt hy
  rw [sqrt_normSq_polarPt (by linarith), abs_lt] at hyn
  obtain ⟨hA, hB⟩ := chart_bounds hc hδ hy
  have hN : (y 0) ^ 2 + (y 1) ^ 2 ≠ 0 := by
    intro h; rw [h, sqrt_zero] at hyn; linarith
  have hiff := angle_iff_alpha (α := α) (p := (y 0, y 1)) hN hyθ
  have e : sin α * y 0 - cos α * y 1 = 4 / 5 *
      ((-(3 / 5) * cos α + 4 / 5 * sin α) * (y 0 - x.1) + (-(3 / 5) * sin α - 4 / 5 * cos α) *
      (y 1 - x.2)) + 3 / 5 *
      (-(-(3 / 5) * sin α - 4 / 5 * cos α) * (y 0 - x.1) + (-(3 / 5) * cos α + 4 / 5 * sin α) *
      (y 1 - x.2)) := by
    simp only [x, polarPt_fst, polarPt_snd]; ring
  rw
      [← normSq_lt_iff_circleGraph hc x y (by rw [hp]; linarith) hrad
      (lt_of_lt_of_le hA (m1.trans m3))
    (lt_of_lt_of_le hB (m1.trans m3)), mem_annularSector_iff hρ hα', normSq_polarPt, hiff]
  dsimp only
  rw [← Real.sqrt_lt' hR]
  constructor
  · rintro ⟨-, h2, h3⟩; exact ⟨h2, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1, by linarith⟩

end Examples

end CrowdCollision
