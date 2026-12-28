/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.SmoothClasses
import Papers.AshrafyanGomes2026.PlaneCharts
import Papers.AshrafyanGomes2026.KernelDisk
import Papers.AshrafyanGomes2026.Square

/-! # Proposition 6.3: every `ψ_a` minimizes on the unit square

The minimality claim of Proposition 6.3 of `main_lipschitz_final.tex` (lines 2430–2470): for
`0 ≤ a ≤ π⁻²`, `ψ_a = xy + a sin(πx) sin(πy)` lies in the admissible classes of the lifting `xy`
and minimizes `J` on `𝒜` and `𝒥` on `ℬ`, with value `2/π`. The paper applies Proposition 5.8 with
the constant field `Z = (1, 0)`: `|Z| = 1`, the interior equation holds trivially, the boundary
condition `2 Z₁ ν₁ ν₂ + Z₂ (ν₁² - ν₂²) = 0` reduces to `ν₁ ν₂ = 0`, true on each side, and
`Z · TD²ψ_a = |TD²ψ_a|` since `TD²ψ_a = (2 + 2aπ² cos(πx) cos(πy), 0)` has positive first entry.

Here:
* `memW110_sin_mul_sin`: `ψ_a - xy = a sin(πx) sin(πy)` is in `W^{1,1}_0` of the square, by the
  cutoffs `kₙ(x) kₙ(y)`, `kₙ(s) = χ(-(n+1) s(1-s))`, since `|sin(πs)| ≤ 2π s(1-s)`;
* `hasLipschitzBoundary_unitSquare`: flat charts on the sides, and at the corners the charts
  rotated by `(3/5, 4/5)` with graph `t ↦ max(4t/3, -3t/4)`;
* `ae_normal_square`: `ν₁ ν₂ = 0` at arclength-almost every boundary point, off the corners;
* `squareFamily_isMin`: the target. -/

noncomputable section

namespace CrowdCollision

namespace Examples

open Real Set MeasureTheory Filter Topology Metric Coerc
open scoped ENNReal NNReal ContDiff

/-! ### The zero trace of `a sin(πx) sin(πy)` -/

theorem abs_sin_pi_mul_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |sin (π * s)| ≤ 2 * π * (s * (1 - s)) := by
  obtain ⟨h0, h1⟩ := hs
  have hpi := pi_pos
  have hnn : 0 ≤ sin (π * s) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
  rw [abs_of_nonneg hnn]
  have ha : sin (π * s) ≤ π * s := sin_le (by positivity)
  have hb : sin (π * s) ≤ π * (1 - s) := by
    rw [← sin_pi_sub, show π - π * s = π * (1 - s) by ring]
    exact sin_le (by nlinarith)
  rcases le_total s (1 / 2) with h | h
  · nlinarith
  · nlinarith

/-- The one-variable cutoffs `kₙ(s) = χ(-(n+1) s(1-s))`. -/
def sqCut (n : ℕ) (s : ℝ) : ℝ := cutoff (-((n : ℝ) + 1) * (s * (1 - s)))

theorem contDiff_sqCut (n : ℕ) : ContDiff ℝ ∞ (sqCut n) :=
  contDiff_cutoff.comp (by fun_prop)

theorem sqCut_nonneg (n : ℕ) (s : ℝ) : 0 ≤ sqCut n s := cutoff_nonneg _

theorem sqCut_le_one (n : ℕ) (s : ℝ) : sqCut n s ≤ 1 := cutoff_le_one _

theorem sqCut_eq_zero {n : ℕ} {s : ℝ} (h : ((n : ℝ) + 1) * (s * (1 - s)) ≤ 1) :
    sqCut n s = 0 :=
  cutoff_eq_zero (by rw [neg_mul]; linarith)

theorem sqCut_eq_one {n : ℕ} {s : ℝ} (h : 2 ≤ ((n : ℝ) + 1) * (s * (1 - s))) :
    sqCut n s = 1 :=
  cutoff_eq_one (by rw [neg_mul]; linarith)

theorem hasDerivAt_sqCut (n : ℕ) (s : ℝ) :
    HasDerivAt (sqCut n)
      (deriv cutoff (-((n : ℝ) + 1) * (s * (1 - s))) * (-((n : ℝ) + 1) * (1 - 2 * s))) s := by
  have hcd : Differentiable ℝ cutoff := contDiff_cutoff.differentiable (by simp)
  have hg : HasDerivAt (fun s : ℝ => -((n : ℝ) + 1) * (s * (1 - s)))
      (-((n : ℝ) + 1) * (1 - 2 * s)) s := by
    have := ((hasDerivAt_id' s).mul ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s))).const_mul
      (-((n : ℝ) + 1))
    exact this.congr_deriv (by simp only [Pi.sub_apply]; ring)
  exact (hcd _).hasDerivAt.comp s hg

/-- `|sin(πs) kₙ'(s)| ≤ 2πC` on `(0, 1)`, with `C` the bound of `|s χ'(s)|`. -/
theorem abs_sin_mul_deriv_sqCut_le {C : ℝ} (hC : ∀ s, |s * deriv cutoff s| ≤ C) (n : ℕ)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    |sin (π * s) * deriv (sqCut n) s| ≤ 2 * π * C := by
  rw [(hasDerivAt_sqCut n s).deriv]
  set w := -((n : ℝ) + 1) * (s * (1 - s))
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hg : 0 < s * (1 - s) := mul_pos hs.1 (by linarith [hs.2])
  have hsin := abs_sin_pi_mul_le (Ioo_subset_Icc_self hs)
  have h12 : |1 - 2 * s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have e : |sin (π * s) * (deriv cutoff w * (-((n : ℝ) + 1) * (1 - 2 * s)))| =
      |sin (π * s)| * |deriv cutoff w| * (((n : ℝ) + 1) * |1 - 2 * s|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hn]
    ring
  have e2 : |w * deriv cutoff w| = ((n : ℝ) + 1) * (s * (1 - s)) * |deriv cutoff w| := by
    rw [abs_mul, show w = -(((n : ℝ) + 1) * (s * (1 - s))) by simp only [w]; ring, abs_neg,
      abs_of_pos (by positivity)]
  rw [e]
  calc |sin (π * s)| * |deriv cutoff w| * (((n : ℝ) + 1) * |1 - 2 * s|)
      ≤ 2 * π * (s * (1 - s)) * |deriv cutoff w| * (((n : ℝ) + 1) * 1) := by gcongr
    _ = 2 * π * (((n : ℝ) + 1) * (s * (1 - s)) * |deriv cutoff w|) := by ring
    _ ≤ 2 * π * C := by rw [← e2]; gcongr; exact hC w

theorem isOpen_unitSquare : IsOpen unitSquare := isOpen_Ioo.prod isOpen_Ioo

theorem isBounded_unitSquare : Bornology.IsBounded unitSquare :=
  (Metric.isBounded_Ioo (0 : ℝ) 1).prod (Metric.isBounded_Ioo (0 : ℝ) 1)

theorem mem_Ioo_of_pos {s : ℝ} (h : 0 < s * (1 - s)) : s ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · by_contra h'
    have := not_lt.mp h'
    nlinarith
  · by_contra h'
    have := not_lt.mp h'
    nlinarith

/-- `a sin(πx) sin(πy) ∈ W^{1,1}_0` of the unit square. -/
theorem memW110_sin_mul_sin (a : ℝ) :
    MemW110 unitSquare (fun p => a * sin (π * p.1) * sin (π * p.2)) := by
  obtain ⟨C, hC⟩ := exists_bound_mul_deriv_cutoff
  have hk := contDiff_sqCut
  have hkd : ∀ n, Differentiable ℝ (sqCut n) := fun n => (hk n).differentiable (by simp)
  set η : ℕ → ℝ × ℝ → ℝ := fun n p => sqCut n p.1 * sqCut n p.2 with hηdef
  have hηc : ∀ n, ContDiff ℝ ∞ (η n) := fun n =>
    ((hk n).comp contDiff_fst).mul ((hk n).comp contDiff_snd)
  have hη : ∀ n, IsTestFn unitSquare (η n) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set K := {p : ℝ × ℝ | 1 ≤ ((n : ℝ) + 1) * (p.1 * (1 - p.1)) ∧
      1 ≤ ((n : ℝ) + 1) * (p.2 * (1 - p.2))}
    have hKc : IsClosed K :=
      (isClosed_le (g := fun p : ℝ × ℝ => ((n : ℝ) + 1) * (p.1 * (1 - p.1))) continuous_const
        (by fun_prop)).inter
        (isClosed_le (g := fun p : ℝ × ℝ => ((n : ℝ) + 1) * (p.2 * (1 - p.2))) continuous_const
        (by fun_prop))
    have hKΩ : K ⊆ unitSquare := by
      intro p hp
      refine ⟨mem_Ioo_of_pos ?_, mem_Ioo_of_pos ?_⟩
      · by_contra h'; have := not_lt.mp h'; nlinarith [hp.1]
      · by_contra h'; have := not_lt.mp h'; nlinarith [hp.2]
    have hsupp : tsupport (η n) ⊆ K := by
      refine closure_minimal (fun p hp => ?_) hKc
      by_contra hpK
      apply hp
      simp only [K, mem_ofPred_eq, not_and_or, not_le] at hpK
      rcases hpK with h | h
      · simp only [η, sqCut_eq_zero h.le, zero_mul]
      · simp only [η, sqCut_eq_zero h.le, mul_zero]
    refine ⟨hηc n, ?_, hsupp.trans hKΩ⟩
    exact isCompact_of_isClosed_isBounded (isClosed_tsupport _)
      (isBounded_unitSquare.subset (hsupp.trans hKΩ))
  have hdx : ∀ n p, dx (η n) p = deriv (sqCut n) p.1 * sqCut n p.2 := fun n p =>
    dx_eq ((hηc n).differentiable (by simp) p) ((hkd n p.1).hasDerivAt.mul_const (sqCut n p.2))
  have hdy : ∀ n p, dy (η n) p = sqCut n p.1 * deriv (sqCut n) p.2 := fun n p =>
    dy_eq ((hηc n).differentiable (by simp) p) ((hkd n p.2).hasDerivAt.const_mul (sqCut n p.1))
  have hk1 : ∀ n s, |sqCut n s| ≤ 1 := fun n s =>
    abs_le.mpr ⟨by linarith [sqCut_nonneg n s], sqCut_le_one n s⟩
  have hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ => a * sin (π * p.1) * sin (π * p.2)) := by fun_prop
  refine memW110_of_cutoffs isOpen_unitSquare isBounded_unitSquare hu hη
    (fun n p => ⟨mul_nonneg (sqCut_nonneg n _) (sqCut_nonneg n _),
      by nlinarith [sqCut_le_one n p.1, sqCut_nonneg n p.1, sqCut_nonneg n p.2,
        sqCut_le_one n p.2]⟩) ?_
    (B := |a| * (2 * π * C)) (fun n p hp => ⟨?_, ?_⟩)
  · intro p hp
    have g1 : 0 < p.1 * (1 - p.1) := mul_pos hp.1.1 (by linarith [hp.1.2])
    have g2 : 0 < p.2 * (1 - p.2) := mul_pos hp.2.1 (by linarith [hp.2.2])
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / (p.1 * (1 - p.1)) + 2 / (p.2 * (1 - p.2)))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
    have d1 : 0 ≤ 2 / (p.1 * (1 - p.1)) := by positivity
    have d2 : 0 ≤ 2 / (p.2 * (1 - p.2)) := by positivity
    have l1 : 2 < ((n : ℝ) + 1) * (p.1 * (1 - p.1)) := by
      rw [← div_lt_iff₀ g1]; linarith
    have l2 : 2 < ((n : ℝ) + 1) * (p.2 * (1 - p.2)) := by
      rw [← div_lt_iff₀ g2]; linarith
    have hopen : IsOpen {q : ℝ × ℝ | 2 < ((n : ℝ) + 1) * (q.1 * (1 - q.1)) ∧
        2 < ((n : ℝ) + 1) * (q.2 * (1 - q.2))} :=
      (isOpen_lt (g := fun q : ℝ × ℝ => ((n : ℝ) + 1) * (q.1 * (1 - q.1))) continuous_const
        (by fun_prop)).inter
        (isOpen_lt (g := fun q : ℝ × ℝ => ((n : ℝ) + 1) * (q.2 * (1 - q.2))) continuous_const
        (by fun_prop))
    filter_upwards [hopen.mem_nhds ⟨l1, l2⟩] with q hq
    simp only [η, sqCut_eq_one hq.1.le, sqCut_eq_one hq.2.le, mul_one]
  · rw [hdx]
    have e : a * sin (π * p.1) * sin (π * p.2) * (deriv (sqCut n) p.1 * sqCut n p.2) =
        (a * sin (π * p.2) * sqCut n p.2) * (sin (π * p.1) * deriv (sqCut n) p.1) := by ring
    rw [e, abs_mul, abs_mul, abs_mul]
    have hX := abs_sin_mul_deriv_sqCut_le hC n hp.1
    calc |a| * |sin (π * p.2)| * |sqCut n p.2| * |sin (π * p.1) * deriv (sqCut n) p.1|
        ≤ |a| * 1 * 1 * (2 * π * C) := by
          gcongr
          · exact abs_sin_le_one _
          · exact hk1 n _
      _ = |a| * (2 * π * C) := by ring
  · rw [hdy]
    have e : a * sin (π * p.1) * sin (π * p.2) * (sqCut n p.1 * deriv (sqCut n) p.2) =
        (a * sin (π * p.1) * sqCut n p.1) * (sin (π * p.2) * deriv (sqCut n) p.2) := by ring
    rw [e, abs_mul, abs_mul, abs_mul]
    have hX := abs_sin_mul_deriv_sqCut_le hC n hp.2
    calc |a| * |sin (π * p.1)| * |sqCut n p.1| * |sin (π * p.2) * deriv (sqCut n) p.2|
        ≤ |a| * 1 * 1 * (2 * π * C) := by
          gcongr
          · exact abs_sin_le_one _
          · exact hk1 n _
      _ = |a| * (2 * π * C) := by ring

/-! ### Charts of the square -/

/-- The four corners of the unit square. -/
def squareCorners : Set (ℝ × ℝ) := {(0, 0), (1, 0), (0, 1), (1, 1)}

theorem frontier_unitSquare {x : ℝ × ℝ} (hx : x ∈ frontier unitSquare) :
    (0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1) ∧ (x.1 = 0 ∨ x.1 = 1 ∨ x.2 = 0 ∨ x.2 = 1) := by
  rw [unitSquare, frontier_prod_eq, closure_Ioo zero_ne_one, frontier_Ioo zero_lt_one] at hx
  rcases hx with ⟨⟨h1, h1'⟩, h2⟩ | ⟨h1, ⟨h2, h2'⟩⟩
  · simp only [mem_insert_iff, mem_singleton_iff] at h2
    rcases h2 with h2 | h2
    · exact ⟨⟨h1, h1', by linarith, by linarith⟩, by tauto⟩
    · exact ⟨⟨h1, h1', by linarith, by linarith⟩, by tauto⟩
  · simp only [mem_insert_iff, mem_singleton_iff] at h1
    rcases h1 with h1 | h1
    · exact ⟨⟨by linarith, by linarith, h2, h2'⟩, by tauto⟩
    · exact ⟨⟨by linarith, by linarith, h2, h2'⟩, by tauto⟩

theorem near_bounds {x : ℝ × ℝ} {r : ℝ} (hr : 0 < r) {y : Plane}
    (hy : y ∈ ball (toPlane x) r) : |y 0 - x.1| < r ∧ |y 1 - x.2| < r := by
  rw [mem_ball_toPlane hr] at hy
  exact ⟨abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (y 1 - x.2)]) hr.le,
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (y 0 - x.1)]) hr.le⟩

/-- At a boundary point off the corners, the square is a half-plane `(c, s) · (y - x) > 0` near
the point, with `(c, s)` an axis direction. -/
theorem side_data {x : ℝ × ℝ} (hx : x ∈ frontier unitSquare) (hxc : x ∉ squareCorners) :
    ∃ c s r : ℝ, c ^ 2 + s ^ 2 = 1 ∧ c * s = 0 ∧ 0 < r ∧
      ∀ y ∈ ball (toPlane x) r,
        ((y 0, y 1) ∈ unitSquare ↔ 0 < c * (y 0 - x.1) + s * (y 1 - x.2)) := by
  obtain ⟨⟨a0, a1, b0, b1⟩, h⟩ := frontier_unitSquare hx
  have hne : ∀ u v : ℝ, (u, v) ∈ squareCorners → ¬ (x.1 = u ∧ x.2 = v) := fun u v huv h =>
    hxc (by rw [show x = (u, v) from Prod.ext h.1 h.2]; exact huv)
  have c00 := hne 0 0 (by simp [squareCorners])
  have c10 := hne 1 0 (by simp [squareCorners])
  have c01 := hne 0 1 (by simp [squareCorners])
  have c11 := hne 1 1 (by simp [squareCorners])
  rcases h with h | h | h | h
  · have l0 : 0 < x.2 := lt_of_le_of_ne b0 (fun h' => c00 ⟨h, h'.symm⟩)
    have l1 : x.2 < 1 := lt_of_le_of_ne b1 (fun h' => c01 ⟨h, h'⟩)
    have hr : 0 < min x.2 (1 - x.2) := lt_min l0 (by linarith)
    refine ⟨1, 0, _, by norm_num, by norm_num, hr, fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := near_bounds hr hy
    rw [abs_lt] at h1 h2
    have m1 := min_le_left x.2 (1 - x.2)
    have m2 := min_le_right x.2 (1 - x.2)
    simp only [unitSquare, mem_prod, mem_Ioo]
    constructor
    · rintro ⟨⟨_, _⟩, _, _⟩; linarith
    · intro; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · have l0 : 0 < x.2 := lt_of_le_of_ne b0 (fun h' => c10 ⟨h, h'.symm⟩)
    have l1 : x.2 < 1 := lt_of_le_of_ne b1 (fun h' => c11 ⟨h, h'⟩)
    have hr : 0 < min x.2 (1 - x.2) := lt_min l0 (by linarith)
    refine ⟨-1, 0, _, by norm_num, by norm_num, hr, fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := near_bounds hr hy
    rw [abs_lt] at h1 h2
    have m1 := min_le_left x.2 (1 - x.2)
    have m2 := min_le_right x.2 (1 - x.2)
    simp only [unitSquare, mem_prod, mem_Ioo]
    constructor
    · rintro ⟨⟨_, _⟩, _, _⟩; linarith
    · intro; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · have l0 : 0 < x.1 := lt_of_le_of_ne a0 (fun h' => c00 ⟨h'.symm, h⟩)
    have l1 : x.1 < 1 := lt_of_le_of_ne a1 (fun h' => c10 ⟨h', h⟩)
    have hr : 0 < min x.1 (1 - x.1) := lt_min l0 (by linarith)
    refine ⟨0, 1, _, by norm_num, by norm_num, hr, fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := near_bounds hr hy
    rw [abs_lt] at h1 h2
    have m1 := min_le_left x.1 (1 - x.1)
    have m2 := min_le_right x.1 (1 - x.1)
    simp only [unitSquare, mem_prod, mem_Ioo]
    constructor
    · rintro ⟨⟨_, _⟩, _, _⟩; linarith
    · intro; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · have l0 : 0 < x.1 := lt_of_le_of_ne a0 (fun h' => c01 ⟨h'.symm, h⟩)
    have l1 : x.1 < 1 := lt_of_le_of_ne a1 (fun h' => c11 ⟨h', h⟩)
    have hr : 0 < min x.1 (1 - x.1) := lt_min l0 (by linarith)
    refine ⟨0, -1, _, by norm_num, by norm_num, hr, fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := near_bounds hr hy
    rw [abs_lt] at h1 h2
    have m1 := min_le_left x.1 (1 - x.1)
    have m2 := min_le_right x.1 (1 - x.1)
    simp only [unitSquare, mem_prod, mem_Ioo]
    constructor
    · rintro ⟨⟨_, _⟩, _, _⟩; linarith
    · intro; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem lipschitzWith_max_mul (k₁ k₂ : ℝ) (h₁ : |k₁| ≤ 2) (h₂ : |k₂| ≤ 2) :
    LipschitzWith 2 (fun t : ℝ => max (k₁ * t) (k₂ * t)) :=
  LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.dist_eq, Real.dist_eq]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [← mul_sub, abs_mul]; push_cast; gcongr
    · rw [← mul_sub, abs_mul]; push_cast; gcongr

/-- A corner chart: rotate by `(c, s)` and take the graph of `t ↦ max(k₁ t, k₂ t)`. -/
theorem corner_fit {x : ℝ × ℝ} (c s k₁ k₂ : ℝ) (hc : c ^ 2 + s ^ 2 = 1) (h₁ : |k₁| ≤ 2)
    (h₂ : |k₂| ≤ 2)
    (h : ∀ y ∈ ball (toPlane x) 1, ((y 0, y 1) ∈ unitSquare ↔
      max (k₁ * (-s * (y 0 - x.1) + c * (y 1 - x.2))) (k₂ * (-s * (y 0 - x.1) + c * (y 1 - x.2)))
        < c * (y 0 - x.1) + s * (y 1 - x.2))) :
    ∃ (e : Plane ≃ᵃⁱ[ℝ] Plane) (φ : ℝ → ℝ) (L : ℝ≥0) (r : ℝ),
      LipschitzWith L φ ∧ 0 < r ∧
        e '' (toPlane '' unitSquare ∩ ball (toPlane x) r) =
          {y : Plane | φ (y 1) < y 0} ∩ e '' ball (toPlane x) r :=
  ⟨chartE c s hc x, fun t => max (k₁ * t) (k₂ * t), 2, 1, lipschitzWith_max_mul k₁ k₂ h₁ h₂,
    one_pos, image_chartE_eq (Ω := unitSquare) (chartE c s hc x)
      (fun t => max (k₁ * t) (k₂ * t)) x 1 fun y hy => by
      simp only [chartE_apply_zero, chartE_apply_one]; exact h y hy⟩

theorem corner_data {x : ℝ × ℝ} (hx : x ∈ squareCorners) :
    ∃ (e : Plane ≃ᵃⁱ[ℝ] Plane) (φ : ℝ → ℝ) (L : ℝ≥0) (r : ℝ),
      LipschitzWith L φ ∧ 0 < r ∧
        e '' (toPlane '' unitSquare ∩ ball (toPlane x) r) =
          {y : Plane | φ (y 1) < y 0} ∩ e '' ball (toPlane x) r := by
  have k1 : |(4 / 3 : ℝ)| ≤ 2 := by rw [abs_of_pos (by norm_num)]; norm_num
  have k2 : |(-3 / 4 : ℝ)| ≤ 2 := by rw [abs_of_neg (by norm_num)]; norm_num
  have k3 : |(-4 / 3 : ℝ)| ≤ 2 := by rw [abs_of_neg (by norm_num)]; norm_num
  have k4 : |(3 / 4 : ℝ)| ≤ 2 := by rw [abs_of_pos (by norm_num)]; norm_num
  simp only [squareCorners, mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with hx | hx | hx | hx <;> obtain ⟨hx1, hx2⟩ := Prod.ext_iff.mp hx <;>
    simp only at hx1 hx2
  · refine corner_fit (3 / 5) (4 / 5) (4 / 3) (-3 / 4) (by norm_num) k1 k2 fun y hy => ?_
    obtain ⟨h1, h2⟩ := near_bounds one_pos hy
    rw [abs_lt] at h1 h2
    simp only [unitSquare, mem_prod, mem_Ioo, max_lt_iff]
    constructor
    · rintro ⟨⟨_, _⟩, _, _⟩; constructor <;> linarith
    · rintro ⟨_, _⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · refine corner_fit (-3 / 5) (4 / 5) (-4 / 3) (3 / 4) (by norm_num) k3 k4 fun y hy => ?_
    obtain ⟨h1, h2⟩ := near_bounds one_pos hy
    rw [abs_lt] at h1 h2
    simp only [unitSquare, mem_prod, mem_Ioo, max_lt_iff]
    constructor
    · rintro ⟨⟨_, _⟩, _, _⟩; constructor <;> linarith
    · rintro ⟨_, _⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · refine corner_fit (3 / 5) (-4 / 5) (-4 / 3) (3 / 4) (by norm_num) k3 k4 fun y hy => ?_
    obtain ⟨h1, h2⟩ := near_bounds one_pos hy
    rw [abs_lt] at h1 h2
    simp only [unitSquare, mem_prod, mem_Ioo, max_lt_iff]
    constructor
    · rintro ⟨⟨_, _⟩, _, _⟩; constructor <;> linarith
    · rintro ⟨_, _⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · refine corner_fit (-3 / 5) (-4 / 5) (4 / 3) (-3 / 4) (by norm_num) k1 k2 fun y hy => ?_
    obtain ⟨h1, h2⟩ := near_bounds one_pos hy
    rw [abs_lt] at h1 h2
    simp only [unitSquare, mem_prod, mem_Ioo, max_lt_iff]
    constructor
    · rintro ⟨⟨_, _⟩, _, _⟩; constructor <;> linarith
    · rintro ⟨_, _⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The unit square has Lipschitz boundary. -/
theorem hasLipschitzBoundary_unitSquare : HasLipschitzBoundary unitSquare := by
  intro x hx
  by_cases hxc : x ∈ squareCorners
  · exact corner_data hxc
  · obtain ⟨c, s, r, hc, -, hr, hmem⟩ := side_data hx hxc
    refine ⟨chartE c s hc x, fun _ => 0, 0, r, LipschitzWith.const 0, hr,
      image_chartE_eq (Ω := unitSquare) (chartE c s hc x) (fun _ => 0) x r fun y hy => ?_⟩
    simp only [chartE_apply_zero]
    exact hmem y hy

/-- Off the corners, an outward normal of the square is `±e₁` or `±e₂`: `ν₁ ν₂ = 0` at
arclength-almost every boundary point. -/
theorem ae_normal_square {ν : Plane → Plane} (hν : IsOutwardNormal unitSquare ν) :
    ∀ᵐ y ∂(arclength.restrict (frontier (toPlane '' unitSquare))), ν y 0 * ν y 1 = 0 := by
  have hfr : frontier (toPlane '' unitSquare) = toPlane '' frontier unitSquare := by
    have hΩ' : toPlane '' unitSquare = toPlaneCE.toHomeomorph '' unitSquare := rfl
    rw [hΩ', ← toPlaneCE.toHomeomorph.image_frontier]
    rfl
  refine ae_of_local isClosed_frontier.measurableSet
    ((show squareCorners.Finite by simp [squareCorners]).image toPlane) fun y hy hyN => ?_
  rw [hfr] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hxc : x ∉ squareCorners := fun h => hyN ⟨x, h, rfl⟩
  obtain ⟨c, s, r, hc, hcs, hr, hmem⟩ := side_data hx hxc
  have hfit := image_chartE_eq (Ω := unitSquare) (chartE c s hc x) (fun _ => 0) x r
    fun y hy => by simp only [chartE_apply_zero]; exact hmem y hy
  refine ⟨ball (toPlane x) r, ball_mem_nhds _ hr, ?_⟩
  filter_upwards [hν.2 _ _ 0 r x (LipschitzWith.const 0) hr hfit] with z hz hzb
  rw [hz hzb, chartNormal_chartE]
  have := mul_eq_zero.mp hcs
  simp
  tauto

end Examples

open Examples Real Set MeasureTheory Filter Topology Metric Coerc
open scoped ContDiff ENNReal

/-- **Proposition 6.3, minimality** (lines 2430–2470). For `0 ≤ a ≤ π⁻²`, `ψ_a` lies in the
admissible classes `𝒜` and `ℬ` of the lifting `xy` on the unit square, minimizes `J` on `𝒜` and
`𝒥` on `ℬ`, and both minima equal `2/π`: Proposition 5.8 with `Z = (1, 0)`. -/
theorem squareFamily_isMin {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ (π ^ 2)⁻¹) :
    squareFamily a ∈ classA unitSquare (fun p => p.1 * p.2) ∧
    squareFamily a ∈ classB unitSquare (fun p => p.1 * p.2) ∧
    (∀ χ ∈ classA unitSquare (fun p => p.1 * p.2),
      energyA unitSquare (squareFamily a) ≤ energyA unitSquare χ) ∧
    (∀ χ ∈ classB unitSquare (fun p => p.1 * p.2),
      energyB unitSquare (squareFamily a) ≤ energyB unitSquare χ) ∧
    energyA unitSquare (squareFamily a) = 2 / π ∧
    energyB unitSquare (squareFamily a) = ENNReal.ofReal (2 / π) := by
  have hΩ := isOpen_unitSquare
  have hb := isBounded_unitSquare
  have hsm : ContDiff ℝ ∞ (squareFamily a) := by unfold squareFamily; fun_prop
  obtain ⟨hW, hd, hE⟩ := smooth_mem hΩ hb isOpen_univ (subset_univ _) hsm.contDiffOn
  have htr : MemW110 unitSquare (fun p => squareFamily a p - p.1 * p.2) := by
    have e : (fun p : ℝ × ℝ => squareFamily a p - p.1 * p.2) =
        fun p => a * sin (π * p.1) * sin (π * p.2) := by
      funext p; simp only [squareFamily]; ring
    rw [e]
    exact memW110_sin_mul_sin a
  have hA : squareFamily a ∈ classA unitSquare (fun p => p.1 * p.2) := ⟨hW, ⟨_, _, hd⟩, htr⟩
  have hEv : energyA unitSquare (squareFamily a) = 2 / π := by
    rw [hE, denseEnergy_squareFamily ha₀ ha₁]
  obtain ⟨ν, hν⟩ := exists_isOutwardNormal hΩ hb hasLipschitzBoundary_unitSquare
  have hcal : ∀ p ∈ unitSquare, (fun _ => (1 : ℝ)) p * (TD2 (squareFamily a) p).1 +
      (fun _ => (0 : ℝ)) p * (TD2 (squareFamily a) p).2 =
      √((TD2 (squareFamily a) p).1 ^ 2 + (TD2 (squareFamily a) p).2 ^ 2) := by
    intro p hp
    have hpos := TD2_squareFamily_fst_pos ha₀ ha₁ hp
    have h2 : (TD2 (squareFamily a) p).2 = 0 := by rw [TD2_squareFamily]
    rw [h2]
    simp only [one_mul, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    rw [Real.sqrt_sq hpos.le]
  have hdx0 : ∀ c : ℝ, dx (fun _ : ℝ × ℝ => c) = fun _ => 0 := fun c => funext fun p => by
    simp [dx]
  have hdy0 : ∀ c : ℝ, dy (fun _ : ℝ × ℝ => c) = fun _ => 0 := fun c => funext fun p => by
    simp [dy]
  obtain ⟨h1, h2⟩ := calibration_isMin (Z₁ := fun _ => 1) (Z₂ := fun _ => 0) hΩ hb
    hasLipschitzBoundary_unitSquare isOpen_univ (subset_univ _) contDiffOn_const contDiffOn_const
    (fun p _ => by norm_num) (fun p _ => by simp [hdx0, hdy0]) hν
    (by filter_upwards [ae_normal_square hν] with y hy; linear_combination 2 * hy)
    hA hd hcal
  refine ⟨hA, Relaxed.classA_subset_classB hΩ hA, h1, h2, hEv, ?_⟩
  rw [energyB_eq_energyA hΩ hA, hEv]

end CrowdCollision
