/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.PlaneCharts

/-! # Charts along circles, and boundary points of a chart

Tools for the boundary of the annular sector of Proposition 6.1 of `main_lipschitz_final.tex`:
* `frontier_graph`: a boundary point inside a chart lies on the graph;
* `circleGraph p q σ d`: in the chart `chartE c s x`, with `p = (c, s) · x` and
  `q = (-s, c) · x`, the circle `|y| = |x|` is the graph of `B ↦ -p + σ √(p² - B² - 2qB)`
  near `B = 0`; it is clamped to `|B| ≤ d` to be Lipschitz on the whole line
  (`lipschitzWith_circleGraph`), and `normSq_lt_iff_circleGraph` and
  `lt_normSq_iff_circleGraph` say which side of the circle lies above the graph;
* `chartNormal_cross_circleGraph`: the normal of that chart is parallel to the position;
* `chartNormal_dot_flat`: the normal of a flat chart through the origin is orthogonal to the
  position. -/

noncomputable section

namespace CrowdCollision

namespace Examples

open Real Set MeasureTheory Filter Topology Metric Coerc
open scoped ENNReal NNReal

/-! ### Boundary points of a chart -/

/-- A boundary point of `Ω` inside a fitting chart with continuous graph lies on the graph. -/
theorem frontier_graph {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {e : Plane ≃ᵃⁱ[ℝ] Plane}
    {φ : ℝ → ℝ} (hφ : Continuous φ) {x : ℝ × ℝ} {r : ℝ}
    (hfit : e '' (toPlane '' Ω ∩ ball (toPlane x) r) =
      {y : Plane | φ (y 1) < y 0} ∩ e '' ball (toPlane x) r)
    {z : Plane} (hz : z ∈ frontier (toPlane '' Ω)) (hzb : z ∈ ball (toPlane x) r) :
    φ ((e z) 1) = (e z) 0 := by
  have hO : IsOpen (toPlane '' Ω) := toPlaneCE.toHomeomorph.isOpenMap _ hΩ
  rw [hO.frontier_eq] at hz
  obtain ⟨hzc, hzO⟩ := hz
  have hF : Continuous fun w : Plane => (e w) 0 - φ ((e w) 1) :=
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp e.continuous).sub
      (hφ.comp ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp e.continuous))
  apply le_antisymm
  · have hsub : ball (toPlane x) r ∩ toPlane '' Ω ⊆ {w : Plane | 0 ≤ (e w) 0 - φ ((e w) 1)} := by
      intro w hw
      have : e w ∈ e '' (toPlane '' Ω ∩ ball (toPlane x) r) := ⟨w, ⟨hw.2, hw.1⟩, rfl⟩
      rw [hfit] at this
      have h' : φ ((e w) 1) < (e w) 0 := this.1
      change 0 ≤ (e w) 0 - φ ((e w) 1)
      linarith
    have hz' := closure_minimal hsub (isClosed_le continuous_const hF)
      (isOpen_ball.inter_closure ⟨hzb, hzc⟩)
    change 0 ≤ (e z) 0 - φ ((e z) 1) at hz'
    linarith
  · by_contra h
    push Not at h
    have : e z ∈ e '' (toPlane '' Ω ∩ ball (toPlane x) r) := by
      rw [hfit]; exact ⟨h, z, hzb, rfl⟩
    obtain ⟨w, hw, hwz⟩ := this
    rw [e.injective hwz] at hw
    exact hzO hw.1

/-! ### Circle graphs -/

/-- The clamp of `B` to `[-d, d]`. -/
def clampAbs (d B : ℝ) : ℝ := max (-d) (min d B)

theorem clampAbs_of_abs_le {d B : ℝ} (h : |B| ≤ d) : clampAbs d B = B := by
  rw [abs_le] at h
  simp [clampAbs, min_eq_right h.2, max_eq_right h.1]

theorem abs_clampAbs_le {d : ℝ} (hd : 0 ≤ d) (B : ℝ) : |clampAbs d B| ≤ d := by
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem lipschitzWith_clampAbs (d : ℝ) : LipschitzWith 1 (clampAbs d) :=
  (LipschitzWith.id.const_min d).const_max (-d)

/-- The circle `|y| = |x|` in the chart `chartE c s x`, clamped to `|B| ≤ d`. -/
def circleGraph (p q σ d : ℝ) (B : ℝ) : ℝ :=
  -p + σ * √(p ^ 2 - clampAbs d B ^ 2 - 2 * q * clampAbs d B)

theorem abs_sqrt_sub_sqrt_le {m u v : ℝ} (hm : 0 < m) (hu : m ≤ u) (hv : m ≤ v) :
    |√u - √v| ≤ |u - v| / (2 * √m) := by
  have hsm : 0 < √m := sqrt_pos.mpr hm
  have h1 : √m ≤ √u := sqrt_le_sqrt hu
  have h2 : √m ≤ √v := sqrt_le_sqrt hv
  have e : (√u - √v) * (√u + √v) = u - v := by
    nlinarith [sq_sqrt (hm.le.trans hu), sq_sqrt (hm.le.trans hv)]
  rw [le_div_iff₀ (by positivity)]
  calc |√u - √v| * (2 * √m) ≤ |√u - √v| * (√u + √v) := by gcongr; linarith
    _ = |u - v| := by
      rw [← e, abs_mul, abs_of_pos (by linarith : 0 < √u + √v)]

/-- The radicand stays above `p²/2` on `|C| ≤ d`. -/
theorem half_le_radicand {p q d C : ℝ} (hrad : d ^ 2 + 2 * |q| * d ≤ p ^ 2 / 2)
    (hC : |C| ≤ d) : p ^ 2 / 2 ≤ p ^ 2 - C ^ 2 - 2 * q * C := by
  have h1 : C ^ 2 ≤ d ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hC 2
  have h2 : q * C ≤ |q| * d := by
    calc q * C ≤ |q * C| := le_abs_self _
      _ = |q| * |C| := abs_mul _ _
      _ ≤ |q| * d := by gcongr
  nlinarith

theorem lipschitzWith_circleGraph {p q σ d : ℝ} (hp : p ≠ 0) (hσ : |σ| ≤ 1) (hd : 0 ≤ d)
    (hrad : d ^ 2 + 2 * |q| * d ≤ p ^ 2 / 2) :
    ∃ L, LipschitzWith L (circleGraph p q σ d) := by
  have hm : 0 < p ^ 2 / 2 := by positivity
  set K := (d + |q|) / √(p ^ 2 / 2)
  have hK : 0 ≤ K := by positivity
  refine ⟨K.toNNReal, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  rw [Real.coe_toNNReal _ hK, Real.dist_eq, Real.dist_eq]
  set C₁ := clampAbs d a
  set C₂ := clampAbs d b
  have hC₁ := abs_clampAbs_le hd a
  have hC₂ := abs_clampAbs_le hd b
  have hCC : |C₁ - C₂| ≤ |a - b| := by
    have := (lipschitzWith_clampAbs d).dist_le_mul a b
    simpa [Real.dist_eq] using this
  have hs := abs_sqrt_sub_sqrt_le hm (half_le_radicand hrad hC₁) (half_le_radicand hrad hC₂)
  have hdiff : |(p ^ 2 - C₁ ^ 2 - 2 * q * C₁) - (p ^ 2 - C₂ ^ 2 - 2 * q * C₂)| ≤
      2 * (d + |q|) * |a - b| := by
    have e : (p ^ 2 - C₁ ^ 2 - 2 * q * C₁) - (p ^ 2 - C₂ ^ 2 - 2 * q * C₂) =
        -(C₁ - C₂) * (C₁ + C₂ + 2 * q) := by ring
    rw [e, abs_mul, abs_neg]
    have : |C₁ + C₂ + 2 * q| ≤ 2 * (d + |q|) := by
      calc |C₁ + C₂ + 2 * q| ≤ |C₁| + |C₂| + |2 * q| := abs_add_three _ _ _
        _ ≤ d + d + 2 * |q| := by rw [abs_mul, abs_two]; linarith
        _ = 2 * (d + |q|) := by ring
    calc |C₁ - C₂| * |C₁ + C₂ + 2 * q| ≤ |a - b| * (2 * (d + |q|)) := by
          gcongr
      _ = 2 * (d + |q|) * |a - b| := by ring
  have e2 : circleGraph p q σ d a - circleGraph p q σ d b =
      σ * (√(p ^ 2 - C₁ ^ 2 - 2 * q * C₁) - √(p ^ 2 - C₂ ^ 2 - 2 * q * C₂)) := by
    simp only [circleGraph, C₁, C₂]; ring
  rw [e2, abs_mul]
  have hsm : 0 < √(p ^ 2 / 2) := sqrt_pos.mpr hm
  calc |σ| * |√(p ^ 2 - C₁ ^ 2 - 2 * q * C₁) - √(p ^ 2 - C₂ ^ 2 - 2 * q * C₂)|
      ≤ 1 * (2 * (d + |q|) * |a - b| / (2 * √(p ^ 2 / 2))) := by
        gcongr
        exact hs.trans (by gcongr)
    _ = K * |a - b| := by simp only [K]; field_simp

/-- In the chart `chartE c s x`, the squared norm is `(A + p)² + (B + q)²`. -/
theorem normSq_chart {c s : ℝ} (hc : c ^ 2 + s ^ 2 = 1) (x : ℝ × ℝ) (y : Plane) :
    y 0 ^ 2 + y 1 ^ 2 =
      (c * (y 0 - x.1) + s * (y 1 - x.2) + (c * x.1 + s * x.2)) ^ 2 +
      (-s * (y 0 - x.1) + c * (y 1 - x.2) + (-s * x.1 + c * x.2)) ^ 2 := by
  linear_combination (-(y 0 ^ 2 + y 1 ^ 2)) * hc

theorem normSq_chart_point {c s : ℝ} (hc : c ^ 2 + s ^ 2 = 1) (x : ℝ × ℝ) :
    x.1 ^ 2 + x.2 ^ 2 = (c * x.1 + s * x.2) ^ 2 + (-s * x.1 + c * x.2) ^ 2 := by
  linear_combination (-(x.1 ^ 2 + x.2 ^ 2)) * hc

/-- Outside a circle, seen from a chart whose direction points away from the centre (`p > 0`):
`|x|² < |y|²` iff `y` lies above the graph `circleGraph p q 1 d`. -/
theorem lt_normSq_iff_circleGraph {c s d : ℝ} (hc : c ^ 2 + s ^ 2 = 1) (x : ℝ × ℝ) (y : Plane)
    (hdp : d ≤ (c * x.1 + s * x.2) / 2)
    (hrad : d ^ 2 + 2 * |-s * x.1 + c * x.2| * d ≤ (c * x.1 + s * x.2) ^ 2 / 2)
    (hA : |c * (y 0 - x.1) + s * (y 1 - x.2)| < d)
    (hB : |-s * (y 0 - x.1) + c * (y 1 - x.2)| < d) :
    x.1 ^ 2 + x.2 ^ 2 < y 0 ^ 2 + y 1 ^ 2 ↔
      circleGraph (c * x.1 + s * x.2) (-s * x.1 + c * x.2) 1 d
        (-s * (y 0 - x.1) + c * (y 1 - x.2)) < c * (y 0 - x.1) + s * (y 1 - x.2) := by
  set p := c * x.1 + s * x.2
  set q := -s * x.1 + c * x.2
  set A := c * (y 0 - x.1) + s * (y 1 - x.2)
  set B := -s * (y 0 - x.1) + c * (y 1 - x.2)
  have hd : 0 ≤ d := (abs_nonneg _).trans hA.le
  rw [normSq_chart hc x y, normSq_chart_point hc x, circleGraph,
    clampAbs_of_abs_le hB.le, one_mul]
  have hAp : 0 < A + p := by rw [abs_lt] at hA; linarith
  have hr := half_le_radicand hrad hB.le
  rw [show -p + √(p ^ 2 - B ^ 2 - 2 * q * B) < A ↔ √(p ^ 2 - B ^ 2 - 2 * q * B) < A + p by
    constructor <;> intro h <;> linarith, Real.sqrt_lt' hAp]
  constructor <;> intro h <;> nlinarith

/-- Inside a circle, seen from a chart whose direction points to the centre (`p < 0`):
`|y|² < |x|²` iff `y` lies above the graph `circleGraph p q (-1) d`. -/
theorem normSq_lt_iff_circleGraph {c s d : ℝ} (hc : c ^ 2 + s ^ 2 = 1) (x : ℝ × ℝ) (y : Plane)
    (hdp : d ≤ -(c * x.1 + s * x.2) / 2)
    (hrad : d ^ 2 + 2 * |-s * x.1 + c * x.2| * d ≤ (c * x.1 + s * x.2) ^ 2 / 2)
    (hA : |c * (y 0 - x.1) + s * (y 1 - x.2)| < d)
    (hB : |-s * (y 0 - x.1) + c * (y 1 - x.2)| < d) :
    y 0 ^ 2 + y 1 ^ 2 < x.1 ^ 2 + x.2 ^ 2 ↔
      circleGraph (c * x.1 + s * x.2) (-s * x.1 + c * x.2) (-1) d
        (-s * (y 0 - x.1) + c * (y 1 - x.2)) < c * (y 0 - x.1) + s * (y 1 - x.2) := by
  set p := c * x.1 + s * x.2
  set q := -s * x.1 + c * x.2
  set A := c * (y 0 - x.1) + s * (y 1 - x.2)
  set B := -s * (y 0 - x.1) + c * (y 1 - x.2)
  rw [normSq_chart hc x y, normSq_chart_point hc x, circleGraph,
    clampAbs_of_abs_le hB.le]
  have hAp : 0 < -(A + p) := by rw [abs_lt] at hA; linarith
  have hr := half_le_radicand hrad hB.le
  rw [show -p + -1 * √(p ^ 2 - B ^ 2 - 2 * q * B) < A ↔
      -(A + p) < √(p ^ 2 - B ^ 2 - 2 * q * B) by
    constructor <;> intro h <;> linarith, Real.lt_sqrt hAp.le]
  constructor <;> intro h <;> nlinarith

/-- The derivative of the circle graph inside the clamp. -/
theorem hasDerivAt_circleGraph {p q σ d B : ℝ} (hB : |B| < d)
    (hr : 0 < p ^ 2 - B ^ 2 - 2 * q * B) :
    HasDerivAt (circleGraph p q σ d) (-σ * (B + q) / √(p ^ 2 - B ^ 2 - 2 * q * B)) B := by
  have hev : (fun t => -p + σ * √(p ^ 2 - t ^ 2 - 2 * q * t)) =ᶠ[𝓝 B] circleGraph p q σ d := by
    have hU : IsOpen {t : ℝ | |t| < d} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hU.mem_nhds hB] with t ht
    simp only [circleGraph, clampAbs_of_abs_le (le_of_lt ht)]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev.symm
  have h1 : HasDerivAt (fun t : ℝ => p ^ 2 - t ^ 2 - 2 * q * t) (-(2 * B) - 2 * q) B := by
    have := ((hasDerivAt_const B (p ^ 2)).sub (hasDerivAt_pow 2 B)).sub
      ((hasDerivAt_id' B).const_mul (2 * q))
    exact this.congr_deriv (by simp)
  have h2 := ((h1.sqrt hr.ne').const_mul σ).const_add (-p)
  refine h2.congr_deriv ?_
  have hs : 0 < √(p ^ 2 - B ^ 2 - 2 * q * B) := sqrt_pos.mpr hr
  field_simp
  ring

/-- On the graph of a circle chart, the normal is parallel to the position. -/
theorem chartNormal_cross_circleGraph {c s σ d : ℝ} (hc : c ^ 2 + s ^ 2 = 1) (hσ : σ ^ 2 = 1)
    (x : ℝ × ℝ) (z : Plane)
    (hB : |chartE c s hc x z 1| < d)
    (hr : 0 < (c * x.1 + s * x.2) ^ 2 - chartE c s hc x z 1 ^ 2 -
      2 * (-s * x.1 + c * x.2) * chartE c s hc x z 1)
    (hz : circleGraph (c * x.1 + s * x.2) (-s * x.1 + c * x.2) σ d (chartE c s hc x z 1) =
      chartE c s hc x z 0) :
    chartNormal (chartE c s hc x)
        (circleGraph (c * x.1 + s * x.2) (-s * x.1 + c * x.2) σ d) z 0 * z 1 -
      chartNormal (chartE c s hc x)
        (circleGraph (c * x.1 + s * x.2) (-s * x.1 + c * x.2) σ d) z 1 * z 0 = 0 := by
  set p := c * x.1 + s * x.2 with hpd
  set q := -s * x.1 + c * x.2 with hqd
  set B := chartE c s hc x z 1 with hBd
  rw [chartNormal_chartE, (hasDerivAt_circleGraph hB hr).deriv]
  set S := √(p ^ 2 - B ^ 2 - 2 * q * B) with hSd
  set D := -σ * (B + q) / S with hDd
  set k := (√(1 + D ^ 2))⁻¹
  have e0 : (k • !₂[-c - s * D, -s + c * D] : Plane) 0 = k * (-c - s * D) := by simp
  have e1 : (k • !₂[-c - s * D, -s + c * D] : Plane) 1 = k * (-s + c * D) := by simp
  rw [e0, e1]
  have hs : 0 < S := sqrt_pos.mpr hr
  have hz' : chartE c s hc x z 0 = -p + σ * S := by
    rw [← hz, circleGraph, clampAbs_of_abs_le hB.le]
  rw [chartE_apply_zero, hpd] at hz'
  have h1 : (B + q) - (-s * z 0 + c * z 1) = 0 := by
    rw [hBd, hqd, chartE_apply_one]; ring
  have h2 : (c * z 0 + s * z 1) - σ * S = 0 := by linear_combination hz'
  have h3 : σ ^ 2 - 1 = 0 := by rw [hσ]; ring
  have key : (-c - s * D) * z 1 - (-s + c * D) * z 0 =
      (S * (B + q) * (σ ^ 2 - 1) + S * ((B + q) - (-s * z 0 + c * z 1)) +
        σ * (B + q) * ((c * z 0 + s * z 1) - σ * S)) / S := by
    rw [hDd]; field_simp; ring
  rw [show k * (-c - s * D) * z 1 - k * (-s + c * D) * z 0 =
    k * ((-c - s * D) * z 1 - (-s + c * D) * z 0) by ring, key, h1, h2, h3]
  simp

/-- On the graph of a flat chart through the origin (`(c, s) · x = 0`), the normal is
orthogonal to the position. -/
theorem chartNormal_dot_flat {c s : ℝ} (hc : c ^ 2 + s ^ 2 = 1) (x : ℝ × ℝ)
    (hx : c * x.1 + s * x.2 = 0) (z : Plane) (hz : (fun _ : ℝ => (0 : ℝ)) (chartE c s hc x z 1) =
      chartE c s hc x z 0) :
    chartNormal (chartE c s hc x) (fun _ => 0) z 0 * z 0 +
      chartNormal (chartE c s hc x) (fun _ => 0) z 1 * z 1 = 0 := by
  rw [chartNormal_chartE]
  simp only [chartE_apply_zero] at hz
  simp
  linear_combination hz - hx

end Examples

end CrowdCollision
