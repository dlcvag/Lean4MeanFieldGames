/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.SmoothNormal
import Papers.AshrafyanGomes2026.PlaneBridge

/-! # Explicit graph charts of plane domains

The tools to check the hypotheses of Proposition 5.8 on the explicit domains of Section 6 of
`main_lipschitz_final.tex`, the square and the annular sector:
* `rotIso c s`: the rotation `y ↦ (c y₀ + s y₁, -s y₀ + c y₁)` of the Euclidean plane, for
  `c² + s² = 1`, and `chartE c s x`, the rigid motion `y ↦ rotIso c s (y - x)`;
* `chartNormal_chartE`: the normal of the chart `(chartE c s x, φ)`,
  `(√(1 + φ'²))⁻¹ (-c - s φ', -s + c φ')`;
* `image_chartE_eq`: a chart fits as soon as membership in `Ω` is the graph inequality on the
  ball;
* `isOutwardNormal_of_library` and `exists_isOutwardNormal`: a bounded Lipschitz domain has an
  outward normal in the sense of the challenge (the library's `exists_isOutwardNormal`);
* `ae_of_local`: a property holds at arclength-almost every point of the boundary if it holds
  almost everywhere near each boundary point outside a finite set. -/

noncomputable section

namespace CrowdCollision

namespace Examples

open Real Set MeasureTheory Filter Topology Metric Coerc
open scoped ENNReal NNReal

/-! ### Rotations and rigid motions of the plane -/

/-- The rotation `y ↦ (c y₀ + s y₁, -s y₀ + c y₁)` of the Euclidean plane, `c² + s² = 1`. -/
def rotIso (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : Plane ≃ₗᵢ[ℝ] Plane where
  toFun y := !₂[c * y 0 + s * y 1, -s * y 0 + c * y 1]
  invFun y := !₂[c * y 0 - s * y 1, s * y 0 + c * y 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by ext i; fin_cases i <;> simp <;> ring
  left_inv y := by
    ext i; fin_cases i <;> simp
    · linear_combination y 0 * h
    · linear_combination y 1 * h
  right_inv y := by
    ext i; fin_cases i <;> simp
    · linear_combination y 0 * h
    · linear_combination y 1 * h
  norm_map' y := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    simp
    linear_combination (y 0 ^ 2 + y 1 ^ 2) * h

@[simp] theorem rotIso_apply_zero (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (y : Plane) :
    rotIso c s h y 0 = c * y 0 + s * y 1 := by simp [rotIso]

@[simp] theorem rotIso_apply_one (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (y : Plane) :
    rotIso c s h y 1 = -s * y 0 + c * y 1 := by simp [rotIso]

@[simp] theorem rotIso_symm_apply_zero (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (y : Plane) :
    (rotIso c s h).symm y 0 = c * y 0 - s * y 1 := by
  change (!₂[c * y 0 - s * y 1, s * y 0 + c * y 1] : Plane) 0 = _
  simp

@[simp] theorem rotIso_symm_apply_one (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (y : Plane) :
    (rotIso c s h).symm y 1 = s * y 0 + c * y 1 := by
  change (!₂[c * y 0 - s * y 1, s * y 0 + c * y 1] : Plane) 1 = _
  simp

/-- The rigid motion `y ↦ rotIso c s (y - x)`: it takes `x` to the origin and the unit vector
`(c, s)` to the first axis. -/
def chartE (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (x : ℝ × ℝ) : Plane ≃ᵃⁱ[ℝ] Plane :=
  AffineIsometryEquiv.mk' (fun y => rotIso c s h (y - toPlane x)) (rotIso c s h) (toPlane x)
    (fun y => by simp)

@[simp] theorem chartE_apply_zero (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (x : ℝ × ℝ) (y : Plane) :
    chartE c s h x y 0 = c * (y 0 - x.1) + s * (y 1 - x.2) := by
  simp [chartE]
  ring

@[simp] theorem chartE_apply_one (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (x : ℝ × ℝ) (y : Plane) :
    chartE c s h x y 1 = -s * (y 0 - x.1) + c * (y 1 - x.2) := by
  simp [chartE]
  ring

/-- The normal of the chart `(chartE c s x, φ)`. -/
theorem chartNormal_chartE (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (x : ℝ × ℝ) (φ : ℝ → ℝ)
    (y : Plane) :
    chartNormal (chartE c s h x) φ y =
      (√(1 + deriv φ (chartE c s h x y 1) ^ 2))⁻¹ •
        !₂[-c - s * deriv φ (chartE c s h x y 1), -s + c * deriv φ (chartE c s h x y 1)] := by
  unfold chartNormal
  rw [chartE, AffineIsometryEquiv.linearIsometryEquiv_mk', ← chartE, map_smul]
  congr 1
  ext i; fin_cases i <;> simp

/-! ### Fitting charts -/

theorem mem_ball_toPlane {x : ℝ × ℝ} {r : ℝ} (hr : 0 < r) {y : Plane} :
    y ∈ ball (toPlane x) r ↔ (y 0 - x.1) ^ 2 + (y 1 - x.2) ^ 2 < r ^ 2 := by
  rw [mem_ball, EuclideanSpace.dist_eq, Real.sqrt_lt' hr]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- A chart fits `Ω` at `x` as soon as, on the ball, membership in `Ω` is the graph inequality. -/
theorem image_chartE_eq {Ω : Set (ℝ × ℝ)} (e : Plane ≃ᵃⁱ[ℝ] Plane) (φ : ℝ → ℝ) (x : ℝ × ℝ)
    (r : ℝ) (h : ∀ y ∈ ball (toPlane x) r, ((y 0, y 1) ∈ Ω ↔ φ ((e y) 1) < (e y) 0)) :
    e '' (toPlane '' Ω ∩ ball (toPlane x) r) =
      {y : Plane | φ (y 1) < y 0} ∩ e '' ball (toPlane x) r := by
  ext z
  constructor
  · rintro ⟨y, ⟨⟨p, hp, rfl⟩, hy⟩, rfl⟩
    exact ⟨(h _ hy).1 (by simpa using hp), ⟨_, hy, rfl⟩⟩
  · rintro ⟨hz, ⟨y, hy, rfl⟩⟩
    refine ⟨y, ⟨⟨(y 0, y 1), (h y hy).2 hz, ?_⟩, hy⟩, rfl⟩
    exact toPlane_ofPlane y

/-! ### Outward normals -/

open AnalysisBase.Domains AnalysisBase.Sobolev in
/-- The library's outward normal of `toPlane '' Ω` is an outward normal in the sense of the
challenge: a challenge chart `(e, φ)` is the library chart `(e ∘ chartIso, φ ∘ (·)₀)`, with the
same normal (`SmoothOpt.chartNormal_eq`). -/
theorem isOutwardNormal_of_library {Ω : Set (ℝ × ℝ)} {ν : Plane → Plane}
    (hν : AnalysisBase.Domains.IsOutwardNormal (n := 1) (toPlane '' Ω) ν) :
    CrowdCollision.IsOutwardNormal Ω ν := by
  refine ⟨hν.1, fun e φ L r x hL hr hfit => ?_⟩
  have hproj : LipschitzWith 1 (fun z : Ambient 1 => z 0) :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, EuclideanSpace.dist_eq]
      simp [Real.dist_eq, Real.sqrt_sq_eq_abs]
  let c : LipschitzChart 1 :=
    ⟨e.trans chartIso.toAffineIsometryEquiv, fun z => φ (z 0), _, r, hL.comp hproj, hr⟩
  have hc : c.Fits (toPlane '' Ω) (toPlane x) := by
    have hc' : ∀ S : Set Plane, c.motion '' S = chartIso '' (e '' S) := fun S => by
      rw [Set.image_image]
      exact congrArg (· '' S) (funext fun z => rfl)
    unfold AnalysisBase.Domains.LipschitzChart.Fits
    change c.motion '' (toPlane '' Ω ∩ Metric.ball (toPlane x) r) =
      AnalysisBase.Domains.graphRegion (fun z : AnalysisBase.Domains.Ambient 1 => φ (z 0)) ∩
        c.motion '' Metric.ball (toPlane x) r
    rw [hc', hc', hfit, Set.image_inter chartIso.injective]
    exact congrArg (· ∩ _) (chartIso_image_graphRegion φ)
  have hae := hν.2 c (toPlane x) hc
  rw [SmoothOpt.boundaryMeasure_eq] at hae
  filter_upwards [hae] with y hy hyb
  rw [hy hyb, ← SmoothOpt.chartNormal_eq c y]
  have h1 : c.motion.trans chartIso.symm.toAffineIsometryEquiv = e := by
    ext y : 1
    simp [c]
  have h2 : (fun t => c.graph (SmoothOpt.pt1 t)) = φ := by
    funext t
    simp [c]
  rw [h1, h2]

/-- A bounded open set with Lipschitz boundary has an outward normal. -/
theorem exists_isOutwardNormal {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hL : HasLipschitzBoundary Ω) : ∃ ν, CrowdCollision.IsOutwardNormal Ω ν := by
  have hO : IsOpen (toPlane '' Ω) := toPlaneCE.toHomeomorph.isOpenMap _ hΩ
  have hB : Bornology.IsBounded (toPlane '' Ω) :=
    (toPlaneCE : (ℝ × ℝ) →L[ℝ] Plane).lipschitzWith.isBounded_image hb
  obtain ⟨ν, hν, -⟩ := AnalysisBase.Domains.exists_isOutwardNormal
    (Ω := (⟨toPlane '' Ω, hO⟩ : TopologicalSpace.Opens Plane)) hB
    (hasLipschitzBoundary_toPlane hL)
  exact ⟨ν, isOutwardNormal_of_library hν⟩

/-! ### Almost everywhere on the boundary -/

/-- A property holds at arclength-almost every point of `S` if every point of `S` outside a finite
set has a neighbourhood in which it holds almost everywhere. -/
theorem ae_of_local {S N : Set Plane} {P : Plane → Prop} (hS : MeasurableSet S) (hN : N.Finite)
    (h : ∀ y ∈ S, y ∉ N → ∃ t ∈ 𝓝 y, ∀ᵐ z ∂(arclength.restrict S), z ∈ t → P z) :
    ∀ᵐ z ∂(arclength.restrict S), P z := by
  set μ := arclength.restrict S
  rw [ae_iff]
  set T := {z | ¬P z}
  have h1 : μ (T ∩ (S \ N)) = 0 := by
    refine measure_null_of_locally_null _ fun y hy => ?_
    obtain ⟨t, ht, hae⟩ := h y hy.2.1 hy.2.2
    refine ⟨T ∩ (S \ N) ∩ t, inter_mem_nhdsWithin _ ht, ?_⟩
    rw [ae_iff] at hae
    exact measure_mono_null (fun z hz => fun hzt => hz.1.1 (hzt hz.2)) hae
  have h2 : μ N = 0 := by
    have h0 := hausdorffMeasure_of_dimH_lt (d := 1) (s := N)
      (by rw [dimH_countable hN.countable]; norm_num)
    have : arclength N = 0 := by simpa [arclength] using h0
    exact le_antisymm ((Measure.restrict_le_self N).trans_eq this) bot_le
  have h3 : μ Sᶜ = 0 := by
    rw [Measure.restrict_apply hS.compl]
    simp
  refine measure_mono_null (fun z hz => ?_) (measure_union_null (measure_union_null h1 h2) h3)
  by_cases hzS : z ∈ S
  · by_cases hzN : z ∈ N
    · exact Or.inl (Or.inr hzN)
    · exact Or.inl (Or.inl ⟨hz, hzS, hzN⟩)
  · exact Or.inr hzS

end Examples

end CrowdCollision
