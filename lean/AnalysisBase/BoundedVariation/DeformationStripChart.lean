/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.LipschitzBoundary

/-! # Height functions for Lipschitz boundary charts

Step 4 of the direct proof of compactness of `BD(Ω) ↪ L¹(Ω)`, fifth part. Near a boundary point
`x`, a fitting chart of a set `Ω` with Lipschitz boundary gives, in ambient coordinates, a
continuous *height* `h(y) = (M y)₀ - g((M y)')` such that `Ω ∩ B(x, r) = B(x, r) ∩ {h > 0}`, and
`n + 1` unit vectors `ξ_o` along which the height increases at rate at least `1/2`, and which
span `ℝ^(n+1)` quantitatively.

* `exists_strip_chart`: the height, the directions and their constants.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric AnalysisBase.Domains
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

/-- The chart-space directions `(1, 0)` and `(1, a e_k)`. -/
noncomputable def chartDir (n : ℕ) (a : ℝ) : Option (Fin n) → ChartSpace n
  | none => WithLp.toLp 2 ((1 : ℝ), (0 : Ambient n))
  | some k => WithLp.toLp 2 ((1 : ℝ), a • EuclideanSpace.single k (1 : ℝ))

theorem chartDir_inner_none (n : ℕ) (a : ℝ) (w : ChartSpace n) :
    ⟪chartDir n a none, w⟫ = w.fst := by
  simp [chartDir, WithLp.prod_inner_apply]

theorem chartDir_inner_some (n : ℕ) (a : ℝ) (k : Fin n) (w : ChartSpace n) :
    ⟪chartDir n a (some k), w⟫ = w.fst + a * w.snd k := by
  have : ⟪EuclideanSpace.single k (1 : ℝ), w.snd⟫ = w.snd k := by
    simp [EuclideanSpace.inner_single_left]
  simp [chartDir, WithLp.prod_inner_apply, inner_smul_left, this, mul_comm]

theorem norm_chartDir_snd_le (n : ℕ) (a : ℝ) (ha : 0 ≤ a) (o : Option (Fin n)) :
    ‖(chartDir n a o).snd‖ ≤ a := by
  cases o <;> simp [chartDir, norm_smul, abs_of_nonneg ha, ha]

theorem chartDir_fst (n : ℕ) (a : ℝ) (o : Option (Fin n)) : (chartDir n a o).fst = 1 := by
  cases o <;> simp [chartDir]

theorem norm_fst_le_chart {n : ℕ} (x : ChartSpace n) : ‖x.fst‖ ≤ ‖x‖ := by
  have := WithLp.prod_norm_sq_eq_of_L2 x
  by_contra h
  replace h := not_le.1 h
  nlinarith [norm_nonneg x, norm_nonneg x.fst, norm_nonneg x.snd]

theorem norm_snd_le_chart {n : ℕ} (x : ChartSpace n) : ‖x.snd‖ ≤ ‖x‖ := by
  have := WithLp.prod_norm_sq_eq_of_L2 x
  by_contra h
  replace h := not_le.1 h
  nlinarith [norm_nonneg x, norm_nonneg x.fst, norm_nonneg x.snd]

theorem norm_le_fst_add_snd_chart {n : ℕ} (x : ChartSpace n) : ‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖ := by
  have := WithLp.prod_norm_sq_eq_of_L2 x
  by_contra h
  replace h := not_le.1 h
  nlinarith [norm_nonneg x, norm_nonneg x.fst, norm_nonneg x.snd]

/-- The norm of a vector is at most the sum of the absolute values of its coordinates. -/
theorem norm_le_sum_abs_coord {n : ℕ} (v : Ambient n) : ‖v‖ ≤ ∑ k, |v k| := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  simp [norm_smul]

/-- **Quantitative spanning in chart space.** -/
theorem norm_le_sum_chartDir {n : ℕ} {a : ℝ} (ha : 0 < a) (w : ChartSpace n) :
    ‖w‖ ≤ (1 + (n + 1) / a) * ∑ o, |⟪chartDir n a o, w⟫| := by
  rw [Fintype.sum_option]
  simp only [chartDir_inner_none, chartDir_inner_some]
  set p₀ : ℝ := |w.fst| with hp₀
  set S : ℝ := ∑ k, |w.fst + a * w.snd k| with hS
  have hp₀0 : 0 ≤ p₀ := abs_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hk : ∀ k, |w.snd k| ≤ (|w.fst + a * w.snd k| + p₀) / a := fun k => by
    rw [le_div_iff₀ ha]
    have : a * w.snd k = (w.fst + a * w.snd k) - w.fst := by ring
    calc |w.snd k| * a = |a * w.snd k| := by rw [abs_mul, abs_of_pos ha, mul_comm]
      _ = |(w.fst + a * w.snd k) - w.fst| := by rw [← this]
      _ ≤ |w.fst + a * w.snd k| + |w.fst| := abs_sub _ _
  have h1 : ‖w.snd‖ ≤ (S + n * p₀) / a := by
    refine (norm_le_sum_abs_coord w.snd).trans ?_
    calc ∑ k, |w.snd k| ≤ ∑ k, (|w.fst + a * w.snd k| + p₀) / a := Finset.sum_le_sum fun k _ => hk k
      _ = (S + n * p₀) / a := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]; simp [hS]
  have h2 : ‖w‖ ≤ p₀ + (S + n * p₀) / a := by
    have := norm_le_fst_add_snd_chart w
    rw [Real.norm_eq_abs] at this
    linarith
  have hna : (0 : ℝ) ≤ (n + 1) / a := by positivity
  have hna' : (n : ℝ) / a ≤ (n + 1) / a := by gcongr; linarith
  calc ‖w‖ ≤ p₀ + (S + n * p₀) / a := h2
    _ = p₀ * (1 + n / a) + S * (1 / a) := by ring
    _ ≤ p₀ * (1 + (n + 1) / a) + S * (1 + (n + 1) / a) := by
        have h : 1 + (n : ℝ) / a ≤ 1 + (n + 1) / a := by linarith
        have h' : 1 / a ≤ 1 + (n + 1) / a := by
          have : 1 / a ≤ ((n : ℝ) + 1) / a := by
            gcongr; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
          linarith
        exact add_le_add (mul_le_mul_of_nonneg_left h hp₀0) (mul_le_mul_of_nonneg_left h' hS0)
    _ = (1 + (n + 1) / a) * (p₀ + S) := by ring

theorem norm_chartDir_le (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (o : Option (Fin n)) :
    ‖chartDir n a o‖ ≤ 3 / 2 := by
  have := norm_le_fst_add_snd_chart (chartDir n a o)
  have h2 := norm_chartDir_snd_le n a ha o
  rw [chartDir_fst] at this
  simp only [norm_one] at this
  linarith

theorem one_le_norm_chartDir (n : ℕ) (a : ℝ) (o : Option (Fin n)) : 1 ≤ ‖chartDir n a o‖ := by
  have := norm_fst_le_chart (chartDir n a o)
  rwa [chartDir_fst, norm_one] at this

/-- **Height function and directions of a Lipschitz boundary chart.** If `Ω` has a Lipschitz
boundary and `x ∈ frontier Ω`, there are `r > 0`, a continuous height `h` which is `Λ`-Lipschitz
from above, with `Ω ∩ B(x, r) = B(x, r) ∩ {h > 0}`, and unit vectors `ξ_o` along which `h`
increases at rate at least `κ`, with `‖v‖ ≤ C ∑ₒ |⟪ξ_o, v⟫|`. -/
theorem exists_strip_chart {n : ℕ} {Ω : Set (Ambient (n + 1))} (hL : HasLipschitzBoundary Ω)
    {x : Ambient (n + 1)} (hx : x ∈ frontier Ω) :
    ∃ (r : ℝ) (h : Ambient (n + 1) → ℝ) (Λ κ C : ℝ) (ξ : Option (Fin n) → Ambient (n + 1)),
      0 < r ∧ Continuous h ∧ 0 < Λ ∧ 0 < κ ∧ 0 < C ∧
      (∀ y z, h y ≤ h z + Λ * ‖y - z‖) ∧
      (∀ y ∈ ball x r, (y ∈ Ω ↔ 0 < h y)) ∧ (∀ o, ‖ξ o‖ = 1) ∧
      (∀ o y (s : ℝ), 0 ≤ s → h y + κ * s ≤ h (y + s • ξ o)) ∧
      (∀ v, ‖v‖ ≤ C * ∑ o, |⟪ξ o, v⟫|) := by
  obtain ⟨c, hc⟩ := hL x hx
  set M := c.motion with hM
  set L : ℝ := (c.lip : ℝ) with hLdef
  have hL0 : 0 ≤ L := c.lip.coe_nonneg
  set a : ℝ := 1 / (2 * (L + 1)) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 2 := by
    rw [ha, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hLa : L * a ≤ 1 / 2 := by
    rw [ha, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hg : ∀ p q : Ambient n, c.graph (p + q) ≤ c.graph p + L * ‖q‖ := fun p q => by
    have := c.lipschitz.dist_le_mul (p + q) p
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, ← hLdef] at this
    linarith [le_abs_self (c.graph (p + q) - c.graph p)]
  -- the normalised directions in chart space
  set θ : Option (Fin n) → ChartSpace n := fun o => (‖chartDir n a o‖)⁻¹ • chartDir n a o with hθ
  have hn0 : ∀ o, 0 < ‖chartDir n a o‖ := fun o =>
    lt_of_lt_of_le one_pos (one_le_norm_chartDir n a o)
  have hcl : ∀ o, 2 / 3 ≤ (‖chartDir n a o‖)⁻¹ := fun o => by
    rw [le_inv_comm₀ (by norm_num) (hn0 o)]
    have := norm_chartDir_le n ha0.le ha1 o
    linarith
  have hθn : ∀ o, ‖θ o‖ = 1 := fun o => by
    simp only [hθ, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (hn0 o).ne'
  refine ⟨c.radius, fun y => (M y).fst - c.graph (M y).snd, 1 + L, 1 / 3,
    3 / 2 * (1 + (n + 1) / a), fun o => M.linearIsometryEquiv.symm (θ o), c.radius_pos, ?_,
    by positivity, by norm_num, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((WithLp.continuous_fst 2 ℝ (Ambient n)).comp M.continuous).sub
      (c.continuous_graph.comp ((WithLp.continuous_snd 2 ℝ (Ambient n)).comp M.continuous))
  · intro y z
    have h1 : ‖M y - M z‖ = ‖y - z‖ := by rw [← dist_eq_norm, ← dist_eq_norm, M.dist_map]
    have h2 : c.graph (M z).snd - c.graph (M y).snd ≤ L * ‖(M y - M z).snd‖ := by
      have := c.lipschitz.dist_le_mul (M z).snd (M y).snd
      rw [Real.dist_eq, dist_eq_norm, ← hLdef] at this
      have e : (M y - M z).snd = (M y).snd - (M z).snd := rfl
      rw [e, ← norm_neg ((M y).snd - (M z).snd), neg_sub]
      linarith [le_abs_self (c.graph (M z).snd - c.graph (M y).snd)]
    have h3 : (M y).fst - (M z).fst ≤ ‖(M y - M z).fst‖ := by
      have e : (M y - M z).fst = (M y).fst - (M z).fst := rfl
      rw [e, Real.norm_eq_abs]; exact le_abs_self _
    have h4 := norm_fst_le_chart (M y - M z)
    have h5 := norm_snd_le_chart (M y - M z)
    have h6 : L * ‖(M y - M z).snd‖ ≤ L * ‖y - z‖ := by
      rw [← h1]; exact mul_le_mul_of_nonneg_left h5 hL0
    nlinarith
  · intro y hy
    have hyM : M y ∈ M '' ball x c.radius := ⟨y, hy, rfl⟩
    have : y ∈ Ω ↔ M y ∈ graphRegion c.graph ∩ M '' ball x c.radius := by
      rw [← hc, M.injective.mem_set_image]
      exact ⟨fun h => ⟨h, hy⟩, fun h => h.1⟩
    rw [this]
    simp only [mem_inter_iff, hyM, and_true, graphRegion, mem_ofPred_eq, sub_pos]
  · intro o; simp [hθn]
  · intro o y s hs
    have hMy : M (y + s • M.linearIsometryEquiv.symm (θ o)) = M y + s • θ o := by
      have := M.map_vadd y (s • M.linearIsometryEquiv.symm (θ o))
      simp only [vadd_eq_add] at this
      rw [add_comm y, this, add_comm, map_smul, LinearIsometryEquiv.apply_symm_apply]
    simp only [hMy]
    have hco := hcl o
    have e1 : (M y + s • θ o).fst = (M y).fst + s * (‖chartDir n a o‖)⁻¹ := by
      rw [show (M y + s • θ o).fst = (M y).fst + s * (θ o).fst from rfl]
      simp [hθ, chartDir_fst]
    have e2 : (M y + s • θ o).snd = (M y).snd + s • (θ o).snd := rfl
    have h1 := hg (M y).snd (s • (θ o).snd)
    have hsn : ‖(θ o).snd‖ ≤ (‖chartDir n a o‖)⁻¹ * a := by
      have : (θ o).snd = (‖chartDir n a o‖)⁻¹ • (chartDir n a o).snd := rfl
      rw [this, norm_smul, norm_inv, norm_norm]
      exact mul_le_mul_of_nonneg_left (norm_chartDir_snd_le n a ha0.le o) (inv_nonneg.2 (hn0 o).le)
    have h2 : ‖s • (θ o).snd‖ ≤ s * ((‖chartDir n a o‖)⁻¹ * a) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left hsn hs
    rw [e1, e2]
    have h3 : s * ((‖chartDir n a o‖)⁻¹ * (L * a)) ≤ s * ((‖chartDir n a o‖)⁻¹ * (1 / 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLa (inv_nonneg.2 (hn0 o).le)) hs
    nlinarith [mul_le_mul_of_nonneg_left h2 hL0, mul_nonneg hs hL0]
  · intro v
    have h := norm_le_sum_chartDir (n := n) ha0 (M.linearIsometryEquiv v)
    rw [LinearIsometryEquiv.norm_map] at h
    have hin : ∀ o, ⟪M.linearIsometryEquiv.symm (θ o), v⟫ =
        (‖chartDir n a o‖)⁻¹ * ⟪chartDir n a o, M.linearIsometryEquiv v⟫ := fun o => by
      rw [← M.linearIsometryEquiv.inner_map_map (M.linearIsometryEquiv.symm (θ o)) v,
        LinearIsometryEquiv.apply_symm_apply]
      simp only [hθ, real_inner_smul_left]
    have hle : ∀ o, |⟪chartDir n a o, M.linearIsometryEquiv v⟫| ≤
        3 / 2 * |⟪M.linearIsometryEquiv.symm (θ o), v⟫| := fun o => by
      rw [hin o, abs_mul, abs_of_nonneg (inv_nonneg.2 (hn0 o).le)]
      nlinarith [abs_nonneg ⟪chartDir n a o, M.linearIsometryEquiv v⟫, hcl o]
    have hsum : ∑ o, |⟪chartDir n a o, M.linearIsometryEquiv v⟫| ≤
        3 / 2 * ∑ o, |⟪M.linearIsometryEquiv.symm (θ o), v⟫| := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun o _ => hle o
    calc ‖v‖ ≤ (1 + (n + 1) / a) * ∑ o, |⟪chartDir n a o, M.linearIsometryEquiv v⟫| := h
      _ ≤ (1 + (n + 1) / a) * (3 / 2 * ∑ o, |⟪M.linearIsometryEquiv.symm (θ o), v⟫|) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 3 / 2 * (1 + (n + 1) / a) * ∑ o, |⟪M.linearIsometryEquiv.symm (θ o), v⟫| := by ring

end AnalysisBase.BoundedVariation
