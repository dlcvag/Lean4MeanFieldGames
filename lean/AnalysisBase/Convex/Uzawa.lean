/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.ProjectionInequality

/-!
# Uzawa and Arrow–Hurwicz Algorithms for Constrained Convex Optimization

This module formalizes Chapter VII, Section 1 of Ekeland and Témam, *Convex Analysis and
Variational Problems* (1999, pp. 186–193):

1. **Lemma VII.1.1 (p. 187):** a Gâteaux-differentiable functional `J` whose derivative is
   strongly monotone on a convex set `A` satisfies the quadratic lower bound `(1.10)`, and is
   therefore strictly convex, lower semicontinuous on `A`, and coercive on `A`.
2. **Proposition VII.1.1 (p. 189):** strong convergence `u n → u_bar` of Uzawa's primal-dual
   algorithm for `L(u, p) = J(u) + ⟪p, Φ u⟫` on `A × B`, assuming existence of a saddle point
   `(u_bar, p_bar)` and the step-size condition `0 < ρ_min ≤ ρ n ≤ ρ_max` with
   `c ^ 2 * ρ_max < 2 * α`.
3. **Proposition VII.1.2 (p. 192):** admissibility of contraction step sizes (`0 < ρ₁` with
   `ρ₁ * ‖A‖ < 2` implies `‖I - ρ₁ • A‖ < 1`) for symmetric coercive `A`, and strong convergence
   `u n → u_bar` of the Arrow–Hurwicz algorithm for the quadratic Lagrangian
   `L(u, p) = (1 / 2) * ⟪A u, u⟫ - ⟪ℓ, u⟫ + ⟪p, Φ u⟫` on `V × B` under
   `ρ₁ * ρ₂ * ‖Φ‖ ^ 2 < 2 * (1 - ‖I - ρ₁ • A‖)`.

## Main results

* `AnalysisBase.Convex.strictConvexOn_lsc_coercive_of_strongly_monotone_deriv`: Lemma VII.1.1
  (note `Strongly-Monotone-Gateaux-Strict-Convex-Coercive`).
* `AnalysisBase.Convex.uzawa_tendsto`: Proposition VII.1.1 (note `Uzawa-Algorithm-Convergence`).
* `AnalysisBase.Convex.norm_id_sub_smul_lt_one_of_symmetric_coercive`: contraction bound on
  `I - ρ₁ • A` in Proposition VII.1.2 (note `Arrow-Hurwicz-Contraction-Step`).
* `AnalysisBase.Convex.arrow_hurwicz_tendsto`: Proposition VII.1.2
  (note `Arrow-Hurwicz-Algorithm-Convergence`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology Set
open scoped RealInnerProductSpace

namespace AnalysisBase.Convex

/-! ### Private helper lemmas -/

/-- Points along the closed segment from `v` to `u` lie in a convex set `A`. -/
private theorem segment_mem_convex {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : Set V} (hA : Convex ℝ A) {v u : V} (hv : v ∈ A) (hu : u ∈ A)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : v + t • (u - v) ∈ A := by
  have hmem := hA hv hu (sub_nonneg.2 ht.2) ht.1 (by ring)
  convert hmem using 1
  module

/-- Directional derivative along a segment `t ↦ J (v + t • w)` from pointwise Gâteaux
differentiability on `A`. -/
private theorem hasDerivAt_along_segment {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : Set V} (hA : Convex ℝ A) {J : V → ℝ} {J' : V → StrongDual ℝ V}
    (hJ_deriv : ∀ u ∈ A, ∀ w, HasDerivAt (fun t : ℝ => J (u + t • w)) (J' u w) 0)
    {v u : V} (hv : v ∈ A) (hu : u ∈ A) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => J (v + s • (u - v))) (J' (v + t • (u - v)) (u - v)) t := by
  have h0 := hJ_deriv (v + t • (u - v)) (segment_mem_convex hA hv hu ht) (u - v)
  have hshift : HasDerivAt (fun s : ℝ => J (v + t • (u - v) + s • (u - v)))
      (J' (v + t • (u - v)) (u - v)) (t - t) := by
    rwa [sub_self]
  have hcomp := hshift.comp_sub_const t t
  have hfun : (fun s : ℝ => J (v + s • (u - v))) =
      fun s => J (v + t • (u - v) + (s - t) • (u - v)) := by
    funext s
    congr 1
    module
  rw [hfun]
  exact hcomp

/-- Variational inequality for a metric projection onto a convex set `B` in a real inner product
space, deduced from `norm_eq_iInf_iff_real_inner_le_zero`. -/
private theorem inner_le_zero_of_norm_sub_min {Z : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {B : Set Z} (hB_conv : Convex ℝ B) {z p : Z} (hp : p ∈ B)
    (hmin : ∀ q ∈ B, ‖z - p‖ ≤ ‖z - q‖) :
    ∀ q ∈ B, ⟪z - p, q - p⟫ ≤ 0 := by
  let : Nonempty B := ⟨⟨p, hp⟩⟩
  have heq : ‖z - p‖ = ⨅ w : B, ‖z - w‖ := by
    refine le_antisymm (le_ciInf fun w => hmin w.1 w.2) ?_
    exact ciInf_le (f := fun w : B => ‖z - w‖)
      ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ ⟨p, hp⟩
  exact (norm_eq_iInf_iff_real_inner_le_zero hB_conv hp).mp heq

/-- Non-expansiveness between a metric projection `p₁` of `z₁` onto `B` and a point `p₂ ∈ B`
satisfying the projection variational inequality for `z₂`. -/
private theorem norm_sub_le_of_proj_and_vi {Z : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {B : Set Z} (hB_conv : Convex ℝ B) {z₁ p₁ z₂ p₂ : Z}
    (hp₁ : p₁ ∈ B) (hmin₁ : ∀ q ∈ B, ‖z₁ - p₁‖ ≤ ‖z₁ - q‖)
    (hp₂ : p₂ ∈ B) (hvi₂ : ∀ q ∈ B, ⟪z₂ - p₂, q - p₂⟫ ≤ 0) :
    ‖p₁ - p₂‖ ≤ ‖z₁ - z₂‖ := by
  have h1 : ⟪z₁ - p₁, p₂ - p₁⟫ ≤ 0 :=
    inner_le_zero_of_norm_sub_min hB_conv hp₁ hmin₁ p₂ hp₂
  have h2 : ⟪z₂ - p₂, p₁ - p₂⟫ ≤ 0 := hvi₂ p₁ hp₁
  exact AnalysisBase.FunctionalAnalysis.norm_sub_le_of_inner_sub_add_nonpos (add_nonpos h1 h2)

/-- Mixed first-order optimality inequality Ekeland–Témam II(2.2) for `v ↦ J v + φ v` when `J` is
Gâteaux differentiable and `φ` is real-valued convex on `A`. -/
private theorem mixed_vi_of_isMinOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : Set V} (hA_conv : Convex ℝ A) {J φ : V → ℝ} {J' : V → StrongDual ℝ V}
    (hJ_deriv : ∀ u ∈ A, ∀ w, HasDerivAt (fun t : ℝ => J (u + t • w)) (J' u w) 0)
    (hφ_conv : ConvexOn ℝ A φ) {u₀ : V} (hu₀ : u₀ ∈ A)
    (hmin : ∀ v ∈ A, J u₀ + φ u₀ ≤ J v + φ v) :
    ∀ v ∈ A, 0 ≤ J' u₀ (v - u₀) + (φ v - φ u₀) := by
  intro v hv
  have hslope_le : ∀ t ∈ Ioo (0 : ℝ) 1,
      -(φ v - φ u₀) ≤ slope (fun s : ℝ => J (u₀ + s • (v - u₀))) 0 t := by
    intro t ht
    have hxt_mem : (1 - t) • u₀ + t • v ∈ A :=
      hA_conv hu₀ hv (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
    have hxt_eq : (1 - t) • u₀ + t • v = u₀ + t • (v - u₀) := by module
    have hφ_seg := hφ_conv.2 hu₀ hv (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
    simp only [smul_eq_mul] at hφ_seg
    rw [hxt_eq] at hxt_mem hφ_seg
    have hmin_t := hmin (u₀ + t • (v - u₀)) hxt_mem
    have hdiff : -(φ v - φ u₀) * t ≤ J (u₀ + t • (v - u₀)) - J (u₀ + (0 : ℝ) • (v - u₀)) := by
      simp only [zero_smul, add_zero]
      linarith
    rw [slope_def_field, sub_zero]
    exact (le_div_iff₀ ht.1).2 hdiff
  have hlim := (hJ_deriv u₀ hu₀ (v - u₀)).tendsto_slope_zero_right
  have hge : -(φ v - φ u₀) ≤ J' u₀ (v - u₀) := by
    refine ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht => ?_)
    have hst := hslope_le t ht
    rw [slope_def_field, sub_zero, le_div_iff₀ ht.1] at hst
    simp only [zero_add, smul_eq_mul, mem_ofPred_eq]
    rw [le_inv_mul_iff₀ ht.1]
    linarith
  linarith

/-- Telescoping Lyapunov decrease: if `0 ≤ E n`, `0 ≤ δ n`, `0 < γ`, and
`E (n + 1) + γ * δ n ≤ E n` for all `n`, then `δ n → 0`. -/
private theorem tendsto_zero_of_lyapunov_step {E δ : ℕ → ℝ} {γ : ℝ}
    (hE : ∀ n, 0 ≤ E n) (hδ : ∀ n, 0 ≤ δ n) (hγ : 0 < γ)
    (hstep : ∀ n, E (n + 1) + γ * δ n ≤ E n) :
    Tendsto δ atTop (𝓝 0) := by
  have hanti : Antitone E := antitone_nat_of_succ_le fun n => by
    linarith [hstep n, mul_nonneg hγ.le (hδ n)]
  have hbdd : BddBelow (range E) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hE n⟩
  have hE_lim : Tendsto E atTop (𝓝 (⨅ n, E n)) := tendsto_atTop_ciInf hanti hbdd
  have hE_succ : Tendsto (fun n => E (n + 1)) atTop (𝓝 (⨅ n, E n)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hE_lim
  have hdiff : Tendsto (fun n => E n - E (n + 1)) atTop (𝓝 0) := by
    simpa [sub_self] using hE_lim.sub hE_succ
  have hupper : Tendsto (fun n => (E n - E (n + 1)) / γ) atTop (𝓝 0) := by
    simpa [zero_div] using hdiff.div_const γ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hδ fun n => ?_
  rw [le_div_iff₀ hγ]
  linarith [hstep n]

/-- If `‖d n‖ ^ 2 → 0`, then `d n → 0`. -/
private theorem tendsto_zero_of_norm_sq_tendsto_zero {V : Type*} [SeminormedAddCommGroup V]
    {d : ℕ → V} (h : Tendsto (fun n => ‖d n‖ ^ 2) atTop (𝓝 0)) :
    Tendsto d atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt : Tendsto (fun n => Real.sqrt (‖d n‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp h
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-! ### Main results -/

/-- **Lemma VII.1.1** (`Strongly-Monotone-Gateaux-Strict-Convex-Coercive`, Ekeland and Témam 1999,
Chapter VII, Section 1.1, p. 187): let `A` be a convex subset of a real normed space `V` (in
particular, any real Hilbert space), and let `J : V → ℝ` be Gâteaux differentiable on `A` with
derivative `J' : V → StrongDual ℝ V` that is strongly monotone on `A` with constant `α > 0`:
`α * ‖u - v‖ ^ 2 ≤ (J' u - J' v) (u - v)` for all `u, v ∈ A`. Then `J` is strictly convex on `A`,
lower semicontinuous on `A`, satisfies the quadratic lower bound `(1.10)`
`J v + J' v (u - v) + (α / 2) * ‖u - v‖ ^ 2 ≤ J u` for all `u, v ∈ A`, and is coercive on `A` in
the sense `(1.11)` that `J u → +∞` as `‖u‖ → +∞` with `u ∈ A`. -/
theorem strictConvexOn_lsc_coercive_of_strongly_monotone_deriv {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : Set V} (hA_conv : Convex ℝ A) {J : V → ℝ} {J' : V → StrongDual ℝ V}
    (hJ_deriv : ∀ u ∈ A, ∀ w, HasDerivAt (fun t : ℝ => J (u + t • w)) (J' u w) 0)
    {α : ℝ} (hα : 0 < α)
    (hJ_mono : ∀ u ∈ A, ∀ v ∈ A, α * ‖u - v‖ ^ 2 ≤ (J' u - J' v) (u - v)) :
    StrictConvexOn ℝ A J ∧
      LowerSemicontinuousOn J A ∧
      (∀ u ∈ A, ∀ v ∈ A, J v + J' v (u - v) + (α / 2) * ‖u - v‖ ^ 2 ≤ J u) ∧
      (∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ A, R < ‖u‖ → M < J u) := by
  have hquad : ∀ u ∈ A, ∀ v ∈ A, J v + J' v (u - v) + (α / 2) * ‖u - v‖ ^ 2 ≤ J u := by
    intro u hu v hv
    let w : V := u - v
    let g : ℝ → ℝ := fun t =>
      J (v + t • w) - (J v + t * J' v w + (α / 2) * t ^ 2 * ‖w‖ ^ 2)
    let dg : ℝ → ℝ := fun t =>
      J' (v + t • w) w - (J' v w + α * t * ‖w‖ ^ 2)
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (dg t) t := by
      intro t ht
      have hJ_t : HasDerivAt (fun s : ℝ => J (v + s • w)) (J' (v + t • w) w) t :=
        hasDerivAt_along_segment hA_conv hJ_deriv hv hu ht
      have hpoly_t : HasDerivAt
          (fun s : ℝ => J v + s * J' v w + (α / 2) * s ^ 2 * ‖w‖ ^ 2)
          (J' v w + α * t * ‖w‖ ^ 2) t := by
        have h1 : HasDerivAt (fun s : ℝ => J v + s * J' v w) (0 + 1 * J' v w) t :=
          (hasDerivAt_const t (J v)).add ((hasDerivAt_id t).mul_const (J' v w))
        have h2 : HasDerivAt (fun s : ℝ => (α / 2) * s ^ 2 * ‖w‖ ^ 2)
            ((α / 2) * (2 * t ^ (2 - 1)) * ‖w‖ ^ 2) t := by
          simpa [mul_assoc] using
            (((hasDerivAt_pow 2 t).const_mul (α / 2)).mul_const (‖w‖ ^ 2))
        convert h1.add h2 using 1
        ring
      exact hJ_t.sub hpoly_t
    have hdg_nonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ dg t := by
      intro t ht
      have hmem : v + t • w ∈ A :=
        segment_mem_convex hA_conv hv hu (Ioo_subset_Icc_self ht)
      have hmono_t := hJ_mono (v + t • w) hmem v hv
      have hsub : v + t • w - v = t • w := by abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, mul_pow,
        sub_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hmono_t
      have hcancel : α * t * ‖w‖ ^ 2 ≤ J' (v + t • w) w - J' v w := by
        have hmul : t * (α * t * ‖w‖ ^ 2) ≤ t * (J' (v + t • w) w - J' v w) := by
          linarith
        exact le_of_mul_le_mul_left hmul ht.1
      dsimp [dg]
      linarith
    have hmono_g : MonotoneOn g (Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt) ?_ ?_
      · rw [interior_Icc]
        exact fun t ht =>
          (hg_deriv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [(hg_deriv t (Ioo_subset_Icc_self ht)).deriv]
        exact hdg_nonneg t ht
    have hg01 : g 0 ≤ g 1 := hmono_g ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have hv1 : v + (1 : ℝ) • w = u := by
      dsimp [w]
      module
    dsimp [g] at hg01
    rw [zero_smul, add_zero, hv1] at hg01
    linarith
  have hstrict : StrictConvexOn ℝ A J := by
    refine ⟨hA_conv, fun u hu v hv huv a b ha hb hab => ?_⟩
    set z : V := a • u + b • v with hz_def
    have hzA : z ∈ A := hA_conv hu hv ha.le hb.le hab
    have hzu := hquad u hu z hzA
    have hzv := hquad v hv z hzA
    have hlin : a * J' z (u - z) + b * J' z (v - z) = 0 := by
      have hvec : a • (u - z) + b • (v - z) = 0 := by
        rw [hz_def]
        calc
          a • (u - (a • u + b • v)) + b • (v - (a • u + b • v))
              = (a - (a + b) * a) • u + (b - (a + b) * b) • v := by module
          _ = 0 := by simp [hab]
      calc
        a * J' z (u - z) + b * J' z (v - z)
            = J' z (a • (u - z) + b • (v - z)) := by
              rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        _ = 0 := by rw [hvec, map_zero]
    have huz_eq : u - z = b • (u - v) := by
      rw [hz_def]
      calc
        u - (a • u + b • v) = (a + b) • u - (a • u + b • v) := by rw [hab, one_smul]
        _ = b • (u - v) := by module
    have huz_pos : 0 < ‖u - z‖ ^ 2 := by
      rw [huz_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hb]
      exact sq_pos_of_pos (mul_pos hb (norm_sub_pos_iff.mpr huv))
    have hq_pos : 0 < a * ((α / 2) * ‖u - z‖ ^ 2) + b * ((α / 2) * ‖v - z‖ ^ 2) :=
      add_pos_of_pos_of_nonneg
        (mul_pos ha (mul_pos (half_pos hα) huz_pos))
        (mul_nonneg hb.le (mul_nonneg (half_pos hα).le (sq_nonneg _)))
    have hcomb :
        (a + b) * J z + (a * J' z (u - z) + b * J' z (v - z)) +
          (a * ((α / 2) * ‖u - z‖ ^ 2) + b * ((α / 2) * ‖v - z‖ ^ 2)) ≤
          a * J u + b * J v := by
      nlinarith [ha.le, hb.le]
    rw [hab, one_mul, hlin, add_zero] at hcomb
    simp only [smul_eq_mul]
    linarith
  have hlsc : LowerSemicontinuousOn J A := by
    intro v hv y hy
    let φ : V → ℝ := fun u => J v + J' v (u - v)
    have hφ_cont : Continuous φ :=
      continuous_const.add ((J' v).continuous.comp (continuous_id.sub continuous_const))
    have hy_φ : y < φ v := by
      dsimp [φ]
      simpa using hy
    have hev : ∀ᶠ u in 𝓝[A] v, y < φ u :=
      (hφ_cont.continuousWithinAt.tendsto.eventually (eventually_gt_nhds hy_φ))
    filter_upwards [hev, self_mem_nhdsWithin] with u hu_gt huA
    have hq := hquad u huA v hv
    have hsq : 0 ≤ (α / 2) * ‖u - v‖ ^ 2 := mul_nonneg (half_pos hα).le (sq_nonneg _)
    dsimp [φ] at hu_gt
    linarith
  have hcoer : ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ A, R < ‖u‖ → M < J u := by
    intro M
    rcases A.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · exact ⟨0, fun _ hu => False.elim hu⟩
    · set K : ℝ := ‖J' v₀‖
      set C₀ : ℝ := J v₀ - K ^ 2 / (2 * α)
      set D : ℝ := K / α + Real.sqrt ((2 / α) * (max (M - C₀) 0 + 1))
      refine ⟨‖v₀‖ + max D 0, fun u hu hR => ?_⟩
      have hd_gt : max D 0 < ‖u - v₀‖ := by
        have htri : ‖u‖ - ‖v₀‖ ≤ ‖u - v₀‖ := norm_sub_norm_le u v₀
        linarith
      have hd_D : D < ‖u - v₀‖ := lt_of_le_of_lt (le_max_left D 0) hd_gt
      have hquad_u := hquad u hu v₀ hv₀
      have hdual_ge : -(K * ‖u - v₀‖) ≤ J' v₀ (u - v₀) := by
        have habs : |J' v₀ (u - v₀)| ≤ K * ‖u - v₀‖ := by
          simpa [Real.norm_eq_abs] using (J' v₀).le_opNorm (u - v₀)
        linarith [(abs_le.mp habs).1]
      set s : ℝ := Real.sqrt ((2 / α) * (max (M - C₀) 0 + 1))
      have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
      have hshift_gt : s < ‖u - v₀‖ - K / α := by
        dsimp [D] at hd_D
        linarith
      have hshift_sq : s ^ 2 < (‖u - v₀‖ - K / α) ^ 2 := by
        refine sq_lt_sq.mpr ?_
        rwa [abs_of_nonneg hs_nonneg, abs_of_pos (lt_of_le_of_lt hs_nonneg hshift_gt)]
      have hs_sq : (α / 2) * s ^ 2 = max (M - C₀) 0 + 1 := by
        have harg_nonneg : 0 ≤ (2 / α) * (max (M - C₀) 0 + 1) :=
          mul_nonneg (div_nonneg zero_le_two hα.le) (by positivity)
        dsimp [s]
        rw [Real.sq_sqrt harg_nonneg]
        field_simp [hα.ne']
      have halg :
          J v₀ - K * ‖u - v₀‖ + (α / 2) * ‖u - v₀‖ ^ 2 =
            C₀ + (α / 2) * (‖u - v₀‖ - K / α) ^ 2 := by
        dsimp [C₀]
        field_simp [hα.ne']
        ring
      have hM_le : M ≤ C₀ + max (M - C₀) 0 := by
        have := le_max_left (M - C₀) 0
        linarith
      have hgt_sq : (α / 2) * s ^ 2 < (α / 2) * (‖u - v₀‖ - K / α) ^ 2 :=
        mul_lt_mul_of_pos_left hshift_sq (half_pos hα)
      linarith
  exact ⟨hstrict, hlsc, hquad, hcoer⟩

/-- **Proposition VII.1.1: Convergence of Uzawa's Algorithm** (`Uzawa-Algorithm-Convergence`,
Ekeland and Témam 1999, Chapter VII, Section 1.1, p. 189): let `A ⊆ V` be a convex subset of a
real normed space `V`, let `B ⊆ Z` be a convex subset of a real inner product space `Z`, let
`J : V → ℝ` be Gâteaux differentiable on `A` with strongly monotone derivative (`α > 0`), let
`Φ : V → Z` satisfy convexity of `v ↦ ⟪p, Φ v⟫` on `A` for every `p ∈ B` and be `c`-Lipschitz on
`A` (correcting the exponent typo `‖u - v‖_V^2` in `(1.9)` on p. 187 to `‖u - v‖`, as used in
`(1.12)` and `(1.29)`), and assume `(u_bar, p_bar) ∈ A × B` is a saddle point of
`L(u, p) = J u + ⟪p, Φ u⟫` on `A × B` (taken directly as a hypothesis in place of Lemma VII.1.2,
which removes the need for boundedness of `B`). If sequences `u : ℕ → V` in `A`, `p : ℕ → Z` in
`B`, and step sizes `ρ : ℕ → ℝ` satisfy `0 < ρ_min ≤ ρ n ≤ ρ_max` with `c ^ 2 * ρ_max < 2 * α`,
`u n` minimizes `v ↦ J v + ⟪p n, Φ v⟫` on `A`, and `p (n + 1)` minimizes distance to
`p n + ρ n • Φ (u n)` on `B`, then `u n → u_bar` strongly in `V`. -/
theorem uzawa_tendsto {V Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {A : Set V} {B : Set Z} (hA_conv : Convex ℝ A) (hB_conv : Convex ℝ B)
    {J : V → ℝ} {J' : V → StrongDual ℝ V} {Φ : V → Z}
    (hJ_deriv : ∀ u ∈ A, ∀ w, HasDerivAt (fun t : ℝ => J (u + t • w)) (J' u w) 0)
    {α c : ℝ} (hα : 0 < α)
    (hJ_mono : ∀ u ∈ A, ∀ v ∈ A, α * ‖u - v‖ ^ 2 ≤ (J' u - J' v) (u - v))
    (hΦ_conv : ∀ p ∈ B, ConvexOn ℝ A (fun v => ⟪p, Φ v⟫))
    (hΦ_lip : ∀ u ∈ A, ∀ v ∈ A, ‖Φ u - Φ v‖ ≤ c * ‖u - v‖)
    {u_bar : V} (hu_bar : u_bar ∈ A) {p_bar : Z} (hp_bar : p_bar ∈ B)
    (hsaddle : IsSaddlePointOn A B (fun u p => J u + ⟪p, Φ u⟫) u_bar p_bar)
    {u : ℕ → V} {p : ℕ → Z} {ρ : ℕ → ℝ} {ρ_min ρ_max : ℝ}
    (hρ_min : 0 < ρ_min) (hρ_bounds : ∀ n, ρ_min ≤ ρ n ∧ ρ n ≤ ρ_max)
    (hρ_max : c ^ 2 * ρ_max < 2 * α)
    (hu_mem : ∀ n, u n ∈ A)
    (hu_min : ∀ n, ∀ v ∈ A, J (u n) + ⟪p n, Φ (u n)⟫ ≤ J v + ⟪p n, Φ v⟫)
    (hp_mem : ∀ n, p n ∈ B)
    (hp_proj : ∀ n, ∀ q ∈ B,
      ‖(p n + ρ n • Φ (u n)) - p (n + 1)‖ ≤ ‖(p n + ρ n • Φ (u n)) - q‖) :
    Tendsto u atTop (𝓝 u_bar) := by
  have _hJ_strict :=
    (strictConvexOn_lsc_coercive_of_strongly_monotone_deriv hA_conv hJ_deriv hα hJ_mono).1
  have hbar_min : ∀ v ∈ A, J u_bar + ⟪p_bar, Φ u_bar⟫ ≤ J v + ⟪p_bar, Φ v⟫ :=
    fun v hv => hsaddle v hv p_bar hp_bar
  have hbar_dual : ∀ q ∈ B, ⟪q - p_bar, Φ u_bar⟫ ≤ 0 := by
    intro q hq
    have hle := hsaddle u_bar hu_bar q hq
    rw [inner_sub_left]
    linarith
  have hvi_bar : ∀ v ∈ A, 0 ≤ J' u_bar (v - u_bar) + ⟪p_bar, Φ v - Φ u_bar⟫ := by
    intro v hv
    have h := mixed_vi_of_isMinOn hA_conv hJ_deriv (hΦ_conv p_bar hp_bar) hu_bar hbar_min v hv
    rwa [← inner_sub_right] at h
  let r : ℕ → Z := fun n => p n - p_bar
  set β : ℝ := ρ_min * (2 * α - c ^ 2 * ρ_max) with hβ_def
  have hβ_pos : 0 < β := mul_pos hρ_min (by linarith)
  have hlyap : ∀ n, ‖r (n + 1)‖ ^ 2 + β * ‖u n - u_bar‖ ^ 2 ≤ ‖r n‖ ^ 2 := by
    intro n
    have hρn_pos : 0 < ρ n := lt_of_lt_of_le hρ_min (hρ_bounds n).1
    have hvi_n : 0 ≤ J' (u n) (u_bar - u n) + ⟪p n, Φ u_bar - Φ (u n)⟫ := by
      have h := mixed_vi_of_isMinOn hA_conv hJ_deriv
        (hΦ_conv (p n) (hp_mem n)) (hu_mem n) (hu_min n) u_bar hu_bar
      rwa [← inner_sub_right] at h
    have hvi_bar_n : 0 ≤ J' u_bar (u n - u_bar) + ⟪p_bar, Φ (u n) - Φ u_bar⟫ :=
      hvi_bar (u n) (hu_mem n)
    have hsum_vi :
        (J' (u n) - J' u_bar) (u n - u_bar) + ⟪r n, Φ (u n) - Φ u_bar⟫ ≤ 0 := by
      have hJ_flip : J' (u n) (u_bar - u n) = -J' (u n) (u n - u_bar) := by
        rw [← map_neg, neg_sub]
      have hΦ_flip : ⟪p n, Φ u_bar - Φ (u n)⟫ = -⟪p n, Φ (u n) - Φ u_bar⟫ := by
        rw [← inner_neg_right, neg_sub]
      dsimp [r]
      rw [sub_apply, inner_sub_left]
      linarith
    have hmono_n := hJ_mono (u n) (hu_mem n) u_bar hu_bar
    have hinner_le : ⟪r n, Φ (u n) - Φ u_bar⟫ ≤ -(α * ‖u n - u_bar‖ ^ 2) := by
      linarith
    have hbar_proj_vi : ∀ q ∈ B, ⟪(p_bar + ρ n • Φ u_bar) - p_bar, q - p_bar⟫ ≤ 0 := by
      intro q hq
      have hsub : (p_bar + ρ n • Φ u_bar) - p_bar = ρ n • Φ u_bar := by abel
      rw [hsub, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
      exact mul_nonpos_of_nonneg_of_nonpos hρn_pos.le (hbar_dual q hq)
    have hr_step : ‖r (n + 1)‖ ≤ ‖r n + ρ n • (Φ (u n) - Φ u_bar)‖ := by
      have hzdiff :
          (p n + ρ n • Φ (u n)) - (p_bar + ρ n • Φ u_bar) =
            r n + ρ n • (Φ (u n) - Φ u_bar) := by
        dsimp [r]
        module
      rw [← hzdiff]
      exact norm_sub_le_of_proj_and_vi hB_conv
        (hp_mem (n + 1)) (hp_proj n) hp_bar hbar_proj_vi
    have hr_sq :
        ‖r (n + 1)‖ ^ 2 ≤ ‖r n + ρ n • (Φ (u n) - Φ u_bar)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hr_step 2
    have hexpand :
        ‖r n + ρ n • (Φ (u n) - Φ u_bar)‖ ^ 2 =
          ‖r n‖ ^ 2 + 2 * ρ n * ⟪r n, Φ (u n) - Φ u_bar⟫ +
            (ρ n) ^ 2 * ‖Φ (u n) - Φ u_bar‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hρn_pos, mul_pow]
      ring
    have hlip_n := hΦ_lip (u n) (hu_mem n) u_bar hu_bar
    have hlip_sq : ‖Φ (u n) - Φ u_bar‖ ^ 2 ≤ c ^ 2 * ‖u n - u_bar‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hlip_n 2
      rwa [mul_pow] at h1
    have hterm1 :
        2 * ρ n * ⟪r n, Φ (u n) - Φ u_bar⟫ ≤ -(2 * α * ρ n * ‖u n - u_bar‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_left hinner_le (by positivity : 0 ≤ 2 * ρ n)
      linarith
    have hterm2 :
        (ρ n) ^ 2 * ‖Φ (u n) - Φ u_bar‖ ^ 2 ≤ c ^ 2 * (ρ n) ^ 2 * ‖u n - u_bar‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hlip_sq (sq_nonneg (ρ n))
      linarith
    have hcoef_ge : β ≤ 2 * α * ρ n - c ^ 2 * (ρ n) ^ 2 := by
      have hc2_le : c ^ 2 * ρ n ≤ c ^ 2 * ρ_max :=
        mul_le_mul_of_nonneg_left (hρ_bounds n).2 (sq_nonneg c)
      have hfactor_nonneg : 0 ≤ 2 * α - c ^ 2 * ρ_max := by linarith
      calc
        β = ρ_min * (2 * α - c ^ 2 * ρ_max) := hβ_def
        _ ≤ ρ n * (2 * α - c ^ 2 * ρ_max) :=
          mul_le_mul_of_nonneg_right (hρ_bounds n).1 hfactor_nonneg
        _ ≤ ρ n * (2 * α - c ^ 2 * ρ n) :=
          mul_le_mul_of_nonneg_left (by linarith) hρn_pos.le
        _ = 2 * α * ρ n - c ^ 2 * (ρ n) ^ 2 := by ring
    have hcoef_mul :
        β * ‖u n - u_bar‖ ^ 2 ≤
          (2 * α * ρ n - c ^ 2 * (ρ n) ^ 2) * ‖u n - u_bar‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoef_ge (sq_nonneg _)
    linarith
  have hsq_zero : Tendsto (fun n => ‖u n - u_bar‖ ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_lyapunov_step (E := fun n => ‖r n‖ ^ 2)
      (fun n => sq_nonneg _) (fun n => sq_nonneg _) hβ_pos hlyap
  have hdiff_zero : Tendsto (fun n => u n - u_bar) atTop (𝓝 0) :=
    tendsto_zero_of_norm_sq_tendsto_zero hsq_zero
  simpa using hdiff_zero.add_const u_bar

/-- **Proposition VII.1.2, step-size contraction bound** (`Arrow-Hurwicz-Contraction-Step`,
Ekeland and Témam 1999, Chapter VII, Section 1.2, p. 192): if `A : V →L[ℝ] V` on a real inner
product space `V` is symmetric (`⟪A u, v⟫ = ⟪u, A v⟫`) and coercive with constant `α > 0`
(`α * ‖v‖ ^ 2 ≤ ⟪A v, v⟫`), then for every `ρ₁ > 0` satisfying `ρ₁ * ‖A‖ < 2`, the operator
`I - ρ₁ • A` is a strict contraction: `‖ContinuousLinearMap.id ℝ V - ρ₁ • A‖ < 1`. In particular,
admissible step sizes `ρ₁, ρ₂ > 0` satisfying the Arrow–Hurwicz condition
`ρ₁ * ρ₂ * ‖Φ‖ ^ 2 < 2 * (1 - ‖ContinuousLinearMap.id ℝ V - ρ₁ • A‖)` always exist. -/
theorem norm_id_sub_smul_lt_one_of_symmetric_coercive {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : V →L[ℝ] V) {α : ℝ} (hα : 0 < α)
    (hA_symm : ∀ u v : V, ⟪A u, v⟫ = ⟪u, A v⟫)
    (hA_coer : ∀ v : V, α * ‖v‖ ^ 2 ≤ ⟪A v, v⟫)
    {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁_max : ρ₁ * ‖A‖ < 2) :
    ‖ContinuousLinearMap.id ℝ V - ρ₁ • A‖ < 1 := by
  set T : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - ρ₁ • A with hT_def
  by_cases htriv : ∀ v : V, v = 0
  · have hT0 : T = 0 := by
      ext v
      simp [htriv v]
    rw [hT0, norm_zero]
    exact zero_lt_one
  · push Not at htriv
    obtain ⟨v₀, hv₀⟩ := htriv
    have hv₀_sq : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀)
    have hα_le_norm : α ≤ ‖A‖ := by
      have h1 : α * ‖v₀‖ ^ 2 ≤ ⟪A v₀, v₀⟫ := hA_coer v₀
      have h2 : ⟪A v₀, v₀⟫ ≤ ‖A‖ * ‖v₀‖ ^ 2 := by
        calc
          ⟪A v₀, v₀⟫ ≤ ‖A v₀‖ * ‖v₀‖ := real_inner_le_norm _ _
          _ ≤ (‖A‖ * ‖v₀‖) * ‖v₀‖ := mul_le_mul_of_nonneg_right (A.le_opNorm v₀) (norm_nonneg _)
          _ = ‖A‖ * ‖v₀‖ ^ 2 := by ring
      exact le_of_mul_le_mul_right (h1.trans h2) hv₀_sq
    set β : ℝ := max |1 - ρ₁ * α| |1 - ρ₁ * ‖A‖| with hβ_def
    have hβ_nonneg : 0 ≤ β := le_trans (abs_nonneg _) (le_max_left _ _)
    have hβ_lt_one : β < 1 := by
      have hρα_pos : 0 < ρ₁ * α := mul_pos hρ₁ hα
      have hρα_lt : ρ₁ * α < 2 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hα_le_norm hρ₁.le) hρ₁_max
      have hρA_pos : 0 < ρ₁ * ‖A‖ := mul_pos hρ₁ (lt_of_lt_of_le hα hα_le_norm)
      exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)
        (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have hT_symm : ∀ u v : V, ⟪T u, v⟫ = ⟪u, T v⟫ := by
      intro u v
      rw [hT_def]
      simp only [sub_apply, ContinuousLinearMap.id_apply,
        smul_apply, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real, hA_symm u v]
    have hT_quad : ∀ v : V, |⟪T v, v⟫| ≤ β * ‖v‖ ^ 2 := by
      intro v
      have hTv : ⟪T v, v⟫ = ‖v‖ ^ 2 - ρ₁ * ⟪A v, v⟫ := by
        rw [hT_def, sub_apply, ContinuousLinearMap.id_apply,
          smul_apply, inner_sub_left, inner_smul_left,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      have hAv_low : α * ‖v‖ ^ 2 ≤ ⟪A v, v⟫ := hA_coer v
      have hAv_up : ⟪A v, v⟫ ≤ ‖A‖ * ‖v‖ ^ 2 := by
        calc
          ⟪A v, v⟫ ≤ ‖A v‖ * ‖v‖ := real_inner_le_norm _ _
          _ ≤ (‖A‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (A.le_opNorm v) (norm_nonneg _)
          _ = ‖A‖ * ‖v‖ ^ 2 := by ring
      have hlow : (1 - ρ₁ * ‖A‖) * ‖v‖ ^ 2 ≤ ⟪T v, v⟫ := by
        rw [hTv]
        nlinarith [hρ₁.le]
      have hup : ⟪T v, v⟫ ≤ (1 - ρ₁ * α) * ‖v‖ ^ 2 := by
        rw [hTv]
        nlinarith [hρ₁.le]
      have habs1 : -(β * ‖v‖ ^ 2) ≤ (1 - ρ₁ * ‖A‖) * ‖v‖ ^ 2 := by
        have h1 : -β ≤ 1 - ρ₁ * ‖A‖ := by
          have := le_max_right |1 - ρ₁ * α| |1 - ρ₁ * ‖A‖|
          have := neg_abs_le (1 - ρ₁ * ‖A‖)
          linarith
        nlinarith [sq_nonneg ‖v‖]
      have habs2 : (1 - ρ₁ * α) * ‖v‖ ^ 2 ≤ β * ‖v‖ ^ 2 := by
        have h2 : 1 - ρ₁ * α ≤ β :=
          le_trans (le_abs_self _) (le_max_left _ _)
        exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      exact abs_le.mpr ⟨le_trans habs1 hlow, le_trans hup habs2⟩
    have hT_bound : ∀ u : V, ‖T u‖ ≤ β * ‖u‖ := by
      intro u
      by_cases hTu : T u = 0
      · rw [hTu, norm_zero]
        exact mul_nonneg hβ_nonneg (norm_nonneg _)
      · have hu : u ≠ 0 := by
          intro hu0
          exact hTu (by simp [hu0])
        have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
        have hTu_pos : 0 < ‖T u‖ := norm_pos_iff.mpr hTu
        set t : ℝ := ‖u‖ / ‖T u‖ with ht_def
        have ht_pos : 0 < t := div_pos hu_pos hTu_pos
        set w : V := t • T u with hw_def
        have hw_norm : ‖w‖ = ‖u‖ := by
          rw [hw_def, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, ht_def,
            div_mul_cancel₀ _ hTu_pos.ne']
        have hpolar : ⟪T (u + w), u + w⟫ - ⟪T (u - w), u - w⟫ = 4 * ‖u‖ * ‖T u‖ := by
          have hsym_uw : ⟪T w, u⟫ = ⟪T u, w⟫ := by
            rw [hT_symm w u, real_inner_comm]
          have hexp1 : ⟪T (u + w), u + w⟫ = ⟪T u, u⟫ + 2 * ⟪T u, w⟫ + ⟪T w, w⟫ := by
            rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsym_uw]
            ring
          have hexp2 : ⟪T (u - w), u - w⟫ = ⟪T u, u⟫ - 2 * ⟪T u, w⟫ + ⟪T w, w⟫ := by
            rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym_uw]
            ring
          have hTuw : ⟪T u, w⟫ = ‖u‖ * ‖T u‖ := by
            rw [hw_def, inner_smul_right, real_inner_self_eq_norm_sq, ht_def]
            field_simp [hTu_pos.ne']
          linarith
        have hpar : ‖u + w‖ ^ 2 + ‖u - w‖ ^ 2 = 4 * ‖u‖ ^ 2 := by
          rw [norm_add_sq_real, norm_sub_sq_real, hw_norm]
          ring
        have hquad_sum :
            ⟪T (u + w), u + w⟫ - ⟪T (u - w), u - w⟫ ≤ 4 * β * ‖u‖ ^ 2 := by
          have h1 := le_abs_self ⟪T (u + w), u + w⟫
          have h2 := neg_le_abs ⟪T (u - w), u - w⟫
          have h3 := hT_quad (u + w)
          have h4 := hT_quad (u - w)
          have h5 : β * (‖u + w‖ ^ 2 + ‖u - w‖ ^ 2) = β * (4 * ‖u‖ ^ 2) :=
            congr_arg (β * ·) hpar
          linarith
        have h4 : 4 * ‖u‖ * ‖T u‖ ≤ 4 * ‖u‖ * (β * ‖u‖) := by linarith
        exact le_of_mul_le_mul_left h4 (by positivity)
    exact lt_of_le_of_lt (T.opNorm_le_bound hβ_nonneg hT_bound) hβ_lt_one

/-- **Proposition VII.1.2: Convergence of the Arrow–Hurwicz Algorithm**
(`Arrow-Hurwicz-Algorithm-Convergence`, Ekeland and Témam 1999, Chapter VII, Section 1.2, p. 192):
let `V` and `Z` be real Hilbert spaces, let `B ⊆ Z` be a convex subset, let `A : V →L[ℝ] V` be a
symmetric continuous linear operator (`⟪A u, v⟫ = ⟪u, A v⟫`, identified via the Riesz isomorphism
`S : V ≃ V'` of `(1.42)`), let `ℓ : V`, let `Φ : V →L[ℝ] Z`, and assume `(u_bar, p_bar)` with
`p_bar ∈ B` is a saddle point on `V × B` of the quadratic Lagrangian
`L(u, p) = (1 / 2) * ⟪A u, u⟫ - ⟪ℓ, u⟫ + ⟪p, Φ u⟫` (fixing the missing `1 / 2` factor in `(1.36)`
on p. 191 so that `J'(u) = A u - ℓ` matches `(1.39)` and `(1.41)`, and taking existence of the
saddle point as a hypothesis since `B` is not assumed bounded in `(1.33)`). If sequences
`u : ℕ → V` and `p : ℕ → B` satisfy the Arrow–Hurwicz iteration
`u (n + 1) = u n - ρ₁ • (A (u n) - ℓ + Φ.adjoint (p n))` and `p (n + 1)` minimizes distance to
`p n + ρ₂ • Φ (u (n + 1))` on `B` with step sizes `ρ₁ > 0`, `ρ₂ > 0` satisfying
`ρ₁ * ρ₂ * ‖Φ‖ ^ 2 < 2 * (1 - ‖ContinuousLinearMap.id ℝ V - ρ₁ • A‖)`, then `u n → u_bar` strongly
in `V`. -/
theorem arrow_hurwicz_tendsto {V Z : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {B : Set Z} (hB_conv : Convex ℝ B)
    (A : V →L[ℝ] V) (ℓ : V) (Φ : V →L[ℝ] Z)
    (hA_symm : ∀ u v : V, ⟪A u, v⟫ = ⟪u, A v⟫)
    {u_bar : V} {p_bar : Z} (hp_bar : p_bar ∈ B)
    (hsaddle : IsSaddlePointOn Set.univ B
      (fun u p => (1 / 2 : ℝ) * ⟪A u, u⟫ - ⟪ℓ, u⟫ + ⟪p, Φ u⟫) u_bar p_bar)
    {u : ℕ → V} {p : ℕ → Z} {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hstep : ρ₁ * ρ₂ * ‖Φ‖ ^ 2 < 2 * (1 - ‖ContinuousLinearMap.id ℝ V - ρ₁ • A‖))
    (hu_step : ∀ n, u (n + 1) = u n - ρ₁ • (A (u n) - ℓ + Φ.adjoint (p n)))
    (hp_mem : ∀ n, p n ∈ B)
    (hp_proj : ∀ n, ∀ q ∈ B,
      ‖(p n + ρ₂ • Φ (u (n + 1))) - p (n + 1)‖ ≤ ‖(p n + ρ₂ • Φ (u (n + 1))) - q‖) :
    Tendsto u atTop (𝓝 u_bar) := by
  have hbar_dual : ∀ q ∈ B, ⟪q - p_bar, Φ u_bar⟫ ≤ 0 := by
    intro q hq
    have hle := hsaddle u_bar (mem_univ u_bar) q hq
    rw [inner_sub_left]
    linarith
  have hbar_eq : A u_bar - ℓ + Φ.adjoint p_bar = 0 := by
    set g : V := A u_bar - ℓ + Φ.adjoint p_bar with hg_def
    have hvar : ∀ (d : V) (t : ℝ), 0 ≤ t * ⟪g, d⟫ + (1 / 2 : ℝ) * t ^ 2 * ⟪A d, d⟫ := by
      intro d t
      have hle := hsaddle (u_bar + t • d) (mem_univ _) p_bar hp_bar
      dsimp only at hle
      have hsym_ud : ⟪A d, u_bar⟫ = ⟪A u_bar, d⟫ := by
        rw [hA_symm d u_bar, real_inner_comm]
      have hquad_exp :
          (1 / 2 : ℝ) * ⟪A (u_bar + t • d), u_bar + t • d⟫ - (1 / 2 : ℝ) * ⟪A u_bar, u_bar⟫ =
            t * ⟪A u_bar, d⟫ + (1 / 2 : ℝ) * t ^ 2 * ⟪A d, d⟫ := by
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left,
          RCLike.conj_to_real, hsym_ud]
        ring
      have hlin_exp : ⟪ℓ, u_bar + t • d⟫ - ⟪ℓ, u_bar⟫ = t * ⟪ℓ, d⟫ := by
        rw [inner_add_right, inner_smul_right]
        ring
      have hphi_exp : ⟪p_bar, Φ (u_bar + t • d)⟫ - ⟪p_bar, Φ u_bar⟫ = t * ⟪Φ.adjoint p_bar, d⟫ := by
        rw [map_add, map_smul, inner_add_right, inner_smul_right,
          ← ContinuousLinearMap.adjoint_inner_left Φ d p_bar]
        ring
      have hg_inner : t * ⟪g, d⟫ =
          t * ⟪A u_bar, d⟫ - t * ⟪ℓ, d⟫ + t * ⟪Φ.adjoint p_bar, d⟫ := by
        rw [hg_def, inner_add_left, inner_sub_left]
        ring
      linarith
    by_contra hg_ne
    have hg_sq_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg_ne)
    by_cases hAg : ⟪A g, g⟫ ≤ 0
    · have h1 := hvar (-g) 1
      rw [inner_neg_right, real_inner_self_eq_norm_sq, map_neg, inner_neg_left,
        inner_neg_right, neg_neg] at h1
      linarith
    · push Not at hAg
      set t₀ : ℝ := ‖g‖ ^ 2 / ⟪A g, g⟫
      have ht₀_pos : 0 < t₀ := div_pos hg_sq_pos hAg
      have h1 := hvar (-g) t₀
      rw [inner_neg_right, real_inner_self_eq_norm_sq, map_neg, inner_neg_left,
        inner_neg_right, neg_neg] at h1
      have hsimp :
          t₀ * -‖g‖ ^ 2 + (1 / 2 : ℝ) * t₀ ^ 2 * ⟪A g, g⟫ =
            -((1 / 2 : ℝ) * (‖g‖ ^ 2) ^ 2 / ⟪A g, g⟫) := by
        dsimp [t₀]
        field_simp [hAg.ne']
        ring
      rw [hsimp] at h1
      have hnum : 0 < (1 / 2 : ℝ) * (‖g‖ ^ 2) ^ 2 / ⟪A g, g⟫ := by positivity
      linarith
  let w : ℕ → V := fun n => u n - u_bar
  let r : ℕ → Z := fun n => p n - p_bar
  let T : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - ρ₁ • A
  set β : ℝ := ‖T‖ with hβ_def
  have hβ_nonneg : 0 ≤ β := norm_nonneg T
  set lam : ℝ := ρ₂ / ρ₁ with hlam_def
  have hlam_pos : 0 < lam := div_pos hρ₂ hρ₁
  set γ : ℝ := lam * (2 * (1 - β) - ρ₁ * ρ₂ * ‖Φ‖ ^ 2) with hγ_def
  have hγ_pos : 0 < γ := mul_pos hlam_pos (by linarith)
  let E : ℕ → ℝ := fun n => ‖r n‖ ^ 2 + lam * β * ‖w n‖ ^ 2
  have hE_nonneg : ∀ n, 0 ≤ E n := fun n =>
    add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hlam_pos.le hβ_nonneg) (sq_nonneg _))
  have hlyap : ∀ n, E (n + 1) + γ * ‖w (n + 1)‖ ^ 2 ≤ E n := by
    intro n
    have hbar_proj_vi : ∀ q ∈ B, ⟪(p_bar + ρ₂ • Φ u_bar) - p_bar, q - p_bar⟫ ≤ 0 := by
      intro q hq
      have hsub : (p_bar + ρ₂ • Φ u_bar) - p_bar = ρ₂ • Φ u_bar := by abel
      rw [hsub, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
      exact mul_nonpos_of_nonneg_of_nonpos hρ₂.le (hbar_dual q hq)
    have hr_step : ‖r (n + 1)‖ ≤ ‖r n + ρ₂ • Φ (w (n + 1))‖ := by
      have hzdiff :
          (p n + ρ₂ • Φ (u (n + 1))) - (p_bar + ρ₂ • Φ u_bar) =
            r n + ρ₂ • Φ (w (n + 1)) := by
        dsimp [r, w]
        rw [map_sub]
        module
      rw [← hzdiff]
      exact norm_sub_le_of_proj_and_vi hB_conv
        (hp_mem (n + 1)) (hp_proj n) hp_bar hbar_proj_vi
    have hr_sq : ‖r (n + 1)‖ ^ 2 ≤ ‖r n + ρ₂ • Φ (w (n + 1))‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hr_step 2
    have hr_expand :
        ‖r n + ρ₂ • Φ (w (n + 1))‖ ^ 2 =
          ‖r n‖ ^ 2 + 2 * ρ₂ * ⟪r n, Φ (w (n + 1))⟫ + ρ₂ ^ 2 * ‖Φ (w (n + 1))‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hρ₂, mul_pow]
      ring
    have hΦ_norm_sq : ‖Φ (w (n + 1))‖ ^ 2 ≤ ‖Φ‖ ^ 2 * ‖w (n + 1)‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (Φ.le_opNorm (w (n + 1))) 2
      rwa [mul_pow] at h1
    have hΦ_term :
        ρ₂ ^ 2 * ‖Φ (w (n + 1))‖ ^ 2 ≤ ρ₂ ^ 2 * ‖Φ‖ ^ 2 * ‖w (n + 1)‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hΦ_norm_sq (sq_nonneg ρ₂)
      linarith
    have hw_rec : w (n + 1) = T (w n) - ρ₁ • Φ.adjoint (r n) := by
      have hstep_n := hu_step n
      have hlin_sub :
          (A (u n) - ℓ + Φ.adjoint (p n)) - (A u_bar - ℓ + Φ.adjoint p_bar) =
            A (w n) + Φ.adjoint (r n) := by
        dsimp [w, r]
        rw [map_sub, map_sub]
        abel
      dsimp [w, T]
      rw [hstep_n, sub_apply, ContinuousLinearMap.id_apply, smul_apply]
      calc
        u n - ρ₁ • (A (u n) - ℓ + Φ.adjoint (p n)) - u_bar
            = (u n - u_bar) - ρ₁ • ((A (u n) - ℓ + Φ.adjoint (p n)) - 0) := by
              rw [sub_zero]; abel
        _ = (u n - u_bar) - ρ₁ • (A (w n) + Φ.adjoint (r n)) := by
              rw [← hbar_eq, hlin_sub]
        _ = (u n - u_bar - ρ₁ • A (w n)) - ρ₁ • Φ.adjoint (r n) := by
              rw [smul_add]; abel
    have hw_inner :
        ‖w (n + 1)‖ ^ 2 =
          ⟪T (w n), w (n + 1)⟫ - ρ₁ * ⟪r n, Φ (w (n + 1))⟫ := by
      calc
        ‖w (n + 1)‖ ^ 2 = ⟪w (n + 1), w (n + 1)⟫ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪T (w n) - ρ₁ • Φ.adjoint (r n), w (n + 1)⟫ := by rw [hw_rec]
        _ = ⟪T (w n), w (n + 1)⟫ - ρ₁ * ⟪Φ.adjoint (r n), w (n + 1)⟫ := by
              rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
        _ = ⟪T (w n), w (n + 1)⟫ - ρ₁ * ⟪r n, Φ (w (n + 1))⟫ := by
              rw [ContinuousLinearMap.adjoint_inner_left]
    have hT_cs :
        ⟪T (w n), w (n + 1)⟫ ≤ (β / 2) * ‖w n‖ ^ 2 + (β / 2) * ‖w (n + 1)‖ ^ 2 := by
      have h1 : ⟪T (w n), w (n + 1)⟫ ≤ β * (‖w n‖ * ‖w (n + 1)‖) := by
        calc
          ⟪T (w n), w (n + 1)⟫ ≤ ‖T (w n)‖ * ‖w (n + 1)‖ := real_inner_le_norm _ _
          _ ≤ (β * ‖w n‖) * ‖w (n + 1)‖ :=
                mul_le_mul_of_nonneg_right (T.le_opNorm (w n)) (norm_nonneg _)
          _ = β * (‖w n‖ * ‖w (n + 1)‖) := by ring
      have h2 : 2 * (‖w n‖ * ‖w (n + 1)‖) ≤ ‖w n‖ ^ 2 + ‖w (n + 1)‖ ^ 2 := by
        have := sq_nonneg (‖w n‖ - ‖w (n + 1)‖)
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg hβ_nonneg zero_le_two)
      linarith
    have hcross_ρ₁ :
        ρ₁ * ⟪r n, Φ (w (n + 1))⟫ ≤
          (β / 2) * ‖w n‖ ^ 2 + (β / 2 - 1) * ‖w (n + 1)‖ ^ 2 := by
      linarith
    have hcross_ρ₂ :
        2 * ρ₂ * ⟪r n, Φ (w (n + 1))⟫ ≤
          lam * β * ‖w n‖ ^ 2 + (lam * β - 2 * lam) * ‖w (n + 1)‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hcross_ρ₁ (by positivity : 0 ≤ 2 * lam)
      have hlam_ρ₁ : 2 * lam * (ρ₁ * ⟪r n, Φ (w (n + 1))⟫) = 2 * ρ₂ * ⟪r n, Φ (w (n + 1))⟫ := by
        rw [hlam_def]
        field_simp [hρ₁.ne']
      rw [hlam_ρ₁] at hmul
      linarith
    have hγ_ident :
        (2 * lam - 2 * (lam * β) - ρ₂ ^ 2 * ‖Φ‖ ^ 2) * ‖w (n + 1)‖ ^ 2 =
          γ * ‖w (n + 1)‖ ^ 2 := by
      congr 1
      rw [hγ_def, hlam_def]
      field_simp [hρ₁.ne']
    dsimp [E]
    linarith [hγ_ident]
  have hw_succ_sq : Tendsto (fun n => ‖w (n + 1)‖ ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_lyapunov_step (E := E) hE_nonneg (fun n => sq_nonneg _) hγ_pos hlyap
  have hw_succ : Tendsto (fun n => w (n + 1)) atTop (𝓝 0) :=
    tendsto_zero_of_norm_sq_tendsto_zero hw_succ_sq
  have hw_zero : Tendsto w atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hw_succ
  simpa [w] using hw_zero.add_const u_bar

end AnalysisBase.Convex
