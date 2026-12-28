/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Hyperbolic.Wave

/-!
# Duhamel's formula for the one-dimensional nonhomogeneous wave equation

For `f ∈ C¹(ℝ × [0, ∞))`, Duhamel's formula
`u(x, t) = ½ ∫₀ᵗ ∫_{x-(t-s)}^{x+(t-s)} f(y, s) dy ds`
belongs to `C²(ℝ × [0, ∞))`, solves the nonhomogeneous wave equation `u_tt - u_xx = f` on
`ℝ × (0, ∞)`, and satisfies the homogeneous initial conditions `u = 0` and `u_t = 0` at `t = 0`
(L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.4.2, Theorem 4 and Example (i),
p. 81).

Evans states §2.4.2, Theorem 4 in `n` space dimensions (with `n ≥ 2` in the theorem header and
regularity `f ∈ C^{⌊n/2⌋ + 1}(ℝⁿ × [0, ∞))`), and immediately works out the `n = 1` case in
Example (i) (p. 81) by substituting d'Alembert's formula (8) into Duhamel's integral (41); for
`n = 1`, `⌊n/2⌋ + 1 = 1`, i.e. `f ∈ C¹(ℝ × [0, ∞))`.

## Main declarations

* `PDEBase.Hyperbolic.waveDuhamel`: Duhamel's formula `u` for `n = 1` (Evans §2.4.2, (41) and
  Example (i), p. 81).
* `PDEBase.Hyperbolic.waveDuhamel_intervalIntegrable`: explicit interval integrability of both the
  inner spatial integral and the outer time integral for `t ≥ 0`.
* `PDEBase.Hyperbolic.waveDuhamel_contDiffOn`: `u ∈ C²(ℝ × [0, ∞))` (Theorem 4 (i) for `n = 1`).
* `PDEBase.Hyperbolic.waveDuhamel_wave`: `u_tt - u_xx = f` on `ℝ × (0, ∞)` (Theorem 4 (ii) for
  `n = 1`).
* `PDEBase.Hyperbolic.waveDuhamel_tendsto`, `PDEBase.Hyperbolic.waveDuhamel_tendsto_deriv`:
  zero initial displacement and zero initial velocity at `t = 0` and as limits from `ℝ × (0, ∞)`
  (Theorem 4 (iii) for `n = 1`).
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace PDEBase.Hyperbolic

/-! ### Calculus helpers on `ℝ × [0, ∞)` -/

private theorem dist_fst_le_dist (p q : ℝ × ℝ) : dist p.1 q.1 ≤ dist p q := by
  rw [Prod.dist_eq]; exact le_max_left _ _

private theorem dist_snd_le_dist (p q : ℝ × ℝ) : dist p.2 q.2 ≤ dist p q := by
  rw [Prod.dist_eq]; exact le_max_right _ _

private theorem dist_le_of_mem_uIcc {a b x : ℝ} (hx : x ∈ uIcc a b) :
    dist x a ≤ dist b a := by
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hx
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith [hx.1]),
      abs_of_nonneg (by linarith)]
    linarith [hx.2]
  · rw [uIcc_of_ge hba] at hx
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith [hx.2]),
      abs_of_nonpos (by linarith)]
    linarith [hx.1]

/-- Fréchet differentiability within `ℝ × [0, ∞)` from partial derivatives when the spatial
partial derivative is continuous on `ℝ × [0, ∞)`. -/
private theorem hasFDerivWithinAt_upperHalf_of_partials {G Gx Gt : ℝ × ℝ → ℝ}
    (hx : ∀ p : ℝ × ℝ, 0 ≤ p.2 → HasDerivAt (fun x => G (x, p.2)) (Gx p) p.1)
    (ht : ∀ p : ℝ × ℝ, 0 ≤ p.2 → HasDerivWithinAt (fun t => G (p.1, t)) (Gt p) (Ici 0) p.2)
    (hGx : ContinuousOn Gx (univ ×ˢ Ici 0)) {p : ℝ × ℝ} (hp : p ∈ univ ×ˢ Ici 0) :
    HasFDerivWithinAt G
      (Gx p • ContinuousLinearMap.fst ℝ ℝ ℝ + Gt p • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (univ ×ˢ Ici 0) p := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have ht_o := Asymptotics.isLittleO_iff.mp
    (hasDerivWithinAt_iff_isLittleO.mp (ht p hp.2)) (show 0 < c / 2 by positivity)
  obtain ⟨δ₁, hδ₁, hV₁⟩ := Metric.mem_nhdsWithin_iff.mp ht_o
  obtain ⟨δ₂, hδ₂, hV₂⟩ := Metric.continuousWithinAt_iff.mp (hGx p hp) (c / 2)
    (show 0 < c / 2 by positivity)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds p (lt_min hδ₁ hδ₂)] with q hq_ball hqS
  have hq_dist : dist q p < min δ₁ δ₂ := Metric.mem_ball.mp hq_ball
  have hq₁ : dist q.2 p.2 < δ₁ :=
    lt_of_le_of_lt (dist_snd_le_dist q p) (lt_of_lt_of_le hq_dist (min_le_left _ _))
  have ht_est : ‖G (p.1, q.2) - G p - (q.2 - p.2) • Gt p‖ ≤ c / 2 * ‖q.2 - p.2‖ :=
    hV₁ ⟨hq₁, hqS.2⟩
  let φ : ℝ → ℝ := fun x => G (x, q.2) - Gx p * x
  have hφ_deriv : ∀ x ∈ uIcc p.1 q.1,
      HasDerivWithinAt φ (Gx (x, q.2) - Gx p) (uIcc p.1 q.1) x := by
    intro x _
    have hd := (hx (x, q.2) hqS.2).sub ((hasDerivAt_id x).const_mul (Gx p))
    simpa [φ, Pi.sub_def] using hd.hasDerivWithinAt
  have hφ_bound : ∀ x ∈ uIcc p.1 q.1, ‖Gx (x, q.2) - Gx p‖ ≤ c / 2 := by
    intro x hx_mem
    have hdist : dist (x, q.2) p < δ₂ := by
      rw [Prod.dist_eq]
      refine max_lt ?_ (lt_of_le_of_lt (dist_snd_le_dist q p)
        (lt_of_lt_of_le hq_dist (min_le_right _ _)))
      exact lt_of_le_of_lt (dist_le_of_mem_uIcc hx_mem)
        (lt_of_le_of_lt (dist_fst_le_dist q p) (lt_of_lt_of_le hq_dist (min_le_right _ _)))
    have hlt := @hV₂ (x, q.2) ⟨trivial, hqS.2⟩ hdist
    rw [dist_eq_norm] at hlt
    exact hlt.le
  have hx_est : ‖φ q.1 - φ p.1‖ ≤ c / 2 * ‖q.1 - p.1‖ :=
    (convex_uIcc p.1 q.1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hφ_deriv hφ_bound left_mem_uIcc right_mem_uIcc
  have hdecomp : G q - G p -
      (Gx p • ContinuousLinearMap.fst ℝ ℝ ℝ + Gt p • ContinuousLinearMap.snd ℝ ℝ ℝ) (q - p) =
      (φ q.1 - φ p.1) + (G (p.1, q.2) - G p - (q.2 - p.2) • Gt p) := by
    rcases p with ⟨x₀, t₀⟩; rcases q with ⟨x₁, t₁⟩
    simp [φ]
    ring
  rw [hdecomp]
  have h1 : ‖q.1 - p.1‖ ≤ ‖q - p‖ := by
    change ‖(q - p).1‖ ≤ ‖q - p‖; rw [Prod.norm_def]; exact le_max_left _ _
  have h2 : ‖q.2 - p.2‖ ≤ ‖q - p‖ := by
    change ‖(q - p).2‖ ≤ ‖q - p‖; rw [Prod.norm_def]; exact le_max_right _ _
  calc ‖(φ q.1 - φ p.1) + (G (p.1, q.2) - G p - (q.2 - p.2) • Gt p)‖
      ≤ ‖φ q.1 - φ p.1‖ + ‖G (p.1, q.2) - G p - (q.2 - p.2) • Gt p‖ := norm_add_le _ _
    _ ≤ c / 2 * ‖q.1 - p.1‖ + c / 2 * ‖q.2 - p.2‖ := add_le_add hx_est ht_est
    _ ≤ c / 2 * ‖q - p‖ + c / 2 * ‖q - p‖ := by gcongr
    _ = c * ‖q - p‖ := by ring

private theorem contDiffOn_one_upperHalf_of_partials {G Gx Gt : ℝ × ℝ → ℝ}
    (hx : ∀ p : ℝ × ℝ, 0 ≤ p.2 → HasDerivAt (fun x => G (x, p.2)) (Gx p) p.1)
    (ht : ∀ p : ℝ × ℝ, 0 ≤ p.2 → HasDerivWithinAt (fun t => G (p.1, t)) (Gt p) (Ici 0) p.2)
    (hGx : ContinuousOn Gx (univ ×ˢ Ici 0)) (hGt : ContinuousOn Gt (univ ×ˢ Ici 0)) :
    ContDiffOn ℝ 1 G (univ ×ˢ Ici 0) ∧
      ∀ p ∈ univ ×ˢ Ici 0,
        fderivWithin ℝ G (univ ×ˢ Ici 0) p =
          Gx p • ContinuousLinearMap.fst ℝ ℝ ℝ + Gt p • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  have hU : UniqueDiffOn ℝ (univ ×ˢ Ici (0 : ℝ)) :=
    (uniqueDiffOn_univ (E := ℝ)).prod (uniqueDiffOn_Ici 0)
  have hfd : ∀ p ∈ univ ×ˢ Ici (0 : ℝ),
      HasFDerivWithinAt G
        (Gx p • ContinuousLinearMap.fst ℝ ℝ ℝ + Gt p • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (univ ×ˢ Ici 0) p :=
    fun p hp => hasFDerivWithinAt_upperHalf_of_partials hx ht hGx hp
  have heq : ∀ p ∈ univ ×ˢ Ici (0 : ℝ),
      fderivWithin ℝ G (univ ×ˢ Ici 0) p =
        Gx p • ContinuousLinearMap.fst ℝ ℝ ℝ + Gt p • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    fun p hp => (hfd p hp).fderivWithin (hU p hp)
  refine ⟨?_, heq⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderivWithin hU]
  refine ⟨fun p hp => (hfd p hp).differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  refine ContinuousOn.congr ?_ heq
  exact (hGx.smul continuousOn_const).add (hGt.smul continuousOn_const)

/-- Joint continuity on `ℝ × [0, ∞)` of `(x, t) ↦ ∫₀ᵗ H(x, t, s) ds`. -/
private theorem continuousOn_param_integral {H : ℝ → ℝ → ℝ → ℝ}
    (hH : ContinuousOn (fun q : ℝ × ℝ × ℝ => H q.1 q.2.1 q.2.2) (univ ×ˢ Ici 0 ×ˢ Ici 0)) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ s in (0 : ℝ)..p.2, H p.1 p.2 s) (univ ×ˢ Ici 0) := by
  rintro ⟨x₀, t₀⟩ ⟨-, ht₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let K : Set (ℝ × ℝ × ℝ) := Icc (x₀ - 1) (x₀ + 1) ×ˢ Icc 0 (t₀ + 1) ×ˢ Icc 0 (t₀ + 1)
  have hK_sub : K ⊆ univ ×ˢ Ici 0 ×ˢ Ici 0 := by
    rintro ⟨x, t, s⟩ ⟨-, ht, hs⟩; exact ⟨trivial, ht.1, hs.1⟩
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hHK : ContinuousOn (fun q : ℝ × ℝ × ℝ => H q.1 q.2.1 q.2.2) K := hH.mono hK_sub
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hHK
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right M 1)
  have ht₀1 : 0 < t₀ + 1 := by linarith [mem_Ici.mp ht₀]
  obtain ⟨δ₁, hδ₁, hUC⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous hHK) (ε / (2 * (t₀ + 1))) (by positivity)
  refine ⟨min 1 (min δ₁ (ε / (2 * M'))),
    lt_min one_pos (lt_min hδ₁ (by positivity)), ?_⟩
  rintro ⟨x, t⟩ ⟨-, ht⟩ hdist
  have hx_lt1 : |x - x₀| < 1 := by
    have h1 : dist x x₀ ≤ dist (x, t) (x₀, t₀) := dist_fst_le_dist (x, t) (x₀, t₀)
    rw [Real.dist_eq] at h1
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hdist (min_le_left _ _))
  have ht_lt1 : |t - t₀| < 1 := by
    have h1 : dist t t₀ ≤ dist (x, t) (x₀, t₀) := dist_snd_le_dist (x, t) (x₀, t₀)
    rw [Real.dist_eq] at h1
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hdist (min_le_left _ _))
  have hx_mem : x ∈ Icc (x₀ - 1) (x₀ + 1) := by
    rw [abs_lt] at hx_lt1; exact ⟨by linarith, by linarith⟩
  have hx₀_mem : x₀ ∈ Icc (x₀ - 1) (x₀ + 1) := ⟨by linarith, by linarith⟩
  have ht_mem : t ∈ Icc 0 (t₀ + 1) := by
    rw [abs_lt] at ht_lt1; exact ⟨ht, by linarith⟩
  have ht₀_mem : t₀ ∈ Icc 0 (t₀ + 1) := ⟨ht₀, by linarith⟩
  have hcont_xt : ContinuousOn (fun s => H x t s) (Icc 0 (t₀ + 1)) :=
    hHK.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
      fun s hs => ⟨hx_mem, ht_mem, hs⟩
  have hcont_x₀t₀ : ContinuousOn (fun s => H x₀ t₀ s) (Icc 0 (t₀ + 1)) :=
    hHK.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
      fun s hs => ⟨hx₀_mem, ht₀_mem, hs⟩
  have hint1 : IntervalIntegrable (fun s => H x t s) volume 0 t₀ :=
    (hcont_xt.mono
      (by rw [uIcc_of_le ht₀]; exact Icc_subset_Icc_right (by linarith))).intervalIntegrable
  have hint2 : IntervalIntegrable (fun s => H x t s) volume t₀ t :=
    (hcont_xt.mono (by
      rcases le_total t₀ t with h | h
      · rw [uIcc_of_le h]; exact Icc_subset_Icc ht₀ ht_mem.2
      · rw [uIcc_of_ge h]; exact Icc_subset_Icc ht ht₀_mem.2)).intervalIntegrable
  have hint3 : IntervalIntegrable (fun s => H x₀ t₀ s) volume 0 t₀ :=
    (hcont_x₀t₀.mono
      (by rw [uIcc_of_le ht₀]; exact Icc_subset_Icc_right (by linarith))).intervalIntegrable
  rw [dist_eq_norm]
  have hsplit : (∫ s in (0 : ℝ)..t, H x t s) - (∫ s in (0 : ℝ)..t₀, H x₀ t₀ s) =
      (∫ s in (0 : ℝ)..t₀, (H x t s - H x₀ t₀ s)) + ∫ s in t₀..t, H x t s := by
    have h_adj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have h_sub := intervalIntegral.integral_sub hint1 hint3
    rw [← h_adj, h_sub]
    ring
  rw [hsplit]
  have hI1 : ‖∫ s in (0 : ℝ)..t₀, (H x t s - H x₀ t₀ s)‖ ≤ ε / (2 * (t₀ + 1)) * |t₀ - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [uIoc_of_le ht₀] at hs
    have hs_mem : s ∈ Icc 0 (t₀ + 1) := ⟨hs.1.le, by linarith [hs.2]⟩
    have hd_q : dist (x, t, s) (x₀, t₀, s) < δ₁ := by
      have hd1 : dist (x, t, s) (x₀, t₀, s) = dist (x, t) (x₀, t₀) := by
        simp [Prod.dist_eq]
      rw [hd1]
      exact lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _))
    have hlt := hUC (x, t, s) ⟨hx_mem, ht_mem, hs_mem⟩ (x₀, t₀, s) ⟨hx₀_mem, ht₀_mem, hs_mem⟩ hd_q
    rw [dist_eq_norm] at hlt
    exact hlt.le
  have hI2 : ‖∫ s in t₀..t, H x t s‖ ≤ M' * |t - t₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    have hs_mem : s ∈ Icc 0 (t₀ + 1) := by
      rcases le_total t₀ t with h | h
      · rw [uIoc_of_le h] at hs; exact ⟨le_trans ht₀ hs.1.le, le_trans hs.2 ht_mem.2⟩
      · rw [uIoc_of_ge h] at hs; exact ⟨le_trans ht hs.1.le, le_trans hs.2 ht₀_mem.2⟩
    exact le_trans (hM (x, t, s) ⟨hx_mem, ht_mem, hs_mem⟩) (le_max_left M 1)
  have ht_eps : |t - t₀| < ε / (2 * M') := by
    have h1 : dist t t₀ ≤ dist (x, t) (x₀, t₀) := dist_snd_le_dist (x, t) (x₀, t₀)
    rw [Real.dist_eq] at h1
    exact lt_of_le_of_lt h1
      (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _)))
  have h1_lt : ε / (2 * (t₀ + 1)) * |t₀ - 0| < ε / 2 := by
    rw [sub_zero, abs_of_nonneg ht₀]
    have : t₀ < t₀ + 1 := by linarith
    calc ε / (2 * (t₀ + 1)) * t₀ < ε / (2 * (t₀ + 1)) * (t₀ + 1) := by gcongr
      _ = ε / 2 := by field_simp
  have h2_lt : M' * |t - t₀| < ε / 2 := by
    calc M' * |t - t₀| < M' * (ε / (2 * M')) := by gcongr
      _ = ε / 2 := by field_simp
  calc ‖(∫ s in (0 : ℝ)..t₀, (H x t s - H x₀ t₀ s)) + ∫ s in t₀..t, H x t s‖
      ≤ ‖∫ s in (0 : ℝ)..t₀, (H x t s - H x₀ t₀ s)‖ + ‖∫ s in t₀..t, H x t s‖ := norm_add_le _ _
    _ ≤ ε / (2 * (t₀ + 1)) * |t₀ - 0| + M' * |t - t₀| := add_le_add hI1 hI2
    _ < ε / 2 + ε / 2 := add_lt_add h1_lt h2_lt
    _ = ε := add_halves ε

/-- Differentiation under `∫₀ᵗ` with respect to `x` for continuous integrands on `ℝ × [0, t]`. -/
private theorem hasDerivAt_integral_Icc {F Fx : ℝ → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (univ ×ˢ Icc 0 t))
    (hFx : ContinuousOn (fun p : ℝ × ℝ => Fx p.1 p.2) (univ ×ˢ Icc 0 t))
    (hderiv : ∀ x : ℝ, ∀ s ∈ Icc 0 t, HasDerivAt (fun y => F y s) (Fx x s) x) (x₀ : ℝ) :
    HasDerivAt (fun x => ∫ s in (0 : ℝ)..t, F x s) (∫ s in (0 : ℝ)..t, Fx x₀ s) x₀ := by
  let K : Set (ℝ × ℝ) := Icc (x₀ - 1) (x₀ + 1) ×ˢ Icc 0 t
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ univ ×ˢ Icc 0 t := fun p hp => ⟨trivial, hp.2⟩
  obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn (hFx.mono hK_sub)
  have hs_nhds : Icc (x₀ - 1) (x₀ + 1) ∈ 𝓝 x₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hF_slice : ∀ x : ℝ, ContinuousOn (F x) (uIcc 0 t) := fun x => by
    rw [uIcc_of_le ht]
    exact hF.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨trivial, hs⟩
  have hFx_slice : ContinuousOn (Fx x₀) (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    exact hFx.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨trivial, hs⟩
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    (Eventually.of_forall fun x => (hF_slice x).aestronglyMeasurable measurableSet_uIcc
      |>.mono_measure (Measure.restrict_mono uIoc_subset_uIcc le_rfl))
    (hF_slice x₀).intervalIntegrable
    (hFx_slice.aestronglyMeasurable measurableSet_uIcc
      |>.mono_measure (Measure.restrict_mono uIoc_subset_uIcc le_rfl))
    (Eventually.of_forall fun s hs x hx => by
      rw [uIoc_of_le ht] at hs
      exact hC (x, s) ⟨hx, hs.1.le, hs.2⟩)
    (intervalIntegrable_const (c := C))
    (Eventually.of_forall fun s hs x _ => by
      rw [uIoc_of_le ht] at hs
      exact hderiv x s ⟨hs.1.le, hs.2⟩)).2

/-- Leibniz rule on `[0, ∞)` for `t ↦ ∫₀ᵗ G(t, s) ds`. -/
private theorem hasDerivWithinAt_leibniz_Ici {G Gt : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hGt : ContinuousOn (fun p : ℝ × ℝ => Gt p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hderiv : ∀ t ∈ Ici (0 : ℝ), ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun r => G r s) (Gt t s) (Ici 0) t)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    HasDerivWithinAt (fun t => ∫ s in (0 : ℝ)..t, G t s)
      (G t₀ t₀ + ∫ s in (0 : ℝ)..t₀, Gt t₀ s) (Ici 0) t₀ := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let K : Set (ℝ × ℝ) := Icc 0 (t₀ + 1) ×ˢ Icc 0 (t₀ + 1)
  have hK_sub : K ⊆ Ici 0 ×ˢ Ici 0 := fun p hp => ⟨hp.1.1, hp.2.1⟩
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have ht₀1 : 0 < t₀ + 1 := by linarith
  obtain ⟨δ₁, hδ₁, hUC_G⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous (hG.mono hK_sub)) (c / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, hUC_Gt⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous (hGt.mono hK_sub))
    (c / (2 * (t₀ + 1))) (by positivity)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds t₀ (lt_min one_pos (lt_min hδ₁ hδ₂))] with t ht_ball ht
  have hdist : dist t t₀ < min 1 (min δ₁ δ₂) := Metric.mem_ball.mp ht_ball
  have ht_lt1 : |t - t₀| < 1 := by
    rw [← Real.dist_eq]; exact lt_of_lt_of_le hdist (min_le_left _ _)
  have ht_mem : t ∈ Icc 0 (t₀ + 1) := by
    rw [abs_lt] at ht_lt1; exact ⟨ht, by linarith⟩
  have ht₀_mem : t₀ ∈ Icc 0 (t₀ + 1) := ⟨ht₀, by linarith⟩
  have hcont_Gt : ContinuousOn (fun s => G t s) (Icc 0 (t₀ + 1)) :=
    (hG.mono hK_sub).comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨ht_mem, hs⟩
  have hcont_Gt₀ : ContinuousOn (fun s => G t₀ s) (Icc 0 (t₀ + 1)) :=
    (hG.mono hK_sub).comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨ht₀_mem, hs⟩
  have hcont_Gtt₀ : ContinuousOn (fun s => Gt t₀ s) (Icc 0 (t₀ + 1)) :=
    (hGt.mono hK_sub).comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨ht₀_mem, hs⟩
  have hint_t0 : IntervalIntegrable (fun s => G t s) volume 0 t₀ :=
    (hcont_Gt.mono
      (by rw [uIcc_of_le ht₀]; exact Icc_subset_Icc_right (by linarith))).intervalIntegrable
  have hint_tt : IntervalIntegrable (fun s => G t s) volume t₀ t :=
    (hcont_Gt.mono (by
      rcases le_total t₀ t with h | h
      · rw [uIcc_of_le h]; exact Icc_subset_Icc ht₀ ht_mem.2
      · rw [uIcc_of_ge h]; exact Icc_subset_Icc ht ht₀_mem.2)).intervalIntegrable
  have hint_t₀0 : IntervalIntegrable (fun s => G t₀ s) volume 0 t₀ :=
    (hcont_Gt₀.mono
      (by rw [uIcc_of_le ht₀]; exact Icc_subset_Icc_right (by linarith))).intervalIntegrable
  have hint_Gtt₀ : IntervalIntegrable (fun s => Gt t₀ s) volume 0 t₀ :=
    (hcont_Gtt₀.mono
      (by rw [uIcc_of_le ht₀]; exact Icc_subset_Icc_right (by linarith))).intervalIntegrable
  have hdecomp : (∫ s in (0 : ℝ)..t, G t s) - (∫ s in (0 : ℝ)..t₀, G t₀ s) -
      (t - t₀) • (G t₀ t₀ + ∫ s in (0 : ℝ)..t₀, Gt t₀ s) =
      (∫ s in (0 : ℝ)..t₀, (G t s - G t₀ s - Gt t₀ s * (t - t₀))) +
        ∫ s in t₀..t, (G t s - G t₀ t₀) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals hint_t0 hint_tt
    have h2 : ∫ s in (0 : ℝ)..t₀, (G t s - G t₀ s - Gt t₀ s * (t - t₀)) =
        (∫ s in (0 : ℝ)..t₀, G t s) - (∫ s in (0 : ℝ)..t₀, G t₀ s) -
          (∫ s in (0 : ℝ)..t₀, Gt t₀ s) * (t - t₀) := by
      rw [intervalIntegral.integral_sub (hint_t0.sub hint_t₀0) (hint_Gtt₀.mul_const (t - t₀)),
        intervalIntegral.integral_sub hint_t0 hint_t₀0, intervalIntegral.integral_mul_const]
    have h3 : ∫ s in t₀..t, (G t s - G t₀ t₀) =
        (∫ s in t₀..t, G t s) - (t - t₀) * G t₀ t₀ := by
      rw [intervalIntegral.integral_sub hint_tt intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
    rw [← h1, h2, h3, smul_eq_mul]
    ring
  rw [hdecomp]
  have hI1 : ‖∫ s in (0 : ℝ)..t₀, (G t s - G t₀ s - Gt t₀ s * (t - t₀))‖ ≤
      (c / (2 * (t₀ + 1)) * ‖t - t₀‖) * |t₀ - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [uIoc_of_le ht₀] at hs
    have hs_mem : s ∈ Icc 0 (t₀ + 1) := ⟨hs.1.le, by linarith [hs.2]⟩
    let ψ : ℝ → ℝ := fun r => G r s - Gt t₀ s * r
    have hsub_Ici : uIcc t₀ t ⊆ Ici 0 := by
      rcases le_total t₀ t with h | h
      · rw [uIcc_of_le h]; exact fun r hr => le_trans ht₀ hr.1
      · rw [uIcc_of_ge h]; exact fun r hr => le_trans ht hr.1
    have hψ_d : ∀ r ∈ uIcc t₀ t, HasDerivWithinAt ψ (Gt r s - Gt t₀ s) (uIcc t₀ t) r := by
      intro r hr
      have hd1 := (hderiv r (hsub_Ici hr) s hs.1.le).mono hsub_Ici
      have hd2 := ((hasDerivAt_id r).const_mul (Gt t₀ s)).hasDerivWithinAt (s := uIcc t₀ t)
      simpa [ψ, Pi.sub_def] using hd1.sub hd2
    have hψ_b : ∀ r ∈ uIcc t₀ t, ‖Gt r s - Gt t₀ s‖ ≤ c / (2 * (t₀ + 1)) := by
      intro r hr
      have hr_mem : r ∈ Icc 0 (t₀ + 1) := by
        rcases le_total t₀ t with h | h
        · rw [uIcc_of_le h] at hr; exact ⟨le_trans ht₀ hr.1, le_trans hr.2 ht_mem.2⟩
        · rw [uIcc_of_ge h] at hr; exact ⟨le_trans ht hr.1, le_trans hr.2 ht₀_mem.2⟩
      have hdr : dist (r, s) (t₀, s) < δ₂ := by
        have hd_eq : dist (r, s) (t₀, s) = dist r t₀ := by simp [Prod.dist_eq]
        rw [hd_eq]
        exact lt_of_le_of_lt (dist_le_of_mem_uIcc hr)
          (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _)))
      have hlt := hUC_Gt (r, s) ⟨hr_mem, hs_mem⟩ (t₀, s) ⟨ht₀_mem, hs_mem⟩ hdr
      rw [dist_eq_norm] at hlt
      exact hlt.le
    have hmvt := (convex_uIcc t₀ t).norm_image_sub_le_of_norm_hasDerivWithin_le
      hψ_d hψ_b left_mem_uIcc right_mem_uIcc
    have hψ_eq : ψ t - ψ t₀ = G t s - G t₀ s - Gt t₀ s * (t - t₀) := by simp [ψ]; ring
    rwa [← hψ_eq]
  have hI2 : ‖∫ s in t₀..t, (G t s - G t₀ t₀)‖ ≤ c / 2 * |t - t₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    have hs_mem : s ∈ Icc 0 (t₀ + 1) := by
      rcases le_total t₀ t with h | h
      · rw [uIoc_of_le h] at hs; exact ⟨le_trans ht₀ hs.1.le, le_trans hs.2 ht_mem.2⟩
      · rw [uIoc_of_ge h] at hs; exact ⟨le_trans ht hs.1.le, le_trans hs.2 ht₀_mem.2⟩
    have hds : dist (t, s) (t₀, t₀) < δ₁ := by
      rw [Prod.dist_eq]
      have hd_t : dist t t₀ < δ₁ :=
        lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _))
      refine max_lt hd_t (lt_of_le_of_lt ?_ hd_t)
      exact dist_le_of_mem_uIcc (uIoc_subset_uIcc hs)
    have hlt := hUC_G (t, s) ⟨ht_mem, hs_mem⟩ (t₀, t₀) ⟨ht₀_mem, ht₀_mem⟩ hds
    rw [dist_eq_norm] at hlt
    exact hlt.le
  have h1_le : (c / (2 * (t₀ + 1)) * ‖t - t₀‖) * |t₀ - 0| ≤ c / 2 * ‖t - t₀‖ := by
    rw [sub_zero, abs_of_nonneg ht₀]
    have hle : t₀ ≤ t₀ + 1 := by linarith
    calc (c / (2 * (t₀ + 1)) * ‖t - t₀‖) * t₀
        = c / (2 * (t₀ + 1)) * t₀ * ‖t - t₀‖ := by ring
      _ ≤ c / (2 * (t₀ + 1)) * (t₀ + 1) * ‖t - t₀‖ := by gcongr
      _ = c / 2 * ‖t - t₀‖ := by field_simp
  rw [← Real.norm_eq_abs] at hI2
  calc ‖(∫ s in (0 : ℝ)..t₀, (G t s - G t₀ s - Gt t₀ s * (t - t₀))) +
          ∫ s in t₀..t, (G t s - G t₀ t₀)‖
      ≤ ‖∫ s in (0 : ℝ)..t₀, (G t s - G t₀ s - Gt t₀ s * (t - t₀))‖ +
          ‖∫ s in t₀..t, (G t s - G t₀ t₀)‖ := norm_add_le _ _
    _ ≤ (c / (2 * (t₀ + 1)) * ‖t - t₀‖) * |t₀ - 0| + c / 2 * ‖t - t₀‖ := add_le_add hI1 hI2
    _ ≤ c / 2 * ‖t - t₀‖ + c / 2 * ‖t - t₀‖ := add_le_add h1_le le_rfl
    _ = c * ‖t - t₀‖ := by ring

/-! ### Spatial primitive and integrability of `waveDuhamel` -/

private def spatialPrim (f : ℝ → ℝ → ℝ) (z s : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..z, f y s

private theorem hasDerivAt_spatialPrim {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0))
    (z : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun w => spatialPrim f w s) (f z s) z := by
  have hc : Continuous fun y : ℝ => f y s := by
    rw [← continuousOn_univ]
    exact hf.comp (continuousOn_id.prodMk continuousOn_const) fun y _ => ⟨trivial, hs⟩
  exact (hc.integral_hasStrictDerivAt 0 z).hasDerivAt

private theorem continuousOn_spatialPrim {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0)) :
    ContinuousOn (fun p : ℝ × ℝ => spatialPrim f p.1 p.2) (univ ×ˢ Ici 0) := by
  rintro ⟨z₀, s₀⟩ ⟨-, hs₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let R : ℝ := |z₀| + 1
  let K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc 0 (s₀ + 1)
  have hK_sub : K ⊆ univ ×ˢ Ici 0 := fun p hp => ⟨trivial, hp.2.1⟩
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hfK : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) K := hf.mono hK_sub
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hfK
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right M 1)
  have hR_pos : 0 < R := by positivity
  obtain ⟨δ₁, hδ₁, hUC⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous hfK) (ε / (2 * R)) (by positivity)
  refine ⟨min 1 (min δ₁ (ε / (2 * M'))), lt_min one_pos (lt_min hδ₁ (by positivity)), ?_⟩
  rintro ⟨z, s⟩ ⟨-, hs⟩ hdist
  have hz_lt1 : |z - z₀| < 1 := by
    have h1 := dist_fst_le_dist (z, s) (z₀, s₀); rw [Real.dist_eq] at h1
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hdist (min_le_left _ _))
  have hs_lt1 : |s - s₀| < 1 := by
    have h1 := dist_snd_le_dist (z, s) (z₀, s₀); rw [Real.dist_eq] at h1
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hdist (min_le_left _ _))
  have hs_mem : s ∈ Icc 0 (s₀ + 1) := by rw [abs_lt] at hs_lt1; exact ⟨hs, by linarith⟩
  have hs₀_mem : s₀ ∈ Icc 0 (s₀ + 1) := ⟨hs₀, by linarith⟩
  have hz_abs : |z| ≤ R := by
    have := abs_sub_abs_le_abs_sub z z₀; linarith
  have hc_s : Continuous fun y : ℝ => f y s := by
    rw [← continuousOn_univ]
    exact hf.comp (continuousOn_id.prodMk continuousOn_const) fun y _ => ⟨trivial, hs⟩
  have hc_s₀ : Continuous fun y : ℝ => f y s₀ := by
    rw [← continuousOn_univ]
    exact hf.comp (continuousOn_id.prodMk continuousOn_const) fun y _ => ⟨trivial, hs₀⟩
  rw [dist_eq_norm]
  have hsplit : spatialPrim f z s - spatialPrim f z₀ s₀ =
      (∫ y in (0 : ℝ)..z₀, (f y s - f y s₀)) + ∫ y in z₀..z, f y s := by
    unfold spatialPrim
    have h_adj := intervalIntegral.integral_add_adjacent_intervals
      (hc_s.intervalIntegrable (μ := volume) 0 z₀) (hc_s.intervalIntegrable (μ := volume) z₀ z)
    have h_sub := intervalIntegral.integral_sub (hc_s.intervalIntegrable (μ := volume) 0 z₀)
      (hc_s₀.intervalIntegrable (μ := volume) 0 z₀)
    rw [← h_adj, h_sub]
    ring
  rw [hsplit]
  have hI1 : ‖∫ y in (0 : ℝ)..z₀, (f y s - f y s₀)‖ ≤ ε / (2 * R) * |z₀ - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    have hy_mem : y ∈ Icc (-R) R := by
      rcases le_total 0 z₀ with h0 | h0
      · rw [uIoc_of_le h0] at hy
        have := le_abs_self z₀
        exact ⟨by linarith [hy.1, abs_nonneg z₀], by linarith [hy.2]⟩
      · rw [uIoc_of_ge h0] at hy
        have := neg_le_abs z₀
        exact ⟨by linarith [hy.1], by linarith [hy.2, abs_nonneg z₀]⟩
    have hd_y : dist (y, s) (y, s₀) < δ₁ := by
      have hd_eq : dist (y, s) (y, s₀) = dist s s₀ := by simp [Prod.dist_eq]
      rw [hd_eq]
      exact lt_of_le_of_lt (dist_snd_le_dist (z, s) (z₀, s₀))
        (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hlt := hUC (y, s) ⟨hy_mem, hs_mem⟩ (y, s₀) ⟨hy_mem, hs₀_mem⟩ hd_y
    rw [dist_eq_norm] at hlt
    exact hlt.le
  have hI2 : ‖∫ y in z₀..z, f y s‖ ≤ M' * |z - z₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    have hy_mem : y ∈ Icc (-R) R := by
      rw [abs_le] at hz_abs
      rcases le_total z₀ z with h | h
      · rw [uIoc_of_le h] at hy
        have := neg_le_abs z₀
        exact ⟨by linarith [hy.1], by linarith [hy.2, hz_abs.2]⟩
      · rw [uIoc_of_ge h] at hy
        have := le_abs_self z₀
        exact ⟨by linarith [hy.1, hz_abs.1], by linarith [hy.2]⟩
    exact le_trans (hM (y, s) ⟨hy_mem, hs_mem⟩) (le_max_left M 1)
  have hz_eps : |z - z₀| < ε / (2 * M') := by
    have h1 := dist_fst_le_dist (z, s) (z₀, s₀); rw [Real.dist_eq] at h1
    exact lt_of_le_of_lt h1
      (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _)))
  have h1_lt : ε / (2 * R) * |z₀ - 0| < ε / 2 := by
    rw [sub_zero]
    have : |z₀| < R := by simp [R]
    calc ε / (2 * R) * |z₀| < ε / (2 * R) * R := by gcongr
      _ = ε / 2 := by field_simp
  have h2_lt : M' * |z - z₀| < ε / 2 := by
    calc M' * |z - z₀| < M' * (ε / (2 * M')) := by gcongr
      _ = ε / 2 := by field_simp
  calc ‖(∫ y in (0 : ℝ)..z₀, (f y s - f y s₀)) + ∫ y in z₀..z, f y s‖
      ≤ ‖∫ y in (0 : ℝ)..z₀, (f y s - f y s₀)‖ + ‖∫ y in z₀..z, f y s‖ := norm_add_le _ _
    _ ≤ ε / (2 * R) * |z₀ - 0| + M' * |z - z₀| := add_le_add hI1 hI2
    _ < ε / 2 + ε / 2 := add_lt_add h1_lt h2_lt
    _ = ε := add_halves ε

private theorem inner_eq_spatialPrim {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0))
    (x t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ y in (x - (t - s))..(x + (t - s)), f y s) =
      spatialPrim f (x + (t - s)) s - spatialPrim f (x - (t - s)) s := by
  have hc : Continuous fun y : ℝ => f y s := by
    rw [← continuousOn_univ]
    exact hf.comp (continuousOn_id.prodMk continuousOn_const) fun y _ => ⟨trivial, hs⟩
  unfold spatialPrim
  rw [← integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

/-- Explicit interval integrability of both the inner spatial integral and the outer time integral
in `PDEBase.Hyperbolic.waveDuhamel` for `t ≥ 0` (L. C. Evans, *Partial Differential Equations*,
2nd ed., §2.4.2, formula (41) and Example (i), p. 81), certifying that neither integral is
vacuous. -/
theorem waveDuhamel_intervalIntegrable {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0))
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∀ s ∈ Icc 0 t,
        IntervalIntegrable (fun y => f y s) volume (x - (t - s)) (x + (t - s))) ∧
      IntervalIntegrable (fun s => ∫ y in (x - (t - s))..(x + (t - s)), f y s) volume 0 t := by
  refine ⟨fun s hs => ?_, ?_⟩
  · have hc : Continuous fun y : ℝ => f y s := by
      rw [← continuousOn_univ]
      exact hf.comp (continuousOn_id.prodMk continuousOn_const) fun y _ => ⟨trivial, hs.1⟩
    exact hc.intervalIntegrable _ _
  · have hP := continuousOn_spatialPrim hf
    have hc_outer : ContinuousOn
        (fun s => spatialPrim f (x + (t - s)) s - spatialPrim f (x - (t - s)) s) (uIcc 0 t) := by
      rw [uIcc_of_le ht]
      have h1 : ContinuousOn (fun s => spatialPrim f (x + (t - s)) s) (Icc 0 t) :=
        hP.comp ((continuousOn_const.add (continuousOn_const.sub continuousOn_id)).prodMk
          continuousOn_id) fun s hs => ⟨trivial, hs.1⟩
      have h2 : ContinuousOn (fun s => spatialPrim f (x - (t - s)) s) (Icc 0 t) :=
        hP.comp ((continuousOn_const.sub (continuousOn_const.sub continuousOn_id)).prodMk
          continuousOn_id) fun s hs => ⟨trivial, hs.1⟩
      exact h1.sub h2
    refine hc_outer.intervalIntegrable.congr fun s hs => ?_
    rw [uIoc_of_le ht] at hs
    exact (inner_eq_spatialPrim hf x t hs.1.le).symm

private theorem waveDuhamel_eq_spatialPrim {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0))
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    waveDuhamel f x t =
      (∫ s in (0 : ℝ)..t,
        (spatialPrim f (x + (t - s)) s - spatialPrim f (x - (t - s)) s)) / 2 := by
  unfold waveDuhamel
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  exact inner_eq_spatialPrim hf x t hs.1

/-! ### First and second partial derivatives of `waveDuhamel` -/

private def duhamelUx (f : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..p.2, (f (p.1 + (p.2 - s)) s - f (p.1 - (p.2 - s)) s)) / 2

private def duhamelUt (f : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..p.2, (f (p.1 + (p.2 - s)) s + f (p.1 - (p.2 - s)) s)) / 2

private theorem hasDerivAt_waveDuhamel_x {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0))
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun y => waveDuhamel f y t) (duhamelUx f (x, t)) x := by
  have heq : (fun y => waveDuhamel f y t) =
      fun y => (∫ s in (0 : ℝ)..t,
        (spatialPrim f (y + (t - s)) s - spatialPrim f (y - (t - s)) s)) / 2 :=
    funext fun y => waveDuhamel_eq_spatialPrim hf y ht
  rw [heq]
  have hP := continuousOn_spatialPrim hf
  have hF : ContinuousOn
      (fun p : ℝ × ℝ => spatialPrim f (p.1 + (t - p.2)) p.2 - spatialPrim f (p.1 - (t - p.2)) p.2)
      (univ ×ˢ Icc 0 t) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => spatialPrim f (p.1 + (t - p.2)) p.2)
        (univ ×ˢ Icc 0 t) :=
      hP.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 + (t - p.2), p.2)).continuousOn
        fun p hp => ⟨trivial, hp.2.1⟩
    have h2 : ContinuousOn (fun p : ℝ × ℝ => spatialPrim f (p.1 - (t - p.2)) p.2)
        (univ ×ˢ Icc 0 t) :=
      hP.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 - (t - p.2), p.2)).continuousOn
        fun p hp => ⟨trivial, hp.2.1⟩
    exact h1.sub h2
  have hFx : ContinuousOn
      (fun p : ℝ × ℝ => f (p.1 + (t - p.2)) p.2 - f (p.1 - (t - p.2)) p.2)
      (univ ×ˢ Icc 0 t) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => f (p.1 + (t - p.2)) p.2) (univ ×ˢ Icc 0 t) :=
      hf.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 + (t - p.2), p.2)).continuousOn
        fun p hp => ⟨trivial, hp.2.1⟩
    have h2 : ContinuousOn (fun p : ℝ × ℝ => f (p.1 - (t - p.2)) p.2) (univ ×ˢ Icc 0 t) :=
      hf.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 - (t - p.2), p.2)).continuousOn
        fun p hp => ⟨trivial, hp.2.1⟩
    exact h1.sub h2
  have hd : ∀ y : ℝ, ∀ s ∈ Icc 0 t,
      HasDerivAt (fun z => spatialPrim f (z + (t - s)) s - spatialPrim f (z - (t - s)) s)
        (f (y + (t - s)) s - f (y - (t - s)) s) y := by
    intro y s hs
    have h1 := (hasDerivAt_spatialPrim hf (y + (t - s)) hs.1).comp_add_const y (t - s)
    have h2 := (hasDerivAt_spatialPrim hf (y - (t - s)) hs.1).comp_sub_const y (t - s)
    exact h1.sub h2
  exact (hasDerivAt_integral_Icc
    (F := fun y s => spatialPrim f (y + (t - s)) s - spatialPrim f (y - (t - s)) s)
    (Fx := fun y s => f (y + (t - s)) s - f (y - (t - s)) s)
    ht hF hFx hd x).div_const 2

private theorem hasDerivWithinAt_waveDuhamel_t {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0))
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r => waveDuhamel f x r) (duhamelUt f (x, t)) (Ici 0) t := by
  have hP := continuousOn_spatialPrim hf
  let G : ℝ → ℝ → ℝ := fun r s => spatialPrim f (x + (r - s)) s - spatialPrim f (x - (r - s)) s
  let Gt : ℝ → ℝ → ℝ := fun r s => f (x + (r - s)) s + f (x - (r - s)) s
  have hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Ici 0 ×ˢ Ici 0) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => spatialPrim f (x + (p.1 - p.2)) p.2)
        (Ici 0 ×ˢ Ici 0) :=
      hP.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (x + (p.1 - p.2), p.2)).continuousOn
        fun p hp => ⟨trivial, hp.2⟩
    have h2 : ContinuousOn (fun p : ℝ × ℝ => spatialPrim f (x - (p.1 - p.2)) p.2)
        (Ici 0 ×ˢ Ici 0) :=
      hP.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (x - (p.1 - p.2), p.2)).continuousOn
        fun p hp => ⟨trivial, hp.2⟩
    exact h1.sub h2
  have hGt : ContinuousOn (fun p : ℝ × ℝ => Gt p.1 p.2) (Ici 0 ×ˢ Ici 0) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => f (x + (p.1 - p.2)) p.2) (Ici 0 ×ˢ Ici 0) :=
      hf.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (x + (p.1 - p.2), p.2)).continuousOn
        fun p hp => ⟨trivial, hp.2⟩
    have h2 : ContinuousOn (fun p : ℝ × ℝ => f (x - (p.1 - p.2)) p.2) (Ici 0 ×ˢ Ici 0) :=
      hf.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (x - (p.1 - p.2), p.2)).continuousOn
        fun p hp => ⟨trivial, hp.2⟩
    exact h1.add h2
  have hd : ∀ r ∈ Ici (0 : ℝ), ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ => G τ s) (Gt r s) (Ici 0) r := by
    intro r _ s hs
    have haff1 : HasDerivAt (fun τ => x + (τ - s)) 1 r := by
      simpa using ((hasDerivAt_id r).sub_const s).const_add x
    have haff2 : HasDerivAt (fun τ => x - (τ - s)) (-1) r := by
      simpa using ((hasDerivAt_id r).sub_const s).const_sub x
    have h1 : HasDerivAt (fun τ => spatialPrim f (x + (τ - s)) s) (f (x + (r - s)) s * 1) r := by
      simpa [Function.comp_def] using (hasDerivAt_spatialPrim hf (x + (r - s)) hs).comp r haff1
    have h2 : HasDerivAt (fun τ => spatialPrim f (x - (τ - s)) s)
        (f (x - (r - s)) s * (-1)) r := by
      simpa [Function.comp_def] using (hasDerivAt_spatialPrim hf (x - (r - s)) hs).comp r haff2
    have hsub : HasDerivAt (fun τ => G τ s) (Gt r s) r := by
      have h12 := h1.sub h2
      have hval : f (x + (r - s)) s * 1 - f (x - (r - s)) s * (-1) = Gt r s := by
        simp only [Gt]; ring
      rwa [hval] at h12
    exact hsub.hasDerivWithinAt
  have hleib := (hasDerivWithinAt_leibniz_Ici hG hGt hd ht).div_const 2
  have hGtt : G t t = 0 := by simp [G]
  have hval : (G t t + ∫ s in (0 : ℝ)..t, Gt t s) / 2 = duhamelUt f (x, t) := by
    simp [hGtt, duhamelUt, Gt]
  rw [hval] at hleib
  exact hleib.congr (fun r hr => waveDuhamel_eq_spatialPrim hf x hr)
    (waveDuhamel_eq_spatialPrim hf x ht)

private theorem spatial_deriv_of_contDiffOn {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0)) :
    (∀ x : ℝ, ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun y => f y s) (deriv (fun y => f y s) x) x) ∧
      ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => f y p.2) p.1) (univ ×ˢ Ici 0) := by
  let F : ℝ × ℝ → ℝ := fun p => f p.1 p.2
  have hU : UniqueDiffOn ℝ (univ ×ˢ Ici (0 : ℝ)) :=
    (uniqueDiffOn_univ (E := ℝ)).prod (uniqueDiffOn_Ici 0)
  have hf' := hf
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderivWithin hU,
    contDiffOn_zero] at hf'
  obtain ⟨hFd, -, hFc⟩ := hf'
  have hderiv : ∀ x : ℝ, ∀ s : ℝ, 0 ≤ s →
      HasDerivAt (fun y => f y s) (fderivWithin ℝ F (univ ×ˢ Ici 0) (x, s) (1, 0)) x := by
    intro x s hs
    have h1 : HasFDerivWithinAt F (fderivWithin ℝ F (univ ×ˢ Ici 0) (x, s))
        (univ ×ˢ Ici 0) (x, s) :=
      (hFd (x, s) ⟨trivial, mem_Ici.mpr hs⟩).hasFDerivWithinAt
    have h2 : HasDerivWithinAt (fun y : ℝ => (y, s)) (1, 0) univ x :=
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x s)).hasDerivWithinAt
    have hmaps : MapsTo (fun y : ℝ => (y, s)) univ (univ ×ˢ Ici 0) :=
      fun _ _ => ⟨trivial, mem_Ici.mpr hs⟩
    have hcomp := h1.comp_hasDerivWithinAt x h2 hmaps
    exact hasDerivWithinAt_univ.mp hcomp
  refine ⟨fun x s hs => ?_, ?_⟩
  · have hd := hderiv x s hs
    rwa [hd.deriv]
  · refine ContinuousOn.congr
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn hFc) ?_
    rintro ⟨x, s⟩ ⟨-, hs⟩
    exact (hderiv x s hs).deriv

private theorem hasDerivAt_charPlus_x {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0))
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun y => ∫ s in (0 : ℝ)..t, f (y + (t - s)) s)
      (∫ s in (0 : ℝ)..t, deriv (fun z => f z s) (x + (t - s))) x := by
  obtain ⟨hfd, hfx_c⟩ := spatial_deriv_of_contDiffOn hf
  have hfc := hf.continuousOn
  have hF : ContinuousOn (fun p : ℝ × ℝ => f (p.1 + (t - p.2)) p.2) (univ ×ˢ Icc 0 t) :=
    hfc.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 + (t - p.2), p.2)).continuousOn
      fun p hp => ⟨trivial, hp.2.1⟩
  have hFx : ContinuousOn
      (fun p : ℝ × ℝ => deriv (fun z => f z p.2) (p.1 + (t - p.2))) (univ ×ˢ Icc 0 t) :=
    hfx_c.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 + (t - p.2), p.2)).continuousOn
      fun p hp => ⟨trivial, hp.2.1⟩
  refine hasDerivAt_integral_Icc (F := fun y s => f (y + (t - s)) s)
    (Fx := fun y s => deriv (fun z => f z s) (y + (t - s))) ht hF hFx (fun y s hs => ?_) x
  exact (hfd (y + (t - s)) s hs.1).comp_add_const y (t - s)

private theorem hasDerivAt_charMinus_x {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0))
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun y => ∫ s in (0 : ℝ)..t, f (y - (t - s)) s)
      (∫ s in (0 : ℝ)..t, deriv (fun z => f z s) (x - (t - s))) x := by
  obtain ⟨hfd, hfx_c⟩ := spatial_deriv_of_contDiffOn hf
  have hfc := hf.continuousOn
  have hF : ContinuousOn (fun p : ℝ × ℝ => f (p.1 - (t - p.2)) p.2) (univ ×ˢ Icc 0 t) :=
    hfc.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 - (t - p.2), p.2)).continuousOn
      fun p hp => ⟨trivial, hp.2.1⟩
  have hFx : ContinuousOn
      (fun p : ℝ × ℝ => deriv (fun z => f z p.2) (p.1 - (t - p.2))) (univ ×ˢ Icc 0 t) :=
    hfx_c.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 - (t - p.2), p.2)).continuousOn
      fun p hp => ⟨trivial, hp.2.1⟩
  refine hasDerivAt_integral_Icc (F := fun y s => f (y - (t - s)) s)
    (Fx := fun y s => deriv (fun z => f z s) (y - (t - s))) ht hF hFx (fun y s hs => ?_) x
  exact (hfd (y - (t - s)) s hs.1).comp_sub_const y (t - s)

private theorem hasDerivWithinAt_charPlus_t {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0))
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r => ∫ s in (0 : ℝ)..r, f (x + (r - s)) s)
      (f x t + ∫ s in (0 : ℝ)..t, deriv (fun z => f z s) (x + (t - s))) (Ici 0) t := by
  obtain ⟨hfd, hfx_c⟩ := spatial_deriv_of_contDiffOn hf
  have hfc := hf.continuousOn
  let G : ℝ → ℝ → ℝ := fun r s => f (x + (r - s)) s
  let Gt : ℝ → ℝ → ℝ := fun r s => deriv (fun z => f z s) (x + (r - s))
  have hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Ici 0 ×ˢ Ici 0) :=
    hfc.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (x + (p.1 - p.2), p.2)).continuousOn
      fun p hp => ⟨trivial, hp.2⟩
  have hGt : ContinuousOn (fun p : ℝ × ℝ => Gt p.1 p.2) (Ici 0 ×ˢ Ici 0) :=
    hfx_c.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (x + (p.1 - p.2), p.2)).continuousOn
      fun p hp => ⟨trivial, hp.2⟩
  have hd : ∀ r ∈ Ici (0 : ℝ), ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ => G τ s) (Gt r s) (Ici 0) r := by
    intro r _ s hs
    have haff : HasDerivAt (fun τ => x + (τ - s)) 1 r := by
      simpa using ((hasDerivAt_id r).sub_const s).const_add x
    have h1 : HasDerivAt (fun τ => G τ s) (Gt r s) r := by
      simpa [G, Gt, Function.comp_def] using (hfd (x + (r - s)) s hs).comp r haff
    exact h1.hasDerivWithinAt
  simpa [G, Gt] using hasDerivWithinAt_leibniz_Ici hG hGt hd ht

private theorem hasDerivWithinAt_charMinus_t {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0))
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r => ∫ s in (0 : ℝ)..r, f (x - (r - s)) s)
      (f x t - ∫ s in (0 : ℝ)..t, deriv (fun z => f z s) (x - (t - s))) (Ici 0) t := by
  obtain ⟨hfd, hfx_c⟩ := spatial_deriv_of_contDiffOn hf
  have hfc := hf.continuousOn
  let G : ℝ → ℝ → ℝ := fun r s => f (x - (r - s)) s
  let Gt : ℝ → ℝ → ℝ := fun r s => -deriv (fun z => f z s) (x - (r - s))
  have hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Ici 0 ×ˢ Ici 0) :=
    hfc.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (x - (p.1 - p.2), p.2)).continuousOn
      fun p hp => ⟨trivial, hp.2⟩
  have hGt : ContinuousOn (fun p : ℝ × ℝ => Gt p.1 p.2) (Ici 0 ×ˢ Ici 0) :=
    (hfx_c.comp (s := Ici 0 ×ˢ Ici 0)
      (by fun_prop : Continuous fun p : ℝ × ℝ => (x - (p.1 - p.2), p.2)).continuousOn
      fun p hp => ⟨trivial, hp.2⟩).neg
  have hd : ∀ r ∈ Ici (0 : ℝ), ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ => G τ s) (Gt r s) (Ici 0) r := by
    intro r _ s hs
    have haff : HasDerivAt (fun τ => x - (τ - s)) (-1) r := by
      simpa using ((hasDerivAt_id r).sub_const s).const_sub x
    have h1 : HasDerivAt (fun τ => G τ s) (Gt r s) r := by
      simpa [G, Gt, Function.comp_def] using (hfd (x - (r - s)) s hs).comp r haff
    exact h1.hasDerivWithinAt
  have hleib := hasDerivWithinAt_leibniz_Ici hG hGt hd ht
  have hval : G t t + (∫ s in (0 : ℝ)..t, Gt t s) =
      f x t - ∫ s in (0 : ℝ)..t, deriv (fun z => f z s) (x - (t - s)) := by
    have h_neg : (∫ s in (0 : ℝ)..t, Gt t s) =
        -(∫ s in (0 : ℝ)..t, deriv (fun z => f z s) (x - (t - s))) :=
      intervalIntegral.integral_neg
    have hGtt : G t t = f x t := by simp [G]
    rw [hGtt, h_neg, sub_eq_add_neg]
  rwa [hval] at hleib

private theorem contDiffOn_charPlus {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0)) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => ∫ s in (0 : ℝ)..p.2, f (p.1 + (p.2 - s)) s)
      (univ ×ˢ Ici 0) := by
  obtain ⟨-, hfx_c⟩ := spatial_deriv_of_contDiffOn hf
  have hIx : ContinuousOn
      (fun p : ℝ × ℝ => ∫ s in (0 : ℝ)..p.2, deriv (fun z => f z s) (p.1 + (p.2 - s)))
      (univ ×ˢ Ici 0) := by
    refine continuousOn_param_integral
      (H := fun x t s => deriv (fun z => f z s) (x + (t - s))) ?_
    exact hfx_c.comp
      (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => (q.1 + (q.2.1 - q.2.2), q.2.2)).continuousOn
      fun q hq => ⟨trivial, hq.2.2⟩
  exact (contDiffOn_one_upperHalf_of_partials
    (G := fun p : ℝ × ℝ => ∫ s in (0 : ℝ)..p.2, f (p.1 + (p.2 - s)) s)
    (fun p hp => hasDerivAt_charPlus_x hf p.1 hp)
    (fun p hp => hasDerivWithinAt_charPlus_t hf p.1 hp)
    hIx (hf.continuousOn.add hIx)).1

private theorem contDiffOn_charMinus {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0)) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => ∫ s in (0 : ℝ)..p.2, f (p.1 - (p.2 - s)) s)
      (univ ×ˢ Ici 0) := by
  obtain ⟨-, hfx_c⟩ := spatial_deriv_of_contDiffOn hf
  have hIx : ContinuousOn
      (fun p : ℝ × ℝ => ∫ s in (0 : ℝ)..p.2, deriv (fun z => f z s) (p.1 - (p.2 - s)))
      (univ ×ˢ Ici 0) := by
    refine continuousOn_param_integral
      (H := fun x t s => deriv (fun z => f z s) (x - (t - s))) ?_
    exact hfx_c.comp
      (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => (q.1 - (q.2.1 - q.2.2), q.2.2)).continuousOn
      fun q hq => ⟨trivial, hq.2.2⟩
  exact (contDiffOn_one_upperHalf_of_partials
    (G := fun p : ℝ × ℝ => ∫ s in (0 : ℝ)..p.2, f (p.1 - (p.2 - s)) s)
    (fun p hp => hasDerivAt_charMinus_x hf p.1 hp)
    (fun p hp => hasDerivWithinAt_charMinus_t hf p.1 hp)
    hIx (hf.continuousOn.sub hIx)).1

private theorem duhamelUx_eq_chars {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0))
    {p : ℝ × ℝ} (hp : p ∈ univ ×ˢ Ici 0) :
    duhamelUx f p = ((∫ s in (0 : ℝ)..p.2, f (p.1 + (p.2 - s)) s) -
      ∫ s in (0 : ℝ)..p.2, f (p.1 - (p.2 - s)) s) / 2 := by
  have hc1 : ContinuousOn (fun s => f (p.1 + (p.2 - s)) s) (uIcc 0 p.2) := by
    rw [uIcc_of_le hp.2]
    exact hf.comp (by fun_prop : Continuous fun s : ℝ => (p.1 + (p.2 - s), s)).continuousOn
      fun s hs => ⟨trivial, hs.1⟩
  have hc2 : ContinuousOn (fun s => f (p.1 - (p.2 - s)) s) (uIcc 0 p.2) := by
    rw [uIcc_of_le hp.2]
    exact hf.comp (by fun_prop : Continuous fun s : ℝ => (p.1 - (p.2 - s), s)).continuousOn
      fun s hs => ⟨trivial, hs.1⟩
  unfold duhamelUx; rw [intervalIntegral.integral_sub hc1.intervalIntegrable hc2.intervalIntegrable]

private theorem duhamelUt_eq_chars {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0))
    {p : ℝ × ℝ} (hp : p ∈ univ ×ˢ Ici 0) :
    duhamelUt f p = ((∫ s in (0 : ℝ)..p.2, f (p.1 + (p.2 - s)) s) +
      ∫ s in (0 : ℝ)..p.2, f (p.1 - (p.2 - s)) s) / 2 := by
  have hc1 : ContinuousOn (fun s => f (p.1 + (p.2 - s)) s) (uIcc 0 p.2) := by
    rw [uIcc_of_le hp.2]
    exact hf.comp (by fun_prop : Continuous fun s : ℝ => (p.1 + (p.2 - s), s)).continuousOn
      fun s hs => ⟨trivial, hs.1⟩
  have hc2 : ContinuousOn (fun s => f (p.1 - (p.2 - s)) s) (uIcc 0 p.2) := by
    rw [uIcc_of_le hp.2]
    exact hf.comp (by fun_prop : Continuous fun s : ℝ => (p.1 - (p.2 - s), s)).continuousOn
      fun s hs => ⟨trivial, hs.1⟩
  unfold duhamelUt; rw [intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable]

/-! ### Main theorems (Evans §2.4.2, Theorem 4 for `n = 1`) -/

/-- **Evans §2.4.2, Theorem 4 (i) (p. 81), for `n = 1`.** For `f ∈ C¹(ℝ × [0, ∞))`, Duhamel's
formula defines `u ∈ C²(ℝ × [0, ∞))`.

Evans states Theorem 4 in `n` space dimensions (with `n ≥ 2` in the theorem header and regularity
`f ∈ C^{⌊n/2⌋ + 1}(ℝⁿ × [0, ∞))`), and derives the `n = 1` formula in Example (i) (p. 81); for
`n = 1`, `⌊n/2⌋ + 1 = 1`. -/
theorem waveDuhamel_contDiffOn {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0)) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => waveDuhamel f p.1 p.2) (univ ×ˢ Ici 0) := by
  have hU : UniqueDiffOn ℝ (univ ×ˢ Ici (0 : ℝ)) :=
    (uniqueDiffOn_univ (E := ℝ)).prod (uniqueDiffOn_Ici 0)
  have hCp := contDiffOn_charPlus hf
  have hCm := contDiffOn_charMinus hf
  have hUx_cd : ContDiffOn ℝ 1 (duhamelUx f) (univ ×ˢ Ici 0) :=
    ((hCp.sub hCm).div_const 2).congr fun p hp => duhamelUx_eq_chars hf.continuousOn hp
  have hUt_cd : ContDiffOn ℝ 1 (duhamelUt f) (univ ×ˢ Ici 0) :=
    ((hCp.add hCm).div_const 2).congr fun p hp => duhamelUt_eq_chars hf.continuousOn hp
  obtain ⟨hU_c1, hU_fd⟩ := contDiffOn_one_upperHalf_of_partials
    (G := fun p : ℝ × ℝ => waveDuhamel f p.1 p.2)
    (fun p hp => hasDerivAt_waveDuhamel_x hf.continuousOn p.1 hp)
    (fun p hp => hasDerivWithinAt_waveDuhamel_t hf.continuousOn p.1 hp)
    hUx_cd.continuousOn hUt_cd.continuousOn
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_fderivWithin hU]
  refine ⟨hU_c1.differentiableOn (by simp), by simp, ?_⟩
  refine ContDiffOn.congr ?_ hU_fd
  exact (hUx_cd.smul contDiffOn_const).add (hUt_cd.smul contDiffOn_const)

/-- **Evans §2.4.2, Theorem 4 (ii) (p. 81), for `n = 1`.** For `f ∈ C¹(ℝ × [0, ∞))`, Duhamel's
formula solves the nonhomogeneous wave equation `u_tt - u_xx = f` on `ℝ × (0, ∞)`.

Evans states Theorem 4 in `n` space dimensions (`u_tt - Δu = f` in `ℝⁿ × (0, ∞)`); for `n = 1`,
`Δu = u_xx` and `⌊n/2⌋ + 1 = 1` (Example (i), p. 81). -/
theorem waveDuhamel_wave {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0))
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun s => deriv (fun r => waveDuhamel f x r) s) t -
      deriv (fun y => deriv (fun z => waveDuhamel f z t) y) x = f x t := by
  have ht_eq : (fun s => deriv (fun r => waveDuhamel f x r) s) =ᶠ[𝓝 t]
      fun s => ((∫ τ in (0 : ℝ)..s, f (x + (s - τ)) τ) +
        ∫ τ in (0 : ℝ)..s, f (x - (s - τ)) τ) / 2 := by
    filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
    have hd : HasDerivAt (fun r => waveDuhamel f x r) (duhamelUt f (x, s)) s :=
      (hasDerivWithinAt_waveDuhamel_t hf.continuousOn x hs.le).hasDerivAt (Ici_mem_nhds hs)
    rw [hd.deriv, duhamelUt_eq_chars hf.continuousOn ⟨trivial, mem_Ici.mpr hs.le⟩]
  have hx_eq : (fun y => deriv (fun z => waveDuhamel f z t) y) =
      fun y => ((∫ τ in (0 : ℝ)..t, f (y + (t - τ)) τ) -
        ∫ τ in (0 : ℝ)..t, f (y - (t - τ)) τ) / 2 := by
    ext y
    rw [(hasDerivAt_waveDuhamel_x hf.continuousOn y ht.le).deriv,
      duhamelUx_eq_chars hf.continuousOn (p := (y, t)) ⟨trivial, mem_Ici.mpr ht.le⟩]
  have hdt_plus : HasDerivAt (fun s => ∫ τ in (0 : ℝ)..s, f (x + (s - τ)) τ)
      (f x t + ∫ τ in (0 : ℝ)..t, deriv (fun z => f z τ) (x + (t - τ))) t :=
    (hasDerivWithinAt_charPlus_t hf x ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hdt_minus : HasDerivAt (fun s => ∫ τ in (0 : ℝ)..s, f (x - (s - τ)) τ)
      (f x t - ∫ τ in (0 : ℝ)..t, deriv (fun z => f z τ) (x - (t - τ))) t :=
    (hasDerivWithinAt_charMinus_t hf x ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hdx_plus := hasDerivAt_charPlus_x hf x ht.le
  have hdx_minus := hasDerivAt_charMinus_x hf x ht.le
  have hdt : HasDerivAt
      (fun s => ((∫ τ in (0 : ℝ)..s, f (x + (s - τ)) τ) +
        ∫ τ in (0 : ℝ)..s, f (x - (s - τ)) τ) / 2)
      (((f x t + ∫ τ in (0 : ℝ)..t, deriv (fun z => f z τ) (x + (t - τ))) +
        (f x t - ∫ τ in (0 : ℝ)..t, deriv (fun z => f z τ) (x - (t - τ)))) / 2) t := by
    simpa [Pi.add_def] using (hdt_plus.add hdt_minus).div_const 2
  have hdx : HasDerivAt
      (fun y => ((∫ τ in (0 : ℝ)..t, f (y + (t - τ)) τ) -
        ∫ τ in (0 : ℝ)..t, f (y - (t - τ)) τ) / 2)
      (((∫ τ in (0 : ℝ)..t, deriv (fun z => f z τ) (x + (t - τ))) -
        ∫ τ in (0 : ℝ)..t, deriv (fun z => f z τ) (x - (t - τ))) / 2) x := by
    simpa [Pi.sub_def] using (hdx_plus.sub hdx_minus).div_const 2
  rw [ht_eq.deriv_eq, hx_eq, hdt.deriv, hdx.deriv]
  ring

/-- **Evans §2.4.2, Theorem 4 (iii), first limit (p. 81), for `n = 1`.** Duhamel's formula
satisfies `u(x⁰, 0) = 0` and `u(x, t) → 0` as `(x, t) → (x⁰, 0)`, `t > 0`.

Evans states Theorem 4 in `n` space dimensions; this is the `n = 1` specialization (Example (i),
p. 81). -/
theorem waveDuhamel_tendsto {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0))
    (x₀ : ℝ) :
    waveDuhamel f x₀ 0 = 0 ∧
      Tendsto (fun p : ℝ × ℝ => waveDuhamel f p.1 p.2)
        (𝓝[{p : ℝ × ℝ | 0 < p.2}] (x₀, 0)) (𝓝 0) := by
  have hval : waveDuhamel f x₀ 0 = 0 := by simp [waveDuhamel]
  refine ⟨hval, ?_⟩
  have hc := (waveDuhamel_contDiffOn hf).continuousOn
  have hmem : (x₀, (0 : ℝ)) ∈ univ ×ˢ Ici (0 : ℝ) := ⟨trivial, mem_Ici.mpr le_rfl⟩
  have hsub : {p : ℝ × ℝ | 0 < p.2} ⊆ univ ×ˢ Ici 0 :=
    fun _ (hp : 0 < _) => ⟨trivial, mem_Ici.mpr hp.le⟩
  simpa [hval] using (hc.continuousWithinAt hmem).tendsto.mono_left (nhdsWithin_mono _ hsub)

/-- **Evans §2.4.2, Theorem 4 (iii), second limit (p. 81), for `n = 1`.** The right-hand time
derivative of `u(x⁰, ·)` at `t = 0` is `0`, and `u_t(x, t) → 0` as `(x, t) → (x⁰, 0)`, `t > 0`.

Evans states Theorem 4 in `n` space dimensions; this is the `n = 1` specialization (Example (i),
p. 81). -/
theorem waveDuhamel_tendsto_deriv {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ici 0))
    (x₀ : ℝ) :
    HasDerivWithinAt (fun r => waveDuhamel f x₀ r) 0 (Ici 0) 0 ∧
      Tendsto (fun p : ℝ × ℝ => deriv (fun r => waveDuhamel f p.1 r) p.2)
        (𝓝[{p : ℝ × ℝ | 0 < p.2}] (x₀, 0)) (𝓝 0) := by
  have hd0 : HasDerivWithinAt (fun r => waveDuhamel f x₀ r) 0 (Ici 0) 0 := by
    simpa [duhamelUt] using hasDerivWithinAt_waveDuhamel_t hf.continuousOn x₀ le_rfl
  refine ⟨hd0, ?_⟩
  have hCp := contDiffOn_charPlus hf
  have hCm := contDiffOn_charMinus hf
  have hUt_cont : ContinuousOn (duhamelUt f) (univ ×ˢ Ici 0) :=
    (((hCp.add hCm).div_const 2).congr fun p hp =>
      duhamelUt_eq_chars hf.continuousOn hp).continuousOn
  have hmem : (x₀, (0 : ℝ)) ∈ univ ×ˢ Ici (0 : ℝ) := ⟨trivial, mem_Ici.mpr le_rfl⟩
  have hsub : {p : ℝ × ℝ | 0 < p.2} ⊆ univ ×ˢ Ici 0 :=
    fun _ (hp : 0 < _) => ⟨trivial, mem_Ici.mpr hp.le⟩
  have hlim : Tendsto (duhamelUt f) (𝓝[{p : ℝ × ℝ | 0 < p.2}] (x₀, 0)) (𝓝 0) := by
    have h0 : duhamelUt f (x₀, 0) = 0 := by simp [duhamelUt]
    simpa [h0] using (hUt_cont.continuousWithinAt hmem).tendsto.mono_left (nhdsWithin_mono _ hsub)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p.2)
  exact ((hasDerivWithinAt_waveDuhamel_t hf.continuousOn p.1 hp.le).hasDerivAt
    (Ici_mem_nhds hp)).deriv.symm

end PDEBase.Hyperbolic
