/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.ViscosityBasics
import PDEBase.HamiltonJacobi.ViscosityUniqueness

/-!
# Front Propagation at Constant Speed

This module formalizes Corollary 2.29 (`coro:Front`, `chapter2-HJ.tex`, lines 1036–1042, for the
first-order front propagation problem `C-Front` at lines 976–988) from Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*:

For constant speed `α > 0` and bounded uniformly continuous initial datum `u₀ : ℝ^d → ℝ`, the
function `u(t, x) = min { u₀(y) : y ∈ closedBall x (α * t) }` is bounded and uniformly continuous
on `[0, ∞) × ℝ^d`, satisfies `u(0, x) = u₀(x)`, is a viscosity solution of
`∂_t u + α ‖D_x u‖ = 0` on `(0, ∞) × ℝ^d`, and is the unique bounded uniformly continuous
viscosity solution.

Because the book deduces Corollary 2.29 from Theorem 2.28 (whose proof is left as Exercise
`exe front`), we give a direct self-contained proof via attainment on closed balls, radial
projection for uniform continuity, the dynamic programming (semigroup) property, direct `C¹`
subsolution and supersolution tests, and uniqueness via `viscositySolution_unique`.

## Main results

* `PDEBase.HamiltonJacobi.frontPropagation_ball_isViscositySolution`: attainment, initial data,
  boundedness, uniform continuity, and viscosity solution property for `u(t, x)`.
* `PDEBase.HamiltonJacobi.frontPropagation_ball_unique`: uniqueness among bounded uniformly
  continuous viscosity solutions.
-/

open Set Filter Topology Metric ContinuousLinearMap

noncomputable section

namespace PDEBase.HamiltonJacobi

/-! ### Helper lemmas for the ball-minimum formula -/

private lemma sInf_closedBall_attained {d : ℕ} {α : ℝ} (hα : 0 < α)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀_cont : Continuous u₀)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    (∃ y ∈ Metric.closedBall x (α * t), sInf (u₀ '' Metric.closedBall x (α * t)) = u₀ y) ∧
      ∀ y ∈ Metric.closedBall x (α * t), sInf (u₀ '' Metric.closedBall x (α * t)) ≤ u₀ y := by
  have hK : IsCompact (Metric.closedBall x (α * t)) := isCompact_closedBall x (α * t)
  have hne : (Metric.closedBall x (α * t)).Nonempty :=
    ⟨x, Metric.mem_closedBall_self (mul_nonneg hα.le ht)⟩
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hK.exists_isMinOn hne hu₀_cont.continuousOn
  have hbdd : BddBelow (u₀ '' Metric.closedBall x (α * t)) :=
    ⟨u₀ y₀, by rintro _ ⟨y, hy, rfl⟩; exact hy₀_min hy⟩
  have heq : sInf (u₀ '' Metric.closedBall x (α * t)) = u₀ y₀ := by
    apply le_antisymm
    · exact csInf_le hbdd ⟨y₀, hy₀_mem, rfl⟩
    · refine le_csInf (hne.image u₀) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hy₀_min hy
  refine ⟨⟨y₀, hy₀_mem, heq⟩, fun y hy => ?_⟩
  rw [heq]
  exact hy₀_min hy

private lemma sInf_closedBall_semigroup {d : ℕ} {α : ℝ} (hα : 0 < α)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀_cont : Continuous u₀)
    {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    (∀ z ∈ Metric.closedBall x (α * s),
      sInf (u₀ '' Metric.closedBall x (α * t)) ≤
        sInf (u₀ '' Metric.closedBall z (α * (t - s)))) ∧
    (∃ z ∈ Metric.closedBall x (α * s),
      sInf (u₀ '' Metric.closedBall x (α * t)) =
        sInf (u₀ '' Metric.closedBall z (α * (t - s)))) := by
  have ht : 0 ≤ t := le_trans hs hst
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have hle : ∀ z ∈ Metric.closedBall x (α * s),
      sInf (u₀ '' Metric.closedBall x (α * t)) ≤
        sInf (u₀ '' Metric.closedBall z (α * (t - s))) := by
    intro z hz
    obtain ⟨y, hy_mem, hy_eq⟩ := (sInf_closedBall_attained hα hu₀_cont hts z).1
    rw [hy_eq]
    have hy_in : y ∈ Metric.closedBall x (α * t) := by
      rw [Metric.mem_closedBall] at hy_mem hz ⊢
      calc dist y x ≤ dist y z + dist z x := dist_triangle y z x
        _ ≤ α * (t - s) + α * s := add_le_add hy_mem hz
        _ = α * t := by ring
    exact (sInf_closedBall_attained hα hu₀_cont ht x).2 y hy_in
  refine ⟨hle, ?_⟩
  obtain ⟨y, hy_mem, hy_eq⟩ := (sInf_closedBall_attained hα hu₀_cont ht x).1
  by_cases ht0 : t = 0
  · have hs0 : s = 0 := le_antisymm (ht0 ▸ hst) hs
    refine ⟨x, Metric.mem_closedBall_self (by positivity), ?_⟩
    simp [ht0, hs0]
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    let z : EuclideanSpace ℝ (Fin d) := x + (s / t) • (y - x)
    have hz_mem : z ∈ Metric.closedBall x (α * s) := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hy_mem ⊢
      have hzx : z - x = (s / t) • (y - x) := by simp [z]
      rw [hzx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs ht_pos.le)]
      calc (s / t) * ‖y - x‖ ≤ (s / t) * (α * t) :=
            mul_le_mul_of_nonneg_left hy_mem (div_nonneg hs ht_pos.le)
        _ = α * s := by field_simp [ht_pos.ne']
    have hy_in_z : y ∈ Metric.closedBall z (α * (t - s)) := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hy_mem ⊢
      have hyz : y - z = ((t - s) / t) • (y - x) := by
        have h1 : (1 : ℝ) - s / t = (t - s) / t := by field_simp [ht_pos.ne']
        calc y - z = (y - x) - (s / t) • (y - x) := by dsimp only [z]; abel
          _ = (1 - s / t) • (y - x) := by rw [sub_smul, one_smul]
          _ = ((t - s) / t) • (y - x) := by rw [h1]
      rw [hyz, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hts ht_pos.le)]
      calc ((t - s) / t) * ‖y - x‖ ≤ ((t - s) / t) * (α * t) :=
            mul_le_mul_of_nonneg_left hy_mem (div_nonneg hts ht_pos.le)
        _ = α * (t - s) := by field_simp [ht_pos.ne']
    refine ⟨z, hz_mem, le_antisymm (hle z hz_mem) ?_⟩
    rw [hy_eq]
    exact (sInf_closedBall_attained hα hu₀_cont hts z).2 y hy_in_z

private lemma sInf_closedBall_uniformContinuousOn {d : ℕ} {α : ℝ} (hα : 0 < α)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀_uc : UniformContinuous u₀) :
    UniformContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) => sInf (u₀ '' Metric.closedBall q.2 (α * q.1)))
      (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
  let u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q => sInf (u₀ '' Metric.closedBall q.2 (α * q.1))
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hu₀_uc ε hε
  refine ⟨min (δ / 2) (δ / (2 * α)), lt_min (by positivity) (by positivity), ?_⟩
  have hstep : ∀ (t₁ t₂ : ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin d)),
      0 ≤ t₁ → 0 ≤ t₂ → dist t₁ t₂ < δ / (2 * α) → dist x₁ x₂ < δ / 2 →
      u (t₁, x₁) - u (t₂, x₂) < ε := by
    intro t₁ t₂ x₁ x₂ ht₁ ht₂ hdt hdx
    obtain ⟨y₂, hy₂_mem, hy₂_eq⟩ := (sInf_closedBall_attained hα hu₀_uc.continuous ht₂ x₂).1
    have hy₂_norm : ‖y₂ - x₂‖ ≤ α * t₂ := by
      rwa [Metric.mem_closedBall, dist_eq_norm] at hy₂_mem
    have hex_y₁ : ∃ y₁ ∈ Metric.closedBall x₁ (α * t₁), dist y₁ y₂ < δ := by
      by_cases hcase : ‖y₂ - x₂‖ ≤ α * t₁
      · refine ⟨x₁ + (y₂ - x₂), ?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_eq_norm]
          simpa using hcase
        · rw [dist_eq_norm]
          have hsub : x₁ + (y₂ - x₂) - y₂ = x₁ - x₂ := by abel
          rw [hsub, ← dist_eq_norm]
          linarith
      · push Not at hcase
        have hy₂_pos : 0 < ‖y₂ - x₂‖ := lt_of_le_of_lt (mul_nonneg hα.le ht₁) hcase
        let c : ℝ := (α * t₁) / ‖y₂ - x₂‖
        have hc_nn : 0 ≤ c := div_nonneg (mul_nonneg hα.le ht₁) hy₂_pos.le
        have hc_lt1 : c < 1 := (div_lt_one hy₂_pos).mpr hcase
        refine ⟨x₁ + c • (y₂ - x₂), ?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_eq_norm]
          have hsub : x₁ + c • (y₂ - x₂) - x₁ = c • (y₂ - x₂) := by abel
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nn]
          dsimp only [c]
          rw [div_mul_cancel₀ _ hy₂_pos.ne']
        · rw [dist_eq_norm]
          have hsub : x₁ + c • (y₂ - x₂) - y₂ = (x₁ - x₂) + (c - 1) • (y₂ - x₂) := by
            rw [sub_smul, one_smul]; abel
          rw [hsub]
          have htri : ‖(x₁ - x₂) + (c - 1) • (y₂ - x₂)‖ ≤
              ‖x₁ - x₂‖ + ‖(c - 1) • (y₂ - x₂)‖ := norm_add_le _ _
          have hterm : ‖(c - 1) • (y₂ - x₂)‖ = ‖y₂ - x₂‖ - α * t₁ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith : c - 1 < 0)]
            dsimp only [c]
            field_simp [hy₂_pos.ne']
            ring
          have hdt' : |t₁ - t₂| < δ / (2 * α) := by rwa [Real.dist_eq] at hdt
          have ht_diff : t₂ - t₁ < δ / (2 * α) := by linarith [(abs_lt.mp hdt').1]
          have hα_diff : α * (t₂ - t₁) < δ / 2 := by
            have := mul_lt_mul_of_pos_left ht_diff hα
            have hsimp : α * (δ / (2 * α)) = δ / 2 := by field_simp [hα.ne']
            linarith
          rw [← dist_eq_norm] at htri
          linarith
    obtain ⟨y₁, hy₁_mem, hy₁_dist⟩ := hex_y₁
    have hu₁_le : u (t₁, x₁) ≤ u₀ y₁ :=
      (sInf_closedBall_attained hα hu₀_uc.continuous ht₁ x₁).2 y₁ hy₁_mem
    have hclose : |u₀ y₁ - u₀ y₂| < ε := by
      simpa [Real.dist_eq] using hδ hy₁_dist
    have hdiff : u₀ y₁ - u₀ y₂ < ε := (abs_lt.mp hclose).2
    have hu₂_eq : u (t₂, x₂) = u₀ y₂ := hy₂_eq
    linarith
  rintro ⟨t₁, x₁⟩ ⟨ht₁, _⟩ ⟨t₂, x₂⟩ ⟨ht₂, _⟩ hdist
  have hdt : dist t₁ t₂ < δ / (2 * α) :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
  have hdx : dist x₁ x₂ < δ / 2 :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
  rw [Real.dist_eq, abs_lt]
  constructor
  · have h2 := hstep t₂ t₁ x₂ x₁ ht₂ ht₁ (by rwa [dist_comm]) (by rwa [dist_comm])
    linarith
  · exact hstep t₁ t₂ x₁ x₂ ht₁ ht₂ hdt hdx

/-! ### Main theorems (Corollary 2.29) -/

/-- **Corollary 2.29, existence and viscosity solution property** (`coro:Front`, Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, `chapter2-HJ.tex`, lines 1036–1042, for
`C-Front` at lines 976–988):

For constant speed `α > 0` and bounded uniformly continuous `u₀ : ℝ^d → ℝ`, the ball-minimum
function `u(t, x) = min { u₀(y) : y ∈ closedBall x (α * t) }` attains its minimum on every closed
ball (`t ≥ 0`), satisfies `u(0, x) = u₀(x)`, is bounded and uniformly continuous on
`[0, ∞) × ℝ^d`, and is a viscosity solution of `∂_t u + α ‖D_x u‖ = 0` on `(0, ∞) × ℝ^d`. -/
theorem frontPropagation_ball_isViscositySolution {d : ℕ} {α : ℝ} (hα : 0 < α)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀_bdd : ∃ M : ℝ, ∀ x, |u₀ x| ≤ M)
    (hu₀_uc : UniformContinuous u₀) :
    let u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun q => sInf (u₀ '' Metric.closedBall q.2 (α * q.1))
    (∀ t ≥ 0, ∀ x, ∃ y ∈ Metric.closedBall x (α * t), u (t, x) = u₀ y) ∧
    (∀ x, u (0, x) = u₀ x) ∧
    Bornology.IsBounded (u '' (Set.Ici (0 : ℝ) ×ˢ Set.univ)) ∧
    UniformContinuousOn u (Set.Ici (0 : ℝ) ×ˢ Set.univ) ∧
    IsViscositySolution (Set.Ioi (0 : ℝ)) (fun _ _ p => α * ‖p‖) u := by
  intro u
  have hu₀_cont : Continuous u₀ := hu₀_uc.continuous
  -- 1. Attainment
  have hatt : ∀ t ≥ 0, ∀ x, ∃ y ∈ Metric.closedBall x (α * t), u (t, x) = u₀ y :=
    fun t ht x => (sInf_closedBall_attained hα hu₀_cont ht x).1
  -- 2. Initial condition
  have hinit : ∀ x, u (0, x) = u₀ x := fun x => by
    simp [u]
  -- 3. Boundedness on `[0, ∞) × ℝ^d`
  have hbdd : Bornology.IsBounded (u '' (Set.Ici (0 : ℝ) ×ˢ Set.univ)) := by
    rcases hu₀_bdd with ⟨M, hM⟩
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨M, ?_⟩
    rintro _ ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩
    obtain ⟨y, _, hy_eq⟩ := hatt t ht x
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, hy_eq]
    exact hM y
  -- 4. Uniform continuity on `[0, ∞) × ℝ^d`
  have huc : UniformContinuousOn u (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
    sInf_closedBall_uniformContinuousOn hα hu₀_uc
  -- 5. Viscosity subsolution on `(0, ∞) × ℝ^d`
  have hsub : IsViscositySubsolution (Set.Ioi (0 : ℝ)) (fun _ _ p => α * ‖p‖) u := by
    intro φ hφ t₀ ht₀ x₀ hmax
    replace hmax := (isLocalMaxOn_prod_univ_iff isOpen_Ioi ht₀ x₀).mp hmax
    have ht₀_pos : 0 < t₀ := ht₀
    let L := fderiv ℝ φ (t₀, x₀)
    let p := L.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))
    have hφ_diff : HasFDerivAt φ L (t₀, x₀) :=
      (hφ.differentiable one_ne_zero (t₀, x₀)).hasFDerivAt
    -- For every vector `v` with `‖v‖ ≤ 1`, show `L (1, 0) + α * p v ≤ 0`.
    have hdir : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ 1 → L (1, 0) + α * p v ≤ 0 := by
      intro v hv
      let γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d) := fun s => (t₀ - s, x₀ - (α * s) • v)
      have hγ_deriv : HasDerivAt γ (-1, -(α • v)) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => t₀ - s) (-1) 0 := by
          have h := (hasDerivAt_const (0 : ℝ) t₀).sub (hasDerivAt_id (0 : ℝ))
          exact h.congr_deriv (by ring)
        have h2 : HasDerivAt (fun s : ℝ => x₀ - (α * s) • v) (-(α • v)) 0 := by
          have ha : HasDerivAt (fun s : ℝ => α * s) α 0 := by
            have h := (hasDerivAt_id (0 : ℝ)).const_mul α
            exact h.congr_deriv (by ring)
          have hsmul : HasDerivAt (fun s : ℝ => (α * s) • v) (α • v) 0 :=
            ha.smul_const v
          have h := (hasDerivAt_const (0 : ℝ) x₀).sub hsmul
          exact h.congr_deriv (by simp)
        exact h1.prodMk h2
      have hγ0 : γ 0 = (t₀, x₀) := by simp [γ]
      have hcomp : HasDerivAt (fun s => φ (γ s)) (L (-1, -(α • v))) 0 := by
        have hfd : HasFDerivAt φ L (γ 0) := by rwa [hγ0]
        exact hfd.comp_hasDerivAt 0 hγ_deriv
      -- For small `s > 0`, `φ (γ s) - φ (γ 0) ≥ 0`.
      obtain ⟨r, hr_pos, hr_max⟩ := Metric.eventually_nhds_iff.mp hmax
      have hev_nonneg : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ (φ (γ s) - φ (γ 0)) / s := by
        have hbound : 0 < min t₀ (r / (1 + α)) := lt_min ht₀_pos (by positivity)
        filter_upwards [Ioo_mem_nhdsGT hbound] with s hs
        have hs_pos : 0 < s := hs.1
        have hs_lt_t₀ : s < t₀ := lt_of_lt_of_le hs.2 (min_le_left _ _)
        have hs_lt_r : s < r / (1 + α) := lt_of_lt_of_le hs.2 (min_le_right _ _)
        have hdist_γ : dist (γ s) (t₀, x₀) < r := by
          rw [Prod.dist_eq, max_lt_iff]
          constructor
          · rw [Real.dist_eq]
            have : t₀ - s - t₀ = -s := by ring
            rw [this, abs_neg, abs_of_pos hs_pos]
            have h1 : s < s * (1 + α) := by nlinarith
            have h2 : s * (1 + α) < r := (lt_div_iff₀ (by positivity)).mp hs_lt_r
            linarith
          · rw [dist_eq_norm]
            have hsubx : x₀ - (α * s) • v - x₀ = -((α * s) • v) := by abel
            rw [hsubx, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hα hs_pos)]
            have h1 : α * s * ‖v‖ ≤ α * s := mul_le_of_le_one_right (mul_pos hα hs_pos).le hv
            have h2 : α * s < (1 + α) * s := by nlinarith
            have h3 : (1 + α) * s < r := by
              have := (lt_div_iff₀ (by positivity : 0 < 1 + α)).mp hs_lt_r
              linarith
            linarith
        have hloc := hr_max hdist_γ
        have hz_mem : x₀ - (α * s) • v ∈ Metric.closedBall x₀ (α * s) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hsubx : x₀ - (α * s) • v - x₀ = -((α * s) • v) := by abel
          rw [hsubx, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hα hs_pos)]
          exact mul_le_of_le_one_right (mul_pos hα hs_pos).le hv
        have hsemi := (sInf_closedBall_semigroup hα hu₀_cont hs_pos.le hs_lt_t₀.le x₀).1
          (x₀ - (α * s) • v) hz_mem
        have hφ_ge : 0 ≤ φ (γ s) - φ (γ 0) := by
          rw [hγ0]
          dsimp only [γ, u] at hloc ⊢
          linarith
        exact div_nonneg hφ_ge hs_pos.le
      have htend : Tendsto (fun s => (φ (γ s) - φ (γ 0)) / s) (𝓝[>] (0 : ℝ))
          (𝓝 (L (-1, -(α • v)))) := by
        have h := hcomp.hasDerivWithinAt (s := Set.Ioi (0 : ℝ))
        rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (by simp)] at h
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [slope_def_field, sub_zero]
      have hnonneg : 0 ≤ L (-1, -(α • v)) := ge_of_tendsto htend hev_nonneg
      have hL_eq : L (-1, -(α • v)) = -(L (1, 0) + α * p v) := by
        have hpair : ((-1 : ℝ), -(α • v)) = -((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) +
            -(α • ((0 : ℝ), v)) := by
          ext <;> simp
        rw [hpair, map_add, map_neg, map_neg, map_smul, smul_eq_mul]
        have hpv : L (0, v) = p v := rfl
        rw [hpv]
        ring
      linarith
    -- Deduce `L (1, 0) + α * ‖p‖ ≤ 0` from `hdir` on the unit ball.
    have hL0 : L (1, 0) ≤ 0 := by
      have h0 := hdir 0 (by simp)
      simp only [map_zero, mul_zero, add_zero] at h0
      exact h0
    have hop : ‖p‖ ≤ -L (1, 0) / α := by
      refine ContinuousLinearMap.opNorm_le_bound p (div_nonneg (by linarith) hα.le) fun v => ?_
      by_cases hv0 : v = 0
      · simp [hv0]
      · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let w : EuclideanSpace ℝ (Fin d) := (‖v‖⁻¹) • v
        have hw_norm : ‖w‖ = 1 := by
          simp [w, norm_smul, inv_mul_cancel₀ hvn.ne']
        have hpos := hdir w hw_norm.le
        have hneg := hdir (-w) (by rw [norm_neg]; exact hw_norm.le)
        rw [map_neg] at hneg
        have habs : |p w| ≤ -L (1, 0) / α := by
          rw [abs_le]
          constructor
          · rw [← neg_div, neg_neg, div_le_iff₀ hα]; linarith
          · rw [le_div_iff₀ hα]; linarith
        have hpw : p w = ‖v‖⁻¹ * p v := by
          simp [w, map_smul, smul_eq_mul]
        rw [hpw, abs_mul, abs_of_pos (inv_pos.mpr hvn)] at habs
        have hmul := mul_le_mul_of_nonneg_right habs hvn.le
        have hsimp : ‖v‖⁻¹ * |p v| * ‖v‖ = |p v| := by field_simp [hvn.ne']
        rw [hsimp] at hmul
        simpa [Real.norm_eq_abs] using hmul
    have hmul := mul_le_mul_of_nonneg_left hop hα.le
    rw [mul_div_cancel₀ _ hα.ne'] at hmul
    linarith
  -- 6. Viscosity supersolution on `(0, ∞) × ℝ^d`
  have hsup : IsViscositySupersolution (Set.Ioi (0 : ℝ)) (fun _ _ p => α * ‖p‖) u := by
    intro φ hφ t₀ ht₀ x₀ hmin
    replace hmin := (isLocalMinOn_prod_univ_iff isOpen_Ioi ht₀ x₀).mp hmin
    have ht₀_pos : 0 < t₀ := ht₀
    let L := fderiv ℝ φ (t₀, x₀)
    let p := L.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))
    have hφ_diff : HasFDerivAt φ L (t₀, x₀) :=
      (hφ.differentiable one_ne_zero (t₀, x₀)).hasFDerivAt
    -- Show `-(ε * (1 + α)) ≤ L (1, 0) + α * ‖p‖` for every `ε > 0`.
    suffices hε_all : ∀ ε > 0, -(ε * (1 + α)) ≤ L (1, 0) + α * ‖p‖ by
      by_contra hlt
      push Not at hlt
      let ε : ℝ := -(L (1, 0) + α * ‖p‖) / (2 * (1 + α))
      have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
      have h := hε_all ε hε_pos
      have hsimp : ε * (1 + α) = -(L (1, 0) + α * ‖p‖) / 2 := by
        dsimp only [ε]; field_simp [show (1 + α : ℝ) ≠ 0 by positivity]
      linarith
    intro ε hε
    obtain ⟨r₁, hr₁_pos, hr₁_min⟩ := Metric.eventually_nhds_iff.mp hmin
    have hlittle := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hφ_diff).bound hε
    obtain ⟨r₂, hr₂_pos, hr₂_bound⟩ := Metric.eventually_nhds_iff.mp hlittle
    let s : ℝ := min (t₀ / 2) (min r₁ r₂ / (2 * (1 + α)))
    have hs_pos : 0 < s := lt_min (by positivity) (div_pos (lt_min hr₁_pos hr₂_pos) (by positivity))
    have hs_le_t₀ : s ≤ t₀ := le_trans (min_le_left _ _) (by linarith)
    have hs_lt_r : (1 + α) * s < min r₁ r₂ := by
      have h1 : s ≤ min r₁ r₂ / (2 * (1 + α)) := min_le_right _ _
      have h2 : (1 + α) * s ≤ min r₁ r₂ / 2 := by
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + α)
        have hsimp : (1 + α) * (min r₁ r₂ / (2 * (1 + α))) = min r₁ r₂ / 2 := by
          field_simp [show (1 + α : ℝ) ≠ 0 by positivity]
        linarith
      have hpos : 0 < min r₁ r₂ := lt_min hr₁_pos hr₂_pos
      linarith
    obtain ⟨z, hz_mem, hz_eq⟩ := (sInf_closedBall_semigroup hα hu₀_cont hs_pos.le hs_le_t₀ x₀).2
    have hzx_norm : ‖z - x₀‖ ≤ α * s := by
      rwa [Metric.mem_closedBall, dist_eq_norm] at hz_mem
    have hstep_norm : ‖((-s : ℝ), z - x₀)‖ ≤ (1 + α) * s := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · rw [Real.norm_eq_abs, abs_neg, abs_of_pos hs_pos]
        nlinarith
      · nlinarith
    have hdist_r1 : dist (t₀ - s, z) (t₀, x₀) < r₁ := by
      have h1 : dist (t₀ - s, z) (t₀, x₀) = ‖((-s : ℝ), z - x₀)‖ := by
        rw [Prod.dist_eq, Prod.norm_def, Real.dist_eq, dist_eq_norm, Real.norm_eq_abs]
        congr 1; ring_nf
      rw [h1]
      exact lt_of_le_of_lt hstep_norm (lt_of_lt_of_le hs_lt_r (min_le_left _ _))
    have hdist_r2 : dist ((-s : ℝ), z - x₀) 0 < r₂ := by
      rw [dist_zero_right]
      exact lt_of_le_of_lt hstep_norm (lt_of_lt_of_le hs_lt_r (min_le_right _ _))
    have hloc := hr₁_min hdist_r1
    have hφ_le : φ (t₀ - s, z) - φ (t₀, x₀) ≤ 0 := by
      dsimp only [u] at hloc
      linarith
    have happrox := hr₂_bound hdist_r2
    have hpair_add : (t₀, x₀) + ((-s : ℝ), z - x₀) = (t₀ - s, z) := by
      ext <;> simp [sub_eq_add_neg]
    rw [hpair_add, Real.norm_eq_abs] at happrox
    have hlow : L ((-s : ℝ), z - x₀) - ε * ‖((-s : ℝ), z - x₀)‖ ≤ φ (t₀ - s, z) - φ (t₀, x₀) := by
      linarith [(abs_le.mp happrox).1]
    have hL_split : L ((-s : ℝ), z - x₀) = -s * L (1, 0) + p (z - x₀) := by
      have hpair : ((-s : ℝ), z - x₀) = (-s) • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) +
          ((0 : ℝ), z - x₀) := by
        ext <;> simp
      rw [hpair, map_add, map_smul, smul_eq_mul]
      rfl
    have hp_low : -(α * ‖p‖ * s) ≤ p (z - x₀) := by
      have h1 : |p (z - x₀)| ≤ ‖p‖ * ‖z - x₀‖ := by
        simpa [Real.norm_eq_abs] using p.le_opNorm (z - x₀)
      have h2 : ‖p‖ * ‖z - x₀‖ ≤ ‖p‖ * (α * s) :=
        mul_le_mul_of_nonneg_left hzx_norm (norm_nonneg p)
      linarith [(abs_le.mp h1).1]
    have hmul_s : -s * (L (1, 0) + α * ‖p‖) - ε * ((1 + α) * s) ≤ 0 := by
      have hε_bound : ε * ‖((-s : ℝ), z - x₀)‖ ≤ ε * ((1 + α) * s) :=
        mul_le_mul_of_nonneg_left hstep_norm hε.le
      linarith
    have hdiv : -(L (1, 0) + α * ‖p‖) - ε * (1 + α) ≤ 0 := by
      have hfac : s * (-(L (1, 0) + α * ‖p‖) - ε * (1 + α)) ≤ 0 := by linarith
      exact nonpos_of_mul_nonpos_right hfac hs_pos
    linarith
  exact ⟨hatt, hinit, hbdd, huc, ⟨hsub, hsup⟩⟩

/-- **Corollary 2.29, uniqueness** (`coro:Front`, Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 1036–1042):

If `v : ℝ × ℝ^d → ℝ` is a viscosity solution of `∂_t v + α ‖D_x v‖ = 0` on `(0, ∞) × ℝ^d` with
`v(0, ·) = u₀` that is bounded and uniformly continuous on `[0, T] × ℝ^d` for every `T > 0`, then
`v(t, x) = min { u₀(y) : y ∈ closedBall x (α * t) }` for all `t ≥ 0` and `x ∈ ℝ^d`. -/
theorem frontPropagation_ball_unique {d : ℕ} {α : ℝ} (hα : 0 < α)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀_bdd : ∃ M : ℝ, ∀ x, |u₀ x| ≤ M)
    (hu₀_uc : UniformContinuous u₀)
    {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_bdd : ∀ T > 0, Bornology.IsBounded (v '' (Set.Icc (0 : ℝ) T ×ˢ Set.univ)))
    (hv_uc : ∀ T > 0, UniformContinuousOn v (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hv_sol : IsViscositySolution (Set.Ioi (0 : ℝ)) (fun _ _ p => α * ‖p‖) v)
    (hv_init : ∀ x, v (0, x) = u₀ x) :
    ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
      v (t, x) = sInf (u₀ '' Metric.closedBall x (α * t)) := by
  let u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q => sInf (u₀ '' Metric.closedBall q.2 (α * q.1))
  obtain ⟨_, hu_init, hu_bdd_all, hu_uc_all, hu_sol_all⟩ :=
    frontPropagation_ball_isViscositySolution hα hu₀_bdd hu₀_uc
  intro t ht x
  let T : ℝ := t + 1
  have hT : 0 < T := by linarith
  have hsub_set : Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ⊆
      Set.Ici (0 : ℝ) ×ˢ Set.univ :=
    Set.prod_mono Set.Icc_subset_Ici_self subset_rfl
  have hu_bdd : Bornology.IsBounded (u '' (Set.Icc (0 : ℝ) T ×ˢ Set.univ)) :=
    hu_bdd_all.subset (Set.image_mono hsub_set)
  have hu_uc : UniformContinuousOn u (Set.Icc (0 : ℝ) T ×ˢ Set.univ) :=
    hu_uc_all.mono hsub_set
  have hIoo_sub : Set.Ioo (0 : ℝ) T ⊆ Set.Ioi (0 : ℝ) := fun _ hs => hs.1
  have hu_sol : IsViscositySolution (Set.Ioo (0 : ℝ) T) (fun _ _ p => α * ‖p‖) u :=
    isViscositySolution_mono isOpen_Ioo hIoo_sub hu_sol_all
  have hv_sol_T : IsViscositySolution (Set.Ioo (0 : ℝ) T) (fun _ _ p => α * ‖p‖) v :=
    isViscositySolution_mono isOpen_Ioo hIoo_sub hv_sol
  have hHp : ∀ (p q : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (_x : EuclideanSpace ℝ (Fin d)),
      |α * ‖p‖ - α * ‖q‖| ≤ α * ‖p - q‖ := by
    intro p q _
    have h1 : α * ‖p‖ - α * ‖q‖ = α * (‖p‖ - ‖q‖) := by ring
    rw [h1, abs_mul, abs_of_pos hα]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le p q) hα.le
  have hHx : ∀ (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (x y : EuclideanSpace ℝ (Fin d)),
      |α * ‖p‖ - α * ‖p‖| ≤ α * ‖x - y‖ * (1 + ‖p‖) := by
    intro p x y
    rw [sub_self, abs_zero]
    positivity
  have huniq := viscositySolution_unique hT hα.le hHp hHx
    (hv_bdd T hT) (hv_uc T hT) hu_bdd hu_uc hv_sol_T hu_sol hv_init hu_init
  exact huniq (t, x) ⟨⟨ht, by linarith⟩, Set.mem_univ x⟩

end PDEBase.HamiltonJacobi
