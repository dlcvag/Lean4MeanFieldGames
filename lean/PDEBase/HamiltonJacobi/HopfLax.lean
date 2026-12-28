/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.HopfLax

/-!
# The Hopf–Lax formula: functional identity and Lipschitz continuity

For `L : ℝⁿ → ℝ` convex and superlinear and `g : ℝⁿ → ℝ` Lipschitz, the Hopf–Lax function is
`u(x, t) = inf_y { t L((x - y)/t) + g(y) }` for `t > 0`. Following L. C. Evans, *Partial
Differential Equations*, 2nd ed., §3.3.2 (pp. 123–127), we prove

* Lemma 1 (functional identity): `u(x, t) = inf_y { (t - s) L((x - y)/(t - s)) + u(y, s) }`
  for `0 < s < t`;
* Lemma 2 (Lipschitz continuity): `u` is Lipschitz on `ℝⁿ × [0, ∞)` and `u = g` at `t = 0`.

The infimum is an `iInf` over `ℝ`; it is not the junk value `0` because the family is bounded
below (`bddBelow_term`), which uses the superlinear growth of `L` and the Lipschitz bound on `g`.
The book writes `min`; we prove the infimum identities (attainment of the minimum is an exercise
in the book and is not needed in these proofs).

## Main declarations

* `PDEBase.HamiltonJacobi.hopfLaxInf`, `PDEBase.HamiltonJacobi.hopfLax`: the Hopf–Lax function.
* `PDEBase.HamiltonJacobi.hopfLaxInf_semigroup`: Lemma 1.
* `PDEBase.HamiltonJacobi.hopfLax_lipschitz`, `PDEBase.HamiltonJacobi.hopfLax_zero`: Lemma 2.
-/

open Set Filter Topology Metric

noncomputable section

namespace PDEBase.HamiltonJacobi

variable {n : ℕ}

/-- Superlinearity in the usable form `K |q| - M ≤ L q`, for a convex (hence continuous) `L`. -/
theorem Superlinear.exists_bound {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : ConvexOn ℝ univ L)
    (hs : Superlinear L)
    (K : ℝ) : ∃ M, ∀ q, K * ‖q‖ - M ≤ L q := by
  have h1 : ∀ᶠ q in comap norm atTop, K ≤ L q / ‖q‖ := hs.eventually (eventually_ge_atTop K)
  rw [Filter.eventually_comap] at h1
  obtain ⟨R, hR⟩ := eventually_atTop.1 h1
  have hc : ContinuousOn L (closedBall 0 (max R 1)) :=
    (hL.continuousOn isOpen_univ).mono (subset_univ _)
  obtain ⟨m, hm⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n))
    (max R 1)).exists_bound_of_continuousOn hc
  refine ⟨max 0 (|K| * max R 1 + m), fun q => ?_⟩
  by_cases h : max R 1 ≤ ‖q‖
  · have hq : 0 < ‖q‖ := lt_of_lt_of_le (lt_max_of_lt_right one_pos) h
    have := hR ‖q‖ ((le_max_left _ _).trans h) q rfl
    rw [le_div_iff₀ hq] at this
    linarith [le_max_left 0 (|K| * max R 1 + m)]
  · push Not at h
    have h2 := hm q (by simpa using h.le)
    have h3 : K * ‖q‖ ≤ |K| * max R 1 :=
      calc K * ‖q‖ ≤ |K| * ‖q‖ := mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _)
        _ ≤ |K| * max R 1 := mul_le_mul_of_nonneg_left h.le (abs_nonneg K)
    have h5 : -(L q) ≤ ‖L q‖ := by rw [Real.norm_eq_abs]; exact neg_le_abs _
    have h2' : ‖L q‖ ≤ m := h2
    linarith [le_max_right 0 (|K| * max R 1 + m)]

section

variable {L φ g : EuclideanSpace ℝ (Fin n) → ℝ} {K : NNReal} {τ : ℝ}

/-- Lower bound for each term, from the Lipschitz bound on `φ` and the growth of `L`. -/
private theorem term_lower (hφ : LipschitzWith K φ) (hτ : 0 < τ) {M : ℝ}
    (hM : ∀ q, K * ‖q‖ - M ≤ L q) (x y : EuclideanSpace ℝ (Fin n)) :
    φ x - τ * M ≤ τ * L (τ⁻¹ • (x - y)) + φ y := by
  have h1 : φ x - φ y ≤ K * ‖x - y‖ := by
    have := hφ.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have h2 : ‖τ⁻¹ • (x - y)‖ = τ⁻¹ * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hτ.le)]
  have h3 := hM (τ⁻¹ • (x - y))
  rw [h2] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hτ.le
  have h5 : τ * (K * (τ⁻¹ * ‖x - y‖) - M) = K * ‖x - y‖ - τ * M := by field_simp
  rw [h5] at h4
  linarith

private theorem bddBelow_term (hφ : LipschitzWith K φ) (hτ : 0 < τ) {M : ℝ}
    (hM : ∀ q, K * ‖q‖ - M ≤ L q) (x : EuclideanSpace ℝ (Fin n)) :
    BddBelow (range fun y => τ * L (τ⁻¹ • (x - y)) + φ y) :=
  ⟨φ x - τ * M, by rintro _ ⟨y, rfl⟩; exact term_lower hφ hτ hM x y⟩

private theorem hopfLaxInf_le (hG : ∀ K : ℝ, ∃ M, ∀ q, K * ‖q‖ - M ≤ L q)
    (hφ : LipschitzWith K φ) (hτ : 0 < τ) (x y : EuclideanSpace ℝ (Fin n)) :
    hopfLaxInf L φ x τ ≤ τ * L (τ⁻¹ • (x - y)) + φ y := by
  obtain ⟨M, hM⟩ := hG K
  exact ciInf_le (bddBelow_term hφ hτ hM x) y

private theorem exists_term_lt (hG : ∀ K : ℝ, ∃ M, ∀ q, K * ‖q‖ - M ≤ L q)
    (hφ : LipschitzWith K φ) (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ y, τ * L (τ⁻¹ • (x - y)) + φ y < hopfLaxInf L φ x τ + ε := by
  obtain ⟨M, hM⟩ := hG K
  have := bddBelow_term hφ hτ hM x
  exact exists_lt_of_ciInf_lt (lt_add_of_pos_right _ hε)

private theorem hopfLaxInf_le_add (hG : ∀ K : ℝ, ∃ M, ∀ q, K * ‖q‖ - M ≤ L q)
    (hφ : LipschitzWith K φ) (hτ : 0 < τ) (x x' : EuclideanSpace ℝ (Fin n)) :
    hopfLaxInf L φ x' τ ≤ hopfLaxInf L φ x τ + K * ‖x - x'‖ := by
  have : hopfLaxInf L φ x' τ - K * ‖x - x'‖ ≤ hopfLaxInf L φ x τ := by
    refine le_ciInf fun y => ?_
    have h1 := hopfLaxInf_le hG hφ hτ x' (y + (x' - x))
    have h2 : x' - (y + (x' - x)) = x - y := by abel
    rw [h2] at h1
    have h3 : φ (y + (x' - x)) ≤ φ y + K * ‖x - x'‖ := by
      have := hφ.dist_le_mul (y + (x' - x)) y
      rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, add_sub_cancel_left, norm_sub_rev] at this
      linarith [le_abs_self (φ (y + (x' - x)) - φ y)]
    linarith
  linarith

/-- **Lipschitz continuity in `x`**: `x ↦ inf_y { τ L((x - y)/τ) + φ y }` is `K`-Lipschitz
(Evans, Lemma 2, step 1). -/
theorem lipschitzWith_hopfLaxInf (hG : ∀ K : ℝ, ∃ M, ∀ q, K * ‖q‖ - M ≤ L q)
    (hφ : LipschitzWith K φ) (hτ : 0 < τ) :
    LipschitzWith K (fun x => hopfLaxInf L φ x τ) := by
  refine LipschitzWith.of_dist_le_mul fun x x' => ?_
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  have h1 := hopfLaxInf_le_add hG hφ hτ x x'
  have h2 := hopfLaxInf_le_add hG hφ hτ x' x
  rw [norm_sub_rev] at h2
  constructor <;> linarith

/-- A constant `C` as in the book's (30): `L 0 ≤ C` and `K |z| - L z ≤ C` for all `z`
(equivalently `C ≥ max_{|w| ≤ K} H(w)` and `C ≥ L(0)`, where `H = L*`). -/
theorem exists_const (hG : ∀ K : ℝ, ∃ M, ∀ q, K * ‖q‖ - M ≤ L q) (K : ℝ) :
    ∃ C, L 0 ≤ C ∧ ∀ z, K * ‖z‖ - L z ≤ C := by
  obtain ⟨M, hM⟩ := hG K
  exact ⟨max M (L 0), le_max_right _ _, fun z => by linarith [hM z, le_max_left M (L 0)]⟩

/-- `|inf_y { τ L((x - y)/τ) + φ y } - φ x| ≤ C τ` (Evans, Lemma 2, step 2). -/
theorem abs_hopfLaxInf_sub_le (hG : ∀ K : ℝ, ∃ M, ∀ q, K * ‖q‖ - M ≤ L q)
    (hφ : LipschitzWith K φ) (hτ : 0 < τ) {C : ℝ} (hC0 : L 0 ≤ C)
    (hC : ∀ z, K * ‖z‖ - L z ≤ C) (x : EuclideanSpace ℝ (Fin n)) :
    |hopfLaxInf L φ x τ - φ x| ≤ C * τ := by
  rw [abs_le]
  constructor
  · have : φ x - τ * C ≤ hopfLaxInf L φ x τ :=
      le_ciInf fun y => term_lower hφ hτ (fun q => by linarith [hC q]) x y
    nlinarith
  · have h := hopfLaxInf_le hG hφ hτ x x
    rw [sub_self, smul_zero] at h
    nlinarith

/-- The key convexity inequality for the functional identity. -/
private theorem convex_step (hL : ConvexOn ℝ univ L) {s τ : ℝ} (hs : 0 < s) (hτ : 0 < τ)
    (x y z : EuclideanSpace ℝ (Fin n)) :
    (τ + s) * L ((τ + s)⁻¹ • (x - z)) ≤
      τ * L (τ⁻¹ • (x - y)) + s * L (s⁻¹ • (y - z)) := by
  have ht : 0 < τ + s := by linarith
  have h := hL.2 (mem_univ (τ⁻¹ • (x - y))) (mem_univ (s⁻¹ • (y - z)))
    (div_pos hτ ht).le (div_pos hs ht).le (by field_simp)
  have e : (τ / (τ + s)) • (τ⁻¹ • (x - y)) + (s / (τ + s)) • (s⁻¹ • (y - z)) =
      (τ + s)⁻¹ • (x - z) := by
    rw [smul_smul, smul_smul]
    have : (τ / (τ + s)) * τ⁻¹ = (τ + s)⁻¹ := by field_simp
    have h' : (s / (τ + s)) * s⁻¹ = (τ + s)⁻¹ := by field_simp
    rw [this, h', ← smul_add]
    congr 1
    abel
  rw [smul_eq_mul, smul_eq_mul, e] at h
  have := mul_le_mul_of_nonneg_left h ht.le
  have e2 : (τ + s) * (τ / (τ + s) * L (τ⁻¹ • (x - y)) + s / (τ + s) * L (s⁻¹ • (y - z))) =
      τ * L (τ⁻¹ • (x - y)) + s * L (s⁻¹ • (y - z)) := by field_simp
  linarith

/-- **Evans §3.3.2, Lemma 1 (functional identity).** For `0 < s < t`,
`u(x, t) = inf_y { (t - s) L((x - y)/(t - s)) + u(y, s) }`, where `u(·, s)` is the Hopf–Lax
function at time `s`. -/
theorem hopfLaxInf_semigroup (hL : ConvexOn ℝ univ L)
    (hG : ∀ K : ℝ, ∃ M, ∀ q, K * ‖q‖ - M ≤ L q) (hg : LipschitzWith K g)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (x : EuclideanSpace ℝ (Fin n)) :
    hopfLaxInf L g x t = hopfLaxInf L (fun y => hopfLaxInf L g y s) x (t - s) := by
  obtain ⟨τ, rfl⟩ : ∃ τ, t = τ + s := ⟨t - s, by ring⟩
  have hτ : 0 < τ := by linarith
  have ht : 0 < τ + s := by linarith
  rw [add_sub_cancel_right]
  have hφ := lipschitzWith_hopfLaxInf hG hg hs
  apply le_antisymm
  · refine le_ciInf fun y => ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨z, hz⟩ := exists_term_lt hG hg hs y hε
    have h1 := hopfLaxInf_le hG hg ht x z
    have h2 := convex_step hL hs hτ x y z
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨w, hw⟩ := exists_term_lt hG hg ht x hε
    set y : EuclideanSpace ℝ (Fin n) := (s / (τ + s)) • x + (τ / (τ + s)) • w with hy
    have e1 : τ⁻¹ • (x - y) = (τ + s)⁻¹ • (x - w) := by
      rw [hy]
      match_scalars <;> field_simp
      ring
    have e2 : s⁻¹ • (y - w) = (τ + s)⁻¹ • (x - w) := by
      rw [hy]
      match_scalars <;> field_simp
      ring
    have h1 := hopfLaxInf_le hG hφ hτ x y
    have h2 := hopfLaxInf_le hG hg hs y w
    rw [e1] at h1
    rw [e2] at h2
    linarith

/-- Lemma 2, time direction: for `0 < s < t`, `|u(x, t) - u(x, s)| ≤ C (t - s)`. -/
theorem abs_hopfLaxInf_time_le (hL : ConvexOn ℝ univ L)
    (hG : ∀ K : ℝ, ∃ M, ∀ q, K * ‖q‖ - M ≤ L q) (hg : LipschitzWith K g) {C : ℝ}
    (hC0 : L 0 ≤ C) (hC : ∀ z, K * ‖z‖ - L z ≤ C) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    |hopfLaxInf L g x t - hopfLaxInf L g x s| ≤ C * (t - s) := by
  rw [hopfLaxInf_semigroup hL hG hg hs hst x]
  exact abs_hopfLaxInf_sub_le hG (lipschitzWith_hopfLaxInf hG hg hs) (by linarith) hC0 hC x

end

section

variable {L g : EuclideanSpace ℝ (Fin n) → ℝ} {K : NNReal}

/-- `u(x, 0) = g(x)`: **Evans §3.3.2, Lemma 2**, the initial condition. -/
theorem hopfLax_zero (L g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hopfLax L g x 0 = g x := by
  simp [hopfLax]

theorem hopfLax_of_pos {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    hopfLax L g x t = hopfLaxInf L g x t := by
  simp [hopfLax, ht]

/-- `u(·, t)` is `K`-Lipschitz for each `t ≥ 0`. -/
theorem hopfLax_lipschitz_space (hG : ∀ K : ℝ, ∃ M, ∀ q, K * ‖q‖ - M ≤ L q)
    (hg : LipschitzWith K g) {t : ℝ} (ht : 0 ≤ t) :
    LipschitzWith K (fun x => hopfLax L g x t) := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa [hopfLax] using hg
  · have := lipschitzWith_hopfLaxInf hG hg ht (L := L)
    simpa [hopfLax, ht] using this

/-- `|u(x, t) - u(x, s)| ≤ C |t - s|` for `s, t ≥ 0`. -/
theorem abs_hopfLax_time_le (hL : ConvexOn ℝ univ L)
    (hG : ∀ K : ℝ, ∃ M, ∀ q, K * ‖q‖ - M ≤ L q) (hg : LipschitzWith K g) {C : ℝ}
    (hC0 : L 0 ≤ C) (hC : ∀ z, K * ‖z‖ - L z ≤ C) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (x : EuclideanSpace ℝ (Fin n)) :
    |hopfLax L g x t - hopfLax L g x s| ≤ C * (t - s) := by
  rcases hst.eq_or_lt with rfl | hst
  · simp
  rcases hs.eq_or_lt with rfl | hs
  · have ht : 0 < t := hst
    rw [hopfLax_zero, hopfLax_of_pos ht]
    simpa using abs_hopfLaxInf_sub_le hG hg ht hC0 hC x
  · rw [hopfLax_of_pos hs, hopfLax_of_pos (hs.trans hst)]
    rw [abs_sub_comm] at *
    have := abs_hopfLaxInf_time_le hL hG hg hC0 hC hs hst x
    rwa [abs_sub_comm]

/-- **Evans §3.3.2, Lemma 2 (Lipschitz continuity).** For all `x, x'` and `s, t ≥ 0`,
`|u(x, t) - u(x', s)| ≤ K |x - x'| + C |t - s|`, where `K = Lip(g)` and `C` is as in the book's
(30). -/
theorem hopfLax_lipschitz (hL : ConvexOn ℝ univ L)
    (hG : ∀ K : ℝ, ∃ M, ∀ q, K * ‖q‖ - M ≤ L q) (hg : LipschitzWith K g) {C : ℝ}
    (hC0 : L 0 ≤ C) (hC : ∀ z, K * ‖z‖ - L z ≤ C) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x x' : EuclideanSpace ℝ (Fin n)) :
    |hopfLax L g x t - hopfLax L g x' s| ≤ K * ‖x - x'‖ + C * |t - s| := by
  have hsp := hopfLax_lipschitz_space hG hg hs
  have h1 := hsp.dist_le_mul x x'
  rw [Real.dist_eq, dist_eq_norm] at h1
  have h2 : |hopfLax L g x t - hopfLax L g x s| ≤ C * |t - s| := by
    rcases le_total s t with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact abs_hopfLax_time_le hL hG hg hC0 hC hs h x
    · rw [abs_of_nonpos (sub_nonpos.2 h), abs_sub_comm]
      have := abs_hopfLax_time_le hL hG hg hC0 hC ht h x
      simpa using this
  calc |hopfLax L g x t - hopfLax L g x' s|
      ≤ |hopfLax L g x t - hopfLax L g x s| + |hopfLax L g x s - hopfLax L g x' s| :=
        abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- The Hopf–Lax function is Lipschitz on `ℝⁿ × [0, ∞)` (Evans, Lemma 2). -/
theorem hopfLax_lipschitzOn (hL : ConvexOn ℝ univ L)
    (hG : ∀ K : ℝ, ∃ M, ∀ q, K * ‖q‖ - M ≤ L q) (hg : LipschitzWith K g) {C : ℝ}
    (hC0 : L 0 ≤ C) (hC : ∀ z, K * ‖z‖ - L z ≤ C) :
    LipschitzOnWith (K + C.toNNReal) (fun p : EuclideanSpace ℝ (Fin n) × ℝ => hopfLax L g p.1 p.2)
      {p | 0 ≤ p.2} := by
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
  have h := hopfLax_lipschitz hL hG hg hC0 hC hq hp p.1 q.1
  have hC' : 0 ≤ C := by
    have := hC 0
    simp at this
    linarith
  rw [Real.dist_eq, Prod.dist_eq]
  have a1 : ‖p.1 - q.1‖ ≤ max (dist p.1 q.1) (dist p.2 q.2) := by
    rw [← dist_eq_norm]; exact le_max_left _ _
  have a2 : |p.2 - q.2| ≤ max (dist p.1 q.1) (dist p.2 q.2) := by
    rw [← Real.dist_eq]; exact le_max_right _ _
  push_cast
  rw [Real.coe_toNNReal _ hC']
  nlinarith [NNReal.coe_nonneg K, mul_le_mul_of_nonneg_left a1 (NNReal.coe_nonneg K),
    mul_le_mul_of_nonneg_left a2 hC']

/-- The Hopf–Lax function converges to `g` as `t → 0⁺`, uniformly: `|u(x, t) - g(x)| ≤ C t`
(Evans, Lemma 2, step 2). -/
theorem abs_hopfLax_sub_le (hG : ∀ K : ℝ, ∃ M, ∀ q, K * ‖q‖ - M ≤ L q)
    (hg : LipschitzWith K g) {C : ℝ} (hC0 : L 0 ≤ C) (hC : ∀ z, K * ‖z‖ - L z ≤ C)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) : |hopfLax L g x t - g x| ≤ C * t := by
  rw [hopfLax_of_pos ht]
  exact abs_hopfLaxInf_sub_le hG hg ht hC0 hC x

end

end PDEBase.HamiltonJacobi
