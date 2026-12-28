/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.HopfLax

/-!
# Semiconcavity of the Hopf–Lax formula

Following L. C. Evans, *Partial Differential Equations*, 2nd ed., §3.3.3 (pp. 129–130), we prove
the two semiconcavity estimates for the Hopf–Lax function
`u(x, t) = inf_y { t L((x - y)/t) + g(y) }` (`PDEBase.HamiltonJacobi.hopfLax`):

* **Lemma 3 (Semiconcavity, p. 129)** (`hopfLax_semiconcave_of_initial`): if `L : ℝⁿ → ℝ` is
  convex and superlinear, `g : ℝⁿ → ℝ` is Lipschitz, and
  `g(x + z) - 2 g(x) + g(x - z) ≤ C ‖z‖²` for all `x, z ∈ ℝⁿ`, then
  `u(x + z, t) - 2 u(x, t) + u(x - z, t) ≤ C ‖z‖²` for all `x, z ∈ ℝⁿ` and `t > 0`.
* **Lemma 4 (Semiconcavity again, p. 130)** (`hopfLax_semiconcave_of_uniformConvex`): if
  `H : ℝⁿ → ℝ` is `C²` and uniformly convex with constant `θ > 0`
  (`D²H(p)(ξ, ξ) ≥ θ ‖ξ‖²` for all `p, ξ ∈ ℝⁿ`), `L = H*` is the Legendre transform of `H`, and
  `g : ℝⁿ → ℝ` is Lipschitz (not assumed semiconcave), then
  `u(x + z, t) - 2 u(x, t) + u(x - z, t) ≤ (1 / (θ t)) ‖z‖²` for all `x, z ∈ ℝⁿ` and `t > 0`.

As in `HopfLax.lean`, the infimum in `hopfLax` is an `iInf` over `ℝ` that is bounded below under
the growth bound on `L` and the Lipschitz bound on `g`, and both proofs work with `ε`-approximate
minimizers without requiring attainment of the minimum. In Lemma 4, `C²` uniform convexity of `H`
with `θ > 0` implies strong convexity (Evans (36)), a global quadratic lower bound ensuring that
`L(q) = ⨆ p, ⟪p, q⟫ - H(p)` is bounded above and grows superlinearly, and the dual midpoint
smoothness bound `(1/2) L(v₁) + (1/2) L(v₂) ≤ L((v₁ + v₂)/2) + (1/(8θ)) ‖v₁ - v₂‖²` (Evans (37)).

## Main declarations

* `PDEBase.HamiltonJacobi.hopfLax_semiconcave_of_initial`: Evans §3.3.3, Lemma 3 (p. 129).
* `PDEBase.HamiltonJacobi.hopfLax_semiconcave_of_uniformConvex`: Evans §3.3.3, Lemma 4 (p. 130).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology Metric

noncomputable section

namespace PDEBase.HamiltonJacobi

/-! ### Boundedness below and approximate minimizers for `hopfLaxInf` -/

section HopfLaxBounds

variable {n : ℕ} {L g : EuclideanSpace ℝ (Fin n) → ℝ} {K : NNReal} {t : ℝ}

private theorem term_lower_bound (hg : LipschitzWith K g) (ht : 0 < t) {M : ℝ}
    (hM : ∀ q, (K : ℝ) * ‖q‖ - M ≤ L q) (x y : EuclideanSpace ℝ (Fin n)) :
    g x - t * M ≤ t * L (t⁻¹ • (x - y)) + g y := by
  have h1 : g x - g y ≤ K * ‖x - y‖ := by
    have hdist := hg.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at hdist
    exact (le_abs_self _).trans hdist
  have h2 : ‖t⁻¹ • (x - y)‖ = t⁻¹ * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
  have h3 := hM (t⁻¹ • (x - y))
  rw [h2] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 ht.le
  have h5 : t * ((K : ℝ) * (t⁻¹ * ‖x - y‖) - M) = K * ‖x - y‖ - t * M := by field_simp
  rw [h5] at h4
  linarith

private theorem bddBelow_hopfLax_term (hg : LipschitzWith K g) (ht : 0 < t) {M : ℝ}
    (hM : ∀ q, (K : ℝ) * ‖q‖ - M ≤ L q) (x : EuclideanSpace ℝ (Fin n)) :
    BddBelow (range fun y => t * L (t⁻¹ • (x - y)) + g y) :=
  ⟨g x - t * M, by rintro _ ⟨y, rfl⟩; exact term_lower_bound hg ht hM x y⟩

private theorem hopfLaxInf_le_term (hg : LipschitzWith K g) (ht : 0 < t) {M : ℝ}
    (hM : ∀ q, (K : ℝ) * ‖q‖ - M ≤ L q) (x y : EuclideanSpace ℝ (Fin n)) :
    hopfLaxInf L g x t ≤ t * L (t⁻¹ • (x - y)) + g y :=
  ciInf_le (bddBelow_hopfLax_term hg ht hM x) y

private theorem exists_hopfLax_term_lt (hg : LipschitzWith K g) (ht : 0 < t) {M : ℝ}
    (hM : ∀ q, (K : ℝ) * ‖q‖ - M ≤ L q) (x : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ y, t * L (t⁻¹ • (x - y)) + g y < hopfLaxInf L g x t + ε := by
  have hbdd := bddBelow_hopfLax_term hg ht hM x
  exact exists_lt_of_ciInf_lt (lt_add_of_pos_right _ hε)

end HopfLaxBounds

/-! ### Lemma 3: Semiconcavity from semiconcave initial data -/

/-- **Evans §3.3.3, Lemma 3 (Semiconcavity, p. 129).** If `L : ℝⁿ → ℝ` is convex and superlinear,
`g : ℝⁿ → ℝ` is Lipschitz continuous, and `g(x + z) - 2 g(x) + g(x - z) ≤ C ‖z‖²` for all
`x, z ∈ ℝⁿ`, then the Hopf–Lax function `u = hopfLax L g` satisfies
`u(x + z, t) - 2 u(x, t) + u(x - z, t) ≤ C ‖z‖²` for all `x, z ∈ ℝⁿ` and `t > 0`.

Compared to the book's wording, the standing §3.3.2 hypotheses on `L` and `g` are stated explicitly
so that the `iInf` defining `hopfLax` is bounded below (without Lipschitz growth control on `g`,
e.g. `g(x) = -‖x‖²` with `L(q) = ‖q‖² / 2`, `C = -2`, and `t = 1`, the infimum is `-∞` and Lean's
junk `sInf` value `0` violates the inequality), and `min_y` is replaced by `⨅ y` via
`ε`-approximate minimizers. -/
theorem hopfLax_semiconcave_of_initial {n : ℕ}
    {L g : EuclideanSpace ℝ (Fin n) → ℝ} {K : NNReal} {C : ℝ}
    (hL : ConvexOn ℝ Set.univ L) (hLs : Superlinear L) (hg : LipschitzWith K g)
    (hg_sc : ∀ x z : EuclideanSpace ℝ (Fin n), g (x + z) - 2 * g x + g (x - z) ≤ C * ‖z‖ ^ 2)
    {t : ℝ} (ht : 0 < t) (x z : EuclideanSpace ℝ (Fin n)) :
    hopfLax L g (x + z) t - 2 * hopfLax L g x t + hopfLax L g (x - z) t ≤ C * ‖z‖ ^ 2 := by
  obtain ⟨M, hM⟩ := hLs.exists_bound hL K
  rw [hopfLax_of_pos ht, hopfLax_of_pos ht, hopfLax_of_pos ht]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, hy⟩ := exists_hopfLax_term_lt hg ht hM x (half_pos hε)
  have hplus := hopfLaxInf_le_term hg ht hM (x + z) (y + z)
  have hminus := hopfLaxInf_le_term hg ht hM (x - z) (y - z)
  have eq_plus : x + z - (y + z) = x - y := by abel
  have eq_minus : x - z - (y - z) = x - y := by abel
  rw [eq_plus] at hplus
  rw [eq_minus] at hminus
  have hsc := hg_sc y z
  linarith

/-! ### Uniformly convex Hamiltonians and dual smoothness of the Legendre transform -/

section UniformlyConvex

variable {n : ℕ} {H L : EuclideanSpace ℝ (Fin n) → ℝ} {θ : ℝ}

/-- One-dimensional convexity along lines with quadratic shift, deduced from the Hessian bound
`θ ‖ξ‖² ≤ D²H(p)(ξ, ξ)`. -/
private theorem convexOn_line_sub_quad (hH_smooth : ContDiff ℝ 2 H)
    (hH_uconv : ∀ p ξ : EuclideanSpace ℝ (Fin n),
      θ * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ H) p ξ ξ)
    (p ξ : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (fun s : ℝ => H (p + s • ξ) - θ / 2 * s ^ 2 * ‖ξ‖ ^ 2) ∧
      HasDerivAt (fun s : ℝ => H (p + s • ξ) - θ / 2 * s ^ 2 * ‖ξ‖ ^ 2)
        (fderiv ℝ H p ξ) 0 := by
  have hH_diff : Differentiable ℝ H := hH_smooth.differentiable (by decide)
  have hDH_diff : Differentiable ℝ (fderiv ℝ H) :=
    (hH_smooth.fderiv_right (m := 1) (by decide)).differentiable (by simp)
  let φ : ℝ → ℝ := fun s => H (p + s • ξ) - θ / 2 * s ^ 2 * ‖ξ‖ ^ 2
  let φ' : ℝ → ℝ := fun s => fderiv ℝ H (p + s • ξ) ξ - θ * s * ‖ξ‖ ^ 2
  have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ => p + r • ξ) ξ s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const ξ).const_add p
  have hφ' : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s => by
    have h1 : HasDerivAt (fun r : ℝ => H (p + r • ξ)) (fderiv ℝ H (p + s • ξ) ξ) s :=
      (hH_diff (p + s • ξ)).hasFDerivAt.comp_hasDerivAt s (hline s)
    have h2 : HasDerivAt (fun r : ℝ => θ / 2 * r ^ 2 * ‖ξ‖ ^ 2) (θ * s * ‖ξ‖ ^ 2) s := by
      simpa using
        (((hasDerivAt_pow 2 s).const_mul (θ / 2)).mul_const (‖ξ‖ ^ 2)).congr_deriv (by ring)
    exact h1.sub h2
  have hderiv_eq : deriv φ = φ' := funext fun s => (hφ' s).deriv
  have hφ'' : ∀ s : ℝ,
      HasDerivAt φ' (fderiv ℝ (fderiv ℝ H) (p + s • ξ) ξ ξ - θ * ‖ξ‖ ^ 2) s := fun s => by
    have h1 : HasDerivAt (fun r : ℝ => fderiv ℝ H (p + r • ξ) ξ)
        (fderiv ℝ (fderiv ℝ H) (p + s • ξ) ξ ξ) s := by
      have happ := ((ContinuousLinearMap.apply ℝ ℝ ξ).hasFDerivAt.comp (p + s • ξ)
        (hDH_diff (p + s • ξ)).hasFDerivAt).comp_hasDerivAt s (hline s)
      simpa [Function.comp_def] using happ
    have h2 : HasDerivAt (fun r : ℝ => θ * r * ‖ξ‖ ^ 2) (θ * ‖ξ‖ ^ 2) s := by
      simpa using (((hasDerivAt_id s).const_mul θ).mul_const (‖ξ‖ ^ 2)).congr_deriv (by ring)
    exact h1.sub h2
  have hconv : ConvexOn ℝ Set.univ φ := by
    refine convexOn_univ_of_deriv2_nonneg (fun s => (hφ' s).differentiableAt) ?_ fun s => ?_
    · rw [hderiv_eq]
      exact fun s => (hφ'' s).differentiableAt
    · change 0 ≤ deriv (deriv φ) s
      rw [hderiv_eq, (hφ'' s).deriv]
      exact sub_nonneg.mpr (hH_uconv (p + s • ξ) ξ)
  refine ⟨hconv, ?_⟩
  have h0 := hφ' 0
  simpa [φ'] using h0

/-- First-order global quadratic lower bound for a `C²` uniformly convex Hamiltonian. -/
private theorem quad_lower_bound_of_hessian (hH_smooth : ContDiff ℝ 2 H)
    (hH_uconv : ∀ p ξ : EuclideanSpace ℝ (Fin n),
      θ * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ H) p ξ ξ)
    (p : EuclideanSpace ℝ (Fin n)) :
    H 0 + fderiv ℝ H 0 p + θ / 2 * ‖p‖ ^ 2 ≤ H p := by
  obtain ⟨hconv, hderiv0⟩ := convexOn_line_sub_quad hH_smooth hH_uconv 0 p
  have hslope := hconv.le_slope_of_hasDerivAt (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    zero_lt_one hderiv0
  rw [slope_def_field] at hslope
  simp only [zero_add, one_smul, zero_smul, one_pow, mul_one, sub_zero, div_one] at hslope
  linarith

/-- Midpoint strong convexity inequality (Evans §3.3.3, (36)):
`H((p₁ + p₂)/2) ≤ (1/2) H(p₁) + (1/2) H(p₂) - (θ/8) ‖p₁ - p₂‖²`. -/
private theorem midpoint_le_of_hessian (hH_smooth : ContDiff ℝ 2 H)
    (hH_uconv : ∀ p ξ : EuclideanSpace ℝ (Fin n),
      θ * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ H) p ξ ξ)
    (p₁ p₂ : EuclideanSpace ℝ (Fin n)) :
    H ((2 : ℝ)⁻¹ • (p₁ + p₂)) ≤
      1 / 2 * H p₁ + 1 / 2 * H p₂ - θ / 8 * ‖p₁ - p₂‖ ^ 2 := by
  obtain ⟨hconv, _⟩ := convexOn_line_sub_quad hH_smooth hH_uconv p₂ (p₁ - p₂)
  have hmid := hconv.2 (mem_univ (1 : ℝ)) (mem_univ (0 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hpt : p₂ + ((1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (0 : ℝ)) • (p₁ - p₂) =
      (2 : ℝ)⁻¹ • (p₁ + p₂) := by
    ext i
    simp
    ring
  have hp1 : p₂ + (1 : ℝ) • (p₁ - p₂) = p₁ := by simp
  have hp0 : p₂ + (0 : ℝ) • (p₁ - p₂) = p₂ := by simp
  simp only [smul_eq_mul] at hmid hpt
  rw [hpt, hp1, hp0] at hmid
  linarith

/-- For `θ > 0`, the family `p ↦ ⟪p, q⟫ - H(p)` is bounded above on `ℝⁿ`. -/
private theorem bddAbove_legendre_term (hH_smooth : ContDiff ℝ 2 H) (hθ : 0 < θ)
    (hH_uconv : ∀ p ξ : EuclideanSpace ℝ (Fin n),
      θ * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ H) p ξ ξ)
    (q : EuclideanSpace ℝ (Fin n)) :
    BddAbove (range fun p : EuclideanSpace ℝ (Fin n) => inner ℝ p q - H p) := by
  refine ⟨(‖q‖ + ‖fderiv ℝ H 0‖) ^ 2 / (2 * θ) - H 0, ?_⟩
  rintro _ ⟨p, rfl⟩
  have hlow := quad_lower_bound_of_hessian hH_smooth hH_uconv p
  have hin : inner ℝ p q ≤ ‖p‖ * ‖q‖ := real_inner_le_norm p q
  have hdf : -‖fderiv ℝ H 0‖ * ‖p‖ ≤ fderiv ℝ H 0 p := by
    have habs : |fderiv ℝ H 0 p| ≤ ‖fderiv ℝ H 0‖ * ‖p‖ := by
      simpa [Real.norm_eq_abs] using (fderiv ℝ H 0).le_opNorm p
    linarith [neg_abs_le (fderiv ℝ H 0 p)]
  have hsq : 0 ≤ θ / 2 * (‖p‖ - (‖q‖ + ‖fderiv ℝ H 0‖) / θ) ^ 2 := by positivity
  have hid : (‖q‖ + ‖fderiv ℝ H 0‖) * ‖p‖ - θ / 2 * ‖p‖ ^ 2 =
      (‖q‖ + ‖fderiv ℝ H 0‖) ^ 2 / (2 * θ) -
        θ / 2 * (‖p‖ - (‖q‖ + ‖fderiv ℝ H 0‖) / θ) ^ 2 := by
    field_simp
    ring
  linarith

/-- Linear lower growth `K ‖q‖ - M ≤ L(q)` for the Legendre transform `L = H*`. -/
private theorem legendre_exists_linear_lower_bound (hH_smooth : ContDiff ℝ 2 H) (hθ : 0 < θ)
    (hH_uconv : ∀ p ξ : EuclideanSpace ℝ (Fin n),
      θ * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ H) p ξ ξ)
    (hL : ∀ q : EuclideanSpace ℝ (Fin n),
      L q = ⨆ p : EuclideanSpace ℝ (Fin n), inner ℝ p q - H p)
    (K : ℝ) :
    ∃ M : ℝ, ∀ q : EuclideanSpace ℝ (Fin n), K * ‖q‖ - M ≤ L q := by
  set R : ℝ := max K 0
  have hR : 0 ≤ R := le_max_right K 0
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_bound_of_continuousOn
      hH_smooth.continuous.continuousOn
  refine ⟨M, fun q => ?_⟩
  rw [hL q]
  have hbdd := bddAbove_legendre_term hH_smooth hθ hH_uconv q
  by_cases hq : q = 0
  · subst hq
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ closedBall 0 R := by simp [hR]
    have hH0 : H 0 ≤ M := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM 0 h0_mem)
    have hsup := le_ciSup hbdd (0 : EuclideanSpace ℝ (Fin n))
    simp only [inner_zero_left, zero_sub, norm_zero, mul_zero] at hsup ⊢
    linarith
  · have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
    set p : EuclideanSpace ℝ (Fin n) := (R / ‖q‖) • q
    have hp_mem : p ∈ closedBall 0 R := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hR hq_pos.le),
        div_mul_cancel₀ _ hq_pos.ne']
    have hHp : H p ≤ M := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM p hp_mem)
    have hpq : inner ℝ p q = R * ‖q‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_eq_mul_div, sq,
         ← mul_assoc, mul_div_cancel_right₀ _ hq_pos.ne']
    have hKR : K * ‖q‖ ≤ R * ‖q‖ := mul_le_mul_of_nonneg_right (le_max_left K 0) hq_pos.le
    have hsup := le_ciSup hbdd p
    linarith

/-- Dual midpoint smoothness of the Legendre transform `L = H*` (Evans §3.3.3, (37)):
`(1/2) L(v₁) + (1/2) L(v₂) ≤ L((v₁ + v₂)/2) + (1/(8θ)) ‖v₁ - v₂‖²`. -/
private theorem legendre_midpoint_smooth (hH_smooth : ContDiff ℝ 2 H) (hθ : 0 < θ)
    (hH_uconv : ∀ p ξ : EuclideanSpace ℝ (Fin n),
      θ * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ H) p ξ ξ)
    (hL : ∀ q : EuclideanSpace ℝ (Fin n),
      L q = ⨆ p : EuclideanSpace ℝ (Fin n), inner ℝ p q - H p)
    (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    1 / 2 * L v₁ + 1 / 2 * L v₂ ≤
      L ((2 : ℝ)⁻¹ • (v₁ + v₂)) + 1 / (8 * θ) * ‖v₁ - v₂‖ ^ 2 := by
  have hbdd_mid := bddAbove_legendre_term hH_smooth hθ hH_uconv ((2 : ℝ)⁻¹ • (v₁ + v₂))
  have hpt : ∀ p₁ p₂ : EuclideanSpace ℝ (Fin n),
      1 / 2 * (inner ℝ p₁ v₁ - H p₁) + 1 / 2 * (inner ℝ p₂ v₂ - H p₂) ≤
        L ((2 : ℝ)⁻¹ • (v₁ + v₂)) + 1 / (8 * θ) * ‖v₁ - v₂‖ ^ 2 := fun p₁ p₂ => by
    have hinner : 1 / 2 * inner ℝ p₁ v₁ + 1 / 2 * inner ℝ p₂ v₂ =
        inner ℝ ((2 : ℝ)⁻¹ • (p₁ + p₂)) ((2 : ℝ)⁻¹ • (v₁ + v₂)) +
          1 / 4 * inner ℝ (p₁ - p₂) (v₁ - v₂) := by
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        real_inner_smul_left, inner_smul_right]
      ring
    have hmidH := midpoint_le_of_hessian hH_smooth hH_uconv p₁ p₂
    have hsup_mid : inner ℝ ((2 : ℝ)⁻¹ • (p₁ + p₂)) ((2 : ℝ)⁻¹ • (v₁ + v₂)) -
        H ((2 : ℝ)⁻¹ • (p₁ + p₂)) ≤ L ((2 : ℝ)⁻¹ • (v₁ + v₂)) := by
      rw [hL ((2 : ℝ)⁻¹ • (v₁ + v₂))]
      exact le_ciSup hbdd_mid ((2 : ℝ)⁻¹ • (p₁ + p₂))
    have hcs : inner ℝ (p₁ - p₂) (v₁ - v₂) ≤ ‖p₁ - p₂‖ * ‖v₁ - v₂‖ :=
      real_inner_le_norm (p₁ - p₂) (v₁ - v₂)
    have hsq : 0 ≤ θ / 8 * (‖p₁ - p₂‖ - ‖v₁ - v₂‖ / θ) ^ 2 := by positivity
    have hquad : 1 / 4 * (‖p₁ - p₂‖ * ‖v₁ - v₂‖) - θ / 8 * ‖p₁ - p₂‖ ^ 2 =
        1 / (8 * θ) * ‖v₁ - v₂‖ ^ 2 -
          θ / 8 * (‖p₁ - p₂‖ - ‖v₁ - v₂‖ / θ) ^ 2 := by
      field_simp
      ring
    linarith
  have hstep1 : ∀ p₂ : EuclideanSpace ℝ (Fin n),
      L v₁ ≤ 2 * (L ((2 : ℝ)⁻¹ • (v₁ + v₂)) + 1 / (8 * θ) * ‖v₁ - v₂‖ ^ 2) -
        (inner ℝ p₂ v₂ - H p₂) := fun p₂ => by
    rw [hL v₁]
    refine ciSup_le fun p₁ => ?_
    linarith [hpt p₁ p₂]
  have hstep2 : L v₂ ≤
      2 * (L ((2 : ℝ)⁻¹ • (v₁ + v₂)) + 1 / (8 * θ) * ‖v₁ - v₂‖ ^ 2) - L v₁ := by
    rw [hL v₂]
    refine ciSup_le fun p₂ => ?_
    linarith [hstep1 p₂]
  linarith

end UniformlyConvex

/-! ### Lemma 4: Semiconcavity for uniformly convex Hamiltonians -/

/-- **Evans §3.3.3, Lemma 4 (Semiconcavity again, p. 130).** If `H : ℝⁿ → ℝ` is `C²` and uniformly
convex with constant `θ > 0` (`θ ‖ξ‖² ≤ D²H(p)(ξ, ξ)` for all `p, ξ ∈ ℝⁿ`), `L = H*` is the
Legendre transform `L(q) = sup_p { ⟪p, q⟫ - H(p) }`, and `g : ℝⁿ → ℝ` is Lipschitz continuous,
then the Hopf–Lax function `u = hopfLax L g` satisfies
`u(x + z, t) - 2 u(x, t) + u(x - z, t) ≤ (1 / (θ t)) ‖z‖²` for all `x, z ∈ ℝⁿ` and `t > 0`.

Compared to the book's wording, the Hessian quadratic form `∑_{i,j} H_{p_i p_j}(p) ξ_i ξ_j` in
(35) is written coordinate-freely as `fderiv ℝ (fderiv ℝ H) p ξ ξ` (equal by bilinearity on
`EuclideanSpace ℝ (Fin n)`), convexity and superlinearity of `H` and `L` are deduced from `C²`
uniform convexity rather than assumed separately, and `min_y` in (21) is replaced by `⨅ y`. -/
theorem hopfLax_semiconcave_of_uniformConvex {n : ℕ}
    {H L g : EuclideanSpace ℝ (Fin n) → ℝ} {K : NNReal} {θ : ℝ}
    (hH_smooth : ContDiff ℝ 2 H) (hθ : 0 < θ)
    (hH_uconv : ∀ p ξ : EuclideanSpace ℝ (Fin n),
      θ * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ H) p ξ ξ)
    (hL : ∀ q : EuclideanSpace ℝ (Fin n),
      L q = ⨆ p : EuclideanSpace ℝ (Fin n), inner ℝ p q - H p)
    (hg : LipschitzWith K g)
    {t : ℝ} (ht : 0 < t) (x z : EuclideanSpace ℝ (Fin n)) :
    hopfLax L g (x + z) t - 2 * hopfLax L g x t + hopfLax L g (x - z) t ≤
      1 / (θ * t) * ‖z‖ ^ 2 := by
  obtain ⟨M, hM⟩ := legendre_exists_linear_lower_bound hH_smooth hθ hH_uconv hL K
  rw [hopfLax_of_pos ht, hopfLax_of_pos ht, hopfLax_of_pos ht]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, hy⟩ := exists_hopfLax_term_lt hg ht hM x (half_pos hε)
  have hplus := hopfLaxInf_le_term hg ht hM (x + z) y
  have hminus := hopfLaxInf_le_term hg ht hM (x - z) y
  set v₁ : EuclideanSpace ℝ (Fin n) := t⁻¹ • (x + z - y)
  set v₂ : EuclideanSpace ℝ (Fin n) := t⁻¹ • (x - z - y)
  have hmid_v : (2 : ℝ)⁻¹ • (v₁ + v₂) = t⁻¹ • (x - y) := by
    ext i
    simp [v₁, v₂]
    ring
  have hdiff_v : v₁ - v₂ = (2 * t⁻¹) • z := by
    ext i
    simp [v₁, v₂]
    ring
  have hnorm_v : ‖v₁ - v₂‖ ^ 2 = 4 * t⁻¹ ^ 2 * ‖z‖ ^ 2 := by
    rw [hdiff_v, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * t⁻¹)]
    ring
  have hLmid := legendre_midpoint_smooth hH_smooth hθ hH_uconv hL v₁ v₂
  rw [hmid_v, hnorm_v] at hLmid
  have hmul := mul_le_mul_of_nonneg_left hLmid (by positivity : 0 ≤ 2 * t)
  have hscale : 2 * t * (L (t⁻¹ • (x - y)) + 1 / (8 * θ) * (4 * t⁻¹ ^ 2 * ‖z‖ ^ 2)) =
      2 * t * L (t⁻¹ • (x - y)) + 1 / (θ * t) * ‖z‖ ^ 2 := by
    field_simp
    ring
  have hlhs : 2 * t * (1 / 2 * L v₁ + 1 / 2 * L v₂) = t * L v₁ + t * L v₂ := by ring
  rw [hlhs, hscale] at hmul
  linarith

end PDEBase.HamiltonJacobi
