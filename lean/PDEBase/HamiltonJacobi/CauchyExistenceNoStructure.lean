/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.ViscosityUniqueness
import PDEBase.HamiltonJacobi.PerronCauchyExistence

/-!
# The Cauchy problem without the Lipschitz structure condition

This file treats Theorem 1.38 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter1-HJ.tex`, lines 1911–1918), with Remark 1.37 (lines 1874–1909): under
`con:H-coercive` and `con:u-0-Perron` alone (no `con:H-Lip`), the Cauchy problem
`u_t + H(x, Du) = 0`, `u(·, 0) = u₀` has a Lipschitz viscosity solution, and it is the only
Lipschitz one.

## What is proved, and how it differs from the book

* **Existence** needs no structure condition at all: it is
  `PDEBase.HamiltonJacobi.exists_bounded_uc_viscositySolution_cauchy` (continuity, coercivity,
  boundedness on `ℝ^d × B̄(0, R)`), which also gives that the solution is jointly Lipschitz. The
  book's route (a priori estimates under `con:H-Lip`, then replace `H` by a Hamiltonian
  `H̃ = H` on `‖p‖ ≤ C`, `H̃ = ‖p‖` for `‖p‖ ≥ 2C`, solve for `H̃`) is not followed, because the
  Perron construction here does not use the structure condition.
* **Uniqueness** is proved among viscosity solutions that are Lipschitz in space and time
  (Remark 1.37 says "the unique Lipschitz viscosity solution"; Theorem 1.38 as printed says
  "unique viscosity solution", without a class). The proof replaces the book's truncation of `H`
  outside a ball in `p` by a Lipschitz approximation `H'` of `H` on `ℝ^d × B̄(0, Λ)` from below
  (an inf-convolution), uniformly within `δ`: a viscosity solution that is `Λ`-Lipschitz in `x`
  has test gradients in `B̄(0, Λ)`, where `H' ≤ H ≤ H' + δ`, so it is a subsolution of the `H'`
  equation, and `v + δ t` is a supersolution of it; the comparison principle
  `viscosity_comparison` for `H'` (which has the Lipschitz structure) gives `u ≤ v + δ t`, and
  `δ → 0` finishes. This uses only the uniform continuity of `H` on `ℝ^d × B(0, R)` of
  `con:H-coercive`, which is the book's hypothesis (it is what `con:H-modulus` of Remark 1.21
  would need too). Uniqueness among all bounded uniformly continuous viscosity solutions is not
  proved: it needs that such solutions are Lipschitz, whose proof in the book (Step 2) uses the
  comparison principle under the structure condition.

## Main declarations

* `PDEBase.HamiltonJacobi.cauchy_comparison_of_lipschitz_solutions`: comparison between a
  Lipschitz subsolution and a Lipschitz supersolution, without the structure condition.
* `PDEBase.HamiltonJacobi.cauchy_unique_of_lipschitz`: uniqueness among Lipschitz solutions.
* `PDEBase.HamiltonJacobi.cauchy_existence_uniqueness_no_structure`: Theorem 1.38.
-/

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

/-! ### A one-sided bound on a derivative -/

/-- If `f` is differentiable at `x₀` and `f y ≥ f x₀ - Λ ‖y - x₀‖` near `x₀`, then the derivative
has norm at most `Λ`. -/
private lemma norm_fderiv_le_of_lower_bound {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {ℓ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hf : HasFDerivAt f ℓ x₀)
    (hlow : ∀ᶠ y in 𝓝 x₀, f x₀ - Λ * ‖y - x₀‖ ≤ f y) : ‖ℓ‖ ≤ Λ := by
  refine ContinuousLinearMap.opNorm_le_bound _ hΛ fun x => ?_
  have hline : HasDerivAt (fun s : ℝ => x₀ + s • x) x 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add x₀
  have hf' : HasFDerivAt f ℓ (x₀ + (0 : ℝ) • x) := by simpa using hf
  have hg : HasDerivAt (fun s : ℝ => f (x₀ + s • x)) (ℓ x) 0 := hf'.comp_hasDerivAt (0 : ℝ) hline
  have hcont : Tendsto (fun s : ℝ => x₀ + s • x) (𝓝 0) (𝓝 x₀) := by
    have : Continuous (fun s : ℝ => x₀ + s • x) := by fun_prop
    simpa using this.tendsto 0
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), f x₀ - Λ * ‖s • x‖ ≤ f (x₀ + s • x) := by
    filter_upwards [hcont.eventually hlow] with s hs
    simpa using hs
  have hright := hg.tendsto_slope_zero_right
  have hleft := hg.tendsto_slope_zero_left
  have h1 : -(Λ * ‖x‖) ≤ ℓ x := by
    refine ge_of_tendsto hright ?_
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hspos
    have hspos' : (0 : ℝ) < s := hspos
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hspos'] at hs
    simp only [zero_add, smul_eq_mul, zero_smul, add_zero]
    rw [← div_eq_inv_mul, le_div_iff₀ hspos']
    nlinarith
  have h2 : ℓ x ≤ Λ * ‖x‖ := by
    refine le_of_tendsto hleft ?_
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hsneg
    have hsneg' : s < 0 := hsneg
    rw [norm_smul, Real.norm_eq_abs, abs_of_neg hsneg'] at hs
    simp only [zero_add, smul_eq_mul, zero_smul, add_zero]
    rw [← div_eq_inv_mul, div_le_iff_of_neg hsneg']
    nlinarith
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

/-- A test function touching a function that is `Λ`-Lipschitz in space from above has spatial
gradient of norm at most `Λ`. -/
private lemma norm_inr_fderiv_le_of_localMax {d : ℕ} {I : Set ℝ}
    {u φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hφ : ContDiff ℝ 1 φ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ x y, |u (t₀, x) - u (t₀, y)| ≤ Λ * ‖x - y‖)
    (hmax : IsLocalMaxOn (fun p => u p - φ p) (I ×ˢ univ) (t₀, x₀)) :
    ‖(fderiv ℝ φ (t₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))‖ ≤ Λ := by
  have hdiff : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => φ (t₀, y))
      ((fderiv ℝ φ (t₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) x₀ :=
    (hφ.differentiable one_ne_zero (t₀, x₀)).hasFDerivAt.comp x₀
      (hasFDerivAt_prodMk_right t₀ x₀)
  refine norm_fderiv_le_of_lower_bound hΛ hdiff ?_
  have hmap : Tendsto (fun y : EuclideanSpace ℝ (Fin d) => (t₀, y)) (𝓝 x₀)
      (𝓝[I ×ˢ univ] (t₀, x₀)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun y => ⟨ht₀, trivial⟩⟩
    exact (Continuous.prodMk continuous_const continuous_id).tendsto x₀
  filter_upwards [hmap.eventually hmax] with y hy
  have hy' : u (t₀, y) - φ (t₀, y) ≤ u (t₀, x₀) - φ (t₀, x₀) := hy
  have h2 := (abs_le.mp (hu y x₀)).1
  show φ (t₀, x₀) - Λ * ‖y - x₀‖ ≤ φ (t₀, y)
  linarith

/-- A test function touching a function that is `Λ`-Lipschitz in space from below has spatial
gradient of norm at most `Λ`. -/
private lemma norm_inr_fderiv_le_of_localMin {d : ℕ} {I : Set ℝ}
    {u φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hφ : ContDiff ℝ 1 φ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ x y, |u (t₀, x) - u (t₀, y)| ≤ Λ * ‖x - y‖)
    (hmin : IsLocalMinOn (fun p => u p - φ p) (I ×ˢ univ) (t₀, x₀)) :
    ‖(fderiv ℝ φ (t₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))‖ ≤ Λ := by
  have hdiff : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => -φ (t₀, y))
      (-((fderiv ℝ φ (t₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))))
      x₀ :=
    ((hφ.differentiable one_ne_zero (t₀, x₀)).hasFDerivAt.comp x₀
      (hasFDerivAt_prodMk_right t₀ x₀)).neg
  have hmap : Tendsto (fun y : EuclideanSpace ℝ (Fin d) => (t₀, y)) (𝓝 x₀)
      (𝓝[I ×ˢ univ] (t₀, x₀)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun y => ⟨ht₀, trivial⟩⟩
    exact (Continuous.prodMk continuous_const continuous_id).tendsto x₀
  have key := norm_fderiv_le_of_lower_bound hΛ hdiff (by
    filter_upwards [hmap.eventually hmin] with y hy
    have hy' : u (t₀, x₀) - φ (t₀, x₀) ≤ u (t₀, y) - φ (t₀, y) := hy
    have h2 := (abs_le.mp (hu y x₀)).2
    show -φ (t₀, x₀) - Λ * ‖y - x₀‖ ≤ -φ (t₀, y)
    linarith)
  rwa [norm_neg] at key

/-! ### Lipschitz approximation of the Hamiltonian on a ball -/

/-- On `ℝ^d × B̄(0, Λ)`, a Hamiltonian that is bounded and uniformly continuous there is within
`δ` of a Hamiltonian `H'` with the Lipschitz structure `con:H-Lip` on all of `ℝ^d × (ℝ^d)*`, with
`H' ≤ H` on the ball (an inf-convolution of `H|_{ℝ^d × B̄(0, Λ)}`). -/
private lemma exists_lipschitz_approx {d : ℕ} {Λ M : ℝ} (hΛ : 0 ≤ Λ)
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hM : ∀ x p, ‖p‖ ≤ Λ → |H x p| ≤ M)
    (huc : UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) Λ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℝ) (H' : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ),
      0 ≤ k ∧
      (∀ x p q, |H' x p - H' x q| ≤ k * ‖p - q‖) ∧
      (∀ p x y, |H' x p - H' y p| ≤ k * ‖x - y‖ * (1 + ‖p‖)) ∧
      ∀ x p, ‖p‖ ≤ Λ → H x p - δ ≤ H' x p ∧ H' x p ≤ H x p := by
  obtain ⟨r, hr, hrH⟩ := Metric.uniformContinuousOn_iff.mp huc δ hδ
  let k : ℝ := max (2 * M / r) 0
  have hk : 0 ≤ k := le_max_right _ _
  let S := {z : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) // ‖z.2‖ ≤ Λ}
  have hSne : Nonempty S := ⟨⟨(0, 0), by simpa using hΛ⟩⟩
  let F : S → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ :=
    fun z x p => H z.1.1 z.1.2 + k * (‖x - z.1.1‖ + ‖p - z.1.2‖)
  have hF_low : ∀ z x p, -M ≤ F z x p := by
    intro z x p
    have h1 := (abs_le.mp (hM z.1.1 z.1.2 z.2)).1
    have h2 : 0 ≤ k * (‖x - z.1.1‖ + ‖p - z.1.2‖) := by positivity
    show -M ≤ H z.1.1 z.1.2 + k * (‖x - z.1.1‖ + ‖p - z.1.2‖)
    linarith
  have hbdd : ∀ x p, BddBelow (Set.range fun z : S => F z x p) := fun x p =>
    ⟨-M, by rintro _ ⟨z, rfl⟩; exact hF_low z x p⟩
  let H' : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ :=
    fun x p => ⨅ z : S, F z x p
  have hstep : ∀ x p y q, H' x p ≤ H' y q + k * (‖x - y‖ + ‖p - q‖) := by
    intro x p y q
    have : H' x p - k * (‖x - y‖ + ‖p - q‖) ≤ H' y q := by
      refine le_ciInf fun z => ?_
      have h1 : H' x p ≤ F z x p := ciInf_le (hbdd x p) z
      have h2 : ‖x - z.1.1‖ ≤ ‖y - z.1.1‖ + ‖x - y‖ := by
        calc ‖x - z.1.1‖ = ‖(y - z.1.1) + (x - y)‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      have h3 : ‖p - z.1.2‖ ≤ ‖q - z.1.2‖ + ‖p - q‖ := by
        calc ‖p - z.1.2‖ = ‖(q - z.1.2) + (p - q)‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      have h4 : k * (‖x - z.1.1‖ + ‖p - z.1.2‖) ≤
          k * (‖y - z.1.1‖ + ‖q - z.1.2‖) + k * (‖x - y‖ + ‖p - q‖) := by
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add h2 h3) hk]
      show H' x p - k * (‖x - y‖ + ‖p - q‖) ≤ H z.1.1 z.1.2 + k * (‖y - z.1.1‖ + ‖q - z.1.2‖)
      have h1' : H' x p ≤ H z.1.1 z.1.2 + k * (‖x - z.1.1‖ + ‖p - z.1.2‖) := h1
      linarith
    linarith
  refine ⟨k, H', hk, fun x p q => ?_, fun p x y => ?_, fun x p hp => ⟨?_, ?_⟩⟩
  · have h1 := hstep x p x q
    have h2 := hstep x q x p
    rw [sub_self, norm_zero, zero_add] at h1 h2
    rw [norm_sub_rev q p] at h2
    rw [abs_le]
    constructor <;> linarith
  · have h1 := hstep x p y p
    have h2 := hstep y p x p
    rw [sub_self, norm_zero, add_zero] at h1 h2
    rw [norm_sub_rev y x] at h2
    have h3 : 0 ≤ k * ‖x - y‖ * ‖p‖ := by positivity
    rw [abs_le]
    constructor <;> nlinarith
  · -- the lower bound
    refine le_ciInf fun z => ?_
    show H x p - δ ≤ H z.1.1 z.1.2 + k * (‖x - z.1.1‖ + ‖p - z.1.2‖)
    have hHz := (abs_le.mp (hM z.1.1 z.1.2 z.2)).1
    have hHxp := (abs_le.mp (hM x p hp)).2
    have hnn : 0 ≤ k * (‖x - z.1.1‖ + ‖p - z.1.2‖) := by positivity
    by_cases hnear : ‖x - z.1.1‖ < r ∧ ‖p - z.1.2‖ < r
    · have hd : dist (x, p) z.1 < r := by
        rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
        exact max_lt hnear.1 hnear.2
      have := hrH (x, p) ⟨trivial, mem_closedBall_zero_iff.mpr hp⟩ z.1
        ⟨trivial, mem_closedBall_zero_iff.mpr z.2⟩ hd
      rw [Real.dist_eq] at this
      have h5 := (abs_lt.mp this).2
      have h5' : H x p - H z.1.1 z.1.2 < δ := h5
      show H x p - δ ≤ H z.1.1 z.1.2 + k * (‖x - z.1.1‖ + ‖p - z.1.2‖)
      linarith
    · have hfar : r ≤ ‖x - z.1.1‖ + ‖p - z.1.2‖ := by
        by_contra hlt
        push Not at hlt
        exact hnear ⟨by linarith [norm_nonneg (p - z.1.2)], by linarith [norm_nonneg (x - z.1.1)]⟩
      have hkr : 2 * M ≤ k * r := by
        have := (div_le_iff₀ hr).mp (le_max_left (2 * M / r) 0)
        exact this
      have : k * r ≤ k * (‖x - z.1.1‖ + ‖p - z.1.2‖) := mul_le_mul_of_nonneg_left hfar hk
      linarith
  · have h1 : H' x p ≤ F ⟨(x, p), hp⟩ x p := ciInf_le (hbdd x p) ⟨(x, p), hp⟩
    have h2 : F ⟨(x, p), hp⟩ x p = H x p := by
      show H x p + k * (‖x - x‖ + ‖p - p‖) = H x p
      simp
    linarith

/-! ### Comparison for Lipschitz sub- and supersolutions -/

/-- **Comparison without the structure condition, for Lipschitz solutions** (Remark 1.37 and
Remark 1.21, item 3, of Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter1-HJ.tex`, lines 999–1017 and 1874–1909, transplanted to the Cauchy problem).

Let `H` be bounded and uniformly continuous on `ℝ^d × B̄(0, Λ)`, and let `u` and `v` be bounded
and uniformly continuous on `[0, T] × ℝ^d` and `Λ`-Lipschitz in `x` at every time `t ≥ 0`, `u` a
viscosity subsolution and `v` a viscosity supersolution of `∂_t w + H(x, D_x w) = 0` on
`(0, T) × ℝ^d`, with `u(0, ·) ≤ v(0, ·)`. Then `u ≤ v` on `[0, T] × ℝ^d`. No Lipschitz structure
of `H` is assumed. -/
theorem cauchy_comparison_of_lipschitz_solutions {d : ℕ} {T Λ M : ℝ} (hT : 0 < T) (hΛ : 0 ≤ Λ)
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH_bdd : ∀ x p, ‖p‖ ≤ Λ → |H x p| ≤ M)
    (hH_uc : UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) Λ))
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_bdd : Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hu_uc : UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hv_bdd : Bornology.IsBounded (v '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hv_uc : UniformContinuousOn v (Set.Icc 0 T ×ˢ Set.univ))
    (hu_lip : ∀ t : ℝ, 0 ≤ t → ∀ x y, |u (t, x) - u (t, y)| ≤ Λ * ‖x - y‖)
    (hv_lip : ∀ t : ℝ, 0 ≤ t → ∀ x y, |v (t, x) - v (t, y)| ≤ Λ * ‖x - y‖)
    (hu_sub : IsViscositySubsolution (Set.Ioo 0 T) (fun _ x p => H x p) u)
    (hv_sup : IsViscositySupersolution (Set.Ioo 0 T) (fun _ x p => H x p) v)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin d), u (0, x) ≤ v (0, x)) :
    ∀ p ∈ Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))), u p ≤ v p := by
  intro p hp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hT1 : 0 < T + 1 := by linarith
  let δ : ℝ := ε / (T + 1)
  have hδ : 0 < δ := div_pos hε hT1
  obtain ⟨k, H', hk, hHp', hHx', hH'⟩ := exists_lipschitz_approx hΛ hH_bdd hH_uc hδ
  -- `u` is a subsolution of the approximate equation
  have hsub' : IsViscositySubsolution (Set.Ioo 0 T) (fun _ x p => H' x p) u := by
    intro φ hφ t₀ ht₀ x₀ hmax
    have hg := norm_inr_fderiv_le_of_localMax hΛ hφ ht₀ (hu_lip t₀ ht₀.1.le) hmax
    have h1 := hu_sub φ hφ t₀ ht₀ x₀ hmax
    have h2 := (hH' x₀ _ hg).2
    show fderiv ℝ φ (t₀, x₀) (1, 0) + H' x₀ ((fderiv ℝ φ (t₀, x₀)).comp
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) ≤ 0
    linarith
  -- `v + δ t` is a supersolution of the approximate equation
  let v' : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => v z + δ * z.1
  have hsup' : IsViscositySupersolution (Set.Ioo 0 T) (fun _ x p => H' x p) v' := by
    intro φ hφ t₀ ht₀ x₀ hmin
    let ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => φ z - δ * z.1
    have hψ : ContDiff ℝ 1 ψ := hφ.sub (contDiff_const.mul contDiff_fst)
    have hmin' : IsLocalMinOn (fun p => v p - ψ p) (Set.Ioo 0 T ×ˢ univ) (t₀, x₀) := by
      have heq : (fun p => v p - ψ p) = fun p => v' p - φ p := by
        funext q
        simp only [ψ, v']
        ring
      rw [heq]
      exact hmin
    have hψd : HasFDerivAt ψ (fderiv ℝ φ (t₀, x₀) - δ • ContinuousLinearMap.fst ℝ ℝ
        (EuclideanSpace ℝ (Fin d))) (t₀, x₀) :=
      (hφ.differentiable one_ne_zero (t₀, x₀)).hasFDerivAt.sub
        ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin d))
          (p := (t₀, x₀))).const_mul δ)
    have hcomp : (fderiv ℝ ψ (t₀, x₀)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) =
        (fderiv ℝ φ (t₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := by
      rw [hψd.fderiv]
      ext w
      simp
    have ht : fderiv ℝ ψ (t₀, x₀) (1, 0) = fderiv ℝ φ (t₀, x₀) (1, 0) - δ := by
      rw [hψd.fderiv]
      simp
    have hg := norm_inr_fderiv_le_of_localMin hΛ hψ ht₀ (hv_lip t₀ ht₀.1.le) hmin'
    rw [hcomp] at hg
    have h1 := hv_sup ψ hψ t₀ ht₀ x₀ hmin'
    rw [hcomp, ht] at h1
    have h2 := (hH' x₀ _ hg).1
    show 0 ≤ fderiv ℝ φ (t₀, x₀) (1, 0) + H' x₀ ((fderiv ℝ φ (t₀, x₀)).comp
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))))
    linarith
  have hv'_bdd : Bornology.IsBounded (v' '' (Set.Icc 0 T ×ˢ Set.univ)) := by
    obtain ⟨R, hR⟩ := hv_bdd.subset_closedBall (0 : ℝ)
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R + δ * T)).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    have h1 : v q ∈ closedBall (0 : ℝ) R := hR ⟨q, hq, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h1 ⊢
    have h2 : δ * q.1 ≤ δ * T := mul_le_mul_of_nonneg_left hq.1.2 hδ.le
    have h3 : 0 ≤ δ * q.1 := mul_nonneg hδ.le hq.1.1
    show |v q + δ * q.1| ≤ R + δ * T
    calc |v q + δ * q.1| ≤ |v q| + |δ * q.1| := abs_add_le _ _
      _ ≤ R + δ * T := by rw [abs_of_nonneg h3]; linarith
  have hv'_uc : UniformContinuousOn v' (Set.Icc 0 T ×ˢ Set.univ) := by
    rw [Metric.uniformContinuousOn_iff] at hv_uc ⊢
    intro ε' hε'
    obtain ⟨η, hη, h⟩ := hv_uc (ε' / 2) (half_pos hε')
    refine ⟨min η (ε' / (2 * δ)), lt_min hη (by positivity), fun a ha b hb hab => ?_⟩
    have h1 := h a ha b hb (lt_of_lt_of_le hab (min_le_left _ _))
    have hab2 : dist a b < ε' / (2 * δ) := lt_of_lt_of_le hab (min_le_right _ _)
    have h3 : dist a.1 b.1 ≤ dist a b := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    have h4 : |δ * a.1 - δ * b.1| < ε' / 2 := by
      rw [← mul_sub, abs_mul, abs_of_pos hδ, ← Real.dist_eq]
      have h5 : dist a.1 b.1 < ε' / (2 * δ) := lt_of_le_of_lt h3 hab2
      have h6 := mul_lt_mul_of_pos_left h5 hδ
      calc δ * dist a.1 b.1 < δ * (ε' / (2 * δ)) := h6
        _ = ε' / 2 := by field_simp
    rw [Real.dist_eq] at h1 ⊢
    have h7 : v' a - v' b = (v a - v b) + (δ * a.1 - δ * b.1) := by
      simp only [v']
      ring
    rw [h7]
    calc |(v a - v b) + (δ * a.1 - δ * b.1)| ≤ |v a - v b| + |δ * a.1 - δ * b.1| := abs_add_le _ _
      _ < ε' / 2 + ε' / 2 := add_lt_add h1 h4
      _ = ε' := by ring
  have hHp₀ : ∀ p q x, |(fun (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (x : EuclideanSpace ℝ (Fin d)) => H' x p) p x - (fun (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (x : EuclideanSpace ℝ (Fin d)) => H' x p) q x| ≤ k * ‖p - q‖ := fun p q x => hHp' x p q
  have hcmp := viscosity_comparison (H₀ := fun p x => H' x p) hT hk hHp₀
    (fun p x y => hHx' p x y) hu_bdd hu_uc hv'_bdd hv'_uc hsub' hsup'
    (fun x => by
      have := hinit x
      show u (0, x) ≤ v (0, x) + δ * 0
      linarith) p hp
  have h1 : u p ≤ v p + δ * p.1 := hcmp
  have h2 : δ * p.1 ≤ ε := by
    have : δ * p.1 ≤ δ * (T + 1) := mul_le_mul_of_nonneg_left (by linarith [hp.1.2]) hδ.le
    have h3 : δ * (T + 1) = ε := by
      show ε / (T + 1) * (T + 1) = ε
      field_simp
    linarith
  linarith

/-! ### Uniqueness among Lipschitz solutions -/

private lemma bdd_uc_of_lipschitz {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∃ M : ℝ, ∀ x, |g x| ≤ M) {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {L K : ℝ}
    (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hlip : ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : EuclideanSpace ℝ (Fin d),
      |u (t, x) - u (s, y)| ≤ L * ‖x - y‖ + K * |t - s|)
    (hinit : ∀ x, u (0, x) = g x) {T : ℝ} (hT : 0 < T) :
    Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) ∧
      UniformContinuousOn u (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) := by
  obtain ⟨M, hM⟩ := hg
  refine ⟨?_, ?_⟩
  · refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := M + K * T)).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨t, x⟩ := q
    have ht0 : 0 ≤ t := hq.1.1
    have htT : t ≤ T := hq.1.2
    have h := hlip t ht0 0 le_rfl x x
    rw [sub_self, norm_zero, mul_zero, zero_add, sub_zero, abs_of_nonneg ht0] at h
    have h0 := hinit x
    have hMx := hM x
    have hKt : K * t ≤ K * T := mul_le_mul_of_nonneg_left htT hK
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    have h1 := abs_le.mp h
    have h2 := abs_le.mp hMx
    rw [h0] at h1
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have hl : LipschitzOnWith (Real.toNNReal (L + K)) u
        (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) := by
      refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
      obtain ⟨t, x⟩ := p
      obtain ⟨s, y⟩ := q
      have h := hlip t hp.1.1 s hq.1.1 x y
      rw [Real.coe_toNNReal (L + K) (by linarith), Real.dist_eq, Prod.dist_eq]
      have h1 : ‖x - y‖ ≤ max (dist t s) (dist x y) := by
        rw [← dist_eq_norm]; exact le_max_right _ _
      have h2 : |t - s| ≤ max (dist t s) (dist x y) := by
        rw [← Real.dist_eq]; exact le_max_left _ _
      have h3 := mul_le_mul_of_nonneg_left h1 hL
      have h4 := mul_le_mul_of_nonneg_left h2 hK
      have key : |u (t, x) - u (s, y)| ≤ (L + K) * max (dist t s) (dist x y) := by
        linarith
      exact key
    exact hl.uniformContinuousOn

/-- **Uniqueness among Lipschitz solutions, without the structure condition** (Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Remark 1.37 and Theorem 1.38,
`chapter1-HJ.tex`, lines 1874–1918).

Let `H` be bounded on `ℝ^d × B̄(0, R)` and uniformly continuous on `ℝ^d × B(0, R)` for every `R`
(the book's `BUC(ℝ^d × B(0, R))` of `con:H-coercive`). Two viscosity solutions of
`u_t + H(x, Du) = 0` on `(0, T) × ℝ^d` for every `T > 0`, which are Lipschitz in space and time on
`[0, ∞) × ℝ^d` and take the same bounded initial values, coincide for `t ≥ 0`. -/
theorem cauchy_unique_of_lipschitz {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH_bdd : ∀ R : ℝ, ∃ M : ℝ, ∀ (x : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), ‖p‖ ≤ R → |H x p| ≤ M)
    (hH_buc : ∀ R : ℝ, 0 < R → UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) R))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ∃ M : ℝ, ∀ x, |g x| ≤ M)
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_lip : ∃ L K : ℝ, 0 ≤ L ∧ 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
      ∀ x y : EuclideanSpace ℝ (Fin d), |u (t, x) - u (s, y)| ≤ L * ‖x - y‖ + K * |t - s|)
    (hv_lip : ∃ L K : ℝ, 0 ≤ L ∧ 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
      ∀ x y : EuclideanSpace ℝ (Fin d), |v (t, x) - v (s, y)| ≤ L * ‖x - y‖ + K * |t - s|)
    (hu_sol : ∀ T : ℝ, 0 < T → IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H x p) u)
    (hv_sol : ∀ T : ℝ, 0 < T → IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H x p) v)
    (hu_init : ∀ x, u (0, x) = g x) (hv_init : ∀ x, v (0, x) = g x) :
    ∀ t : ℝ, 0 ≤ t → ∀ x, u (t, x) = v (t, x) := by
  obtain ⟨Lu, Ku, hLu, hKu, hu⟩ := hu_lip
  obtain ⟨Lv, Kv, hLv, hKv, hv⟩ := hv_lip
  let Λ : ℝ := max Lu Lv
  have hΛ : 0 ≤ Λ := hLu.trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := hH_bdd Λ
  have huc : UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) Λ) :=
    (hH_buc (Λ + 1) (by linarith)).mono
      (Set.prod_mono Subset.rfl (Metric.closedBall_subset_ball (by linarith)))
  have hu_x : ∀ t : ℝ, 0 ≤ t → ∀ x y, |u (t, x) - u (t, y)| ≤ Λ * ‖x - y‖ := by
    intro t ht x y
    have h := hu t ht t ht x y
    rw [sub_self, abs_zero, mul_zero, add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hv_x : ∀ t : ℝ, 0 ≤ t → ∀ x y, |v (t, x) - v (t, y)| ≤ Λ * ‖x - y‖ := by
    intro t ht x y
    have h := hv t ht t ht x y
    rw [sub_self, abs_zero, mul_zero, add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  intro t ht x
  have hT : 0 < t + 1 := by linarith
  have hpt : (t, x) ∈ Set.Icc 0 (t + 1) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
    ⟨⟨ht, by linarith⟩, trivial⟩
  obtain ⟨hub, huu⟩ := bdd_uc_of_lipschitz hg hLu hKu hu hu_init hT
  obtain ⟨hvb, hvu⟩ := bdd_uc_of_lipschitz hg hLv hKv hv hv_init hT
  exact le_antisymm
    (cauchy_comparison_of_lipschitz_solutions hT hΛ hM huc hub huu hvb hvu hu_x hv_x
      (hu_sol _ hT).1 (hv_sol _ hT).2 (fun y => by rw [hu_init y, hv_init y]) _ hpt)
    (cauchy_comparison_of_lipschitz_solutions hT hΛ hM huc hvb hvu hub huu hv_x hu_x
      (hv_sol _ hT).1 (hu_sol _ hT).2 (fun y => by rw [hu_init y, hv_init y]) _ hpt)

/-! ### Theorem 1.38 -/

/-- **Theorem 1.38** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter1-HJ.tex`, lines 1911–1918, with Remark 1.37, lines 1874–1909): the Cauchy problem
`u_t + H(x, Du) = 0` in `ℝ^d × (0, ∞)`, `u(·, 0) = u₀` under `con:H-coercive` and
`con:u-0-Perron` only, without the Lipschitz structure condition `con:H-Lip`.

Assume `H` is bounded on `ℝ^d × B̄(0, R)` and uniformly continuous on `ℝ^d × B(0, R)` for every
`R` (the book's `BUC(ℝ^d × B(0, R))`), coercive (`∀ M, ∃ R, ∀ x p, R ≤ ‖p‖ → M ≤ H x p`), and
`u₀` is `C¹`, bounded, with bounded derivative. Then there is a function `U` on `ℝ × ℝ^d` with
`U(0, ·) = u₀`, bounded and uniformly continuous on `[0, T] × ℝ^d` for every `T > 0`, a viscosity
solution on `(0, T) × ℝ^d` for every `T > 0`, Lipschitz in space and time
(`|U(t, x) - U(s, y)| ≤ L ‖x - y‖ + K |t - s|` for `t, s ≥ 0`; this is the book's
`|u_t| + |Du| ≤ C` a.e.), and `U` is the only such solution among viscosity solutions that are
Lipschitz in space and time with the datum `u₀`.

The uniqueness class (Lipschitz solutions) is the one of Remark 1.37; Theorem 1.38 as printed
says only "unique viscosity solution". -/
theorem cauchy_existence_uniqueness_no_structure {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH_bdd : ∀ R : ℝ, ∃ M : ℝ, ∀ (x : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), ‖p‖ ≤ R → |H x p| ≤ M)
    (hH_buc : ∀ R : ℝ, 0 < R → UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) R))
    (hcoer : ∀ M : ℝ, ∃ R : ℝ, ∀ (x : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), R ≤ ‖p‖ → M ≤ H x p)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiff ℝ 1 u₀)
    (hu₀_bdd : ∃ M : ℝ, ∀ x, |u₀ x| ≤ M)
    (hDu₀ : ∃ L₀ : ℝ, ∀ x, ‖fderiv ℝ u₀ x‖ ≤ L₀) :
    ∃ U : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ x, U (0, x) = u₀ x) ∧
      (∀ T : ℝ, 0 < T →
        Bornology.IsBounded (U '' (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))) ∧
      (∀ T : ℝ, 0 < T →
        UniformContinuousOn U (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) ∧
      (∀ T : ℝ, 0 < T → IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H x p) U) ∧
      (∃ L K : ℝ, 0 ≤ L ∧ 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
        ∀ x y : EuclideanSpace ℝ (Fin d), |U (t, x) - U (s, y)| ≤ L * ‖x - y‖ + K * |t - s|) ∧
      (∀ V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        (∃ L K : ℝ, 0 ≤ L ∧ 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
          ∀ x y : EuclideanSpace ℝ (Fin d), |V (t, x) - V (s, y)| ≤ L * ‖x - y‖ + K * |t - s|) →
        (∀ T : ℝ, 0 < T → IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H x p) V) →
        (∀ x, V (0, x) = u₀ x) →
        ∀ t : ℝ, 0 ≤ t → ∀ x, V (t, x) = U (t, x)) := by
  obtain ⟨L₀, hL₀⟩ := hDu₀
  have hH_cont : Continuous (Function.uncurry H) := by
    rw [continuous_iff_continuousAt]
    intro z
    have hmem : z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ
        Metric.ball (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (‖z.2‖ + 1) :=
      ⟨trivial, by rw [mem_ball_zero_iff]; linarith⟩
    exact (hH_buc (‖z.2‖ + 1) (by positivity)).continuousOn.continuousAt
      (IsOpen.mem_nhds (isOpen_univ.prod Metric.isOpen_ball) hmem)
  obtain ⟨C₀, U, hC₀, hinit, -, hbdd, huc, hsol, L, hL, hlip⟩ :=
    exists_bounded_uc_viscositySolution_cauchy hH_cont hcoer hH_bdd hu₀ hu₀_bdd hL₀
  refine ⟨U, hinit, hbdd, huc, hsol, ⟨L, C₀, hL, hC₀, hlip⟩, ?_⟩
  intro V hV hVs hVi t ht x
  exact cauchy_unique_of_lipschitz hH_bdd hH_buc hu₀_bdd hV ⟨L, C₀, hL, hC₀, hlip⟩ hVs hsol hVi
    hinit t ht x

end PDEBase.HamiltonJacobi

end
