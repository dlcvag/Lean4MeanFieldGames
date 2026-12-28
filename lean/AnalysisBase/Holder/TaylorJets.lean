/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Holder.Taylor

/-!
# Taylor polynomials in several variables

For a function `u : E → F` between real normed spaces, `taylorPoly k u x₀` is the order-`k`
Taylor polynomial at `x₀`, built from the diagonal values `Dʲu(x₀)[h]ʲ` of the iterated Fréchet
derivatives. It's defined in `AnalysisBase.Spec.Holder.Taylor`. This file proves the following.

* `iteratedDeriv_comp_add_smul`: derivatives along a ray, the `j`-th derivative of
  `s ↦ u (x₀ + s • e)` is `Dʲu(x₀ + s • e)[e]ʲ`.
* `contDiff_taylorPoly`, `iteratedFDeriv_taylorPoly_succ`: the Taylor polynomial is smooth and its
  derivative of order `k + 1` vanishes.
* `taylorPoly_self`, `iteratedFDeriv_taylorPoly_diag`: it has the value `u x₀` at `x₀`, and its
  diagonal jets up to order `k` at `x₀` agree with those of `u`.
* `iteratedFDeriv_taylorPoly_const`: its `k`-th derivative is constant.
* `norm_sub_taylorPoly_le_of_norm_iteratedFDeriv_le`: the remainder bound
  `‖u x - taylorPoly k u x₀ x‖ ≤ M / (k+1)! * ‖x - x₀‖ ^ (k+1)`.
* `norm_sub_taylorPoly_le_of_holder`: the Hölder remainder bound
  `‖u x - taylorPoly k u x₀ x‖ ≤ C / k! * ‖x - x₀‖ ^ (k + β)`.
* `taylorPoly_comp_affine`, `taylorPoly_comp_smul`: change of variables.

The multivariable Taylor formula with integral remainder is already in Mathlib
(`map_add_eq_sum_add_integral_iteratedFDeriv`); the remainder bounds here are estimates of
that integral. No finite-dimensionality is needed, so every result holds in arbitrary real
normed spaces.

Sources: J. Dieudonné, *Foundations of Modern Analysis*, Section 8.14, and H. Cartan,
*Differential Calculus*, Section 5.6.

The choice of results in this file was suggested by na0b/phigherorder-lean (commit 9ae7a4c,
Apache 2.0). This is an independent implementation, written without consulting that project's
code.
-/

open Filter Finset Set Topology
open scoped Nat

namespace AnalysisBase.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Derivatives along a ray -/

/-- **Derivatives along a ray.** If `u` is `Cʲ` at `x₀ + t • e`, the `j`-th derivative of
`s ↦ u (x₀ + s • e)` at `t` is `Dʲu(x₀ + t • e)[e]ʲ`. -/
theorem iteratedDeriv_comp_add_smul {j : ℕ} {u : E → F} {x₀ e : E} {t : ℝ}
    (hu : ContDiffAt ℝ j u (x₀ + t • e)) :
    iteratedDeriv j (fun s : ℝ => u (x₀ + s • e)) t =
      iteratedFDeriv ℝ j u (x₀ + t • e) (fun _ => e) := by
  induction j generalizing t with
  | zero => simp
  | succ n ih =>
    have hc : Continuous fun s : ℝ => x₀ + s • e := by fun_prop
    have h1 : ∀ᶠ z in 𝓝 (x₀ + t • e), ContDiffAt ℝ (n : WithTop ℕ∞) u z :=
      (hu.of_le (by exact_mod_cast Nat.le_succ n)).eventually (by simp)
    have h2 : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ (n : WithTop ℕ∞) u (x₀ + s • e) :=
      hc.continuousAt.eventually h1
    have hev : (iteratedDeriv n fun s : ℝ => u (x₀ + s • e)) =ᶠ[𝓝 t]
        fun s => iteratedFDeriv ℝ n u (x₀ + s • e) (fun _ => e) :=
      h2.mono fun s hs => ih hs
    rw [iteratedDeriv_succ, hev.deriv_eq]
    exact hu.deriv_fderiv_add_smul

/-- Derivatives along a ray, for `u` of class `Cʲ` on an open set `U`. -/
theorem iteratedDeriv_comp_add_smul_of_contDiffOn {j : ℕ} {u : E → F} {U : Set E}
    (hU : IsOpen U) (hu : ContDiffOn ℝ j u U) {x₀ e : E} {t : ℝ} (hx : x₀ + t • e ∈ U) :
    iteratedDeriv j (fun s : ℝ => u (x₀ + s • e)) t =
      iteratedFDeriv ℝ j u (x₀ + t • e) (fun _ => e) :=
  iteratedDeriv_comp_add_smul (hu.contDiffAt (hU.mem_nhds hx))

/-! ### Homogeneous polynomials -/

/-- The diagonal `x ↦ M (x, …, x)` of a continuous multilinear map is smooth. -/
theorem contDiff_diag_sub {j : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F)
    (a : E) {n : WithTop ℕ∞} : ContDiff ℝ n fun x : E => M (fun _ => x - a) :=
  M.contDiff.comp (contDiff_pi.2 fun _ => contDiff_id.sub contDiff_const)

/-- The derivatives of order larger than `j` of the diagonal of a `j`-linear map vanish. -/
theorem iteratedFDeriv_diag_sub_eq_zero {j m : ℕ} (hm : j < m)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F) (a x : E) :
    iteratedFDeriv ℝ m (fun y : E => M (fun _ => y - a)) x = 0 := by
  let D : E →L[ℝ] (Fin j → E) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ E
  have h1 : (fun y : E => M (fun _ => y - a)) = (M ∘ D) ∘ fun y => y - a := by
    funext y; simp [D]
  have h2 : iteratedFDeriv ℝ m (M ∘ D) (x - a) = 0 := by
    rw [D.iteratedFDeriv_comp_right (n := m) M.contDiff _ le_rfl]
    have h3 : iteratedFDeriv ℝ m M (D (x - a)) = 0 := by
      have := M.norm_iteratedFDeriv_le m (D (x - a))
      simp only [Fintype.card_fin] at this
      rw [Nat.descFactorial_eq_zero_iff_lt.2 hm] at this
      simpa using this
    rw [h3]
    ext; simp
  rw [h1]
  exact (iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := ⇑M ∘ ⇑D) m a x).trans h2

/-! ### The Taylor polynomial -/

/-- The Taylor polynomial is smooth. -/
theorem contDiff_taylorPoly (k : ℕ) (u : E → F) (x₀ : E) {n : WithTop ℕ∞} :
    ContDiff ℝ n (taylorPoly k u x₀) := by
  unfold taylorPoly
  exact ContDiff.sum fun j _ => (contDiff_diag_sub _ x₀).const_smul _

/-- The derivatives of order larger than `k` of the order-`k` Taylor polynomial vanish. -/
theorem iteratedFDeriv_taylorPoly_eq_zero (k : ℕ) (u : E → F) (x₀ : E) {m : ℕ} (hm : k < m)
    (x : E) : iteratedFDeriv ℝ m (taylorPoly k u x₀) x = 0 := by
  have h : taylorPoly k u x₀ = fun y => ∑ j ∈ range (k + 1),
      (j ! : ℝ)⁻¹ • (iteratedFDeriv ℝ j u x₀) (fun _ => y - x₀) := rfl
  rw [h, iteratedFDeriv_fun_sum_apply fun j _ =>
    ((contDiff_diag_sub _ x₀).const_smul _).contDiffAt]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjk : j < m := lt_of_lt_of_le (Finset.mem_range.1 hj) (Nat.succ_le_of_lt hm)
  rw [iteratedFDeriv_const_smul_apply' (contDiff_diag_sub _ x₀).contDiffAt,
    iteratedFDeriv_diag_sub_eq_zero hjk, smul_zero]

/-- The Taylor polynomial of order `k` is annihilated by `D^{k+1}`. -/
theorem iteratedFDeriv_taylorPoly_succ (k : ℕ) (u : E → F) (x₀ : E) (x : E) :
    iteratedFDeriv ℝ (k + 1) (taylorPoly k u x₀) x = 0 :=
  iteratedFDeriv_taylorPoly_eq_zero k u x₀ (Nat.lt_succ_self k) x

/-- The `k`-th derivative of the order-`k` Taylor polynomial is constant. -/
theorem iteratedFDeriv_taylorPoly_const (k : ℕ) (u : E → F) (x₀ x : E) :
    iteratedFDeriv ℝ k (taylorPoly k u x₀) x = iteratedFDeriv ℝ k (taylorPoly k u x₀) x₀ := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ k (taylorPoly k u x₀)) :=
    ((contDiff_taylorPoly k u x₀ (n := (k + 1 : ℕ))).differentiable_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_self k))
  refine is_const_of_fderiv_eq_zero hd (fun y => ?_) x x₀
  ext v w
  have := iteratedFDeriv_taylorPoly_succ k u x₀ y
  have h2 := congrFun (congrArg DFunLike.coe this) (Fin.cons v w)
  simpa [iteratedFDeriv_succ_apply_left] using h2

/-- Along the ray `s ↦ x₀ + s • w`, the Taylor polynomial is a polynomial in `s`. -/
theorem taylorPoly_add_smul (k : ℕ) (u : E → F) (x₀ w : E) (s : ℝ) :
    taylorPoly k u x₀ (x₀ + s • w) =
      ∑ j ∈ range (k + 1), ((j ! : ℝ)⁻¹ * s ^ j) • iteratedFDeriv ℝ j u x₀ (fun _ => w) := by
  unfold taylorPoly
  refine Finset.sum_congr rfl fun j _ => ?_
  have := (iteratedFDeriv ℝ j u x₀).map_smul_univ (fun _ => s) (fun _ => w)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  rw [add_sub_cancel_left, this, smul_smul]

/-- **Diagonal jets.** The diagonal jets of `taylorPoly k u x₀` at `x₀`, up to order `k`, agree
with those of `u`. -/
theorem iteratedFDeriv_taylorPoly_diag (k : ℕ) (u : E → F) (x₀ w : E) {i : ℕ} (hi : i ≤ k) :
    iteratedFDeriv ℝ i (taylorPoly k u x₀) x₀ (fun _ => w) =
      iteratedFDeriv ℝ i u x₀ (fun _ => w) := by
  have h1 := iteratedDeriv_comp_add_smul (j := i) (x₀ := x₀) (e := w) (t := 0)
    (u := taylorPoly k u x₀) (by
      simpa using (contDiff_taylorPoly k u x₀ (n := (i : WithTop ℕ∞))).contDiffAt)
  rw [zero_smul, add_zero] at h1
  rw [← h1]
  have h2 : (fun s : ℝ => taylorPoly k u x₀ (x₀ + s • w)) = fun s : ℝ =>
      ∑ j ∈ range (k + 1), ((j ! : ℝ)⁻¹ * s ^ j) • iteratedFDeriv ℝ j u x₀ (fun _ => w) :=
    funext (taylorPoly_add_smul k u x₀ w)
  rw [h2, iteratedDeriv_fun_sum fun j _ => by fun_prop]
  rw [Finset.sum_eq_single i]
  · rw [iteratedDeriv_smul_const (by fun_prop), iteratedDeriv_const_mul _ (by fun_prop),
      iteratedDeriv_fun_pow_zero]
    simp [Nat.factorial_ne_zero]
  · intro j _ hji
    have hij : i ≠ j := Ne.symm hji
    rw [iteratedDeriv_smul_const (by fun_prop), iteratedDeriv_const_mul _ (by fun_prop),
      iteratedDeriv_fun_pow_zero]
    simp [hij]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) h

/-- The Taylor polynomial takes the value `u x₀` at `x₀`. -/
theorem taylorPoly_self (k : ℕ) (u : E → F) (x₀ : E) : taylorPoly k u x₀ x₀ = u x₀ := by
  have := iteratedFDeriv_taylorPoly_diag k u x₀ 0 (i := 0) (Nat.zero_le k)
  simpa using this

/-- The `k`-th derivative of the order-`k` Taylor polynomial is constant, with diagonal values
`Dᵏu(x₀)[w]ᵏ`. -/
theorem iteratedFDeriv_taylorPoly_const_diag (k : ℕ) (u : E → F) (x₀ x w : E) :
    iteratedFDeriv ℝ k (taylorPoly k u x₀) x (fun _ => w) =
      iteratedFDeriv ℝ k u x₀ (fun _ => w) := by
  rw [iteratedFDeriv_taylorPoly_const, iteratedFDeriv_taylorPoly_diag k u x₀ w le_rfl]


/-! ### Remainder bounds

The integral form of the remainder needs a Bochner integral, hence completeness of `F`. -/

section Remainder

variable [CompleteSpace F]

omit [CompleteSpace F] in
/-- The Taylor polynomial at a point `x₀ + y`, in terms of `y`. -/
theorem taylorPoly_add (k : ℕ) (u : E → F) (x₀ y : E) :
    taylorPoly k u x₀ (x₀ + y) =
      ∑ j ∈ range (k + 1), (j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j u x₀ (fun _ => y) := by
  simp [taylorPoly]

/-- **Integral form of the remainder**, from Mathlib's Taylor formula along a segment. -/
theorem sub_taylorPoly_eq_integral {n : ℕ} {u : E → F} {x₀ y : E}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) u (x₀ + t • y)) :
    u (x₀ + y) - taylorPoly n u x₀ (x₀ + y) = (n ! : ℝ)⁻¹ •
      ∫ t in (0 : ℝ)..1, (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) u (x₀ + t • y) (fun _ => y) := by
  rw [taylorPoly_add, map_add_eq_sum_add_integral_iteratedFDeriv hu]
  abel

theorem integral_one_sub_pow (n : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ n = 1 / (n + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ n) 1]
  simp

omit [CompleteSpace F] in
/-- A pointwise bound on the integrand of the remainder. -/
theorem norm_pow_smul_apply_le {m n : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F)
    (y : E) {t : ℝ} (ht : t ≤ 1) :
    ‖(1 - t) ^ n • A (fun _ => y)‖ ≤ (1 - t) ^ n * (‖A‖ * ‖y‖ ^ m) := by
  rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht)]
  gcongr
  have := A.le_opNorm (fun _ => y)
  simpa using this

/-- **Remainder bound.** If `u` is `C^{k+1}` on a convex open set `U ∋ x₀` with
`‖D^{k+1}u‖ ≤ M` on `U`, then `‖u x - taylorPoly k u x₀ x‖ ≤ M / (k+1)! * ‖x - x₀‖ ^ (k+1)`
for `x ∈ U`. -/
theorem norm_sub_taylorPoly_le_of_norm_iteratedFDeriv_le {k : ℕ} {u : E → F} {U : Set E}
    {x₀ x : E} {M : ℝ} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hu : ContDiffOn ℝ (k + 1 : ℕ) u U) (hx₀ : x₀ ∈ U) (hx : x ∈ U)
    (hM : ∀ z ∈ U, ‖iteratedFDeriv ℝ (k + 1) u z‖ ≤ M) :
    ‖u x - taylorPoly k u x₀ x‖ ≤ M / (k + 1)! * ‖x - x₀‖ ^ (k + 1) := by
  obtain ⟨y, rfl⟩ : ∃ y, x = x₀ + y := ⟨x - x₀, by abel⟩
  rw [add_sub_cancel_left]
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • y ∈ U := fun t ht => by
    simpa using hconv.add_smul_sub_mem hx₀ hx ht
  have hcd : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) u (x₀ + t • y) :=
    fun t ht => hu.contDiffAt (hU.mem_nhds (hmem t ht))
  rw [sub_taylorPoly_eq_integral hcd, norm_smul, norm_inv, Real.norm_natCast]
  have hbound : ‖∫ t in (0 : ℝ)..1,
      (1 - t) ^ k • iteratedFDeriv ℝ (k + 1) u (x₀ + t • y) (fun _ => y)‖ ≤
      ∫ t in (0 : ℝ)..1, (1 - t) ^ k * (M * ‖y‖ ^ (k + 1)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ ?_
    · refine Filter.Eventually.of_forall fun t ht => ?_
      refine (norm_pow_smul_apply_le _ y ht.2).trans ?_
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hM _ (hmem t ⟨ht.1.le, ht.2⟩)) (by positivity))
        (pow_nonneg (sub_nonneg.2 ht.2) _)
    · exact (by fun_prop : Continuous fun t : ℝ =>
        (1 - t) ^ k * (M * ‖y‖ ^ (k + 1))).intervalIntegrable _ _
  have hint : ∫ t in (0 : ℝ)..1, (1 - t) ^ k * (M * ‖y‖ ^ (k + 1)) =
      M * ‖y‖ ^ (k + 1) / (k + 1) := by
    rw [intervalIntegral.integral_mul_const, integral_one_sub_pow]
    field_simp
  rw [hint] at hbound
  calc (k ! : ℝ)⁻¹ * ‖∫ t in (0 : ℝ)..1,
        (1 - t) ^ k • iteratedFDeriv ℝ (k + 1) u (x₀ + t • y) (fun _ => y)‖
      ≤ (k ! : ℝ)⁻¹ * (M * ‖y‖ ^ (k + 1) / (k + 1)) := by gcongr
    _ = M / (k + 1)! * ‖y‖ ^ (k + 1) := by
      rw [Nat.factorial_succ]
      push_cast
      field_simp

/-- **Hölder remainder.** If `k ≥ 1`, `u` is `Cᵏ` on a convex open `U ∋ x₀` and
`‖Dᵏu(a) - Dᵏu(b)‖ ≤ C ‖a - b‖ ^ β` on `U` with `0 < β` (the bound `β ≤ 1` is not needed), then
`‖u x - taylorPoly k u x₀ x‖ ≤ C / k! * ‖x - x₀‖ ^ (k + β)` for `x ∈ U`. -/
theorem norm_sub_taylorPoly_le_of_holder {k : ℕ} (hk : 1 ≤ k) {u : E → F} {U : Set E}
    {x₀ x : E} {C β : ℝ} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hu : ContDiffOn ℝ k u U) (hx₀ : x₀ ∈ U) (hx : x ∈ U) (hβ : 0 < β)
    (hC : ∀ a ∈ U, ∀ b ∈ U,
      ‖iteratedFDeriv ℝ k u a - iteratedFDeriv ℝ k u b‖ ≤ C * ‖a - b‖ ^ β) :
    ‖u x - taylorPoly k u x₀ x‖ ≤ C / k ! * ‖x - x₀‖ ^ ((k : ℝ) + β) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, x = x₀ + y := ⟨x - x₀, by abel⟩
  rw [add_sub_cancel_left]
  by_cases hy0 : y = 0
  · subst hy0
    have hne : ((n + 1 : ℕ) : ℝ) + β ≠ 0 := by positivity
    simp only [add_zero, taylorPoly_self, sub_self, norm_zero]
    rw [Real.zero_rpow hne]
    simp
  have hypos : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hC0 : 0 ≤ C := by
    have h1 := hC _ hx _ hx₀
    rw [add_sub_cancel_left] at h1
    have h2 : 0 ≤ C * ‖y‖ ^ β := (norm_nonneg _).trans h1
    exact (mul_nonneg_iff_of_pos_right (Real.rpow_pos_of_pos hypos β)).1 h2
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • y ∈ U := fun t ht => by
    simpa using hconv.add_smul_sub_mem hx₀ hx ht
  have hcd : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) u (x₀ + t • y) :=
    fun t ht => hu.contDiffAt (hU.mem_nhds (hmem t ht))
  have hform := sub_taylorPoly_eq_integral hcd
  set A : F := iteratedFDeriv ℝ (n + 1) u x₀ (fun _ => y) with hA
  set B : ℝ → F := fun t => iteratedFDeriv ℝ (n + 1) u (x₀ + t • y) (fun _ => y) with hB
  have hcont : ContinuousOn B (Icc 0 1) := by
    intro t ht
    have h1 : ContinuousAt (iteratedFDeriv ℝ (n + 1) u) (x₀ + t • y) :=
      (hcd t ht).continuousAt_iteratedFDeriv le_rfl
    have h2 : ContinuousAt (fun s : ℝ => x₀ + s • y) t := by fun_prop
    exact ((h1.comp_of_eq h2 rfl).eval_const _).continuousWithinAt
  have hi1 : IntervalIntegrable (fun t : ℝ => (1 - t) ^ n • B t) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact (by fun_prop : Continuous fun t : ℝ => (1 - t) ^ n).continuousOn.smul hcont
  have hi2 : IntervalIntegrable (fun t : ℝ => (1 - t) ^ n • A) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => (1 - t) ^ n • A).intervalIntegrable _ _
  have hAint : ∫ t in (0 : ℝ)..1, (1 - t) ^ n • A = (1 / ((n : ℝ) + 1)) • A := by
    rw [intervalIntegral.integral_smul_const, integral_one_sub_pow]
  have hsplit : taylorPoly (n + 1) u x₀ (x₀ + y) =
      taylorPoly n u x₀ (x₀ + y) + ((n + 1)! : ℝ)⁻¹ • A := by
    rw [taylorPoly_add, taylorPoly_add, Finset.sum_range_succ]
  have key : u (x₀ + y) - taylorPoly (n + 1) u x₀ (x₀ + y) =
      (n ! : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1, (1 - t) ^ n • (B t - A) := by
    simp only [smul_sub]
    rw [intervalIntegral.integral_sub hi1 hi2, hAint, hsplit, ← sub_sub, hform, smul_sub,
      smul_smul]
    congr 3
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  have hbound : ‖∫ t in (0 : ℝ)..1, (1 - t) ^ n • (B t - A)‖ ≤
      ∫ t in (0 : ℝ)..1, (1 - t) ^ n * (C * ‖y‖ ^ β * ‖y‖ ^ (n + 1)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ ?_
    · refine Filter.Eventually.of_forall fun t ht => ?_
      have hz := hmem t ⟨ht.1.le, ht.2⟩
      have hH := hC _ hz _ hx₀
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at hH
      have hH2 : C * (t * ‖y‖) ^ β ≤ C * ‖y‖ ^ β := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (mul_nonneg ht.1.le (norm_nonneg _))
            (mul_le_of_le_one_left hypos.le ht.2) hβ.le) hC0
      have hBA : B t - A = (iteratedFDeriv ℝ (n + 1) u (x₀ + t • y) -
          iteratedFDeriv ℝ (n + 1) u x₀) (fun _ => y) := by simp [hA, hB]
      rw [hBA]
      refine (norm_pow_smul_apply_le _ y ht.2).trans ?_
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hH.trans hH2) (by positivity))
        (pow_nonneg (sub_nonneg.2 ht.2) _)
    · exact (by fun_prop : Continuous fun t : ℝ =>
        (1 - t) ^ n * (C * ‖y‖ ^ β * ‖y‖ ^ (n + 1))).intervalIntegrable _ _
  have hint : ∫ t in (0 : ℝ)..1, (1 - t) ^ n * (C * ‖y‖ ^ β * ‖y‖ ^ (n + 1)) =
      C * ‖y‖ ^ β * ‖y‖ ^ (n + 1) / (n + 1) := by
    rw [intervalIntegral.integral_mul_const, integral_one_sub_pow]
    field_simp
  rw [hint] at hbound
  rw [key, norm_smul, norm_inv, Real.norm_natCast]
  have hpow : ‖y‖ ^ (((n + 1 : ℕ) : ℝ) + β) = ‖y‖ ^ (n + 1) * ‖y‖ ^ β := by
    rw [Real.rpow_add hypos, Real.rpow_natCast]
  rw [hpow]
  calc (n ! : ℝ)⁻¹ * ‖∫ t in (0 : ℝ)..1, (1 - t) ^ n • (B t - A)‖
      ≤ (n ! : ℝ)⁻¹ * (C * ‖y‖ ^ β * ‖y‖ ^ (n + 1) / (n + 1)) := by gcongr
    _ = C / (n + 1)! * (‖y‖ ^ (n + 1) * ‖y‖ ^ β) := by
      rw [Nat.factorial_succ]
      push_cast
      field_simp

/-- If all jets of order at most `k` vanish at `x₀`, a Hölder bound on `Dᵏu` gives
`‖u x‖ ≤ C / k! * ‖x - x₀‖ ^ (k + β)`. -/
theorem norm_le_of_holder_of_iteratedFDeriv_eq_zero {k : ℕ} (hk : 1 ≤ k) {u : E → F}
    {U : Set E} {x₀ x : E} {C β : ℝ} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hu : ContDiffOn ℝ k u U) (hx₀ : x₀ ∈ U) (hx : x ∈ U) (hβ : 0 < β)
    (hC : ∀ a ∈ U, ∀ b ∈ U,
      ‖iteratedFDeriv ℝ k u a - iteratedFDeriv ℝ k u b‖ ≤ C * ‖a - b‖ ^ β)
    (hjet : ∀ j ≤ k, iteratedFDeriv ℝ j u x₀ = 0) :
    ‖u x‖ ≤ C / k ! * ‖x - x₀‖ ^ ((k : ℝ) + β) := by
  have h := norm_sub_taylorPoly_le_of_holder hk hU hconv hu hx₀ hx hβ hC
  have h0 : taylorPoly k u x₀ x = 0 := by
    unfold taylorPoly
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [hjet j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
    simp
  rwa [h0, sub_zero] at h

end Remainder

/-! ### Change of variables -/

/-- An affine change of variables commutes with taking Taylor polynomials: for a continuous
linear equivalence `L` and `A z = b + L z`, the Taylor polynomial of `u ∘ A` at `z₀` is the
Taylor polynomial of `u` at `A z₀`, composed with `A`. -/
theorem taylorPoly_comp_affine {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : G ≃L[ℝ] E) (b : E) (k : ℕ) (u : E → F) (z₀ z : G) :
    taylorPoly k (fun y => u (b + L y)) z₀ z = taylorPoly k u (b + L z₀) (b + L z) := by
  unfold taylorPoly
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (fun y => u (b + L y)) = (fun x => u (b + x)) ∘ L := rfl
  have h2 := L.iteratedFDerivWithin_comp_right (fun x => u (b + x)) uniqueDiffOn_univ
    (x := z₀) (Set.mem_univ _) j
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at h2
  rw [h1, h2, iteratedFDeriv_comp_add_left]
  simp [map_sub]

/-- **Change of variables.** For `ρ ≠ 0` and `v y = u (x₀ + ρ • y)`,
`taylorPoly k v 0 y = taylorPoly k u x₀ (x₀ + ρ • y)`. -/
theorem taylorPoly_comp_smul {ρ : ℝ} (hρ : ρ ≠ 0) (k : ℕ) (u : E → F) (x₀ y : E) :
    taylorPoly k (fun y => u (x₀ + ρ • y)) 0 y = taylorPoly k u x₀ (x₀ + ρ • y) := by
  have := taylorPoly_comp_affine (ContinuousLinearEquiv.smulLeft (Units.mk0 ρ hρ)) x₀ k u 0 y
  simpa using this

end AnalysisBase.Holder
