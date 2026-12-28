/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-! # Smoothing kernels with vanishing moments

Compactly supported smooth kernels `χ : EuclideanSpace ℝ (Fin n) → ℝ` of integral one whose
polynomial moments vanish up to a prescribed order `N : ℕ` (`IsSmoothingKernel N χ`):

* `IsSmoothingKernel` and `IsSmoothingKernel.of_le`: definition and order monotonicity.
* `exists_isSmoothingKernel`: existence of kernels of arbitrary order `N : ℕ` in any dimension `n`,
  constructed as a Lagrange-weighted combination of `N + 1` dilates of a normalized `ContDiffBump`.
* `IsSmoothingKernel.scale`, `integral_abs_scale`, and `tsupport_scale_subset`: invariance of
  `IsSmoothingKernel`, preservation of the `L¹` norm, and support scaling under `y ↦ θ^n χ(θ • y)`
  for `0 < θ`.
* `IsSmoothingKernel.exists_neg`: any kernel of order `N ≥ 2` in positive dimension `0 < n` must
  take negative values. (The hypothesis `0 < n` is necessary: in dimension `0`, the constant
  function `1` is a nonnegative kernel of every order.)
* `exists_nonneg_isSmoothingKernel_one`: order `1` is attained by a nonnegative symmetric bump.
* `exists_isSmoothingKernel_tsupport_subset`: existence of an order-`N` kernel supported inside any
  given closed ball `closedBall 0 R` (`0 < R`).
-/

open Filter MeasureTheory Set Topology

open scoped BigOperators ContDiff Pointwise

namespace AnalysisBase.Holder

noncomputable section

/-- A smoothing kernel of order `N`: smooth, compactly supported, of integral one, with vanishing
moments of every order `1 ≤ |α| ≤ N`. -/
structure IsSmoothingKernel {n : ℕ} (N : ℕ) (χ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ χ
  hasCompactSupport : HasCompactSupport χ
  integral_eq_one : ∫ x, χ x = 1
  moment_eq_zero : ∀ α : Fin n →₀ ℕ, 1 ≤ α.degree → α.degree ≤ N →
    ∫ x, (∏ j : Fin n, x j ^ α j) * χ x = 0

/-- Monotonicity in the moment order: a smoothing kernel of order `N` has vanishing moments up to
any smaller order `M ≤ N`. -/
theorem IsSmoothingKernel.of_le {n M N : ℕ} (hMN : M ≤ N)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : IsSmoothingKernel N χ) : IsSmoothingKernel M χ where
  contDiff := hχ.contDiff
  hasCompactSupport := hχ.hasCompactSupport
  integral_eq_one := hχ.integral_eq_one
  moment_eq_zero α h1 hM := hχ.moment_eq_zero α h1 (hM.trans hMN)

private lemma sum_finsupp_eq_degree {n : ℕ} (α : Fin n →₀ ℕ) :
    ∑ j : Fin n, α j = α.degree := by
  rw [Finsupp.degree_apply]
  exact (Finsupp.sum_fintype α (fun _ a => a) (fun _ => rfl)).symm

private lemma integral_monomial_mul_scale {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    {θ : ℝ} (hθ : 0 < θ) (α : Fin n →₀ ℕ) :
    ∫ y : EuclideanSpace ℝ (Fin n), (∏ j : Fin n, y j ^ α j) * (θ ^ n * φ (θ • y)) =
      θ⁻¹ ^ α.degree * ∫ z : EuclideanSpace ℝ (Fin n), (∏ j : Fin n, z j ^ α j) * φ z := by
  have hpt : ∀ y : EuclideanSpace ℝ (Fin n),
      (∏ j : Fin n, y j ^ α j) * (θ ^ n * φ (θ • y)) =
        θ⁻¹ ^ α.degree * (θ ^ n * ((∏ j : Fin n, (θ • y) j ^ α j) * φ (θ • y))) := by
    intro y
    have hprod : (∏ j : Fin n, y j ^ α j) =
        θ⁻¹ ^ α.degree * ∏ j : Fin n, (θ • y) j ^ α j := by
      have hcoord : ∀ j : Fin n, y j ^ α j = θ⁻¹ ^ α j * (θ • y) j ^ α j := fun j => by
        rw [← mul_pow, PiLp.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hθ.ne']
      simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_finsupp_eq_degree]
    rw [hprod]
    ring
  simp_rw [hpt, integral_const_mul]
  rw [MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun z : EuclideanSpace ℝ (Fin n) => (∏ j : Fin n, z j ^ α j) * φ z) θ (hR := hθ.le)]
  rw [finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc (θ ^ n),
    mul_inv_cancel₀ (pow_pos hθ n).ne', one_mul]

/-- Scaling invariance: if `χ` is a smoothing kernel of order `N` and `0 < θ`, then
`y ↦ θ ^ n * χ (θ • y)` is also a smoothing kernel of order `N`. -/
theorem IsSmoothingKernel.scale {n N : ℕ} {χ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hχ : IsSmoothingKernel N χ) {θ : ℝ} (hθ : 0 < θ) :
    IsSmoothingKernel N (fun y => θ ^ n * χ (θ • y)) where
  contDiff := contDiff_const.mul (hχ.contDiff.comp (contDiff_id.const_smul θ))
  hasCompactSupport := (hχ.hasCompactSupport.comp_smul hθ.ne').mul_left
  integral_eq_one := by
    have h0 := integral_monomial_mul_scale χ hθ (0 : Fin n →₀ ℕ)
    simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul,
      map_zero] at h0
    rw [h0, hχ.integral_eq_one]
  moment_eq_zero α h1 hN := by
    rw [integral_monomial_mul_scale χ hθ α, hχ.moment_eq_zero α h1 hN, mul_zero]

/-- `L¹`-norm invariance under kernel scaling: for any `χ` and `0 < θ`,
`∫ y, |θ ^ n * χ (θ • y)| = ∫ x, |χ x|`. -/
theorem integral_abs_scale {n : ℕ} (χ : EuclideanSpace ℝ (Fin n) → ℝ)
    {θ : ℝ} (hθ : 0 < θ) :
    ∫ y, |θ ^ n * χ (θ • y)| = ∫ x, |χ x| := by
  have hpt : ∀ y : EuclideanSpace ℝ (Fin n), |θ ^ n * χ (θ • y)| = θ ^ n * |χ (θ • y)| :=
    fun y => by rw [abs_mul, abs_of_pos (pow_pos hθ n)]
  simp_rw [hpt, integral_const_mul]
  rw [MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun z : EuclideanSpace ℝ (Fin n) => |χ z|) θ (hR := hθ.le)]
  rw [finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_pos hθ n).ne',
    one_mul]

/-- Support scaling: for `0 < θ`, `tsupport (fun y => θ ^ n * χ (θ • y)) ⊆ θ⁻¹ • tsupport χ`. -/
theorem tsupport_scale_subset {n : ℕ} (χ : EuclideanSpace ℝ (Fin n) → ℝ)
    {θ : ℝ} (hθ : 0 < θ) :
    tsupport (fun y => θ ^ n * χ (θ • y)) ⊆ θ⁻¹ • tsupport χ := by
  intro y hy
  have hsub : tsupport (fun z : EuclideanSpace ℝ (Fin n) => θ ^ n * χ (θ • z)) ⊆
      tsupport (fun z => χ (θ • z)) := closure_mono (Function.support_mul_subset_right _ _)
  have hy2 : y ∈ tsupport (fun z => χ (θ • z)) := hsub hy
  have hclosed : IsClosed ((fun z : EuclideanSpace ℝ (Fin n) => θ • z) ⁻¹' tsupport χ) :=
    isClosed_closure.preimage (continuous_const_smul θ)
  have hsup : Function.support (fun z : EuclideanSpace ℝ (Fin n) => χ (θ • z)) ⊆
      (fun z => θ • z) ⁻¹' tsupport χ := fun z hz => subset_closure hz
  have hpre : θ • y ∈ tsupport χ := (closure_minimal hsup hclosed) hy2
  exact ⟨θ • y, hpre, inv_smul_smul₀ hθ.ne' y⟩

private lemma hasCompactSupport_finset_sum {α : Type*} {E F : Type*}
    [TopologicalSpace E] [AddCommMonoid F] (s : Finset α) (f : α → E → F)
    (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using (HasCompactSupport.zero : HasCompactSupport (0 : E → F))
  | insert a s ha ih =>
    have hadd : (fun x => ∑ i ∈ insert a s, f i x) =
        fun x => f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hadd]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma lagrange_basis_eval_zero_sum {N d : ℕ} (hd : d ≤ N) :
    let v : Fin (N + 1) → ℝ := fun i => (i : ℝ) + 1
    ∑ i : Fin (N + 1), (Lagrange.basis Finset.univ v i).eval 0 * v i ^ d =
      if d = 0 then (1 : ℝ) else 0 := by
  intro v
  have hvs : Set.InjOn v (Finset.univ : Finset (Fin (N + 1))) := fun i _ j _ hij => by
    have : (i : ℝ) + 1 = (j : ℝ) + 1 := hij
    have : (i : ℕ) = (j : ℕ) := by exact_mod_cast add_right_cancel this
    exact Fin.ext this
  let P : Polynomial ℝ := Polynomial.X ^ d
  have hdeg : P.degree < (Finset.univ : Finset (Fin (N + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hd1 : (d : ℕ) < N + 1 := Nat.lt_succ_of_le hd
    calc P.degree ≤ (P.natDegree : WithBot ℕ) := Polynomial.degree_le_natDegree
      _ ≤ (d : WithBot ℕ) := WithBot.coe_le_coe.mpr (Polynomial.natDegree_X_pow_le d)
      _ < ((N + 1 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr hd1
  have hP := Lagrange.eq_interpolate hvs hdeg
  have hev := congrArg (Polynomial.eval (0 : ℝ)) hP
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hev
  have hlhs : P.eval (0 : ℝ) = if d = 0 then (1 : ℝ) else 0 := by
    simp only [P, Polynomial.eval_pow, Polynomial.eval_X]
    split_ifs with h0
    · simp [h0]
    · simp [zero_pow h0]
  rw [hlhs] at hev
  rw [hev]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    P]
  ring

/-- Existence of smoothing kernels of arbitrary moment order `N : ℕ` in any dimension `n : ℕ`. -/
theorem exists_isSmoothingKernel (n N : ℕ) :
    ∃ χ : EuclideanSpace ℝ (Fin n) → ℝ, IsSmoothingKernel N χ := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := b.normed volume
  let v : Fin (N + 1) → ℝ := fun i => (i : ℝ) + 1
  let c : Fin (N + 1) → ℝ := fun i => (Lagrange.basis Finset.univ v i).eval 0
  let φ_scale : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i x => (v i)⁻¹ ^ n * φ ((v i)⁻¹ • x)
  let χ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ∑ i : Fin (N + 1), c i * φ_scale i x
  have hv_pos : ∀ i : Fin (N + 1), 0 < v i := fun i => by
    dsimp only [v]
    positivity
  have hterm_cd : ∀ i : Fin (N + 1), ContDiff ℝ ∞ (fun x => c i * φ_scale i x) := fun i =>
    contDiff_const.mul (contDiff_const.mul (b.contDiff_normed.comp
      (contDiff_id.const_smul (v i)⁻¹)))
  have hterm_supp : ∀ i : Fin (N + 1), HasCompactSupport (fun x => c i * φ_scale i x) :=
    fun i => ((b.hasCompactSupport_normed.comp_smul (inv_pos.mpr (hv_pos i)).ne').mul_left).mul_left
  have hterm_int : ∀ (α : Fin n →₀ ℕ) (i : Fin (N + 1)),
      Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
        (∏ j : Fin n, x j ^ α j) * (c i * φ_scale i x)) := by
    intro α i
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
        (∏ j : Fin n, x j ^ α j) * (c i * φ_scale i x)) :=
      (continuous_finsetProd _ fun j _ => (PiLp.continuous_apply 2 _ j).pow (α j)).mul
        (hterm_cd i).continuous
    exact hcont.integrable_of_hasCompactSupport (hterm_supp i).mul_left
  refine ⟨χ, ?_⟩
  refine
    { contDiff := ContDiff.sum fun i _ => hterm_cd i
      hasCompactSupport := hasCompactSupport_finset_sum Finset.univ
        (fun i x => c i * φ_scale i x) fun i _ => hterm_supp i
      integral_eq_one := ?_
      moment_eq_zero := ?_ }
  · have hsum : (fun x : EuclideanSpace ℝ (Fin n) => χ x) =
        fun x => ∑ i : Fin (N + 1),
          (∏ j : Fin n, x j ^ (0 : Fin n →₀ ℕ) j) * (c i * φ_scale i x) := by
      ext x
      simp [χ]
    rw [hsum, integral_finsetSum _ fun i _ => hterm_int 0 i]
    have hterm_val : ∀ i : Fin (N + 1),
        (∫ x : EuclideanSpace ℝ (Fin n),
          (∏ j : Fin n, x j ^ (0 : Fin n →₀ ℕ) j) * (c i * φ_scale i x)) = c i * v i ^ 0 := by
      intro i
      simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul,
        integral_const_mul]
      have hsc := integral_monomial_mul_scale φ (inv_pos.mpr (hv_pos i)) 0
      simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul,
        map_zero, b.integral_normed (μ := volume), mul_one, φ] at hsc
      rw [show (fun y => (v i)⁻¹ ^ n * φ ((v i)⁻¹ • y)) = φ_scale i from rfl] at hsc
      rw [hsc, mul_one]
    simp_rw [hterm_val]
    simpa using lagrange_basis_eval_zero_sum (N := N) (d := 0) (Nat.zero_le N)
  · intro α h1 hN
    have hsum : (fun x : EuclideanSpace ℝ (Fin n) => (∏ j : Fin n, x j ^ α j) * χ x) =
        fun x => ∑ i : Fin (N + 1), (∏ j : Fin n, x j ^ α j) * (c i * φ_scale i x) := by
      ext x
      simp only [χ, Finset.mul_sum]
    rw [hsum, integral_finsetSum _ fun i _ => hterm_int α i]
    have hterm_val : ∀ i : Fin (N + 1),
        (∫ x : EuclideanSpace ℝ (Fin n),
          (∏ j : Fin n, x j ^ α j) * (c i * φ_scale i x)) =
          (c i * v i ^ α.degree) * ∫ z : EuclideanSpace ℝ (Fin n),
            (∏ j : Fin n, z j ^ α j) * φ z := by
      intro i
      have h1' : (fun x : EuclideanSpace ℝ (Fin n) =>
            (∏ j : Fin n, x j ^ α j) * (c i * φ_scale i x)) =
          fun x => c i * ((∏ j : Fin n, x j ^ α j) * φ_scale i x) := by
        ext x
        ring
      rw [h1', integral_const_mul]
      have hsc := integral_monomial_mul_scale φ (inv_pos.mpr (hv_pos i)) α
      rw [inv_inv] at hsc
      dsimp only [φ_scale]
      rw [hsc]
      ring
    simp_rw [hterm_val, ← Finset.sum_mul]
    have hcoef := lagrange_basis_eval_zero_sum (N := N) (d := α.degree) hN
    have hne : α.degree ≠ 0 := Nat.pos_iff_ne_zero.mp h1
    rw [ite_eq_right_iff.mpr fun h => (hne h).elim] at hcoef
    change (∑ i : Fin (N + 1), c i * v i ^ α.degree) * _ = 0
    rw [hcoef, zero_mul]

/-- Any smoothing kernel of order `N ≥ 2` in positive dimension `0 < n` must take negative
values. (The hypothesis `0 < n` is necessary: for `n = 0`, `χ = 1` is a nonnegative kernel of every
order.) -/
theorem IsSmoothingKernel.exists_neg {n N : ℕ} (hn : 0 < n) (hN : 2 ≤ N)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : IsSmoothingKernel N χ) :
    ∃ x : EuclideanSpace ℝ (Fin n), χ x < 0 := by
  by_contra hnonneg
  push Not at hnonneg
  have hmom2 : ∀ i : Fin n, ∫ x : EuclideanSpace ℝ (Fin n), x i ^ 2 * χ x = 0 := by
    intro i
    let α : Fin n →₀ ℕ := Finsupp.single i 2
    have hdeg : α.degree = 2 := by
      rw [← sum_finsupp_eq_degree, Finset.sum_eq_single i]
      · simp [α]
      · intro j _ hji
        simp [α, hji]
      · simp
    have h0 := hχ.moment_eq_zero α (by omega) (by omega)
    have hprod : ∀ x : EuclideanSpace ℝ (Fin n),
        (∏ j : Fin n, x j ^ α j) * χ x = x i ^ 2 * χ x := fun x => by
      have : (∏ j : Fin n, x j ^ α j) = x i ^ 2 := by
        calc (∏ j : Fin n, x j ^ α j) = ∏ j : Fin n, (if j = i then x j ^ 2 else 1) := by
              refine Finset.prod_congr rfl fun j _ => ?_
              by_cases hji : j = i
              · subst hji; simp [α]
              · simp [α, hji]
          _ = x i ^ 2 := by simp
      rw [this]
    simpa only [hprod] using h0
  have hint_sq : ∀ i : Fin n, Integrable (fun x : EuclideanSpace ℝ (Fin n) => x i ^ 2 * χ x) :=
    fun i =>
      (((PiLp.continuous_apply 2 _ i).pow 2).mul
        hχ.contDiff.continuous).integrable_of_hasCompactSupport hχ.hasCompactSupport.mul_left
  have hnorm_zero : ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ 2 * χ x = 0 := by
    have hsq : ∀ x : EuclideanSpace ℝ (Fin n),
        ‖x‖ ^ 2 * χ x = ∑ i : Fin n, x i ^ 2 * χ x := fun x => by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs, Finset.sum_mul]
    simp_rw [hsq]
    rw [integral_finsetSum _ fun i _ => hint_sq i]
    exact Finset.sum_eq_zero fun i _ => hmom2 i
  have hzero_off : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → χ x = 0 := by
    intro x hx0
    by_contra hxne
    have hf_cont : Continuous (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2 * χ y) :=
      (continuous_norm.pow 2).mul hχ.contDiff.continuous
    have hf_supp : HasCompactSupport (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2 * χ y) :=
      hχ.hasCompactSupport.mul_left
    have hf_nn : (0 : EuclideanSpace ℝ (Fin n) → ℝ) ≤ fun y => ‖y‖ ^ 2 * χ y := fun y =>
      mul_nonneg (sq_nonneg _) (hnonneg y)
    have hpos_val : 0 < ‖x‖ ^ 2 * χ x :=
      mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hx0))
        (lt_of_le_of_ne (hnonneg x) (Ne.symm hxne))
    have hpos_int := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume)
      hf_cont hf_supp hf_nn hpos_val.ne'
    linarith
  have hzero_at0 : χ 0 = 0 := by
    let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    let seq : ℕ → EuclideanSpace ℝ (Fin n) := fun k => ((k : ℝ) + 1)⁻¹ • e0
    have htend : Tendsto seq atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa only [← one_div] using tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [seq] using hinv.smul_const e0
    have hval0 : ∀ k : ℕ, χ (seq k) = 0 := fun k => by
      refine hzero_off (seq k) fun hk => ?_
      have he0_ne : e0 ≠ 0 := by
        intro h0
        have := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z ⟨0, hn⟩) h0
        simp [e0] at this
      have hsc : ((k : ℝ) + 1)⁻¹ ≠ 0 := (inv_pos.mpr (by positivity)).ne'
      exact he0_ne ((smul_eq_zero.mp hk).resolve_left hsc)
    have htend_val : Tendsto (fun k : ℕ => χ (seq k)) atTop (𝓝 (χ 0)) :=
      (hχ.contDiff.continuous.tendsto 0).comp htend
    simp_rw [hval0] at htend_val
    exact tendsto_nhds_unique htend_val tendsto_const_nhds
  have hchi0 : χ = 0 := by
    ext x
    by_cases hx : x = 0
    · subst hx; exact hzero_at0
    · exact hzero_off x hx
  have h1 := hχ.integral_eq_one
  simp [hchi0] at h1

/-- Order one is attained by a nonnegative kernel (a normalized radially symmetric bump centered at
`0`). -/
theorem exists_nonneg_isSmoothingKernel_one (n : ℕ) :
    ∃ χ : EuclideanSpace ℝ (Fin n) → ℝ, IsSmoothingKernel 1 χ ∧ ∀ x, 0 ≤ χ x := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let χ : EuclideanSpace ℝ (Fin n) → ℝ := b.normed volume
  refine ⟨χ, ?_, fun x => b.nonneg_normed x⟩
  refine
    { contDiff := b.contDiff_normed
      hasCompactSupport := b.hasCompactSupport_normed
      integral_eq_one := b.integral_normed
      moment_eq_zero := ?_ }
  intro α h1 hle
  have hdeg : α.degree = 1 := le_antisymm hle h1
  have hodd : ∀ x : EuclideanSpace ℝ (Fin n),
      (∏ j : Fin n, (-x) j ^ α j) * χ (-x) = -((∏ j : Fin n, x j ^ α j) * χ x) := by
    intro x
    have hprod : (∏ j : Fin n, (-x) j ^ α j) = -(∏ j : Fin n, x j ^ α j) := by
      have h1' : ∀ j : Fin n, (-x) j ^ α j = (-1 : ℝ) ^ α j * x j ^ α j := fun j => by
        rw [PiLp.neg_apply, ← neg_one_mul (x j), mul_pow]
      simp_rw [h1', Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_finsupp_eq_degree]
      rw [hdeg, pow_one, neg_one_mul]
    rw [hprod, show χ (-x) = χ x from b.normed_neg (μ := volume) x]
    ring
  have hcomp := MeasureTheory.Measure.integral_comp_smul (μ := volume)
    (fun z : EuclideanSpace ℝ (Fin n) => (∏ j : Fin n, z j ^ α j) * χ z) (-1 : ℝ)
  have hneg1 : ∀ z : EuclideanSpace ℝ (Fin n), (-1 : ℝ) • z = -z := fun z => neg_one_smul ℝ z
  simp_rw [hneg1, hodd, integral_neg] at hcomp
  have hone : |((-1 : ℝ) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹| = 1 := by
    rw [abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one]
  rw [hone, one_smul] at hcomp
  linarith

/-- Optional: existence of an order-`N` smoothing kernel whose closed support is contained in
`Metric.closedBall 0 R` for any prescribed radius `0 < R`. -/
theorem exists_isSmoothingKernel_tsupport_subset (n N : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ χ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsSmoothingKernel N χ ∧ tsupport χ ⊆ Metric.closedBall 0 R := by
  obtain ⟨χ₀, hχ₀⟩ := exists_isSmoothingKernel n N
  obtain ⟨M, hM_pos, hM⟩ : ∃ M : ℝ, 0 < M ∧ tsupport χ₀ ⊆ Metric.closedBall 0 M := by
    obtain ⟨M₀, hM₀⟩ := hχ₀.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : _)
    refine ⟨max M₀ 1, by positivity,
      hM₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  let θ : ℝ := M / R
  have hθ : 0 < θ := div_pos hM_pos hR
  refine ⟨fun y => θ ^ n * χ₀ (θ • y), hχ₀.scale hθ, ?_⟩
  refine (tsupport_scale_subset χ₀ hθ).trans ?_
  rintro x ⟨z, hz, rfl⟩
  have hzn : ‖z‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hz
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hθ.le)]
  calc θ⁻¹ * ‖z‖ ≤ θ⁻¹ * M := mul_le_mul_of_nonneg_left hzn (inv_nonneg.mpr hθ.le)
    _ = R := by simp [θ, div_eq_mul_inv]; field_simp

end

end AnalysisBase.Holder
