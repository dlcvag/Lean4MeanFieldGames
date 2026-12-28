/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Holder.ParabolicSpace
import AnalysisBase.Holder.ParabolicInterpolation
import AnalysisBase.Holder.ParabolicSmoothMul
import PDEBase.Parabolic.ParabolicC2HolderMaximum

/-! # Localization, commutator, and patching estimates for parabolic Schauder theory

Provides the localization machinery underlying the global variable-coefficient Schauder estimate
(`PDEBase.Parabolic.SchauderVariableCoefficients`):
* `parabolicOp_mulSeparable_le`: commutator estimate for `parabolicOp` composed with separable
  cutoff multiplication `ParabolicC2HolderSpace.mulSeparable`.
* `parabolic_schauder_local_zero_trace`: coefficient freezing via outer cutoff modification and
  small-oscillation reduction on parabolic cylinders for zero-trace solutions.
* `parabolic_schauder_patching_zero_trace`: patching local cutoff bounds to a global zero-trace
  estimate via `holderWith_of_cutoff`, Ehrling interpolation, and `parabolicC2Holder_sup_bound`.

Sources: O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasilinear
Equations of Parabolic Type* (`Lad`), Chapter IV (no local PDF in `literature/`); D. Gilbarg
and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order* (`GilTru`),
Chapter 6 (Theorem 6.2, pp. 90–94). -/

open MeasureTheory Real Set Filter Topology Metric

open AnalysisBase.Holder

open scoped BoundedContinuousFunction ENNReal NNReal Matrix

noncomputable section

namespace PDEBase.Parabolic

section Helpers

private theorem holderWith_of_cutoff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {α : ℝ≥0} {f : X → Y} {r₀ K₁ M : ℝ} (hr₀ : 0 < r₀) (hK₁_nn : 0 ≤ K₁) (hM_nn : 0 ≤ M)
    (hloc : ∀ x y : X, dist x y ≤ r₀ → dist (f x) (f y) ≤ K₁ * dist x y ^ (α : ℝ))
    (hglob : ∀ x y : X, dist (f x) (f y) ≤ 2 * M) :
    HolderWith (Real.toNNReal (K₁ + (2 / r₀ ^ (α : ℝ)) * M)) α f := by
  have hCnn : 0 ≤ K₁ + (2 / r₀ ^ (α : ℝ)) * M :=
    add_nonneg hK₁_nn (mul_nonneg (div_nonneg zero_le_two (Real.rpow_nonneg hr₀.le _)) hM_nn)
  refine holderOnWith_univ.mp (holderOnWith_of_dist_le fun x _ y _ => ?_)
  rw [Real.coe_toNNReal _ hCnn]
  by_cases hd : dist x y ≤ r₀
  · exact (hloc x y hd).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg (div_nonneg zero_le_two (Real.rpow_nonneg hr₀.le _)) hM_nn))
      (Real.rpow_nonneg dist_nonneg _))
  · have hpow : r₀ ^ (α : ℝ) ≤ dist x y ^ (α : ℝ) :=
      Real.rpow_le_rpow hr₀.le (lt_of_not_ge hd).le α.coe_nonneg
    have hdiv : 2 * M ≤ ((2 / r₀ ^ (α : ℝ)) * M) * dist x y ^ (α : ℝ) := by
      have hp : 0 < r₀ ^ (α : ℝ) := Real.rpow_pos_of_pos hr₀ _
      calc 2 * M = ((2 / r₀ ^ (α : ℝ)) * M) * r₀ ^ (α : ℝ) := by field_simp
        _ ≤ ((2 / r₀ ^ (α : ℝ)) * M) * dist x y ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    exact (hglob x y).trans (hdiv.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hK₁_nn) (Real.rpow_nonneg dist_nonneg _)))

private lemma norm_dirDerivHolderL_le {n : ℕ} {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ : ℝ}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ) (i : Fin n) :
    ‖ParabolicC2HolderSpace.dirDerivHolderL hα (EuclideanSpace.single i 1) u‖ ≤
      ‖ParabolicC2HolderSpace.spaceDerivHolderL hα u‖ := by
  let L : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B => by
    have h1 := B.le_opNorm (EuclideanSpace.single i (1 : ℝ))
    simp only [PiLp.norm_single, norm_one, mul_one] at h1
    exact h1.trans_eq (one_mul _).symm
  exact (norm_holderSpace_postCompCLM_le L _).trans (mul_le_of_le_one_left (norm_nonneg _) hL)

private lemma eq_const_on_ball_derivs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {x x₀ : E} {c r : ℝ} (hdist : ‖x - x₀‖ < r)
    (hconst : ∀ y : E, ‖y - x₀‖ ≤ r → φ y = c) :
    φ x = c ∧ fderiv ℝ φ x = 0 ∧ fderiv ℝ (fderiv ℝ φ) x = 0 := by
  have hx_mem : x ∈ Metric.ball x₀ r := by rw [Metric.mem_ball, dist_eq_norm]; exact hdist
  have hev : φ =ᶠ[𝓝 x] fun _ => c :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx_mem) fun y hy =>
      hconst y (by rw [Metric.mem_ball, dist_eq_norm] at hy; exact hy.le)
  have h1 : fderiv ℝ φ x = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply c
  have hev1 : fderiv ℝ φ =ᶠ[𝓝 x] fun _ => (0 : E →L[ℝ] ℝ) := by
    filter_upwards [hev.eventually_nhds] with y hy
    have hy' : φ =ᶠ[𝓝 y] fun _ => c := hy
    rw [hy'.fderiv_eq]
    exact fderiv_const_apply c
  have h2 : fderiv ℝ (fderiv ℝ φ) x = 0 := by
    rw [hev1.fderiv_eq]; exact fderiv_const_apply (0 : E →L[ℝ] ℝ)
  exact ⟨hev.eq_of_nhds, h1, h2⟩

private lemma eq_const_on_interval_deriv {ψ : ℝ → ℝ} {t s₀ c r : ℝ} (hdist : |t - s₀| < r)
    (hconst : ∀ y : ℝ, |y - s₀| ≤ r → ψ y = c) : ψ t = c ∧ deriv ψ t = 0 := by
  have ht_mem : t ∈ Metric.ball s₀ r := by rw [Metric.mem_ball, Real.dist_eq]; exact hdist
  have hev : ψ =ᶠ[𝓝 t] fun _ => c :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds ht_mem) fun y hy =>
      hconst y (by rw [Metric.mem_ball, Real.dist_eq] at hy; exact hy.le)
  exact ⟨hev.eq_of_nhds, by rw [hev.deriv_eq, deriv_const]⟩

private lemma quadratic_upper_bound_entry {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hM : ∀ i j : Fin n, |M i j| ≤ K) (ξ : EuclideanSpace ℝ (Fin n)) :
    dotProduct ξ.ofLp (M *ᵥ ξ.ofLp) ≤ ((n : ℝ) * K) * ‖ξ‖ ^ 2 := by
  have hnorm : ‖ξ‖ ^ 2 = ∑ i : Fin n, |ξ.ofLp i| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => |ξ.ofLp i|)
  rw [Finset.card_fin, ← hnorm] at hcs
  have hterm : dotProduct ξ.ofLp (M *ᵥ ξ.ofLp) ≤ K * (∑ i : Fin n, |ξ.ofLp i|) ^ 2 := by
    rw [dotProduct]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    have hle : ∑ i : Fin n, ∑ j : Fin n, ξ.ofLp i * (M i j * ξ.ofLp j) ≤
        ∑ i : Fin n, ∑ j : Fin n, K * (|ξ.ofLp i| * |ξ.ofLp j|) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have habs : ξ.ofLp i * (M i j * ξ.ofLp j) ≤ |M i j| * (|ξ.ofLp i| * |ξ.ofLp j|) :=
        (le_abs_self _).trans (by rw [abs_mul, abs_mul]; exact le_of_eq (by ring))
      exact habs.trans (mul_le_mul_of_nonneg_right (hM i j) (by positivity))
    refine hle.trans_eq ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  calc dotProduct ξ.ofLp (M *ᵥ ξ.ofLp) ≤ K * (∑ i : Fin n, |ξ.ofLp i|) ^ 2 := hterm
    _ ≤ K * ((n : ℝ) * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_left hcs hK
    _ = ((n : ℝ) * K) * ‖ξ‖ ^ 2 := by ring

end Helpers

section Commutator

/-- **Commutator bound for `parabolicOp` under separable cutoff multiplication:**
`‖P (ζ v)‖ ≤ (1 + 2 n² K₀ + n K₀) (5 M)² (‖P v‖ + ‖Dv‖_{α,α/2} + ‖v‖_{α,α/2})`. -/
theorem parabolicOp_mulSeparable_le {n : ℕ} {α : ℝ≥0} (hα : α ≤ 1)
    {t₀ t₁ M K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 3 φ)
    (hφ_bd : ∀ k ≤ 3, ∀ x, ‖iteratedFDeriv ℝ k φ x‖ ≤ M)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψ_bd : ∀ k ≤ 2, ∀ t, |iteratedDeriv k ψ t| ≤ M)
    {a : Fin n → Fin n → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ}
    {b : Fin n → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ}
    {c : ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ}
    (ha : ∀ i j, ‖a i j‖ ≤ K₀) (hb : ∀ i, ‖b i‖ ≤ K₀)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ) :
    ‖ParabolicC2HolderSpace.parabolicOp hα a b c
        (ParabolicC2HolderSpace.mulSeparable hα hφ hφ_bd hψ hψ_bd v)‖ ≤
      (1 + 2 * (n : ℝ) ^ 2 * K₀ + (n : ℝ) * K₀) * (5 * M) ^ 2 *
        (‖ParabolicC2HolderSpace.parabolicOp hα a b c v‖ +
          ‖ParabolicC2HolderSpace.spaceDerivHolderL hα v‖ +
          ‖ParabolicC2HolderSpace.valueHolderL hα v‖) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hM : 0 ≤ M := (abs_nonneg (φ 0)).trans (by
    simpa only [← Real.norm_eq_abs, ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := φ)] using
      hφ_bd 0 (by norm_num) 0)
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ_d1 : ContDiff ℝ 2 (fderiv ℝ φ) := hφ.fderiv_right (m := 2) (by norm_num)
  have hφ_d1_diff : Differentiable ℝ (fderiv ℝ φ) := hφ_d1.differentiable (by norm_num)
  have hφ_d2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ φ)) := hφ_d1.fderiv_right (m := 1) (by norm_num)
  have hφ_d2_diff : Differentiable ℝ (fderiv ℝ (fderiv ℝ φ)) := hφ_d2.differentiable (by norm_num)
  have hψ_diff : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hψ2 : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) ψ := by simpa using hψ
  have hψ_d1 : ContDiff ℝ (1 : ℕ) (deriv ψ) := (contDiff_succ_iff_deriv.mp hψ2).2.2
  have hψ_d1_diff : Differentiable ℝ (deriv ψ) := hψ_d1.differentiable (by norm_num)
  let e2Equiv (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
      (E →L[ℝ] E →L[ℝ] F) ≃ₗᵢ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) F :=
    (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] F)).symm.trans
      (continuousMultilinearCurryRightEquiv' ℝ 1 E F).symm
  have hφ0_bd : ∀ x, |φ x| ≤ M := fun x => by
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := φ) (x := x)]
    exact hφ_bd 0 (by norm_num) x
  have hφ1_bd : ∀ x, ‖fderiv ℝ φ x‖ ≤ M := fun x => by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (f := φ) (x := x)]
    exact hφ_bd 1 (by norm_num) x
  have hφ2_bd : ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ M := fun x => by
    have h1 := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := φ) (n := 1) (x := x)
    have h2 : iteratedFDeriv ℝ 1 (fderiv ℝ φ) x =
        (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] ℝ)).symm (fderiv ℝ (fderiv ℝ φ) x) := by
      ext w; rw [iteratedFDeriv_one_apply, continuousMultilinearCurryFin1_symm_apply]
    have h3 : iteratedFDeriv ℝ 2 φ x = e2Equiv ℝ (fderiv ℝ (fderiv ℝ φ) x) := by
      rw [h1, Function.comp_apply, h2]; rfl
    rw [← (e2Equiv ℝ).norm_map, ← h3]
    exact hφ_bd 2 (by norm_num) x
  have hφ3_bd : ∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x‖ ≤ M := fun x => by
    have h1 := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := φ) (n := 2) (x := x)
    have h2 : iteratedFDeriv ℝ 2 (fderiv ℝ φ) x =
        e2Equiv (E →L[ℝ] ℝ) (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x) := by
      have ha1 := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := fderiv ℝ φ) (n := 1) (x := x)
      have ha2 : iteratedFDeriv ℝ 1 (fderiv ℝ (fderiv ℝ φ)) x =
          (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] E →L[ℝ] ℝ)).symm
            (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x) := by
        ext w; rw [iteratedFDeriv_one_apply, continuousMultilinearCurryFin1_symm_apply]
      rw [ha1, Function.comp_apply, ha2]; rfl
    have h3 := hφ_bd 3 (le_refl 3) x
    rw [show (3 : ℕ) = 2 + 1 from rfl, h1, Function.comp_apply,
      LinearIsometryEquiv.norm_map, h2, (e2Equiv (E →L[ℝ] ℝ)).norm_map] at h3
    exact h3
  have hψ0_bd : ∀ t, |ψ t| ≤ M := fun t => by
    simpa only [iteratedDeriv_zero] using hψ_bd 0 (by norm_num) t
  have hψ1_bd : ∀ t, |deriv ψ t| ≤ M := fun t => by
    simpa only [iteratedDeriv_one] using hψ_bd 1 (by norm_num) t
  have hψ2_bd : ∀ t, |deriv (deriv ψ) t| ≤ M := fun t => by
    have h := hψ_bd 2 (le_refl 2) t
    rwa [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h
  obtain ⟨φ_H, hφ_H_eq, hφ_H_norm⟩ := exists_parabolicHolderSpace_of_lipschitz hα (t₀ := t₀)
    (t₁ := t₁) (M := M) (φ := fun q : E × ℝ => φ q.1)
    (fun x _ => by rw [Real.norm_eq_abs]; exact hφ0_bd x)
    (fun x y _ => convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hφ_diff z) (fun z _ => hφ1_bd z) (Set.mem_univ y) (Set.mem_univ x))
    (fun _ _ _ => by simp only [sub_self, norm_zero]; exact mul_nonneg hM (abs_nonneg _))
  obtain ⟨ψ_H, hψ_H_eq, hψ_H_norm⟩ := exists_parabolicHolderSpace_of_lipschitz hα (t₀ := t₀)
    (t₁ := t₁) (M := M) (φ := fun q : E × ℝ => ψ q.2)
    (fun _ t => by rw [Real.norm_eq_abs]; exact hψ0_bd t)
    (fun _ _ _ => by simp only [sub_self, norm_zero]; exact mul_nonneg hM (norm_nonneg _))
    (fun _ t s => convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ _ => (hψ_diff τ).hasDerivAt.hasDerivWithinAt)
      (fun τ _ => by rw [Real.norm_eq_abs]; exact hψ1_bd τ) (Set.mem_univ s) (Set.mem_univ t))
  obtain ⟨ψ'_H, hψ'_H_eq, hψ'_H_norm⟩ := exists_parabolicHolderSpace_of_lipschitz hα (t₀ := t₀)
    (t₁ := t₁) (M := M) (φ := fun q : E × ℝ => deriv ψ q.2)
    (fun _ t => by rw [Real.norm_eq_abs]; exact hψ1_bd t)
    (fun _ _ _ => by simp only [sub_self, norm_zero]; exact mul_nonneg hM (norm_nonneg _))
    (fun _ t s => convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ _ => (hψ_d1_diff τ).hasDerivAt.hasDerivWithinAt)
      (fun τ _ => by rw [Real.norm_eq_abs]; exact hψ2_bd τ) (Set.mem_univ s) (Set.mem_univ t))
  have hDφ : ∀ i : Fin n, ∃ g : ParabolicHolderSpace α E t₀ t₁ ℝ,
      (∀ p, g p = fderiv ℝ φ p.space (EuclideanSpace.single i 1)) ∧ ‖g‖ ≤ 5 * M := fun i =>
    exists_parabolicHolderSpace_of_lipschitz hα (t₀ := t₀) (t₁ := t₁) (M := M)
      (φ := fun q : E × ℝ => fderiv ℝ φ q.1 (EuclideanSpace.single i 1))
      (fun x _ => by
        rw [Real.norm_eq_abs]
        have h1 := (fderiv ℝ φ x).le_opNorm (EuclideanSpace.single i (1 : ℝ))
        simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h1
        exact h1.trans (hφ1_bd x))
      (fun x y _ => by
        rw [Real.norm_eq_abs, ← Real.norm_eq_abs, ← sub_apply]
        have hm := convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ => hφ_d1_diff z) (fun z _ => hφ2_bd z) (Set.mem_univ y) (Set.mem_univ x)
        have h1 := (fderiv ℝ φ x - fderiv ℝ φ y).le_opNorm (EuclideanSpace.single i (1 : ℝ))
        simp only [PiLp.norm_single, norm_one, mul_one] at h1
        exact h1.trans hm)
      (fun _ _ _ => by simp only [sub_self, norm_zero]; exact mul_nonneg hM (abs_nonneg _))
  choose Dφ_H hDφ_H_eq hDφ_H_norm using hDφ
  have hD2φ : ∀ i j : Fin n, ∃ g : ParabolicHolderSpace α E t₀ t₁ ℝ,
      (∀ p, g p = fderiv ℝ (fderiv ℝ φ) p.space (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) ∧ ‖g‖ ≤ 5 * M := fun i j =>
    exists_parabolicHolderSpace_of_lipschitz hα (t₀ := t₀) (t₁ := t₁) (M := M)
      (φ := fun q : E × ℝ =>
        fderiv ℝ (fderiv ℝ φ) q.1 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (fun x _ => by
        rw [Real.norm_eq_abs]
        have h1 := (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1)).le_opNorm
          (EuclideanSpace.single j (1 : ℝ))
        have h2 := (fderiv ℝ (fderiv ℝ φ) x).le_opNorm (EuclideanSpace.single i (1 : ℝ))
        simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h1 h2
        exact h1.trans (h2.trans (hφ2_bd x)))
      (fun x y _ => by
        rw [Real.norm_eq_abs, ← Real.norm_eq_abs]
        have hm := convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ => hφ_d2_diff z) (fun z _ => hφ3_bd z) (Set.mem_univ y) (Set.mem_univ x)
        have h1 := ((fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y)
          (EuclideanSpace.single i 1)).le_opNorm (EuclideanSpace.single j (1 : ℝ))
        have h2 := (fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y).le_opNorm
          (EuclideanSpace.single i (1 : ℝ))
        simp only [sub_apply, PiLp.norm_single, norm_one, mul_one] at h1 h2
        exact h1.trans (h2.trans hm))
      (fun _ _ _ => by simp only [sub_self, norm_zero]; exact mul_nonneg hM (abs_nonneg _))
  choose D2φ_H hD2φ_H_eq hD2φ_H_norm using hD2φ
  let v0 := ParabolicC2HolderSpace.valueHolderL hα v
  let v1 := fun j : Fin n => ParabolicC2HolderSpace.dirDerivHolderL hα (EuclideanSpace.single j 1) v
  let P := ParabolicC2HolderSpace.parabolicOp hα a b c
  let ζ := ParabolicHolderSpace.mulLeftL φ_H (ParabolicHolderSpace.mulLeftL ψ_H (P v))
  let Tψ' := ParabolicHolderSpace.mulLeftL φ_H (ParabolicHolderSpace.mulLeftL ψ'_H v0)
  let Tgrad := ∑ i : Fin n, ∑ j : Fin n, ParabolicHolderSpace.mulLeftL (a i j)
    (ParabolicHolderSpace.mulLeftL ψ_H
      (ParabolicHolderSpace.mulLeftL (Dφ_H i) (v1 j) +
        ParabolicHolderSpace.mulLeftL (Dφ_H j) (v1 i)))
  let Thessa := ∑ i : Fin n, ∑ j : Fin n, ParabolicHolderSpace.mulLeftL (a i j)
    (ParabolicHolderSpace.mulLeftL ψ_H (ParabolicHolderSpace.mulLeftL (D2φ_H i j) v0))
  let Tb := ∑ i : Fin n, ParabolicHolderSpace.mulLeftL (b i)
    (ParabolicHolderSpace.mulLeftL ψ_H (ParabolicHolderSpace.mulLeftL (Dφ_H i) v0))
  let R : ParabolicHolderSpace α E t₀ t₁ ℝ := ζ + Tψ' - Tgrad - Thessa - Tb
  have hR_eq : P (ParabolicC2HolderSpace.mulSeparable hα hφ hφ_bd hψ hψ_bd v) = R := by
    refine holderSpace_ext fun p => ?_
    simp only [P, ParabolicC2HolderSpace.parabolicOp_apply,
      ParabolicC2HolderSpace.mulSeparable_dt, ParabolicC2HolderSpace.mulSeparable_hess,
      ParabolicC2HolderSpace.mulSeparable_grad, ParabolicC2HolderSpace.mulSeparable_val]
    have hsm : ∀ (s : ℝ) (f : E →L[ℝ] ℝ) (w : E), (s • f) w = s * f w := fun _ _ _ => rfl
    have had : ∀ (f g : E →L[ℝ] ℝ) (w : E), (f + g) w = f w + g w := fun _ _ _ => rfl
    simp only [hsm, had]
    have hRp : R p = φ p.space * (ψ p.time.1 * (v.dt p -
          ∑ i : Fin n, ∑ j : Fin n, a i j p * v.hess p
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          ∑ i : Fin n, b i p * v.grad p (EuclideanSpace.single i 1) - c p * v.val p)) +
        φ p.space * (deriv ψ p.time.1 * v.val p) -
        ∑ i : Fin n, ∑ j : Fin n, a i j p * (ψ p.time.1 * (
          fderiv ℝ φ p.space (EuclideanSpace.single i 1) * v.grad p (EuclideanSpace.single j 1) +
          fderiv ℝ φ p.space (EuclideanSpace.single j 1) * v.grad p (EuclideanSpace.single i 1))) -
        ∑ i : Fin n, ∑ j : Fin n, a i j p * (ψ p.time.1 *
          (fderiv ℝ (fderiv ℝ φ) p.space (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) * v.val p)) -
        ∑ i : Fin n, b i p * (ψ p.time.1 *
          (fderiv ℝ φ p.space (EuclideanSpace.single i 1) * v.val p)) := by
      have hsum : ∀ {ι : Type} (s : Finset ι)
          (F : ι → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ),
          (∑ k ∈ s, F k) p = ∑ k ∈ s, F k p := fun s F => by
        induction s using Finset.cons_induction with
        | empty => rfl
        | cons k s hk ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
      have hζp : ζ p = φ p.space * (ψ p.time.1 * P v p) := by
        change φ_H p * (ψ_H p * P v p) = _; rw [hφ_H_eq p, hψ_H_eq p]
      have hTψp : Tψ' p = φ p.space * (deriv ψ p.time.1 * v.val p) := by
        change φ_H p * (ψ'_H p * v0 p) = _; rw [hφ_H_eq p, hψ'_H_eq p]; rfl
      have hTgradp : Tgrad p = ∑ i : Fin n, ∑ j : Fin n, a i j p * (ψ p.time.1 * (
          fderiv ℝ φ p.space (EuclideanSpace.single i 1) * v.grad p (EuclideanSpace.single j 1) +
          fderiv ℝ φ p.space (EuclideanSpace.single j 1) *
            v.grad p (EuclideanSpace.single i 1))) := by
        simp only [Tgrad, hsum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        change a i j p * (ψ_H p * (Dφ_H i p * v1 j p + Dφ_H j p * v1 i p)) = _
        rw [hψ_H_eq p, hDφ_H_eq i p, hDφ_H_eq j p]; rfl
      have hThessap : Thessa p = ∑ i : Fin n, ∑ j : Fin n, a i j p * (ψ p.time.1 *
          (fderiv ℝ (fderiv ℝ φ) p.space (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) * v.val p)) := by
        simp only [Thessa, hsum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        change a i j p * (ψ_H p * (D2φ_H i j p * v0 p)) = _
        rw [hψ_H_eq p, hD2φ_H_eq i j p]; rfl
      have hTbp : Tb p = ∑ i : Fin n, b i p * (ψ p.time.1 *
          (fderiv ℝ φ p.space (EuclideanSpace.single i 1) * v.val p)) := by
        simp only [Tb, hsum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change b i p * (ψ_H p * (Dφ_H i p * v0 p)) = _
        rw [hψ_H_eq p, hDφ_H_eq i p]; rfl
      change ζ p + Tψ' p - Tgrad p - Thessa p - Tb p = _
      rw [hζp, hTψp, hTgradp, hThessap, hTbp]
      simp only [P, ParabolicC2HolderSpace.parabolicOp_apply]
    rw [hRp]
    have hmul_sum1 : ∀ i : Fin n,
        φ p.space * (ψ p.time.1 * (b i p * v.grad p (EuclideanSpace.single i 1))) =
        b i p * (ψ p.time.1 * (φ p.space * v.grad p (EuclideanSpace.single i 1))) :=
      fun i => by ring
    have hmul_sum2 : ∀ i j : Fin n,
        φ p.space * (ψ p.time.1 * (a i j p * v.hess p (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1))) =
        a i j p * (ψ p.time.1 * (φ p.space * v.hess p (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1))) := fun i j => by ring
    simp_rw [mul_sub, Finset.mul_sum, mul_add]
    simp_rw [hmul_sum1, hmul_sum2, Finset.sum_add_distrib]
    have hc1 : ∀ i j : Fin n,
        v.grad p (EuclideanSpace.single i 1) * fderiv ℝ φ p.space (EuclideanSpace.single j 1) =
        fderiv ℝ φ p.space (EuclideanSpace.single j 1) * v.grad p (EuclideanSpace.single i 1) :=
      fun _ _ => mul_comm _ _
    have hc2 : ∀ i j : Fin n,
        v.val p * fderiv ℝ (fderiv ℝ φ) p.space (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) =
        fderiv ℝ (fderiv ℝ φ) p.space (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) * v.val p := fun _ _ => mul_comm _ _
    have hc3 : ∀ i : Fin n,
        v.val p * fderiv ℝ φ p.space (EuclideanSpace.single i 1) =
        fderiv ℝ φ p.space (EuclideanSpace.single i 1) * v.val p := fun _ => mul_comm _ _
    simp_rw [hc1, hc2, hc3]; ring
  have hζ_norm : ‖ζ‖ ≤ (5 * M) ^ 2 * ‖P v‖ :=
    (ParabolicHolderSpace.norm_mulLeftL_le _ _).trans
      ((mul_le_mul hφ_H_norm ((ParabolicHolderSpace.norm_mulLeftL_le _ _).trans
        (mul_le_mul hψ_H_norm le_rfl (norm_nonneg _) (by positivity))) (norm_nonneg _)
        (by positivity)).trans_eq (by ring))
  have hTψ'_norm : ‖Tψ'‖ ≤ (5 * M) ^ 2 * ‖v0‖ :=
    (ParabolicHolderSpace.norm_mulLeftL_le _ _).trans
      ((mul_le_mul hφ_H_norm ((ParabolicHolderSpace.norm_mulLeftL_le _ _).trans
        (mul_le_mul hψ'_H_norm le_rfl (norm_nonneg _) (by positivity))) (norm_nonneg _)
        (by positivity)).trans_eq (by ring))
  have hTgrad_norm : ‖Tgrad‖ ≤ 2 * (n : ℝ) ^ 2 * K₀ * (5 * M) ^ 2 *
      ‖ParabolicC2HolderSpace.spaceDerivHolderL hα v‖ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin n, ‖∑ j : Fin n, _‖
        ≤ ∑ i : Fin n, ∑ j : Fin n, K₀ * (5 * M * (5 * M *
            ‖ParabolicC2HolderSpace.spaceDerivHolderL hα v‖ +
            5 * M * ‖ParabolicC2HolderSpace.spaceDerivHolderL hα v‖)) := by
          refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ => ?_)
          refine (ParabolicHolderSpace.norm_mulLeftL_le _ _).trans (mul_le_mul (ha i j) ?_
            (norm_nonneg _) hK₀)
          refine (ParabolicHolderSpace.norm_mulLeftL_le _ _).trans (mul_le_mul hψ_H_norm ?_
            (norm_nonneg _) (by positivity))
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · exact (ParabolicHolderSpace.norm_mulLeftL_le _ _).trans
              (mul_le_mul (hDφ_H_norm i) (norm_dirDerivHolderL_le hα v j)
                (norm_nonneg _) (by positivity))
          · exact (ParabolicHolderSpace.norm_mulLeftL_le _ _).trans
              (mul_le_mul (hDφ_H_norm j) (norm_dirDerivHolderL_le hα v i)
                (norm_nonneg _) (by positivity))
      _ = 2 * (n : ℝ) ^ 2 * K₀ * (5 * M) ^ 2 *
            ‖ParabolicC2HolderSpace.spaceDerivHolderL hα v‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hThessa_norm : ‖Thessa‖ ≤ (n : ℝ) ^ 2 * K₀ * (5 * M) ^ 2 * ‖v0‖ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin n, ‖∑ j : Fin n, _‖
        ≤ ∑ i : Fin n, ∑ j : Fin n, K₀ * (5 * M * (5 * M * ‖v0‖)) := by
          refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ => ?_)
          refine (ParabolicHolderSpace.norm_mulLeftL_le _ _).trans (mul_le_mul (ha i j) ?_
            (norm_nonneg _) hK₀)
          refine (ParabolicHolderSpace.norm_mulLeftL_le _ _).trans (mul_le_mul hψ_H_norm ?_
            (norm_nonneg _) (by positivity))
          exact (ParabolicHolderSpace.norm_mulLeftL_le _ _).trans
            (mul_le_mul (hD2φ_H_norm i j) le_rfl (norm_nonneg _) (by positivity))
      _ = (n : ℝ) ^ 2 * K₀ * (5 * M) ^ 2 * ‖v0‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hTb_norm : ‖Tb‖ ≤ (n : ℝ) * K₀ * (5 * M) ^ 2 * ‖v0‖ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin n, ‖_‖
        ≤ ∑ i : Fin n, K₀ * (5 * M * (5 * M * ‖v0‖)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (ParabolicHolderSpace.norm_mulLeftL_le _ _).trans (mul_le_mul (hb i) ?_
            (norm_nonneg _) hK₀)
          refine (ParabolicHolderSpace.norm_mulLeftL_le _ _).trans (mul_le_mul hψ_H_norm ?_
            (norm_nonneg _) (by positivity))
          exact (ParabolicHolderSpace.norm_mulLeftL_le _ _).trans
            (mul_le_mul (hDφ_H_norm i) le_rfl (norm_nonneg _) (by positivity))
      _ = (n : ℝ) * K₀ * (5 * M) ^ 2 * ‖v0‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hR_eq]
  have hR_tri : ‖R‖ ≤ ‖ζ‖ + ‖Tψ'‖ + ‖Tgrad‖ + ‖Thessa‖ + ‖Tb‖ := by
    dsimp only [R]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
  calc ‖R‖ ≤ (5 * M) ^ 2 * ‖P v‖ + (5 * M) ^ 2 * ‖v0‖ +
          2 * (n : ℝ) ^ 2 * K₀ * (5 * M) ^ 2 * ‖ParabolicC2HolderSpace.spaceDerivHolderL hα v‖ +
          (n : ℝ) ^ 2 * K₀ * (5 * M) ^ 2 * ‖v0‖ + (n : ℝ) * K₀ * (5 * M) ^ 2 * ‖v0‖ := by
        linarith [hR_tri, hζ_norm, hTψ'_norm, hTgrad_norm, hThessa_norm, hTb_norm]
    _ = (5 * M) ^ 2 * (‖P v‖ + 2 * (n : ℝ) ^ 2 * K₀ *
          ‖ParabolicC2HolderSpace.spaceDerivHolderL hα v‖ +
          (1 + (n : ℝ) ^ 2 * K₀ + (n : ℝ) * K₀) * ‖v0‖) := by ring
    _ ≤ (5 * M) ^ 2 * ((1 + 2 * (n : ℝ) ^ 2 * K₀ + (n : ℝ) * K₀) *
          (‖P v‖ + ‖ParabolicC2HolderSpace.spaceDerivHolderL hα v‖ + ‖v0‖)) := by
        have := norm_nonneg (P v)
        have := norm_nonneg (ParabolicC2HolderSpace.spaceDerivHolderL hα v)
        have := norm_nonneg v0; have : 0 ≤ (n : ℝ) ^ 2 * K₀ := by positivity
        have : 0 ≤ (n : ℝ) * K₀ := by positivity
        gcongr; nlinarith
    _ = (1 + 2 * (n : ℝ) ^ 2 * K₀ + (n : ℝ) * K₀) * (5 * M) ^ 2 *
          (‖P v‖ + ‖ParabolicC2HolderSpace.spaceDerivHolderL hα v‖ + ‖v0‖) := by ring

end Commutator

section LocalAndPatching

/-- **Local parabolic Schauder cutoff estimate for zero-trace elements:** given radius `r > 0`
and a small-oscillation constant `δ > 0` with `K₀ * (8 * r)^α ≤ δ`, produces a uniform constant
`C_loc ≥ 0` and a family of separable cutoffs `ζ_z = 1` on `B(z, 2r) × [s - 2r², s + 2r²]`
estimating `‖ζ_z v‖` uniformly in `z, t₀, t₁, a, b, c, v`. -/
theorem parabolic_schauder_local_zero_trace {n : ℕ} {α : ℝ≥0} (hα : α ≤ 1)
    {lam K₀ δ T_max : ℝ} (hK₀ : 0 ≤ K₀) (hδ : 0 < δ)
    (hsmall : ∀ K : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
        ∀ {A₀ : Matrix (Fin n) (Fin n) ℝ}, A₀.IsSymm →
          (∀ ξ : EuclideanSpace ℝ (Fin n),
            lam * ‖ξ‖ ^ 2 ≤ dotProduct ξ.ofLp (A₀ *ᵥ ξ.ofLp)) →
          (∀ ξ : EuclideanSpace ℝ (Fin n),
            dotProduct ξ.ofLp (A₀ *ᵥ ξ.ofLp) ≤ ((n : ℝ) * K₀) * ‖ξ‖ ^ 2) →
          ∀ {a : Fin n → Fin n → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ}
            {b : Fin n → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ}
            {c : ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ},
            (∀ i j p, |a i j p - A₀ i j| ≤ δ) →
            (∀ i j, ‖a i j‖ ≤ K) → (∀ i, ‖b i‖ ≤ K) → ‖c‖ ≤ K →
            ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ,
              ‖u‖ ≤ C * (‖ParabolicC2HolderSpace.parabolicOp hα a b c u‖ +
                ‖ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u‖ + ‖u.val‖))
    {r : ℝ} (hr_pos : 0 < r) (hr_le_one : r ≤ 1) (hr_osc : K₀ * (8 * r) ^ (α : ℝ) ≤ δ) :
    ∃ (M_r C_loc : ℝ), 0 ≤ M_r ∧ 0 ≤ C_loc ∧
      ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
        ∀ {a : Fin n → Fin n → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ}
          {b : Fin n → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ}
          {c : ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ},
          (∀ i j p, a i j p = a j i p) →
          (∀ (p : ParabolicSlab (EuclideanSpace ℝ (Fin n)) t₀ t₁)
            (ξ : EuclideanSpace ℝ (Fin n)),
            lam * ‖ξ‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, a i j p * ξ i * ξ j) →
          (∀ i j, ‖a i j‖ ≤ K₀) → (∀ i, ‖b i‖ ≤ K₀) → ‖c‖ ≤ K₀ →
          ∀ (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ),
            ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ v = 0 →
            ∀ z : ParabolicSlab (EuclideanSpace ℝ (Fin n)) t₀ t₁,
              ∃ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (hφ : ContDiff ℝ 3 φ)
                (hφ_bd : ∀ k ≤ 3, ∀ x, ‖iteratedFDeriv ℝ k φ x‖ ≤ M_r)
                (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 2 ψ)
                (hψ_bd : ∀ k ≤ 2, ∀ t, |iteratedDeriv k ψ t| ≤ M_r),
                (∀ x, ‖x - z.space‖ ≤ 2 * r → φ x = 1) ∧
                (∀ t, |t - z.time.1| ≤ 2 * r ^ 2 → ψ t = 1) ∧
                ‖ParabolicC2HolderSpace.mulSeparable hα hφ hφ_bd hψ hψ_bd v‖ ≤
                  C_loc * (‖ParabolicC2HolderSpace.parabolicOp hα a b c v‖ +
                    ‖ParabolicC2HolderSpace.spaceDerivHolderL hα v‖ +
                    ‖ParabolicC2HolderSpace.valueHolderL hα v‖ + ‖v.val‖) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨M₁, hM₁_nn, hcut_φ⟩ := exists_contDiff_cutoff_bounds E (rIn := 2) (rOut := 3)
    (by norm_num) (by norm_num) 3
  obtain ⟨M₂, hM₂_nn, hcut_ψ⟩ := exists_contDiff_cutoff_bounds ℝ (rIn := 2) (rOut := 3)
    (by norm_num) (by norm_num) 2
  obtain ⟨M₃, hM₃_nn, hcut_φtilde⟩ := exists_contDiff_cutoff_bounds E (rIn := 4) (rOut := 5)
    (by norm_num) (by norm_num) 1
  obtain ⟨M₄, hM₄_nn, hcut_ψtilde⟩ := exists_contDiff_cutoff_bounds ℝ (rIn := 4) (rOut := 5)
    (by norm_num) (by norm_num) 1
  let M_r : ℝ := max M₁ M₂ * (r⁻¹) ^ 4
  have hM_r_nn : 0 ≤ M_r := by positivity
  let M_η : ℝ := max 1 (max (M₃ * r⁻¹) (M₄ * (r ^ 2)⁻¹))
  have hM_η_nn : 0 ≤ M_η := by positivity
  let K_tilde : ℝ := (1 + 10 * M_η) * K₀
  obtain ⟨C_small, hC_small_nn, hC_small⟩ := hsmall K_tilde
  let C_comm : ℝ := (1 + 2 * (n : ℝ) ^ 2 * K₀ + (n : ℝ) * K₀) * (5 * M_r) ^ 2
  have hC_comm_nn : 0 ≤ C_comm := by positivity
  let C_loc : ℝ := C_small * (max 1 C_comm)
  have hC_loc_nn : 0 ≤ C_loc := by positivity
  have hr_inv_ge : 1 ≤ r⁻¹ := (one_le_inv₀ hr_pos).mpr hr_le_one
  refine ⟨M_r, C_loc, hM_r_nn, hC_loc_nn, fun {t₀ t₁} ht htmax {a b c} ha_symm hlam_a
      ha_K₀ hb_K₀ hc_K₀ v hv0 z => ?_⟩
  let P := ParabolicC2HolderSpace.parabolicOp hα a b c
  obtain ⟨φ, hφ_cd, hφ_range, hφ_1, hφ_0, hφ_der⟩ := hcut_φ z.space hr_pos
  obtain ⟨ψ, hψ_cd, hψ_range, hψ_1, hψ_0, hψ_der⟩ := hcut_ψ z.time.1 (sq_pos_of_pos hr_pos)
  obtain ⟨φt, hφt_cd, hφt_range, hφt_1, hφt_0, hφt_der⟩ := hcut_φtilde z.space hr_pos
  obtain ⟨ψt, hψt_cd, hψt_range, hψt_1, hψt_0, hψt_der⟩ :=
    hcut_ψtilde z.time.1 (sq_pos_of_pos hr_pos)
  have hφ : ContDiff ℝ (3 : ℕ) φ :=
    hφ_cd.of_le (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))
  have hψ : ContDiff ℝ (2 : ℕ) ψ :=
    hψ_cd.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hφ_bd : ∀ k ≤ 3, ∀ x, ‖iteratedFDeriv ℝ k φ x‖ ≤ M_r := fun k hk x => by
    have hp : (r⁻¹) ^ k ≤ (r⁻¹) ^ 4 := pow_le_pow_right₀ hr_inv_ge (by omega)
    exact (hφ_der k hk x).trans (mul_le_mul (le_max_left M₁ M₂) hp (by positivity) (by positivity))
  have hψ_bd : ∀ k ≤ 2, ∀ t, |iteratedDeriv k ψ t| ≤ M_r := fun k hk t => by
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have heq : ((r ^ 2)⁻¹) ^ k = (r⁻¹) ^ (2 * k) := by field_simp; ring
    have hp : ((r ^ 2)⁻¹) ^ k ≤ (r⁻¹) ^ 4 := by
      calc ((r ^ 2)⁻¹) ^ k = (r⁻¹) ^ (2 * k) := heq
        _ ≤ (r⁻¹) ^ 4 := pow_le_pow_right₀ hr_inv_ge (by omega)
    exact (hψ_der k hk t).trans (mul_le_mul (le_max_right M₁ M₂) hp (by positivity) (by positivity))
  have hφt_diff : Differentiable ℝ φt :=
    (hφt_cd.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).differentiable (by norm_num)
  have hψt_diff : Differentiable ℝ ψt :=
    (hψt_cd.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).differentiable (by norm_num)
  have hφt1_bd : ∀ x, ‖fderiv ℝ φt x‖ ≤ M₃ * r⁻¹ := fun x => by
    simpa only [norm_iteratedFDeriv_one, pow_one] using hφt_der 1 (le_refl 1) x
  have hψt1_bd : ∀ t, |deriv ψt t| ≤ M₄ * (r ^ 2)⁻¹ := fun t => by
    simpa only [← Real.norm_eq_abs, ← iteratedDeriv_one,
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, pow_one] using hψt_der 1 (le_refl 1) t
  obtain ⟨η_H, hη_H_eq, hη_H_norm⟩ := exists_parabolicHolderSpace_of_lipschitz hα
    (t₀ := t₀) (t₁ := t₁) (M := M_η) (φ := fun q : E × ℝ => φt q.1 * ψt q.2)
    (fun x t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφt_range x).1,
        abs_of_nonneg (hψt_range t).1]
      have h11 : φt x * ψt t ≤ 1 * 1 := mul_le_mul (hφt_range x).2 (hψt_range t).2
        (hψt_range t).1 zero_le_one
      exact h11.trans (le_trans (by norm_num) (le_max_left 1 _)))
    (fun x y t => by
      rw [Real.norm_eq_abs]
      have heq : φt x * ψt t - φt y * ψt t = ψt t * (φt x - φt y) := by ring
      rw [heq, abs_mul, abs_of_nonneg (hψt_range t).1]
      have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun w _ => hφt_diff w) (fun w _ => hφt1_bd w) (Set.mem_univ y) (Set.mem_univ x)
      rw [Real.norm_eq_abs] at hmv
      have hm1 : ψt t * |φt x - φt y| ≤ 1 * (M₃ * r⁻¹ * ‖x - y‖) :=
        mul_le_mul (hψt_range t).2 hmv (abs_nonneg _) zero_le_one
      have hm3 : M₃ * r⁻¹ ≤ M_η := (le_max_left _ _).trans (le_max_right 1 _)
      exact hm1.trans (by rw [one_mul]; exact mul_le_mul_of_nonneg_right hm3 (norm_nonneg _)))
    (fun x t s => by
      rw [Real.norm_eq_abs]
      have heq : φt x * ψt t - φt x * ψt s = φt x * (ψt t - ψt s) := by ring
      rw [heq, abs_mul, abs_of_nonneg (hφt_range x).1]
      have hmv := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun τ _ => (hψt_diff τ).hasDerivAt.hasDerivWithinAt)
        (fun τ _ => by rw [Real.norm_eq_abs]; exact hψt1_bd τ)
        (Set.mem_univ s) (Set.mem_univ t)
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
      have hm1 : φt x * |ψt t - ψt s| ≤ 1 * (M₄ * (r ^ 2)⁻¹ * |t - s|) :=
        mul_le_mul (hφt_range x).2 hmv (abs_nonneg _) zero_le_one
      have hm4 : M₄ * (r ^ 2)⁻¹ ≤ M_η := (le_max_right _ _).trans (le_max_right 1 _)
      exact hm1.trans (by rw [one_mul]; exact mul_le_mul_of_nonneg_right hm4 (abs_nonneg _)))
  let A₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => a i j z
  have hA₀_symm : A₀.IsSymm := Matrix.IsSymm.ext_iff.mpr fun i j => ha_symm j i z
  have hA₀_low : ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ dotProduct ξ.ofLp (A₀ *ᵥ ξ.ofLp) := fun ξ => by
    refine (hlam_a z ξ).trans_eq ?_
    dsimp only [A₀]; simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hA₀_up : ∀ ξ : E, dotProduct ξ.ofLp (A₀ *ᵥ ξ.ofLp) ≤ ((n : ℝ) * K₀) * ‖ξ‖ ^ 2 := fun ξ =>
    quadratic_upper_bound_entry hK₀
      (fun i j => by
        change |a i j z| ≤ K₀; rw [← Real.norm_eq_abs]
        exact (holderSpace_norm_apply_le (a i j) z).trans (ha_K₀ i j)) ξ
  let a_tilde : Fin n → Fin n → ParabolicHolderSpace α E t₀ t₁ ℝ := fun i j =>
    holderSpace_const (A₀ i j) +
      ParabolicHolderSpace.mulLeftL η_H (a i j - holderSpace_const (A₀ i j))
  have ha_tilde_osc : ∀ i j p, |a_tilde i j p - A₀ i j| ≤ δ := fun i j p => by
    have hdiff : a_tilde i j p - A₀ i j = φt p.space * ψt p.time.1 * (a i j p - a i j z) := by
      change (A₀ i j + η_H p * (a i j p - A₀ i j)) - A₀ i j = _
      rw [hη_H_eq p]; dsimp only [A₀]; simp only [Matrix.of_apply]; ring
    rw [hdiff, abs_mul, abs_mul]
    by_cases hx_out : 5 * r ≤ ‖p.space - z.space‖
    · rw [hφt_0 p.space hx_out, abs_zero, zero_mul, zero_mul]; exact hδ.le
    · by_cases ht_out : 5 * r ^ 2 ≤ |p.time.1 - z.time.1|
      · rw [hψt_0 p.time.1 ht_out, abs_zero, mul_zero, zero_mul]; exact hδ.le
      · have hx_in : ‖p.space - z.space‖ < 5 * r := lt_of_not_ge hx_out
        have ht_in : |p.time.1 - z.time.1| < 5 * r ^ 2 := lt_of_not_ge ht_out
        have hdist : dist p z ≤ 8 * r := by
          rw [ParabolicSlab.dist_def, dist_eq_norm, Real.dist_eq]
          have hsqrt : Real.sqrt |p.time.1 - z.time.1| ≤ 3 * r := by
            rw [Real.sqrt_le_left (by positivity)]
            nlinarith [ht_in, sq_nonneg r]
          linarith
        have ha_diff : |a i j p - a i j z| ≤ K₀ * dist p z ^ (α : ℝ) := by
          rw [← Real.norm_eq_abs]
          exact (holderSpace_norm_sub_apply_le (a i j) p z).trans
            (mul_le_mul_of_nonneg_right (ha_K₀ i j) (Real.rpow_nonneg dist_nonneg _))
        have hpow : dist p z ^ (α : ℝ) ≤ (8 * r) ^ (α : ℝ) :=
          Real.rpow_le_rpow dist_nonneg hdist α.coe_nonneg
        have h11 : |φt p.space| * |ψt p.time.1| ≤ 1 := by
          rw [abs_of_nonneg (hφt_range p.space).1, abs_of_nonneg (hψt_range p.time.1).1]
          exact (mul_le_mul (hφt_range p.space).2 (hψt_range p.time.1).2
            (hψt_range p.time.1).1 zero_le_one).trans_eq (one_mul 1)
        calc |φt p.space| * |ψt p.time.1| * |a i j p - a i j z|
            ≤ 1 * (K₀ * dist p z ^ (α : ℝ)) :=
              mul_le_mul h11 ha_diff (abs_nonneg _) zero_le_one
          _ ≤ K₀ * (8 * r) ^ (α : ℝ) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left hpow hK₀
          _ ≤ δ := hr_osc
  have ha_tilde_norm : ∀ i j, ‖a_tilde i j‖ ≤ K_tilde := fun i j => by
    have hA_bd : |A₀ i j| ≤ K₀ := by
      change |a i j z| ≤ K₀; rw [← Real.norm_eq_abs]
      exact (holderSpace_norm_apply_le (a i j) z).trans (ha_K₀ i j)
    have hc1 : ‖holderSpace_const (α := α) (X := ParabolicSlab E t₀ t₁) (A₀ i j)‖ ≤ K₀ :=
      (holderSpace_norm_const_le (A₀ i j)).trans (by simpa only [Real.norm_eq_abs] using hA_bd)
    have hc2 : ‖a i j - holderSpace_const (A₀ i j)‖ ≤ K₀ + K₀ :=
      (norm_sub_le _ _).trans (add_le_add (ha_K₀ i j) hc1)
    have hc3 : ‖ParabolicHolderSpace.mulLeftL η_H (a i j - holderSpace_const (A₀ i j))‖ ≤
        5 * M_η * (K₀ + K₀) :=
      (ParabolicHolderSpace.norm_mulLeftL_le _ _).trans
        (mul_le_mul hη_H_norm hc2 (norm_nonneg _) (by positivity))
    exact (norm_add_le _ _).trans (by
      calc ‖holderSpace_const (α := α) (X := ParabolicSlab E t₀ t₁) (A₀ i j)‖ +
            ‖ParabolicHolderSpace.mulLeftL η_H (a i j - holderSpace_const (A₀ i j))‖
          ≤ K₀ + 5 * M_η * (K₀ + K₀) := add_le_add hc1 hc3
        _ = K_tilde := by dsimp [K_tilde]; ring)
  let ζv := ParabolicC2HolderSpace.mulSeparable hα hφ hφ_bd hψ hψ_bd v
  have hop_eq : ParabolicC2HolderSpace.parabolicOp hα a_tilde b c ζv = P ζv := by
    refine holderSpace_ext fun p => ?_
    simp only [ParabolicC2HolderSpace.parabolicOp_apply, P]
    have hhess_eq : ∀ i j : Fin n,
        a_tilde i j p * ζv.hess p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        a i j p * ζv.hess p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      intro i j
      by_cases hx4 : ‖p.space - z.space‖ ≤ 4 * r
      · by_cases ht4 : |p.time.1 - z.time.1| ≤ 4 * r ^ 2
        · have hη1 : η_H p = 1 := by rw [hη_H_eq p, hφt_1 p.space hx4, hψt_1 p.time.1 ht4, mul_one]
          have ha1 : a_tilde i j p = a i j p := by
            change A₀ i j + η_H p * (a i j p - A₀ i j) = a i j p
            rw [hη1]; ring
          rw [ha1]
        · have ht3 : 3 * r ^ 2 ≤ |p.time.1 - z.time.1| := by linarith [not_le.mp ht4, sq_nonneg r]
          have hψ0 : ψ p.time.1 = 0 := hψ_0 p.time.1 ht3
          have hz0 : ζv.hess p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0 := by
            dsimp only [ζv]; rw [ParabolicC2HolderSpace.mulSeparable_hess, hψ0, zero_mul]
          rw [hz0, mul_zero, mul_zero]
      · have hx3 : 3 * r < ‖p.space - z.space‖ := by linarith [not_le.mp hx4]
        obtain ⟨hφ0p, hφ1p, hφ2p⟩ := eq_const_on_ball_derivs (x := p.space) (x₀ := p.space)
            (c := 0) (r := ‖p.space - z.space‖ - 3 * r)
            (by rw [sub_self, norm_zero]; exact sub_pos.mpr hx3) fun y hy => hφ_0 y (by
              have htri : ‖p.space - z.space‖ ≤ ‖p.space - y‖ + ‖y - z.space‖ := by
                simpa only [sub_add_sub_cancel] using norm_add_le (p.space - y) (y - z.space)
              rw [norm_sub_rev] at hy; linarith)
        have hz0 : ζv.hess p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0 := by
          dsimp only [ζv]
          rw [ParabolicC2HolderSpace.mulSeparable_hess, hφ0p, hφ1p, hφ2p]
          simp
        rw [hz0, mul_zero, mul_zero]
    simp_rw [hhess_eq]
  have hcomm := parabolicOp_mulSeparable_le hα hK₀ hφ hφ_bd hψ hψ_bd (c := c) ha_K₀ hb_K₀ v
  have htrace0 : ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ ζv = 0 :=
    ParabolicC2HolderSpace.mulSeparable_traceAt_eq_zero hα hφ hφ_bd hψ hψ_bd _ hv0
  have hval_ζv : ‖ζv.val‖ ≤ ‖v.val‖ :=
    (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p => by
      dsimp only [ζv]; rw [ParabolicC2HolderSpace.mulSeparable_val, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_of_nonneg (hφ_range p.space).1,
        abs_of_nonneg (hψ_range p.time.1).1]
      have h1 : φ p.space * ψ p.time.1 ≤ 1 :=
        (mul_le_mul (hφ_range p.space).2 (hψ_range p.time.1).2
          (hψ_range p.time.1).1 zero_le_one).trans_eq (one_mul 1)
      calc φ p.space * ψ p.time.1 * |v.val p| ≤ 1 * ‖v.val‖ :=
            mul_le_mul h1 (by rw [← Real.norm_eq_abs]; exact v.val.norm_coe_le_norm p)
              (abs_nonneg _) zero_le_one
        _ = ‖v.val‖ := one_mul _
  have hK₀_le : K₀ ≤ K_tilde := by
    calc K₀ = (1 + 10 * 0) * K₀ := by ring
      _ ≤ K_tilde := by dsimp only [K_tilde]; gcongr
  have hsm_app := hC_small ht htmax hA₀_symm hA₀_low hA₀_up ha_tilde_osc ha_tilde_norm
    (fun i => (hb_K₀ i).trans hK₀_le) (hc_K₀.trans hK₀_le) ζv
  rw [hop_eq, htrace0, norm_zero, add_zero] at hsm_app
  have hloc_bound : ‖ζv‖ ≤ C_loc * (‖P v‖ + ‖ParabolicC2HolderSpace.spaceDerivHolderL hα v‖ +
      ‖ParabolicC2HolderSpace.valueHolderL hα v‖ + ‖v.val‖) := by
    have hcomb : ‖P ζv‖ + ‖ζv.val‖ ≤ (max 1 C_comm) *
        (‖P v‖ + ‖ParabolicC2HolderSpace.spaceDerivHolderL hα v‖ +
          ‖ParabolicC2HolderSpace.valueHolderL hα v‖ + ‖v.val‖) := by
      calc ‖P ζv‖ + ‖ζv.val‖ ≤ C_comm * (‖P v‖ +
            ‖ParabolicC2HolderSpace.spaceDerivHolderL hα v‖ +
            ‖ParabolicC2HolderSpace.valueHolderL hα v‖) + ‖v.val‖ :=
            add_le_add hcomm hval_ζv
        _ ≤ (max 1 C_comm) * (‖P v‖ + ‖ParabolicC2HolderSpace.spaceDerivHolderL hα v‖ +
              ‖ParabolicC2HolderSpace.valueHolderL hα v‖) + (max 1 C_comm) * ‖v.val‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_right 1 C_comm) (by positivity))
              (le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 C_comm))
        _ = (max 1 C_comm) * (‖P v‖ + ‖ParabolicC2HolderSpace.spaceDerivHolderL hα v‖ +
              ‖ParabolicC2HolderSpace.valueHolderL hα v‖ + ‖v.val‖) := by ring
    calc ‖ζv‖ ≤ C_small * (‖P ζv‖ + ‖ζv.val‖) := hsm_app
      _ ≤ C_small * ((max 1 C_comm) * (‖P v‖ +
            ‖ParabolicC2HolderSpace.spaceDerivHolderL hα v‖ +
            ‖ParabolicC2HolderSpace.valueHolderL hα v‖ + ‖v.val‖)) :=
          mul_le_mul_of_nonneg_left hcomb hC_small_nn
      _ = C_loc * (‖P v‖ + ‖ParabolicC2HolderSpace.spaceDerivHolderL hα v‖ +
            ‖ParabolicC2HolderSpace.valueHolderL hα v‖ + ‖v.val‖) := by
          dsimp [C_loc]; ring
  exact ⟨φ, hφ, hφ_bd, ψ, hψ, hψ_bd,
    hφ_1, fun t ht' => hψ_1 t (by rwa [Real.norm_eq_abs]), hloc_bound⟩

/-- **Patching and absorption for zero-trace solutions:** patches the local cutoff estimate over
`dist p q ≤ r` (`holderWith_of_cutoff`), bounds `‖v.dt‖_∞` from the PDE, absorbs lower-order
terms by interpolation, and removes `‖v.val‖` via `parabolicC2Holder_sup_bound`. -/
theorem parabolic_schauder_patching_zero_trace {n : ℕ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) {lam K₀ r M_r C_loc T_max : ℝ}
    (hlam : 0 < lam) (hK₀ : 0 ≤ K₀) (hr_pos : 0 < r) (hC_loc_nn : 0 ≤ C_loc)
    (hlocal : ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
      ∀ {a : Fin n → Fin n → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ}
        {b : Fin n → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ}
        {c : ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ},
        (∀ i j p, a i j p = a j i p) →
        (∀ (p : ParabolicSlab (EuclideanSpace ℝ (Fin n)) t₀ t₁)
          (ξ : EuclideanSpace ℝ (Fin n)),
          lam * ‖ξ‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, a i j p * ξ i * ξ j) →
        (∀ i j, ‖a i j‖ ≤ K₀) → (∀ i, ‖b i‖ ≤ K₀) → ‖c‖ ≤ K₀ →
        ∀ (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ),
          ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ v = 0 →
          ∀ z : ParabolicSlab (EuclideanSpace ℝ (Fin n)) t₀ t₁,
            ∃ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (hφ : ContDiff ℝ 3 φ)
              (hφ_bd : ∀ k ≤ 3, ∀ x, ‖iteratedFDeriv ℝ k φ x‖ ≤ M_r)
              (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 2 ψ)
              (hψ_bd : ∀ k ≤ 2, ∀ t, |iteratedDeriv k ψ t| ≤ M_r),
              (∀ x, ‖x - z.space‖ ≤ 2 * r → φ x = 1) ∧
              (∀ t, |t - z.time.1| ≤ 2 * r ^ 2 → ψ t = 1) ∧
              ‖ParabolicC2HolderSpace.mulSeparable hα1.le hφ hφ_bd hψ hψ_bd v‖ ≤
                C_loc * (‖ParabolicC2HolderSpace.parabolicOp hα1.le a b c v‖ +
                  ‖ParabolicC2HolderSpace.spaceDerivHolderL hα1.le v‖ +
                  ‖ParabolicC2HolderSpace.valueHolderL hα1.le v‖ + ‖v.val‖)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
        ∀ {a : Fin n → Fin n → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ}
          {b : Fin n → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ}
          {c : ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ},
          (∀ i j p, a i j p = a j i p) →
          (∀ (p : ParabolicSlab (EuclideanSpace ℝ (Fin n)) t₀ t₁)
            (ξ : EuclideanSpace ℝ (Fin n)),
            lam * ‖ξ‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, a i j p * ξ i * ξ j) →
          (∀ i j, ‖a i j‖ ≤ K₀) → (∀ i, ‖b i‖ ≤ K₀) → ‖c‖ ≤ K₀ →
          ∀ v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ,
            ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ v = 0 →
            ‖v‖ ≤ C * ‖ParabolicC2HolderSpace.parabolicOp hα1.le a b c v‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  let R_r : ℝ := 2 / r ^ (α : ℝ)
  have hR_r_nn : 0 ≤ R_r := by positivity
  let L_dt : ℝ := 1 + (n : ℝ) ^ 2 * K₀ + (n : ℝ) * K₀ + K₀
  have hL_dt_ge : 1 ≤ L_dt := by
    dsimp [L_dt]; linarith [mul_nonneg (sq_nonneg (n : ℝ)) hK₀, mul_nonneg (Nat.cast_nonneg n) hK₀]
  let A : ℝ := 2 + 2 * C_loc + R_r + (1 + R_r) * L_dt
  have hA_pos : 0 < A := by
    dsimp [A]; linarith [mul_nonneg (show 0 ≤ 1 + R_r by positivity) (by linarith : 0 ≤ L_dt)]
  let ε : ℝ := 1 / (6 * A)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨C₂, hC₂_nn, hint₂⟩ :=
    ParabolicC2HolderSpace.spaceSecondDeriv_sup_interpolation_uniform (E := E) (F := ℝ) hα0 hε_pos
  obtain ⟨C₁, hC₁_nn, hint₁⟩ :=
    ParabolicC2HolderSpace.spaceDeriv_interpolation_uniform (E := E) (F := ℝ) hα1 hε_pos
  obtain ⟨C₀, hC₀_nn, hint₀⟩ :=
    ParabolicC2HolderSpace.value_interpolation_uniform (E := E) (F := ℝ) hα1.le hε_pos
  let T_max₀ : ℝ := max T_max 0
  have hT_max₀_nn : 0 ≤ T_max₀ := le_max_right T_max 0
  let C_sup : ℝ := Real.exp (K₀ * T_max₀) * T_max₀
  have hC_sup_nn : 0 ≤ C_sup := by positivity
  let C_fin : ℝ := 2 * (A + (A * (C₂ + C₁ + C₀) + A) * C_sup)
  refine ⟨C_fin, by positivity, fun {t₀ t₁} ht htmax {a b c} ha_symm hlam_a ha_K₀ hb_K₀
      hc_K₀ v hv0 => ?_⟩
  let P := ParabolicC2HolderSpace.parabolicOp hα1.le a b c
  let Q : ℝ := ‖P v‖ + ‖ParabolicC2HolderSpace.spaceDerivHolderL hα1.le v‖ +
    ‖ParabolicC2HolderSpace.valueHolderL hα1.le v‖ + ‖v.val‖
  have hQ_nn : 0 ≤ Q := by positivity
  have hpatch : ∀ p q : ParabolicSlab E t₀ t₁, dist p q ≤ r →
      dist (v.hess p) (v.hess q) ≤ (C_loc * Q) * dist p q ^ (α : ℝ) ∧
      dist (v.dt p) (v.dt q) ≤ (C_loc * Q) * dist p q ^ (α : ℝ) := fun p q hpq => by
    obtain ⟨φ, hφ, hφ_bd, ψ, hψ, hψ_bd, hφ1, hψ1, hζ_norm⟩ :=
      hlocal ht htmax ha_symm hlam_a ha_K₀ hb_K₀ hc_K₀ v hv0 p
    let ζv := ParabolicC2HolderSpace.mulSeparable hα1.le hφ hφ_bd hψ hψ_bd v
    have hx_p : ‖p.space - p.space‖ < 2 * r := by simp [hr_pos]
    have hx_q : ‖q.space - p.space‖ < 2 * r := by
      have hdx : ‖q.space - p.space‖ ≤ r := by
        rw [← dist_eq_norm, dist_comm]
        rw [ParabolicSlab.dist_def] at hpq
        linarith [Real.sqrt_nonneg (dist p.time.1 q.time.1)]
      linarith
    have ht_p : |p.time.1 - p.time.1| < 2 * r ^ 2 := by simp [sq_pos_of_pos hr_pos]
    have ht_q : |q.time.1 - p.time.1| < 2 * r ^ 2 := by
      have hsq : Real.sqrt |q.time.1 - p.time.1| ≤ r := by
        rw [ParabolicSlab.dist_def, dist_comm p.time.1 q.time.1, Real.dist_eq] at hpq
        linarith [dist_nonneg (x := p.space) (y := q.space)]
      have hle : |q.time.1 - p.time.1| ≤ r ^ 2 := by
        calc |q.time.1 - p.time.1| = (Real.sqrt |q.time.1 - p.time.1|) ^ 2 :=
              (Real.sq_sqrt (abs_nonneg _)).symm
          _ ≤ r ^ 2 := by gcongr
      linarith [sq_pos_of_pos hr_pos]
    have hφ_p := eq_const_on_ball_derivs hx_p hφ1; have hφ_q := eq_const_on_ball_derivs hx_q hφ1
    have hψ_p := eq_const_on_interval_deriv ht_p hψ1
    have hψ_q := eq_const_on_interval_deriv ht_q hψ1
    have hhess_p : ζv.hess p = v.hess p := by
      ext v' w'; dsimp only [ζv]
      rw [ParabolicC2HolderSpace.mulSeparable_hess, hφ_p.1, hφ_p.2.1, hφ_p.2.2, hψ_p.1]; simp
    have hhess_q : ζv.hess q = v.hess q := by
      ext v' w'; dsimp only [ζv]
      rw [ParabolicC2HolderSpace.mulSeparable_hess, hφ_q.1, hφ_q.2.1, hφ_q.2.2, hψ_q.1]; simp
    have hdt_p : ζv.dt p = v.dt p := by
      dsimp only [ζv]; rw [ParabolicC2HolderSpace.mulSeparable_dt, hφ_p.1, hψ_p.1, hψ_p.2]; ring
    have hdt_q : ζv.dt q = v.dt q := by
      dsimp only [ζv]; rw [ParabolicC2HolderSpace.mulSeparable_dt, hφ_q.1, hψ_q.1, hψ_q.2]; ring
    have hζ_hess : ‖ζv.hess‖ ≤ ‖ζv‖ := by
      rw [ParabolicC2HolderSpace.norm_def]
      linarith [norm_nonneg ζv.val, norm_nonneg ζv.grad, norm_nonneg ζv.dt]
    have hζ_dt : ‖ζv.dt‖ ≤ ‖ζv‖ := by
      rw [ParabolicC2HolderSpace.norm_def]
      linarith [norm_nonneg ζv.val, norm_nonneg ζv.grad, norm_nonneg ζv.hess]
    refine ⟨?_, ?_⟩
    · rw [← hhess_p, ← hhess_q]
      exact (holderSpace_dist_apply_le ζv.hess p q).trans
        (mul_le_mul_of_nonneg_right (hζ_hess.trans hζ_norm) (Real.rpow_nonneg dist_nonneg _))
    · rw [← hdt_p, ← hdt_q]
      exact (holderSpace_dist_apply_le ζv.dt p q).trans
        (mul_le_mul_of_nonneg_right (hζ_dt.trans hζ_norm) (Real.rpow_nonneg dist_nonneg _))
  let S_hess : ℝ := ‖holderSpace_toBCF v.hess‖
  have hS_hess_nn : 0 ≤ S_hess := norm_nonneg _
  have hgrad_le_holder : ‖v.grad‖ ≤ ‖ParabolicC2HolderSpace.spaceDerivHolderL hα1.le v‖ :=
    (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p =>
      ((holderSpace_toBCF (ParabolicC2HolderSpace.spaceDerivHolderL hα1.le v)).norm_coe_le_norm
        p).trans (holderSpace_norm_toBCF_le _)
  have hdt_sup : ‖holderSpace_toBCF v.dt‖ ≤ L_dt * (S_hess + Q) := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p => ?_
    rw [holderSpace_toBCF_apply]
    have hp_eq : v.dt p = P v p +
        (∑ i : Fin n, ∑ j : Fin n, a i j p * v.hess p
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i : Fin n, b i p * v.grad p (EuclideanSpace.single i 1)) + c p * v.val p := by
      simp only [P, ParabolicC2HolderSpace.parabolicOp_apply]; ring
    have hP_le : |P v p| ≤ Q := by
      rw [← Real.norm_eq_abs]
      exact (holderSpace_norm_apply_le (P v) p).trans (by
        dsimp [Q]; linarith [norm_nonneg (ParabolicC2HolderSpace.spaceDerivHolderL hα1.le v),
          norm_nonneg (ParabolicC2HolderSpace.valueHolderL hα1.le v), norm_nonneg v.val])
    have ha_sum : |∑ i : Fin n, ∑ j : Fin n, a i j p * v.hess p
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        (n : ℝ) ^ 2 * K₀ * S_hess := by
      calc |∑ i : Fin n, ∑ j : Fin n, _| ≤ ∑ i : Fin n, ∑ j : Fin n, K₀ * S_hess := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
            rw [abs_mul]
            have h1 := (v.hess p (EuclideanSpace.single i 1)).le_opNorm
              (EuclideanSpace.single j (1 : ℝ))
            have h2 := (v.hess p).le_opNorm (EuclideanSpace.single i (1 : ℝ))
            simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h1 h2
            have h3 : ‖v.hess p‖ ≤ S_hess := by
              rw [← holderSpace_toBCF_apply v.hess p]
              exact (holderSpace_toBCF v.hess).norm_coe_le_norm p
            have h4 : |a i j p| ≤ K₀ := by
              simpa only [Real.norm_eq_abs] using (holderSpace_norm_apply_le (a i j) p).trans
                (ha_K₀ i j)
            exact mul_le_mul h4 (h1.trans (h2.trans h3)) (abs_nonneg _) hK₀
        _ = (n : ℝ) ^ 2 * K₀ * S_hess := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hb_sum : |∑ i : Fin n, b i p * v.grad p (EuclideanSpace.single i 1)| ≤
        (n : ℝ) * K₀ * Q := by
      calc |∑ i : Fin n, _| ≤ ∑ i : Fin n, K₀ * Q := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [abs_mul]
            have h1 := (v.grad p).le_opNorm (EuclideanSpace.single i (1 : ℝ))
            simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h1
            have h2 : ‖v.grad p‖ ≤ Q := (v.grad.norm_coe_le_norm p).trans (hgrad_le_holder.trans (by
              dsimp [Q]; linarith [norm_nonneg (P v),
                norm_nonneg (ParabolicC2HolderSpace.valueHolderL hα1.le v), norm_nonneg v.val]))
            have h3 : |b i p| ≤ K₀ := by
              simpa only [Real.norm_eq_abs] using (holderSpace_norm_apply_le (b i) p).trans
                (hb_K₀ i)
            exact mul_le_mul h3 (h1.trans h2) (abs_nonneg _) hK₀
        _ = (n : ℝ) * K₀ * Q := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hc_bd : |c p * v.val p| ≤ K₀ * Q := by
      rw [abs_mul]
      have h1 : |c p| ≤ K₀ := by
        simpa only [Real.norm_eq_abs] using (holderSpace_norm_apply_le c p).trans hc_K₀
      have h2 : |v.val p| ≤ Q := (v.val.norm_coe_le_norm p).trans (by
        dsimp [Q]; linarith [norm_nonneg (P v),
          norm_nonneg (ParabolicC2HolderSpace.spaceDerivHolderL hα1.le v),
          norm_nonneg (ParabolicC2HolderSpace.valueHolderL hα1.le v)])
      exact mul_le_mul h1 h2 (abs_nonneg _) hK₀
    rw [Real.norm_eq_abs]
    have htri (w x y z : ℝ) : |w + x + y + z| ≤ |w| + |x| + |y| + |z| :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    have hdt_abs : |v.dt p| ≤ |P v p| +
        |∑ i : Fin n, ∑ j : Fin n, a i j p * v.hess p
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| +
        |∑ i : Fin n, b i p * v.grad p (EuclideanSpace.single i 1)| + |c p * v.val p| := by
      rw [hp_eq]; exact htri _ _ _ _
    calc |v.dt p| ≤ Q + (n : ℝ) ^ 2 * K₀ * S_hess + (n : ℝ) * K₀ * Q + K₀ * Q := by
          linarith [hdt_abs, hP_le, ha_sum, hb_sum, hc_bd]
      _ ≤ 1 * (S_hess + Q) + (n : ℝ) ^ 2 * K₀ * (S_hess + Q) +
            (n : ℝ) * K₀ * (S_hess + Q) + K₀ * (S_hess + Q) := by
          gcongr <;> linarith
      _ = L_dt * (S_hess + Q) := by dsimp [L_dt]; ring
  have hglob_of {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (g : ParabolicHolderSpace α E t₀ t₁ F) (p q : ParabolicSlab E t₀ t₁) :
      dist (g p) (g q) ≤ 2 * ‖holderSpace_toBCF g‖ := by
    rw [dist_eq_norm]
    have h1 : ‖g p‖ ≤ ‖holderSpace_toBCF g‖ := (holderSpace_toBCF g).norm_coe_le_norm p
    have h2 : ‖g q‖ ≤ ‖holderSpace_toBCF g‖ := (holderSpace_toBCF g).norm_coe_le_norm q
    exact (norm_sub_le _ _).trans (by linarith)
  have hhess_hw := holderWith_of_cutoff (α := α) hr_pos (mul_nonneg hC_loc_nn hQ_nn)
    hS_hess_nn (fun p q hpq => (hpatch p q hpq).1) (hglob_of v.hess)
  have hdt_hw := holderWith_of_cutoff (α := α) hr_pos (mul_nonneg hC_loc_nn hQ_nn)
    (norm_nonneg _) (fun p q hpq => (hpatch p q hpq).2) (hglob_of v.dt)
  have hhess_norm : ‖v.hess‖ ≤ (1 + R_r) * S_hess + C_loc * Q := by
    rw [holderSpace_norm_def v.hess]
    have hnn := (NNReal.coe_le_coe.mpr hhess_hw.nnholderNorm_le).trans_eq
      (Real.coe_toNNReal _ (by positivity))
    change S_hess + (nnHolderNorm α (v.hess : ParabolicSlab E t₀ t₁ → _) : ℝ) ≤ _
    calc S_hess + (nnHolderNorm α (v.hess : ParabolicSlab E t₀ t₁ → _) : ℝ)
        ≤ S_hess + (C_loc * Q + R_r * S_hess) := add_le_add le_rfl hnn
      _ = (1 + R_r) * S_hess + C_loc * Q := by ring
  have hdt_norm : ‖v.dt‖ ≤ (1 + R_r) * (L_dt * (S_hess + Q)) + C_loc * Q := by
    rw [holderSpace_norm_def v.dt]
    have hnn := (NNReal.coe_le_coe.mpr hdt_hw.nnholderNorm_le).trans_eq
      (Real.coe_toNNReal _ (by positivity))
    calc ‖holderSpace_toBCF v.dt‖ +
          (nnHolderNorm α (v.dt : ParabolicSlab E t₀ t₁ → _) : ℝ)
        ≤ ‖holderSpace_toBCF v.dt‖ + (C_loc * Q + R_r * ‖holderSpace_toBCF v.dt‖) :=
          add_le_add le_rfl hnn
      _ = (1 + R_r) * ‖holderSpace_toBCF v.dt‖ + C_loc * Q := by ring
      _ ≤ (1 + R_r) * (L_dt * (S_hess + Q)) + C_loc * Q :=
          add_le_add (mul_le_mul_of_nonneg_left hdt_sup (by positivity)) le_rfl
  have hv_le_A : ‖v‖ ≤ A * (S_hess + Q) := by
    have hval_le_Q : ‖v.val‖ ≤ Q := by
      dsimp [Q]; linarith [norm_nonneg (P v),
        norm_nonneg (ParabolicC2HolderSpace.spaceDerivHolderL hα1.le v),
        norm_nonneg (ParabolicC2HolderSpace.valueHolderL hα1.le v)]
    have hgrad_le_Q : ‖v.grad‖ ≤ Q := hgrad_le_holder.trans (by
      dsimp [Q]; linarith [norm_nonneg (P v),
        norm_nonneg (ParabolicC2HolderSpace.valueHolderL hα1.le v), norm_nonneg v.val])
    rw [ParabolicC2HolderSpace.norm_def]
    calc ‖v.val‖ + ‖v.grad‖ + ‖v.hess‖ + ‖v.dt‖
        ≤ Q + Q + ((1 + R_r) * S_hess + C_loc * Q) +
            ((1 + R_r) * (L_dt * (S_hess + Q)) + C_loc * Q) :=
          add_le_add (add_le_add (add_le_add hval_le_Q hgrad_le_Q) hhess_norm) hdt_norm
      _ = (1 + R_r + (1 + R_r) * L_dt) * S_hess +
            (2 + 2 * C_loc + (1 + R_r) * L_dt) * Q := by ring
      _ ≤ A * S_hess + A * Q := add_le_add
          (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith [hC_loc_nn]) hS_hess_nn)
          (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith [hR_r_nn]) hQ_nn)
      _ = A * (S_hess + Q) := by ring
  have hv_interp : ‖v‖ ≤ (1 / 2 : ℝ) * ‖v‖ + A * ‖P v‖ +
      (A * (C₂ + C₁ + C₀) + A) * ‖v.val‖ := by
    have h1 := mul_le_mul_of_nonneg_left (hint₂ v) hA_pos.le
    have h2 := mul_le_mul_of_nonneg_left (hint₁ v) hA_pos.le
    have h3 := mul_le_mul_of_nonneg_left (hint₀ v) hA_pos.le
    have hAs : A * (S_hess + Q) = A * S_hess + A * ‖P v‖ +
        A * ‖ParabolicC2HolderSpace.spaceDerivHolderL hα1.le v‖ +
        A * ‖ParabolicC2HolderSpace.valueHolderL hα1.le v‖ + A * ‖v.val‖ := by
      dsimp [S_hess, Q]; ring
    have hε_eq : A * (ε * ‖v‖) + A * (ε * ‖v‖) + A * (ε * ‖v‖) = (1 / 2 : ℝ) * ‖v‖ := by
      dsimp only [ε]; field_simp; ring
    linarith [hv_le_A, h1, h2, h3, hAs, hε_eq]
  have hv_val_sup : ‖v.val‖ ≤ C_sup * ‖P v‖ := by
    have hpsd_v : ∀ (p : ParabolicSlab E t₀ t₁) (ξ : E),
        0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i j p * ξ i * ξ j := fun p ξ =>
      (mul_nonneg hlam.le (sq_nonneg ‖ξ‖)).trans (hlam_a p ξ)
    have hsup := parabolicC2Holder_sup_bound hα1.le ht.le hpsd_v ha_K₀ hb_K₀ hc_K₀ v
    rw [hv0, norm_zero, zero_add] at hsup
    have htm : t₁ - t₀ ≤ T_max₀ := htmax.trans (le_max_left T_max 0)
    have hexp : Real.exp (K₀ * (t₁ - t₀)) ≤ Real.exp (K₀ * T_max₀) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htm hK₀)
    exact hsup.trans ((mul_le_mul hexp (mul_le_mul_of_nonneg_right htm (norm_nonneg _))
      (mul_nonneg (sub_nonneg.mpr ht.le) (norm_nonneg _)) (Real.exp_pos _).le).trans_eq
      (by dsimp [C_sup]; ring))
  have hmul : (A * (C₂ + C₁ + C₀) + A) * ‖v.val‖ ≤
      (A * (C₂ + C₁ + C₀) + A) * (C_sup * ‖P v‖) :=
    mul_le_mul_of_nonneg_left hv_val_sup (by positivity)
  dsimp [C_fin]; linarith [hv_interp, hmul]

end LocalAndPatching

end PDEBase.Parabolic
