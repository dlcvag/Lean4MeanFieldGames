/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Holder.ParabolicSpace
import AnalysisBase.Holder.ParabolicInterpolation
import AnalysisBase.Holder.ParabolicSmoothMul
import PDEBase.Parabolic.SchauderConstantCoefficients
import PDEBase.Parabolic.ParabolicC2HolderMaximum
import PDEBase.Parabolic.SchauderLocalization

/-! # Global parabolic Schauder estimates with variable Hölder coefficients

Establishes the small-oscillation perturbation estimate (`parabolic_schauder_small_oscillation`),
the global a priori Schauder estimate (`parabolic_schauder_global`), Cauchy uniqueness
(`parabolic_schauder_unique`), and the Ladyženskaja–Solonnikov–Ural'ceva (LSU) norm estimate
(`parabolic_schauder_lsu_estimate`) for second-order uniformly parabolic equations
`∂ₜ u - ∑ᵢⱼ aⁱʲ ∂ᵢⱼ u - ∑ᵢ bⁱ ∂ᵢ u - c u = f` in
`ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ` (`0 < α < 1`, `t₀ < t₁`) with
`C^{α,α/2}` coefficients.

All estimates drop both the upper ellipticity parameter `Λ` (since `|a i j p| ≤ K` implies
`ξᵀ a(p) ξ ≤ n * max K 0 * ‖ξ‖²`) and matrix symmetry of `a` (via `parabolicOp_symmetrize`).

Sources: O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasilinear
Equations of Parabolic Type* (`Lad`), Chapter IV (no local PDF in `literature/`); D. Gilbarg
and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order* (`GilTru`),
Chapter 6 (Lemma 6.1 and Theorem 6.2, pp. 90–94; Lemma 6.32, p. 130). -/

open MeasureTheory Real Set Filter Topology Metric

open AnalysisBase.Holder

open scoped BoundedContinuousFunction ENNReal NNReal Matrix

noncomputable section

namespace PDEBase.Parabolic

section Helpers

private lemma norm_dirSecondDerivHolderL_le {n : ℕ} {α : ℝ≥0} {t₀ t₁ : ℝ}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ) (i j : Fin n) :
    ‖ParabolicC2HolderSpace.dirSecondDerivHolderL
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) u‖ ≤ ‖u.hess‖ := by
  let L : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (EuclideanSpace.single i (1 : ℝ)))
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B => by
    dsimp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    have h1 := (B (EuclideanSpace.single i 1)).le_opNorm (EuclideanSpace.single j (1 : ℝ))
    have h2 := B.le_opNorm (EuclideanSpace.single i (1 : ℝ))
    simp only [PiLp.norm_single, norm_one, mul_one] at h1 h2
    exact h1.trans (h2.trans_eq (one_mul _).symm)
  exact (norm_holderSpace_postCompCLM_le L u.hess).trans (mul_le_of_le_one_left (norm_nonneg _) hL)

private lemma norm_toBCF_dirSecondDerivHolderL_le {n : ℕ} {α : ℝ≥0} {t₀ t₁ : ℝ}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ) (i j : Fin n) :
    ‖holderSpace_toBCF (ParabolicC2HolderSpace.dirSecondDerivHolderL
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) u)‖ ≤
      ‖holderSpace_toBCF u.hess‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p => ?_
  rw [holderSpace_toBCF_apply, ParabolicC2HolderSpace.dirSecondDerivHolderL_apply]
  have h1 := (u.hess p (EuclideanSpace.single i 1)).le_opNorm (EuclideanSpace.single j (1 : ℝ))
  have h2 := (u.hess p).le_opNorm (EuclideanSpace.single i (1 : ℝ))
  simp only [PiLp.norm_single, norm_one, mul_one] at h1 h2
  have h3 : ‖u.hess p‖ ≤ ‖holderSpace_toBCF u.hess‖ := by
    rw [← holderSpace_toBCF_apply u.hess p]; exact (holderSpace_toBCF u.hess).norm_coe_le_norm p
  exact h1.trans (h2.trans h3)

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

private lemma nnholderNorm_sub_const_le {α : ℝ≥0} {X : Type*} [MetricSpace X]
    (a : HolderSpace α X ℝ) (c : ℝ) :
    (nnHolderNorm α (fun x : X => (a - holderSpace_const (α := α) (X := X) c) x) : ℝ) ≤ ‖a‖ := by
  have hhw : HolderWith (nnHolderNorm α (a : X → ℝ)) α
      (fun x : X => (a - holderSpace_const (α := α) (X := X) c) x) := by
    refine holderOnWith_univ.mp (holderOnWith_of_dist_le fun x _ y _ => ?_)
    have heq : ∀ z : X, (a - holderSpace_const (α := α) (X := X) c) z = a z - c := fun _ => rfl
    rw [heq x, heq y, dist_sub_right]
    exact (holderSpace_holderWith a).dist_le x y
  exact (NNReal.coe_le_coe.mpr hhw.nnholderNorm_le).trans (holderSpace_nnHolderNorm_le a)

end Helpers

section SmallOscillation

/-- **Small-oscillation Schauder a priori estimate:** for `0 < α < 1`, `0 < lam`, `Lam`, and
`T_max`, there exists `δ > 0` depending only on `n, α, lam, Lam, T_max`, and for every `K` there
exists `C ≥ 0` such that whenever `A₀` is symmetric with `lam ‖ξ‖² ≤ ξᵀ A₀ ξ ≤ Lam ‖ξ‖²`,
`|a i j p - A₀ i j| ≤ δ` everywhere, and `‖a i j‖, ‖b i‖, ‖c‖ ≤ K`, every
`u : ParabolicC2HolderSpace α E t₀ t₁ ℝ` (`t₀ < t₁`, `t₁ - t₀ ≤ T_max`) obeys
`‖u‖ ≤ C * (‖parabolicOp hα1.le a b c u‖ + ‖traceAt t₀ u‖ + ‖u.val‖)`.
Source: `Lad` Ch. IV (no local PDF); `GilTru` Ch. 6 (pp. 90–94, 130). -/
theorem parabolic_schauder_small_oscillation {n : ℕ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) {lam Lam : ℝ} (hlam : 0 < lam) (T_max : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
        ∀ {A₀ : Matrix (Fin n) (Fin n) ℝ}, A₀.IsSymm →
          (∀ ξ : EuclideanSpace ℝ (Fin n),
            lam * ‖ξ‖ ^ 2 ≤ dotProduct ξ.ofLp (A₀ *ᵥ ξ.ofLp)) →
          (∀ ξ : EuclideanSpace ℝ (Fin n),
            dotProduct ξ.ofLp (A₀ *ᵥ ξ.ofLp) ≤ Lam * ‖ξ‖ ^ 2) →
          ∀ {a : Fin n → Fin n → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ}
            {b : Fin n → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ}
            {c : ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ},
            (∀ i j p, |a i j p - A₀ i j| ≤ δ) →
            (∀ i j, ‖a i j‖ ≤ K) → (∀ i, ‖b i‖ ≤ K) → ‖c‖ ≤ K →
            ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ,
              ‖u‖ ≤ C * (‖ParabolicC2HolderSpace.parabolicOp hα1.le a b c u‖ +
                ‖ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u‖ + ‖u.val‖) := by
  obtain ⟨C₀, hC₀_nn, hconst⟩ := constParabolic_schauder_apriori (n := n) hα0 hα1 hlam T_max
    (Lam := Lam)
  let C₁ : ℝ := max C₀ 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  let δ : ℝ := 1 / (4 * C₁ * ((n : ℝ) ^ 2 + 1))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun K => ?_⟩
  let K₁ : ℝ := max K 0 + 1
  have hK₁_pos : 0 < K₁ := by dsimp [K₁]; positivity
  let ε : ℝ := 1 / (4 * C₁ * ((n : ℝ) ^ 2 + (n : ℝ) + 1) * K₁)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨C₂, hC₂_nn, hint₂⟩ :=
    ParabolicC2HolderSpace.spaceSecondDeriv_sup_interpolation_uniform
      (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) hα0 (ε := ε) hε_pos
  obtain ⟨C₃, hC₃_nn, hint₁⟩ :=
    ParabolicC2HolderSpace.spaceDeriv_interpolation_uniform
      (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) hα1 (ε := ε) hε_pos
  obtain ⟨C₄, hC₄_nn, hint₀⟩ :=
    ParabolicC2HolderSpace.value_interpolation_uniform
      (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) hα1.le (ε := ε) hε_pos
  let C : ℝ := 2 * (C₁ + C₁ * K₁ * ((n : ℝ) ^ 2 * C₂ + (n : ℝ) * C₃ + C₄))
  refine ⟨C, by positivity, fun {t₀ t₁} ht htmax {A₀} hAsymm hlow hup
      {a b c} hosc ha hb hc u => ?_⟩
  have ha_K₁ : ∀ i j, ‖a i j‖ ≤ K₁ := fun i j =>
    (ha i j).trans ((le_max_left K 0).trans (by dsimp [K₁]; linarith))
  have hb_K₁ : ∀ i, ‖b i‖ ≤ K₁ := fun i =>
    (hb i).trans ((le_max_left K 0).trans (by dsimp [K₁]; linarith))
  have hc_K₁ : ‖c‖ ≤ K₁ := hc.trans ((le_max_left K 0).trans (by dsimp [K₁]; linarith))
  let P := ParabolicC2HolderSpace.parabolicOp hα1.le a b c
  have hid : constParabolicOp A₀ u = P u +
      (∑ i : Fin n, ∑ j : Fin n,
        ParabolicHolderSpace.mulLeftL (a i j - holderSpace_const (A₀ i j))
          (ParabolicC2HolderSpace.dirSecondDerivHolderL
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) u)) +
      (∑ i : Fin n, ParabolicHolderSpace.mulLeftL (b i)
        (ParabolicC2HolderSpace.dirDerivHolderL hα1.le (EuclideanSpace.single i 1) u)) +
      ParabolicHolderSpace.mulLeftL c (ParabolicC2HolderSpace.valueHolderL hα1.le u) := by
    refine holderSpace_ext fun p => ?_
    have hadd : ∀ (x y : ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ),
        (x + y) p = x p + y p := fun _ _ => rfl
    have hsum_apply : ∀ {ι : Type} (s : Finset ι)
        (F : ι → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ),
        (∑ k ∈ s, F k) p = ∑ k ∈ s, F k p := by
      intro ι s F
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons k s hk ih => rw [Finset.sum_cons, Finset.sum_cons, hadd, ih]
    have hsub : ∀ i j, (a i j - holderSpace_const (α := α)
          (X := ParabolicSlab (EuclideanSpace ℝ (Fin n)) t₀ t₁) (A₀ i j)) p =
        a i j p - A₀ i j := fun _ _ => rfl
    rw [constParabolicOp_apply, hadd, hadd, hadd, hsum_apply, hsum_apply]
    dsimp only [P]
    rw [ParabolicC2HolderSpace.parabolicOp_apply]
    simp only [hsum_apply, ParabolicHolderSpace.mulLeftL_apply, smul_eq_mul, hsub,
      ParabolicC2HolderSpace.dirSecondDerivHolderL_apply,
      ParabolicC2HolderSpace.dirDerivHolderL_apply, ParabolicC2HolderSpace.valueHolderL_apply]
    have hsplit : ∑ i : Fin n, ∑ j : Fin n, (a i j p - A₀ i j) *
          u.hess p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        (∑ i : Fin n, ∑ j : Fin n,
          a i j p * u.hess p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
        (∑ i : Fin n, ∑ j : Fin n,
          A₀ i j * u.hess p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [hsplit]; ring
  have hdiff_sup : ∀ i j,
      ‖holderSpace_toBCF (a i j - holderSpace_const (A₀ i j))‖ ≤ δ := fun i j =>
    (BoundedContinuousFunction.norm_le hδ_pos.le).mpr fun p => by
      rw [holderSpace_toBCF_apply]
      change |a i j p - A₀ i j| ≤ δ
      exact hosc i j p
  have hterm2 : ∀ i j,
      ‖ParabolicHolderSpace.mulLeftL (a i j - holderSpace_const (A₀ i j))
        (ParabolicC2HolderSpace.dirSecondDerivHolderL
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) u)‖ ≤
      δ * ‖u‖ + K₁ * (ε * ‖u‖ + C₂ * ‖u.val‖) := fun i j => by
    have h1 := ParabolicHolderSpace.norm_mulLeftL_refined_le
      (a i j - holderSpace_const (A₀ i j))
      (ParabolicC2HolderSpace.dirSecondDerivHolderL
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) u)
    have h2 : ‖ParabolicC2HolderSpace.dirSecondDerivHolderL
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) u‖ ≤ ‖u‖ :=
      (norm_dirSecondDerivHolderL_le u i j).trans (by
        rw [ParabolicC2HolderSpace.norm_def]
        linarith [norm_nonneg u.val, norm_nonneg u.grad, norm_nonneg u.dt])
    have h3 : (nnHolderNorm α (fun p : ParabolicSlab (EuclideanSpace ℝ (Fin n)) t₀ t₁ =>
        (a i j - holderSpace_const (α := α)
          (X := ParabolicSlab (EuclideanSpace ℝ (Fin n)) t₀ t₁) (A₀ i j)) p) : ℝ) ≤ K₁ :=
      (nnholderNorm_sub_const_le (a i j) (A₀ i j)).trans (ha_K₁ i j)
    have h4 : ‖holderSpace_toBCF (ParabolicC2HolderSpace.dirSecondDerivHolderL
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) u)‖ ≤
        ε * ‖u‖ + C₂ * ‖u.val‖ :=
      (norm_toBCF_dirSecondDerivHolderL_le u i j).trans (hint₂ u)
    have hmul1 : ‖holderSpace_toBCF (a i j - holderSpace_const (A₀ i j))‖ *
          ‖ParabolicC2HolderSpace.dirSecondDerivHolderL
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) u‖ ≤
        δ * ‖u‖ := mul_le_mul (hdiff_sup i j) h2 (norm_nonneg _) hδ_pos.le
    have hmul2 : (nnHolderNorm α (fun p : ParabolicSlab (EuclideanSpace ℝ (Fin n)) t₀ t₁ =>
          (a i j - holderSpace_const (α := α)
            (X := ParabolicSlab (EuclideanSpace ℝ (Fin n)) t₀ t₁) (A₀ i j)) p) : ℝ) *
          ‖holderSpace_toBCF (ParabolicC2HolderSpace.dirSecondDerivHolderL
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) u)‖ ≤
        K₁ * (ε * ‖u‖ + C₂ * ‖u.val‖) :=
      mul_le_mul h3 h4 (norm_nonneg _) hK₁_pos.le
    exact h1.trans (add_le_add hmul1 hmul2)
  have hterm1 : ∀ i,
      ‖ParabolicHolderSpace.mulLeftL (b i)
        (ParabolicC2HolderSpace.dirDerivHolderL hα1.le (EuclideanSpace.single i 1) u)‖ ≤
      K₁ * (ε * ‖u‖ + C₃ * ‖u.val‖) := fun i =>
    (ParabolicHolderSpace.norm_mulLeftL_le _ _).trans
      (mul_le_mul (hb_K₁ i) ((norm_dirDerivHolderL_le hα1.le u i).trans (hint₁ u))
        (norm_nonneg _) hK₁_pos.le)
  have hterm0 :
      ‖ParabolicHolderSpace.mulLeftL c (ParabolicC2HolderSpace.valueHolderL hα1.le u)‖ ≤
      K₁ * (ε * ‖u‖ + C₄ * ‖u.val‖) :=
    (ParabolicHolderSpace.norm_mulLeftL_le _ _).trans
      (mul_le_mul hc_K₁ (hint₀ u) (norm_nonneg _) hK₁_pos.le)
  have hsum2 : ‖∑ i : Fin n, ∑ j : Fin n,
        ParabolicHolderSpace.mulLeftL (a i j - holderSpace_const (A₀ i j))
          (ParabolicC2HolderSpace.dirSecondDerivHolderL
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) u)‖ ≤
      (n : ℝ) ^ 2 * (δ * ‖u‖ + K₁ * (ε * ‖u‖ + C₂ * ‖u.val‖)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin n, ‖∑ j : Fin n, _‖
        ≤ ∑ i : Fin n, ∑ j : Fin n, (δ * ‖u‖ + K₁ * (ε * ‖u‖ + C₂ * ‖u.val‖)) :=
          Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ => hterm2 i j)
      _ = (n : ℝ) ^ 2 * (δ * ‖u‖ + K₁ * (ε * ‖u‖ + C₂ * ‖u.val‖)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsum1 : ‖∑ i : Fin n, ParabolicHolderSpace.mulLeftL (b i)
        (ParabolicC2HolderSpace.dirDerivHolderL hα1.le (EuclideanSpace.single i 1) u)‖ ≤
      (n : ℝ) * (K₁ * (ε * ‖u‖ + C₃ * ‖u.val‖)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin n, ‖_‖
        ≤ ∑ i : Fin n, (K₁ * (ε * ‖u‖ + C₃ * ‖u.val‖)) :=
          Finset.sum_le_sum fun i _ => hterm1 i
      _ = (n : ℝ) * (K₁ * (ε * ‖u‖ + C₃ * ‖u.val‖)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hconst_op_bd : ‖constParabolicOp A₀ u‖ ≤ ‖P u‖ +
      ((n : ℝ) ^ 2 * δ + ((n : ℝ) ^ 2 + (n : ℝ) + 1) * K₁ * ε) * ‖u‖ +
      K₁ * ((n : ℝ) ^ 2 * C₂ + (n : ℝ) * C₃ + C₄) * ‖u.val‖ := by
    rw [hid]
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl hsum2)) hsum1)) hterm0)).trans ?_
    exact le_of_eq (by ring)
  have hu_base : ‖u‖ ≤ C₁ * (‖constParabolicOp A₀ u‖ +
      ‖ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u‖) := by
    have hcu := hconst ht htmax hAsymm hlow hup u
    have hcl : 0 ≤ ‖constParabolicOp A₀ u‖ +
        ‖ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u‖ := by positivity
    exact hcu.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) hcl)
  have hδ_abs : C₁ * ((n : ℝ) ^ 2 * δ) ≤ 1 / 4 := by
    have hle : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 + 1 := by linarith
    have hc' : C₁ * ((n : ℝ) ^ 2 * δ) ≤ C₁ * (((n : ℝ) ^ 2 + 1) * δ) := by gcongr
    have heq : C₁ * (((n : ℝ) ^ 2 + 1) * δ) = 1 / 4 := by
      dsimp only [δ]; field_simp
    linarith
  have hε_abs : C₁ * (((n : ℝ) ^ 2 + (n : ℝ) + 1) * K₁ * ε) = 1 / 4 := by
    dsimp only [ε]; field_simp
  have hu_comb : ‖u‖ ≤ (1 / 2 : ℝ) * ‖u‖ +
      C₁ * ‖P u‖ + C₁ * ‖ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u‖ +
      C₁ * K₁ * ((n : ℝ) ^ 2 * C₂ + (n : ℝ) * C₃ + C₄) * ‖u.val‖ := by
    calc ‖u‖ ≤ C₁ * (‖constParabolicOp A₀ u‖ +
          ‖ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u‖) := hu_base
      _ ≤ C₁ * (‖P u‖ + ((n : ℝ) ^ 2 * δ + ((n : ℝ) ^ 2 + (n : ℝ) + 1) * K₁ * ε) * ‖u‖ +
            K₁ * ((n : ℝ) ^ 2 * C₂ + (n : ℝ) * C₃ + C₄) * ‖u.val‖ +
            ‖ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u‖) := by gcongr
      _ = (C₁ * ((n : ℝ) ^ 2 * δ) + C₁ * (((n : ℝ) ^ 2 + (n : ℝ) + 1) * K₁ * ε)) * ‖u‖ +
            C₁ * ‖P u‖ + C₁ * ‖ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u‖ +
            C₁ * K₁ * ((n : ℝ) ^ 2 * C₂ + (n : ℝ) * C₃ + C₄) * ‖u.val‖ := by ring
      _ ≤ (1 / 4 + 1 / 4) * ‖u‖ +
            C₁ * ‖P u‖ + C₁ * ‖ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u‖ +
            C₁ * K₁ * ((n : ℝ) ^ 2 * C₂ + (n : ℝ) * C₃ + C₄) * ‖u.val‖ := by
          gcongr; linarith [hδ_abs, hε_abs]
      _ = _ := by ring
  let S : ℝ := ‖P u‖ + ‖ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u‖ + ‖u.val‖
  have h1 : ‖P u‖ ≤ S := by
    dsimp [S]
    linarith [norm_nonneg (ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u),
      norm_nonneg u.val]
  have h2 : ‖ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u‖ ≤ S := by
    dsimp [S]; linarith [norm_nonneg (P u), norm_nonneg u.val]
  have h3 : ‖u.val‖ ≤ S := by
    dsimp [S]
    linarith [norm_nonneg (P u),
      norm_nonneg (ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u)]
  have hC1_K : C₁ * ‖P u‖ + C₁ * ‖ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u‖ +
      C₁ * K₁ * ((n : ℝ) ^ 2 * C₂ + (n : ℝ) * C₃ + C₄) * ‖u.val‖ ≤
      (C₁ + C₁ * K₁ * ((n : ℝ) ^ 2 * C₂ + (n : ℝ) * C₃ + C₄)) * S := by
    have hs1 : ‖P u‖ + ‖ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u‖ ≤ S := by
      dsimp [S]; linarith [norm_nonneg u.val]
    have hC1S : C₁ * (‖P u‖ + ‖ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u‖) ≤
        C₁ * S := mul_le_mul_of_nonneg_left hs1 hC₁_pos.le
    have ha2 : C₁ * K₁ * ((n : ℝ) ^ 2 * C₂ + (n : ℝ) * C₃ + C₄) * ‖u.val‖ ≤
        C₁ * K₁ * ((n : ℝ) ^ 2 * C₂ + (n : ℝ) * C₃ + C₄) * S := by gcongr
    linarith
  have hfinal : (1 / 2 : ℝ) * ‖u‖ ≤
      (C₁ + C₁ * K₁ * ((n : ℝ) ^ 2 * C₂ + (n : ℝ) * C₃ + C₄)) * S := by
    linarith [hu_comb, hC1_K]
  dsimp only [C]
  linarith

end SmallOscillation

section GlobalEstimate

/-- **Global variable-coefficient parabolic Schauder estimate:** for `0 < α < 1`, `0 < lam`,
`K`, and `T_max`, there exists `C ≥ 0` depending only on `n, α, lam, K, T_max` such that for every
`t₀ < t₁` with `t₁ - t₀ ≤ T_max`, every `a, b, c` in `ParabolicHolderSpace α` with norms at most
`K` and `lam`-uniformly elliptic `a`, and every `u : ParabolicC2HolderSpace α E t₀ t₁ ℝ`,
`‖u‖ ≤ C * (‖parabolicOp hα1.le a b c u‖ + ‖traceAt t₀ u‖)`
(`Lad`, Ch. IV; `GilTru`, Ch. 6, Lemma 6.1 and Theorem 6.2). -/
theorem parabolic_schauder_global {n : ℕ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) (K T_max : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
        ∀ {a : Fin n → Fin n → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ}
          {b : Fin n → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ}
          {c : ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ},
          (∀ (p : ParabolicSlab (EuclideanSpace ℝ (Fin n)) t₀ t₁)
            (ξ : EuclideanSpace ℝ (Fin n)),
            lam * ‖ξ‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, a i j p * ξ i * ξ j) →
          (∀ i j, ‖a i j‖ ≤ K) → (∀ i, ‖b i‖ ≤ K) → ‖c‖ ≤ K →
          ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ,
            ‖u‖ ≤ C * (‖ParabolicC2HolderSpace.parabolicOp hα1.le a b c u‖ +
              ‖ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u‖) := by
  let K₀ : ℝ := max K 0
  have hK₀_nn : 0 ≤ K₀ := le_max_right K 0
  let K₁ : ℝ := K₀ + 1
  have hK₁_pos : 0 < K₁ := by positivity
  obtain ⟨δ, hδ_pos, hsmall⟩ := parabolic_schauder_small_oscillation (n := n) hα0 hα1 hlam
    (Lam := (n : ℝ) * K₀) T_max
  let r : ℝ := min 1 ((δ / ((8 : ℝ) ^ (α : ℝ) * K₁)) ^ ((α : ℝ)⁻¹))
  have hr_pos : 0 < r := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hr_le_one : r ≤ 1 := min_le_left _ _
  have hr_osc : K₀ * (8 * r) ^ (α : ℝ) ≤ δ := by
    have hr_le_rpow : r ≤ (δ / ((8 : ℝ) ^ (α : ℝ) * K₁)) ^ ((α : ℝ)⁻¹) := min_le_right _ _
    have hα_pos : (0 : ℝ) < (α : ℝ) := hα0
    have hr_pow : r ^ (α : ℝ) ≤ δ / ((8 : ℝ) ^ (α : ℝ) * K₁) := by
      calc r ^ (α : ℝ) ≤ ((δ / ((8 : ℝ) ^ (α : ℝ) * K₁)) ^ ((α : ℝ)⁻¹)) ^ (α : ℝ) :=
            Real.rpow_le_rpow hr_pos.le hr_le_rpow hα_pos.le
        _ = δ / ((8 : ℝ) ^ (α : ℝ) * K₁) :=
            Real.rpow_inv_rpow (by positivity) hα_pos.ne'
    calc K₀ * (8 * r) ^ (α : ℝ) = K₀ * (8 : ℝ) ^ (α : ℝ) * r ^ (α : ℝ) := by
          rw [Real.mul_rpow (by positivity) hr_pos.le]; ring
      _ ≤ K₁ * (8 : ℝ) ^ (α : ℝ) * (δ / ((8 : ℝ) ^ (α : ℝ) * K₁)) := by
          gcongr; dsimp [K₁]; linarith
      _ = δ := by field_simp
  obtain ⟨M_r, C_loc, _hM_r_nn, hC_loc_nn, hlocal⟩ :=
    parabolic_schauder_local_zero_trace hα1.le hK₀_nn hδ_pos hsmall hr_pos hr_le_one hr_osc
  obtain ⟨C_patch, hC_patch_nn, hpatch⟩ :=
    parabolic_schauder_patching_zero_trace hα0 hα1 hlam hK₀_nn hr_pos hC_loc_nn hlocal
  obtain ⟨C_heat, hC_heat_nn, hheat⟩ := heat_parabolicC2Holder_exists_estimate (n := n) hα0 hα1
    T_max
  let M_op : ℝ := 1 + (n : ℝ) ^ 2 * K₀ + 5 * (n : ℝ) * K₀ + 5 * K₀
  have hM_op_nn : 0 ≤ M_op := by positivity
  let C : ℝ := max C_patch (C_patch * (M_op * C_heat) + C_heat)
  refine ⟨C, by positivity, fun {t₀ t₁} ht htmax {a b c} hlam_a ha hb hc u => ?_⟩
  let aSym : Fin n → Fin n → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ :=
    fun i j => (1 / 2 : ℝ) • (a i j + a j i)
  have haSym_symm : ∀ i j p, aSym i j p = aSym j i p := fun i j p => by
    have happ1 : aSym i j p = (1 / 2 : ℝ) * (a i j p + a j i p) := rfl
    have happ2 : aSym j i p = (1 / 2 : ℝ) * (a j i p + a i j p) := rfl
    rw [happ1, happ2, add_comm]
  have haSym_lam : ∀ (p : ParabolicSlab (EuclideanSpace ℝ (Fin n)) t₀ t₁)
      (ξ : EuclideanSpace ℝ (Fin n)),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, aSym i j p * ξ i * ξ j := fun p ξ => by
    have h1 := hlam_a p ξ
    have h2 : lam * ‖ξ‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, a j i p * ξ i * ξ j := by
      rw [Finset.sum_comm]
      exact h1.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    have hsum : ∑ i : Fin n, ∑ j : Fin n, aSym i j p * ξ i * ξ j =
        (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, a i j p * ξ i * ξ j) +
          (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, a j i p * ξ i * ξ j) := by
      have hterm : ∀ i j : Fin n, aSym i j p * ξ i * ξ j =
          (1 / 2 : ℝ) * (a i j p * ξ i * ξ j) + (1 / 2 : ℝ) * (a j i p * ξ i * ξ j) :=
        fun i j => by
          have happ : aSym i j p = (1 / 2 : ℝ) * (a i j p + a j i p) := rfl
          rw [happ]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum]; linarith
  have haSym_K₀ : ∀ i j, ‖aSym i j‖ ≤ K₀ := fun i j => by
    dsimp only [aSym]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hadd : ‖a i j + a j i‖ ≤ K₀ + K₀ :=
      (norm_add_le _ _).trans (add_le_add ((ha i j).trans (le_max_left K 0))
        ((ha j i).trans (le_max_left K 0)))
    linarith
  have hb_K₀ : ∀ i, ‖b i‖ ≤ K₀ := fun i => (hb i).trans (le_max_left K 0)
  have hc_K₀ : ‖c‖ ≤ K₀ := hc.trans (le_max_left K 0)
  let g := ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u
  obtain ⟨w, _hw_pde, hw_trace, hw_norm⟩ := hheat ht htmax 0 g
  rw [norm_zero, zero_add] at hw_norm
  let v := u - w
  have hv_trace : ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ v = 0 := by
    rw [map_sub, hw_trace, sub_self]
  have hv_bound := hpatch ht htmax haSym_symm haSym_lam haSym_K₀ hb_K₀ hc_K₀ v hv_trace
  have hPw : ‖ParabolicC2HolderSpace.parabolicOp hα1.le aSym b c w‖ ≤ M_op * ‖w‖ := by
    refine (ParabolicC2HolderSpace.norm_parabolicOp_le hα1.le aSym b c w).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
    have hsum_a : ∑ i : Fin n, ∑ j : Fin n, ‖aSym i j‖ ≤ (n : ℝ) ^ 2 * K₀ := by
      calc ∑ i : Fin n, ∑ j : Fin n, ‖aSym i j‖ ≤ ∑ _i : Fin n, ∑ _j : Fin n, K₀ :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => haSym_K₀ i j
        _ = (n : ℝ) ^ 2 * K₀ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hsum_b : ∑ i : Fin n, ‖b i‖ ≤ (n : ℝ) * K₀ := by
      calc ∑ i : Fin n, ‖b i‖ ≤ ∑ _i : Fin n, K₀ := Finset.sum_le_sum fun i _ => hb_K₀ i
        _ = (n : ℝ) * K₀ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [M_op]
    linarith [hsum_a, hsum_b, hc_K₀]
  have hop_sym : ParabolicC2HolderSpace.parabolicOp hα1.le aSym b c u =
      ParabolicC2HolderSpace.parabolicOp hα1.le a b c u :=
    parabolicOp_symmetrize hα1.le a b c u
  have hPv : ‖ParabolicC2HolderSpace.parabolicOp hα1.le aSym b c v‖ ≤
      ‖ParabolicC2HolderSpace.parabolicOp hα1.le a b c u‖ + (M_op * C_heat) * ‖g‖ := by
    have hv_eq : ParabolicC2HolderSpace.parabolicOp hα1.le aSym b c v =
        ParabolicC2HolderSpace.parabolicOp hα1.le aSym b c u -
        ParabolicC2HolderSpace.parabolicOp hα1.le aSym b c w := map_sub _ u w
    rw [hv_eq, hop_sym]
    calc ‖ParabolicC2HolderSpace.parabolicOp hα1.le a b c u -
          ParabolicC2HolderSpace.parabolicOp hα1.le aSym b c w‖
        ≤ ‖ParabolicC2HolderSpace.parabolicOp hα1.le a b c u‖ +
            ‖ParabolicC2HolderSpace.parabolicOp hα1.le aSym b c w‖ := norm_sub_le _ _
      _ ≤ ‖ParabolicC2HolderSpace.parabolicOp hα1.le a b c u‖ + M_op * ‖w‖ := by gcongr
      _ ≤ ‖ParabolicC2HolderSpace.parabolicOp hα1.le a b c u‖ + M_op * (C_heat * ‖g‖) := by
          gcongr
      _ = _ := by ring
  have hu_eq : u = v + w := by simp only [v]; abel
  calc ‖u‖ = ‖v + w‖ := by rw [hu_eq]
    _ ≤ ‖v‖ + ‖w‖ := norm_add_le v w
    _ ≤ C_patch * ‖ParabolicC2HolderSpace.parabolicOp hα1.le aSym b c v‖ + C_heat * ‖g‖ :=
        add_le_add hv_bound hw_norm
    _ ≤ C_patch * (‖ParabolicC2HolderSpace.parabolicOp hα1.le a b c u‖ +
          (M_op * C_heat) * ‖g‖) + C_heat * ‖g‖ := by
        gcongr
    _ = C_patch * ‖ParabolicC2HolderSpace.parabolicOp hα1.le a b c u‖ +
          (C_patch * (M_op * C_heat) + C_heat) * ‖g‖ := by ring
    _ ≤ C * ‖ParabolicC2HolderSpace.parabolicOp hα1.le a b c u‖ + C * ‖g‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    _ = C * (‖ParabolicC2HolderSpace.parabolicOp hα1.le a b c u‖ + ‖g‖) := by ring

/-- **Cauchy uniqueness for uniformly parabolic variable-coefficient equations (`t₀ < t₁`):**
under `0 < α < 1` and uniform `lam`-ellipticity of `a` with `‖a i j‖, ‖b i‖, ‖c‖ ≤ K`, two
elements with equal `parabolicOp hα1.le a b c` and equal `traceAt t₀` are equal
(`Lad`, Ch. IV). -/
theorem parabolic_schauder_unique {n : ℕ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) {t₀ t₁ : ℝ} (ht : t₀ < t₁) {lam K : ℝ} (hlam : 0 < lam)
    {a : Fin n → Fin n → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ}
    {b : Fin n → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ}
    {c : ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ}
    (hlam_a : ∀ (p : ParabolicSlab (EuclideanSpace ℝ (Fin n)) t₀ t₁)
      (ξ : EuclideanSpace ℝ (Fin n)),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, a i j p * ξ i * ξ j)
    (ha : ∀ i j, ‖a i j‖ ≤ K) (hb : ∀ i, ‖b i‖ ≤ K) (hc : ‖c‖ ≤ K)
    {u₁ u₂ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ}
    (hpde : ParabolicC2HolderSpace.parabolicOp hα1.le a b c u₁ =
      ParabolicC2HolderSpace.parabolicOp hα1.le a b c u₂)
    (hinit : ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u₁ =
      ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u₂) :
    u₁ = u₂ := by
  obtain ⟨C, _hC, hest⟩ := parabolic_schauder_global (n := n) hα0 hα1 hlam K (t₁ - t₀)
  have hsub := hest ht (le_refl _) hlam_a ha hb hc (u₁ - u₂)
  rw [map_sub, hpde, sub_self, norm_zero, map_sub, hinit, sub_self, norm_zero, add_zero,
    mul_zero] at hsub
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hsub)

/-- **Ladyženskaja–Solonnikov–Ural'ceva (LSU) Schauder estimate:** augments
`parabolic_schauder_global` with the `(1 + α) / 2` time-Hölder seminorm of `Du`
(`Lad`, Ch. I, Lemma 1.1 and Ch. IV). -/
theorem parabolic_schauder_lsu_estimate {n : ℕ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) (K T_max : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
        ∀ {a : Fin n → Fin n → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ}
          {b : Fin n → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ}
          {c : ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ},
          (∀ (p : ParabolicSlab (EuclideanSpace ℝ (Fin n)) t₀ t₁)
            (ξ : EuclideanSpace ℝ (Fin n)),
            lam * ‖ξ‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, a i j p * ξ i * ξ j) →
          (∀ i j, ‖a i j‖ ≤ K) → (∀ i, ‖b i‖ ≤ K) → ‖c‖ ≤ K →
          ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ,
            ‖u‖ + (⨆ x : EuclideanSpace ℝ (Fin n),
                (nnHolderNorm ((1 + α) / 2) (fun t : Set.Icc t₀ t₁ => u.grad ⟨x, t⟩) : ℝ)) ≤
              C * (‖ParabolicC2HolderSpace.parabolicOp hα1.le a b c u‖ +
                ‖ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u‖) := by
  obtain ⟨C₀, hC₀, hglob⟩ := parabolic_schauder_global (n := n) hα0 hα1 hlam K T_max
  refine ⟨2 * C₀, by positivity, fun {t₀ t₁} ht htmax {a b c} hlam_a ha hb hc u => ?_⟩
  have htime_le : ∀ x : EuclideanSpace ℝ (Fin n),
      (nnHolderNorm ((1 + α) / 2) (fun t : Set.Icc t₀ t₁ => u.grad ⟨x, t⟩) : ℝ) ≤ ‖u‖ := fun x => by
    have hhw : HolderWith (Real.toNNReal (‖u.dt‖ + ‖u.hess‖)) ((1 + α) / 2)
        (fun t : Set.Icc t₀ t₁ => u.grad ⟨x, t⟩) :=
      holderOnWith_univ.mp (holderOnWith_of_dist_le fun t _ s _ => by
        rw [Real.coe_toNNReal _ (add_nonneg (norm_nonneg _) (norm_nonneg _)), dist_eq_norm,
          Subtype.dist_eq]
        simpa only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_one, NNReal.coe_ofNat] using
          u.norm_spaceDeriv_time_sub_le x t s)
    have h1 := (NNReal.coe_le_coe.mpr hhw.nnholderNorm_le).trans_eq
      (Real.coe_toNNReal _ (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    have h2 : ‖u.dt‖ + ‖u.hess‖ ≤ ‖u‖ := by
      rw [ParabolicC2HolderSpace.norm_def]; linarith [norm_nonneg u.val, norm_nonneg u.grad]
    exact h1.trans h2
  have hsup_le : (⨆ x : EuclideanSpace ℝ (Fin n),
      (nnHolderNorm ((1 + α) / 2) (fun t : Set.Icc t₀ t₁ => u.grad ⟨x, t⟩) : ℝ)) ≤ ‖u‖ :=
    ciSup_le htime_le
  have hu_le := hglob ht htmax hlam_a ha hb hc u
  linarith

end GlobalEstimate

end PDEBase.Parabolic
