/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Holder.ParabolicSpace

/-! # Parabolic Hölder interpolation inequalities and refined product bounds

Refined product estimates in `HolderSpace` and `ParabolicHolderSpace` separating the supremum
norm of the coefficient from its Hölder seminorm, interval-uniform Ehrling interpolation
inequalities for `ParabolicC2HolderSpace` (`‖u‖_∞`, `‖Du‖_{α,α/2}`, and `‖D²u‖_∞`), Lipschitz
criterion for `ParabolicHolderSpace`, and symmetry of `u.hess`.

Sources: D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second
Order* (`GilTru`), §6.8 (Lemma 6.32, p. 130); O. A. Ladyženskaja, V. A. Solonnikov, and
N. N. Ural'ceva, *Linear and Quasilinear Equations of Parabolic Type* (`Lad`), Chapter I, §1
and Chapter IV (no local PDF in `literature/`). -/

open Filter Metric Set Topology

open scoped BoundedContinuousFunction ENNReal NNReal

namespace AnalysisBase.Holder

noncomputable section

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

private theorem opNorm_le_of_ball {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] G) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : E, ‖v‖ ≤ 1 → ‖L v‖ ≤ C) : ‖L‖ ≤ C := by
  refine L.opNorm_le_bound hC fun v => ?_
  by_cases hv : v = 0
  · subst hv; simp
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let w : E := ‖v‖⁻¹ • v
    have hw : ‖w‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
    have hv_eq : v = ‖v‖ • w := by simp [w, smul_smul, hvn.ne']
    calc ‖L v‖ = ‖v‖ * ‖L w‖ := by
          conv_lhs => rw [hv_eq, map_smul, norm_smul, Real.norm_of_nonneg hvn.le]
      _ ≤ ‖v‖ * C := mul_le_mul_of_nonneg_left (h w hw) hvn.le
      _ = C * ‖v‖ := mul_comm _ _

end Helpers

section RefinedProduct

/-- Refined bilinear product bound in `HolderSpace α X`: separates `‖a‖_∞ * ‖h‖_{0,α}` from
`[a]_α * ‖h‖_∞`. -/
theorem norm_holderSpace_compBilinear_refined_le {α : ℝ≥0} {X G₁ G₂ G₃ : Type*} [MetricSpace X]
    [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    [NormedAddCommGroup G₃] [NormedSpace ℝ G₃]
    (B : G₁ →L[ℝ] G₂ →L[ℝ] G₃) (a : HolderSpace α X G₁) (h : HolderSpace α X G₂) :
    ‖holderSpace_compBilinear B a h‖ ≤
      ‖B‖ * (‖holderSpace_toBCF a‖ * ‖h‖ +
        (nnHolderNorm α (a : X → G₁) : ℝ) * ‖holderSpace_toBCF h‖) := by
  let p : HolderSpace α X G₃ := holderSpace_compBilinear B a h
  have hsup : ‖holderSpace_toBCF p‖ ≤
      ‖B‖ * ‖holderSpace_toBCF a‖ * ‖holderSpace_toBCF h‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
    rw [holderSpace_toBCF_apply]
    change ‖holderSpace_compBilinear B a h x‖ ≤ _
    rw [holderSpace_compBilinear_apply]
    have ha_le : ‖a x‖ ≤ ‖holderSpace_toBCF a‖ := by
      rw [← holderSpace_toBCF_apply a x]; exact (holderSpace_toBCF a).norm_coe_le_norm x
    have hh_le : ‖h x‖ ≤ ‖holderSpace_toBCF h‖ := by
      rw [← holderSpace_toBCF_apply h x]; exact (holderSpace_toBCF h).norm_coe_le_norm x
    exact (B.le_opNorm₂ (a x) (h x)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left ha_le (norm_nonneg B)) hh_le (norm_nonneg _)
        (by positivity))
  let C_raw : ℝ :=
    ‖B‖ * (‖holderSpace_toBCF a‖ * (nnHolderNorm α (h : X → G₂) : ℝ) +
      (nnHolderNorm α (a : X → G₁) : ℝ) * ‖holderSpace_toBCF h‖)
  have hC_nn : 0 ≤ C_raw := by positivity
  have hhw : HolderWith (Real.toNNReal C_raw) α (p : X → G₃) := by
    refine holderOnWith_univ.mp (holderOnWith_of_dist_le fun x _ y _ => ?_)
    rw [Real.coe_toNNReal _ hC_nn, dist_eq_norm]
    have hdiff : p x - p y = B (a x) (h x - h y) + B (a x - a y) (h y) := by
      dsimp only [p]
      rw [holderSpace_compBilinear_apply, holderSpace_compBilinear_apply, map_sub,
        map_sub B (a x) (a y), sub_apply]
      abel
    have ha_x : ‖a x‖ ≤ ‖holderSpace_toBCF a‖ := by
      rw [← holderSpace_toBCF_apply a x]; exact (holderSpace_toBCF a).norm_coe_le_norm x
    have hh_y : ‖h y‖ ≤ ‖holderSpace_toBCF h‖ := by
      rw [← holderSpace_toBCF_apply h y]; exact (holderSpace_toBCF h).norm_coe_le_norm y
    have hdh : ‖h x - h y‖ ≤ (nnHolderNorm α (h : X → G₂) : ℝ) * dist x y ^ (α : ℝ) := by
      rw [← dist_eq_norm]; exact (holderSpace_holderWith h).dist_le x y
    have hda : ‖a x - a y‖ ≤ (nnHolderNorm α (a : X → G₁) : ℝ) * dist x y ^ (α : ℝ) := by
      rw [← dist_eq_norm]; exact (holderSpace_holderWith a).dist_le x y
    have h1 : ‖B (a x) (h x - h y)‖ ≤
        ‖B‖ * (‖holderSpace_toBCF a‖ * (nnHolderNorm α (h : X → G₂) : ℝ)) * dist x y ^ (α : ℝ) :=
      (B.le_opNorm₂ (a x) (h x - h y)).trans (by
        calc ‖B‖ * ‖a x‖ * ‖h x - h y‖
            ≤ ‖B‖ * ‖holderSpace_toBCF a‖ * ((nnHolderNorm α (h : X → G₂) : ℝ) *
                dist x y ^ (α : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left ha_x (norm_nonneg B)) hdh (norm_nonneg _)
                (by positivity)
          _ = _ := by ring)
    have h2 : ‖B (a x - a y) (h y)‖ ≤
        ‖B‖ * ((nnHolderNorm α (a : X → G₁) : ℝ) * ‖holderSpace_toBCF h‖) * dist x y ^ (α : ℝ) :=
      (B.le_opNorm₂ (a x - a y) (h y)).trans (by
        calc ‖B‖ * ‖a x - a y‖ * ‖h y‖
            ≤ ‖B‖ * ((nnHolderNorm α (a : X → G₁) : ℝ) * dist x y ^ (α : ℝ)) *
                ‖holderSpace_toBCF h‖ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hda (norm_nonneg B)) hh_y (norm_nonneg _)
                (by positivity)
          _ = _ := by ring)
    calc ‖p x - p y‖ ≤ ‖B (a x) (h x - h y)‖ + ‖B (a x - a y) (h y)‖ := by
          rw [hdiff]; exact norm_add_le _ _
      _ ≤ C_raw * dist x y ^ (α : ℝ) := by
          have := add_le_add h1 h2
          exact this.trans_eq (by dsimp only [C_raw]; ring)
  have hsemi : (nnHolderNorm α (p : X → G₃) : ℝ) ≤ C_raw := by
    have hnn := hhw.nnholderNorm_le
    exact (NNReal.coe_le_coe.mpr hnn).trans_eq (Real.coe_toNNReal _ hC_nn)
  rw [holderSpace_norm_def p, holderSpace_norm_def h]
  calc ‖holderSpace_toBCF p‖ + (nnHolderNorm α (p : X → G₃) : ℝ)
      ≤ ‖B‖ * ‖holderSpace_toBCF a‖ * ‖holderSpace_toBCF h‖ + C_raw := add_le_add hsup hsemi
    _ = ‖B‖ * (‖holderSpace_toBCF a‖ *
          (‖holderSpace_toBCF h‖ + (nnHolderNorm α (h : X → G₂) : ℝ)) +
          (nnHolderNorm α (a : X → G₁) : ℝ) * ‖holderSpace_toBCF h‖) := by
        dsimp only [C_raw]; ring

/-- Refined scalar product bound in `HolderSpace α X`:
`‖a • h‖_{0,α} ≤ ‖a‖_∞ * ‖h‖_{0,α} + [a]_α * ‖h‖_∞`. -/
theorem norm_holderSpace_smul_refined_le {α : ℝ≥0} {X F : Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : HolderSpace α X ℝ) (h : HolderSpace α X F) :
    ‖holderSpace_compBilinear (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) a h‖ ≤
      ‖holderSpace_toBCF a‖ * ‖h‖ + (nnHolderNorm α (a : X → ℝ) : ℝ) * ‖holderSpace_toBCF h‖ := by
  have h1 := norm_holderSpace_compBilinear_refined_le
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) a h
  have hlsmul : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  exact h1.trans (mul_le_of_le_one_left (by positivity) hlsmul)

/-- Refined scalar product bound for `ParabolicHolderSpace.mulLeftL`:
`‖mulLeftL a h‖ ≤ ‖a‖_∞ * ‖h‖ + [a]_α * ‖h‖_∞`. -/
theorem ParabolicHolderSpace.norm_mulLeftL_refined_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} {t₀ t₁ : ℝ}
    (a : ParabolicHolderSpace α E t₀ t₁ ℝ) (h : ParabolicHolderSpace α E t₀ t₁ F) :
    ‖ParabolicHolderSpace.mulLeftL a h‖ ≤
      ‖holderSpace_toBCF a‖ * ‖h‖ +
        (nnHolderNorm α (a : ParabolicSlab E t₀ t₁ → ℝ) : ℝ) * ‖holderSpace_toBCF h‖ :=
  norm_holderSpace_smul_refined_le a h

end RefinedProduct

section Interpolation

/-- Interval-uniform Ehrling `ε`-interpolation for `Du` (`0 ≤ α < 1`, `ε > 0`):
the constant `C ≥ 0` depends only on `ε` and `α`, uniformly in `t₀, t₁` and `u`
(`Lad`, Ch. I, §1; `GilTru`, Lemma 6.32, p. 130). -/
theorem ParabolicC2HolderSpace.spaceDeriv_interpolation_uniform
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} (hα : α < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t₀ t₁ : ℝ} (u : ParabolicC2HolderSpace α E t₀ t₁ F),
      ‖ParabolicC2HolderSpace.spaceDerivHolderL hα.le u‖ ≤ ε * ‖u‖ + C * ‖u.val‖ := by
  have h1α : 0 < 1 - (α : ℝ) := sub_pos.mpr hα
  let r₀ : ℝ := (min (ε / 6) 1) ^ ((1 - (α : ℝ))⁻¹)
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (lt_min (by positivity) zero_lt_one) _
  have hr₀_pow : r₀ ^ (1 - (α : ℝ)) = min (ε / 6) 1 :=
    Real.rpow_inv_rpow (lt_min (by positivity) zero_lt_one).le h1α.ne'
  let ρ₀ : ℝ := (ε / 6) ^ 2
  have hρ₀_pos : 0 < ρ₀ := by positivity
  let K : ℝ := 1 + 2 / r₀ ^ (α : ℝ) + 2 / ρ₀ ^ ((α : ℝ) / 2)
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (by
    have := div_nonneg zero_le_two (Real.rpow_nonneg hr₀_pos.le (α : ℝ))
    have := div_nonneg zero_le_two (Real.rpow_nonneg hρ₀_pos.le ((α : ℝ) / 2))
    dsimp [K]; linarith)
  let δ : ℝ := ε / (3 * K)
  have hδpos : 0 < δ := by positivity
  refine ⟨6 * K ^ 2 / ε, by positivity, fun {t₀ t₁} u => ?_⟩
  let Cx := Real.toNNReal (r₀ ^ (1 - (α : ℝ)) * ‖u.hess‖ + (2 / r₀ ^ (α : ℝ)) * ‖u.grad‖)
  let Ct := Real.toNNReal (Real.sqrt ρ₀ * (‖u.dt‖ + ‖u.hess‖) +
    (2 / ρ₀ ^ ((α : ℝ) / 2)) * ‖u.grad‖)
  have hx (t : Set.Icc t₀ t₁) := (holderWith_of_cutoff hr₀_pos
    (mul_nonneg (Real.rpow_nonneg hr₀_pos.le _) (norm_nonneg _)) (norm_nonneg u.grad)
    (fun x y hd => by
      have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => (u.hasFDeriv_grad t z).differentiableAt)
        (fun z _ => by rw [(u.hasFDeriv_grad t z).fderiv]; exact holderSpace_norm_apply_le u.hess _)
        (Set.mem_univ y) (Set.mem_univ x)
      have hsplit : dist x y = dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
        by_cases hxy : dist x y = 0
        · simp [hxy, Real.zero_rpow h1α.ne']
        · rw [← Real.rpow_add (lt_of_le_of_ne dist_nonneg (Ne.symm hxy))]; ring_nf; simp
      rw [← dist_eq_norm, ← dist_eq_norm] at hmv
      calc dist (u.grad ⟨x, t⟩) (u.grad ⟨y, t⟩) ≤ ‖u.hess‖ * dist x y := hmv
        _ = (‖u.hess‖ * dist x y ^ (1 - (α : ℝ))) * dist x y ^ (α : ℝ) := by
            rw [mul_assoc, ← hsplit]
        _ ≤ (r₀ ^ (1 - (α : ℝ)) * ‖u.hess‖) * dist x y ^ (α : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
            rw [mul_comm ‖u.hess‖]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow dist_nonneg hd h1α.le) (norm_nonneg _))
    (fun x y => by
      rw [dist_eq_norm]; exact (norm_sub_le _ _).trans
        (by linarith [u.grad.norm_coe_le_norm ⟨x, t⟩, u.grad.norm_coe_le_norm ⟨y, t⟩]))).dist_le
  have ht (x : E) := (holderWith_of_cutoff (α := α / 2)
    (f := fun t : Set.Icc t₀ t₁ => u.grad ⟨x, t⟩) (r₀ := ρ₀)
    (K₁ := Real.sqrt ρ₀ * (‖u.dt‖ + ‖u.hess‖)) (M := ‖u.grad‖) hρ₀_pos
    (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) (norm_nonneg u.grad)
    (fun (t s : Set.Icc t₀ t₁) hd => by
      have hsplit : dist t.1 s.1 ^ ((1 + (α : ℝ)) / 2) =
          Real.sqrt (dist t.1 s.1) * dist t.1 s.1 ^ ((α : ℝ) / 2) := by
        by_cases hts : dist t.1 s.1 = 0
        · simp [hts, Real.zero_rpow (show (1 + (α : ℝ)) / 2 ≠ 0 by positivity)]
        · rw [Real.sqrt_eq_rpow, ← Real.rpow_add (lt_of_le_of_ne dist_nonneg (Ne.symm hts))]
          congr 1; ring
      rw [Subtype.dist_eq] at hd
      rw [dist_eq_norm]; simp only [Subtype.dist_eq, NNReal.coe_div, NNReal.coe_ofNat]
      calc ‖u.grad ⟨x, t⟩ - u.grad ⟨x, s⟩‖
          ≤ (‖u.dt‖ + ‖u.hess‖) * dist t.1 s.1 ^ ((1 + (α : ℝ)) / 2) :=
            u.norm_spaceDeriv_time_sub_le x t s
        _ = (Real.sqrt (dist t.1 s.1) * (‖u.dt‖ + ‖u.hess‖)) * dist t.1 s.1 ^ ((α : ℝ) / 2) := by
            rw [hsplit]; ring
        _ ≤ (Real.sqrt ρ₀ * (‖u.dt‖ + ‖u.hess‖)) * dist t.1 s.1 ^ ((α : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hd)
              (by positivity)) (Real.rpow_nonneg dist_nonneg _))
    (fun (t s : Set.Icc t₀ t₁) => by
      rw [dist_eq_norm]; exact (norm_sub_le _ _).trans
        (by linarith [u.grad.norm_coe_le_norm ⟨x, t⟩, u.grad.norm_coe_le_norm ⟨x, s⟩]))).dist_le
  let v := ParabolicHolderSpace.ofSpatialTemporalHolder (Cx := Cx) (Ct := Ct)
    u.grad u.grad.continuous (fun p => u.grad.norm_coe_le_norm p) hx (fun x t s => by
      simpa only [Subtype.dist_eq, NNReal.coe_div, NNReal.coe_ofNat] using ht x t s)
  have heq : ParabolicC2HolderSpace.spaceDerivHolderL hα.le u = v := holderSpace_ext fun p => rfl
  have hbd_v := ParabolicHolderSpace.norm_ofSpatialTemporalHolder_le (Cx := Cx) (Ct := Ct)
    (norm_nonneg u.grad) u.grad u.grad.continuous (fun p => u.grad.norm_coe_le_norm p) hx
    (fun x t s => by
      simpa only [Subtype.dist_eq, NNReal.coe_div, NNReal.coe_ofNat] using ht x t s)
  have hCx_le : (Cx : ℝ) ≤ (ε / 6) * ‖u.hess‖ + (2 / r₀ ^ (α : ℝ)) * ‖u.grad‖ := by
    dsimp only [Cx]
    rw [Real.coe_toNNReal _ (add_nonneg (mul_nonneg (Real.rpow_nonneg hr₀_pos.le _) (norm_nonneg _))
      (mul_nonneg (div_nonneg zero_le_two (Real.rpow_nonneg hr₀_pos.le _)) (norm_nonneg _))),
      hr₀_pow]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (min_le_left (ε / 6) 1) (norm_nonneg u.hess)) le_rfl
  have hCt_le : (Ct : ℝ) ≤
      (ε / 6) * (‖u.dt‖ + ‖u.hess‖) + (2 / ρ₀ ^ ((α : ℝ) / 2)) * ‖u.grad‖ := by
    have hsqrt_ρ₀ : Real.sqrt ρ₀ = ε / 6 := Real.sqrt_sq (by positivity)
    dsimp only [Ct]
    rw [Real.coe_toNNReal _ (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
      (mul_nonneg (div_nonneg zero_le_two (Real.rpow_nonneg hρ₀_pos.le _)) (norm_nonneg _))),
      hsqrt_ρ₀]
  have hint := u.norm_spaceDeriv_le_interp hδpos
  have hKd : K * (δ * ‖u.hess‖ + (2 / δ) * ‖u.val‖) =
      (ε / 3) * ‖u.hess‖ + (6 * K ^ 2 / ε) * ‖u.val‖ := by
    dsimp [δ]; field_simp; ring
  have hhess_le : ‖u.hess‖ ≤ ‖u‖ := by
    rw [ParabolicC2HolderSpace.norm_def]
    linarith [norm_nonneg u.val, norm_nonneg u.grad, norm_nonneg u.dt]
  have hdt_hess : ‖u.dt‖ + 2 * ‖u.hess‖ ≤ 2 * ‖u‖ := by
    rw [ParabolicC2HolderSpace.norm_def]
    linarith [norm_nonneg u.val, norm_nonneg u.grad, norm_nonneg u.hess, norm_nonneg u.dt]
  rw [heq]
  calc ‖v‖ ≤ ‖u.grad‖ + Cx + Ct := hbd_v
    _ ≤ K * ‖u.grad‖ + (ε / 6) * (‖u.dt‖ + 2 * ‖u.hess‖) := by
        have hKmul : K * ‖u.grad‖ = ‖u.grad‖ + (2 / r₀ ^ (α : ℝ)) * ‖u.grad‖ +
            (2 / ρ₀ ^ ((α : ℝ) / 2)) * ‖u.grad‖ := by dsimp [K]; ring
        have hεmul : (ε / 6) * (‖u.dt‖ + 2 * ‖u.hess‖) =
            (ε / 6) * ‖u.hess‖ + (ε / 6) * (‖u.dt‖ + ‖u.hess‖) := by ring
        linarith [hCx_le, hCt_le, hKmul, hεmul]
    _ ≤ K * (δ * ‖u.hess‖ + (2 / δ) * ‖u.val‖) + (ε / 6) * (2 * ‖u‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hint hKpos.le)
          (mul_le_mul_of_nonneg_left hdt_hess (by positivity))
    _ = (ε / 3) * ‖u.hess‖ + (ε / 3) * ‖u‖ + (6 * K ^ 2 / ε) * ‖u.val‖ := by rw [hKd]; ring
    _ ≤ (ε / 3) * ‖u‖ + (ε / 3) * ‖u‖ + (6 * K ^ 2 / ε) * ‖u.val‖ := by gcongr
    _ ≤ ε * ‖u‖ + (6 * K ^ 2 / ε) * ‖u.val‖ := by
        have hsum : (ε / 3) * ‖u‖ + (ε / 3) * ‖u‖ = (2 / 3) * (ε * ‖u‖) := by ring
        linarith [mul_nonneg hε.le (norm_nonneg u)]

/-- Interval-uniform Ehrling `ε`-interpolation for `u` in `ParabolicHolderSpace α` (`α ≤ 1`,
`ε > 0`): `‖valueHolderL hα u‖ ≤ ε * ‖u‖ + C * ‖u.val‖` with `C ≥ 0` uniform in `t₀, t₁`
(`GilTru`, Lemma 6.32, p. 130; `Lad`, Ch. I, §1). -/
theorem ParabolicC2HolderSpace.value_interpolation_uniform
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} (hα : α ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t₀ t₁ : ℝ} (u : ParabolicC2HolderSpace α E t₀ t₁ F),
      ‖ParabolicC2HolderSpace.valueHolderL hα u‖ ≤ ε * ‖u‖ + C * ‖u.val‖ := by
  have hα_le : (α : ℝ) ≤ 1 := by exact_mod_cast hα
  have h1α2 : 0 < 1 - (α : ℝ) / 2 := by linarith
  let ρ₀ : ℝ := (min (ε / 2) 1) ^ ((1 - (α : ℝ) / 2)⁻¹)
  have hρ₀_pos : 0 < ρ₀ := Real.rpow_pos_of_pos (lt_min (by positivity) zero_lt_one) _
  have hρ₀_pow : ρ₀ ^ (1 - (α : ℝ) / 2) = min (ε / 2) 1 :=
    Real.rpow_inv_rpow (lt_min (by positivity) zero_lt_one).le h1α2.ne'
  let C : ℝ := 3 + 4 / ε + 2 / ρ₀ ^ ((α : ℝ) / 2)
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, hC_nn, fun {t₀ t₁} u => ?_⟩
  let Cx : ℝ≥0 := Real.toNNReal (‖u.grad‖ + (2 / (1 : ℝ) ^ (α : ℝ)) * ‖u.val‖)
  let Ct : ℝ≥0 := Real.toNNReal (ρ₀ ^ (1 - (α : ℝ) / 2) * ‖u.dt‖ +
    (2 / ρ₀ ^ ((α : ℝ) / 2)) * ‖u.val‖)
  have hx (t : Set.Icc t₀ t₁) := (holderWith_of_cutoff zero_lt_one
    (norm_nonneg u.grad) (norm_nonneg u.val)
    (fun x y hd => by
      have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => (u.hasFDeriv_val t z).differentiableAt)
        (fun z _ => by rw [(u.hasFDeriv_val t z).fderiv]; exact u.grad.norm_coe_le_norm _)
        (Set.mem_univ y) (Set.mem_univ x)
      have h1 := Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd α.coe_nonneg hα_le
      rw [Real.rpow_one] at h1
      rw [← dist_eq_norm, ← dist_eq_norm] at hmv
      exact hmv.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)))
    (fun x y => by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by
        linarith [u.val.norm_coe_le_norm ⟨x, t⟩, u.val.norm_coe_le_norm ⟨y, t⟩]))).dist_le
  have ht (x : E) := (holderWith_of_cutoff (α := α / 2)
    (f := fun t : Set.Icc t₀ t₁ => u.val ⟨x, t⟩) (r₀ := ρ₀)
    (K₁ := ρ₀ ^ (1 - (α : ℝ) / 2) * ‖u.dt‖) (M := ‖u.val‖) hρ₀_pos
    (mul_nonneg (Real.rpow_nonneg hρ₀_pos.le _) (norm_nonneg u.dt)) (norm_nonneg u.val)
    (fun (t s : Set.Icc t₀ t₁) hd => by
      let φ : ℝ → F := fun τ => if hτ : τ ∈ Set.Icc t₀ t₁ then u.val ⟨x, ⟨τ, hτ⟩⟩ else 0
      have hmv := (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := φ) (f' := fun τ => if hτ : τ ∈ Set.Icc t₀ t₁ then u.dt ⟨x, ⟨τ, hτ⟩⟩ else 0)
        (fun τ hτ => by simpa only [dite_eq_left hτ] using u.hasDeriv_time x ⟨τ, hτ⟩)
        (fun τ hτ => by rw [dite_eq_left hτ]; exact holderSpace_norm_apply_le u.dt _)
        s.2 t.2
      dsimp only [φ] at hmv
      rw [dite_eq_left t.2, dite_eq_left s.2, ← dist_eq_norm, Real.norm_eq_abs, ← Real.dist_eq]
        at hmv
      have hsplit : dist t.1 s.1 =
          dist t.1 s.1 ^ (1 - (α : ℝ) / 2) * dist t.1 s.1 ^ ((α : ℝ) / 2) := by
        by_cases hts : dist t.1 s.1 = 0
        · simp [hts, Real.zero_rpow h1α2.ne']
        · rw [← Real.rpow_add (lt_of_le_of_ne dist_nonneg (Ne.symm hts))]; ring_nf; simp
      rw [Subtype.dist_eq] at hd
      simp only [Subtype.dist_eq, NNReal.coe_div, NNReal.coe_ofNat]
      calc dist (u.val ⟨x, t⟩) (u.val ⟨x, s⟩) ≤ ‖u.dt‖ * dist t.1 s.1 := hmv
        _ = (‖u.dt‖ * dist t.1 s.1 ^ (1 - (α : ℝ) / 2)) * dist t.1 s.1 ^ ((α : ℝ) / 2) := by
            rw [mul_assoc, ← hsplit]
        _ ≤ (ρ₀ ^ (1 - (α : ℝ) / 2) * ‖u.dt‖) * dist t.1 s.1 ^ ((α : ℝ) / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
            rw [mul_comm ‖u.dt‖]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow dist_nonneg hd h1α2.le) (norm_nonneg _))
    (fun (t s : Set.Icc t₀ t₁) => by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by
        linarith [u.val.norm_coe_le_norm ⟨x, t⟩, u.val.norm_coe_le_norm ⟨x, s⟩]))).dist_le
  let v := ParabolicHolderSpace.ofSpatialTemporalHolder (Cx := Cx) (Ct := Ct)
    u.val u.val.continuous (fun p => u.val.norm_coe_le_norm p) hx (fun x t s => by
      simpa only [Subtype.dist_eq, NNReal.coe_div, NNReal.coe_ofNat] using ht x t s)
  have heq : ParabolicC2HolderSpace.valueHolderL hα u = v := holderSpace_ext fun p => rfl
  have hbd_v := ParabolicHolderSpace.norm_ofSpatialTemporalHolder_le (Cx := Cx) (Ct := Ct)
    (norm_nonneg u.val) u.val u.val.continuous (fun p => u.val.norm_coe_le_norm p) hx
    (fun x t s => by
      simpa only [Subtype.dist_eq, NNReal.coe_div, NNReal.coe_ofNat] using ht x t s)
  have hCx_le : (Cx : ℝ) ≤ ‖u.grad‖ + 2 * ‖u.val‖ := by
    dsimp only [Cx]
    rw [Real.one_rpow, div_one, Real.coe_toNNReal _ (by positivity)]
  have hCt_le : (Ct : ℝ) ≤ (ε / 2) * ‖u.dt‖ + (2 / ρ₀ ^ ((α : ℝ) / 2)) * ‖u.val‖ := by
    dsimp only [Ct]
    rw [Real.coe_toNNReal _ (add_nonneg (mul_nonneg (Real.rpow_nonneg hρ₀_pos.le _) (norm_nonneg _))
      (mul_nonneg (div_nonneg zero_le_two (Real.rpow_nonneg hρ₀_pos.le _)) (norm_nonneg _))),
      hρ₀_pow]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left (ε / 2) 1) (norm_nonneg u.dt)) le_rfl
  have hgrad_le := u.norm_spaceDeriv_le_interp (δ := ε / 2) (by positivity)
  have h4ε : (2 / (ε / 2)) = 4 / ε := by ring
  rw [h4ε] at hgrad_le
  have hsum_le : ‖u.hess‖ + ‖u.dt‖ ≤ ‖u‖ := by
    rw [ParabolicC2HolderSpace.norm_def]
    linarith [norm_nonneg u.val, norm_nonneg u.grad]
  rw [heq]
  calc ‖v‖ ≤ ‖u.val‖ + Cx + Ct := hbd_v
    _ ≤ ‖u.val‖ + (‖u.grad‖ + 2 * ‖u.val‖) +
          ((ε / 2) * ‖u.dt‖ + (2 / ρ₀ ^ ((α : ℝ) / 2)) * ‖u.val‖) := by linarith
    _ ≤ ‖u.val‖ + (((ε / 2) * ‖u.hess‖ + (4 / ε) * ‖u.val‖) + 2 * ‖u.val‖) +
          ((ε / 2) * ‖u.dt‖ + (2 / ρ₀ ^ ((α : ℝ) / 2)) * ‖u.val‖) := by linarith
    _ = (ε / 2) * (‖u.hess‖ + ‖u.dt‖) + C * ‖u.val‖ := by dsimp only [C]; ring
    _ ≤ (ε / 2) * ‖u‖ + C * ‖u.val‖ := by gcongr
    _ ≤ ε * ‖u‖ + C * ‖u.val‖ := by linarith [mul_nonneg hε.le (norm_nonneg u)]

/-- Interval-uniform Ehrling `ε`-interpolation for `‖u.hess‖_∞` (`0 < α`, `ε > 0`):
`‖holderSpace_toBCF u.hess‖ ≤ ε * ‖u‖ + C * ‖u.val‖` with `C ≥ 0` uniform in `t₀, t₁`
(`GilTru`, Lemma 6.32, p. 130; `Lad`, Ch. I, §1). -/
theorem ParabolicC2HolderSpace.spaceSecondDeriv_sup_interpolation_uniform
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t₀ t₁ : ℝ} (u : ParabolicC2HolderSpace α E t₀ t₁ F),
      ‖holderSpace_toBCF u.hess‖ ≤ ε * ‖u‖ + C * ‖u.val‖ := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := hα
  let h : ℝ := (1 / 2) * ε ^ ((α : ℝ)⁻¹)
  have hh_pos : 0 < h := by positivity
  have h2h_pow : (2 * h) ^ (α : ℝ) = ε := by
    have h2 : 2 * h = ε ^ ((α : ℝ)⁻¹) := by dsimp [h]; ring
    rw [h2, Real.rpow_inv_rpow hε.le hα_pos.ne']
  let C : ℝ := 4 / h ^ 2
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, hC_nn, fun {t₀ t₁} u => ?_⟩
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p => ?_
  rw [holderSpace_toBCF_apply]
  refine opNorm_le_of_ball (u.hess p) (by positivity) fun v hv => ?_
  refine opNorm_le_of_ball (u.hess p v) (by positivity) fun w hw => ?_
  let x : E := p.space
  let t : Set.Icc t₀ t₁ := p.time
  have hp_eq : p = ⟨x, t⟩ := rfl
  let φ : ℝ → F := fun s =>
    u.val ⟨x + h • v + s • w, t⟩ - u.val ⟨x + s • w, t⟩ - s • (h • u.hess p v w)
  have hφ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) h,
      HasDerivWithinAt φ
        ((u.grad ⟨x + h • v + s • w, t⟩ - u.grad ⟨x + s • w, t⟩ - h • u.hess p v) w)
        (Set.Icc (0 : ℝ) h) s := fun s _ => by
    have hs1 : HasDerivAt (fun σ : ℝ => x + h • v + σ • w) w s := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const w).const_add (x + h • v)
    have hs2 : HasDerivAt (fun σ : ℝ => x + σ • w) w s := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const w).const_add x
    have h1 := (u.hasFDeriv_val t (x + h • v + s • w)).comp_hasDerivAt s hs1
    have h2 := (u.hasFDeriv_val t (x + s • w)).comp_hasDerivAt s hs2
    have h3 : HasDerivAt (fun σ : ℝ => σ • (h • u.hess p v w)) (h • u.hess p v w) s := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id s).smul_const (h • u.hess p v w)
    have hcomb := (h1.sub h2).sub h3
    change HasDerivWithinAt φ (u.grad ⟨x + h • v + s • w, t⟩ w - u.grad ⟨x + s • w, t⟩ w -
        h • u.hess p v w) (Set.Icc (0 : ℝ) h) s
    exact hcomb.hasDerivWithinAt
  have hφ_bound : ∀ s ∈ Set.Icc (0 : ℝ) h,
      ‖(u.grad ⟨x + h • v + s • w, t⟩ - u.grad ⟨x + s • w, t⟩ - h • u.hess p v) w‖ ≤
        h * (2 * h) ^ (α : ℝ) * ‖u.hess‖ := fun s hs => by
    let ψ : ℝ → (E →L[ℝ] F) := fun τ => u.grad ⟨x + τ • v + s • w, t⟩ - τ • u.hess p v
    have hψ_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) h,
        HasDerivWithinAt ψ ((u.hess ⟨x + τ • v + s • w, t⟩ - u.hess p) v)
          (Set.Icc (0 : ℝ) h) τ := fun τ _ => by
      have hτ : HasDerivAt (fun r : ℝ => x + r • v + s • w) v τ := by
        have hadd : (fun r : ℝ => x + r • v + s • w) = fun r : ℝ => (x + s • w) + r • v :=
          funext fun r => add_right_comm x (r • v) (s • w)
        rw [hadd]
        simpa only [id_eq, one_smul] using ((hasDerivAt_id τ).smul_const v).const_add (x + s • w)
      have h1 := (u.hasFDeriv_grad t (x + τ • v + s • w)).comp_hasDerivAt τ hτ
      have h2 : HasDerivAt (fun r : ℝ => r • u.hess p v) (u.hess p v) τ := by
        simpa only [id_eq, one_smul] using (hasDerivAt_id τ).smul_const (u.hess p v)
      exact (h1.sub h2).hasDerivWithinAt
    have hψ_bd : ∀ τ ∈ Set.Icc (0 : ℝ) h,
        ‖(u.hess ⟨x + τ • v + s • w, t⟩ - u.hess p) v‖ ≤
          ‖u.hess‖ * (2 * h) ^ (α : ℝ) := fun τ hτ => by
      have hsub := holderSpace_norm_sub_apply_le u.hess ⟨x + τ • v + s • w, t⟩ p
      have hdist : dist (⟨x + τ • v + s • w, t⟩ : ParabolicSlab E t₀ t₁) p ≤ 2 * h := by
        rw [hp_eq, ParabolicSlab.dist_mk_same_time, dist_eq_norm]
        calc ‖(x + τ • v + s • w) - x‖ = ‖τ • v + s • w‖ := by congr 1; abel
          _ ≤ ‖τ • v‖ + ‖s • w‖ := norm_add_le _ _
          _ = τ * ‖v‖ + s * ‖w‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hτ.1, Real.norm_of_nonneg hs.1]
          _ ≤ h * 1 + h * 1 :=
              add_le_add (mul_le_mul hτ.2 hv (norm_nonneg _) hh_pos.le)
                (mul_le_mul hs.2 hw (norm_nonneg _) hh_pos.le)
          _ = 2 * h := by ring
      have hpow : dist (⟨x + τ • v + s • w, t⟩ : ParabolicSlab E t₀ t₁) p ^ (α : ℝ) ≤
          (2 * h) ^ (α : ℝ) :=
        Real.rpow_le_rpow dist_nonneg hdist α.coe_nonneg
      have hhol : ‖u.hess ⟨x + τ • v + s • w, t⟩ - u.hess p‖ ≤ ‖u.hess‖ * (2 * h) ^ (α : ℝ) :=
        hsub.trans (mul_le_mul_of_nonneg_left hpow (norm_nonneg u.hess))
      exact ((u.hess ⟨x + τ • v + s • w, t⟩ - u.hess p).le_opNorm v).trans
        ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans (by rw [mul_one]; exact hhol))
    have hmv_ψ := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
      hψ_deriv hψ_bd (Set.left_mem_Icc.mpr hh_pos.le) (Set.right_mem_Icc.mpr hh_pos.le)
    rw [sub_zero, Real.norm_of_nonneg hh_pos.le] at hmv_ψ
    have hψ_diff : ψ h - ψ 0 =
        u.grad ⟨x + h • v + s • w, t⟩ - u.grad ⟨x + s • w, t⟩ - h • u.hess p v := by
      simp only [ψ, zero_smul, add_zero, sub_zero]; abel
    have hmv_ψ' : ‖u.grad ⟨x + h • v + s • w, t⟩ - u.grad ⟨x + s • w, t⟩ - h • u.hess p v‖ ≤
        h * (2 * h) ^ (α : ℝ) * ‖u.hess‖ := by
      rw [← hψ_diff]; exact hmv_ψ.trans_eq (by ring)
    exact ((u.grad ⟨x + h • v + s • w, t⟩ -
        u.grad ⟨x + s • w, t⟩ - h • u.hess p v).le_opNorm w).trans
      ((mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans (by rw [mul_one]; exact hmv_ψ'))
  have hmv_φ := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
    hφ_deriv hφ_bound (Set.left_mem_Icc.mpr hh_pos.le) (Set.right_mem_Icc.mpr hh_pos.le)
  rw [sub_zero, Real.norm_of_nonneg hh_pos.le] at hmv_φ
  have hφ_diff : (h ^ 2) • u.hess p v w =
      ((u.val ⟨x + h • v + h • w, t⟩ - u.val ⟨x + h • w, t⟩) -
        (u.val ⟨x + h • v, t⟩ - u.val ⟨x, t⟩)) - (φ h - φ 0) := by
    simp only [φ, zero_smul, add_zero]
    rw [sub_zero, smul_smul, ← sq]
    abel
  have hval4 : ‖(u.val ⟨x + h • v + h • w, t⟩ - u.val ⟨x + h • w, t⟩) -
      (u.val ⟨x + h • v, t⟩ - u.val ⟨x, t⟩)‖ ≤ 4 * ‖u.val‖ := by
    have h1 := norm_sub_le (u.val ⟨x + h • v + h • w, t⟩) (u.val ⟨x + h • w, t⟩)
    have h2 := norm_sub_le (u.val ⟨x + h • v, t⟩) (u.val ⟨x, t⟩)
    exact (norm_sub_le _ _).trans (by
      linarith [u.val.norm_coe_le_norm ⟨x + h • v + h • w, t⟩,
        u.val.norm_coe_le_norm ⟨x + h • w, t⟩,
        u.val.norm_coe_le_norm ⟨x + h • v, t⟩, u.val.norm_coe_le_norm ⟨x, t⟩])
  have hscaled : h ^ 2 * ‖u.hess p v w‖ ≤
      4 * ‖u.val‖ + h ^ 2 * (2 * h) ^ (α : ℝ) * ‖u.hess‖ := by
    calc h ^ 2 * ‖u.hess p v w‖ = ‖(h ^ 2) • u.hess p v w‖ := by
          rw [norm_smul, Real.norm_of_nonneg (sq_nonneg h)]
      _ ≤ ‖(u.val ⟨x + h • v + h • w, t⟩ - u.val ⟨x + h • w, t⟩) -
            (u.val ⟨x + h • v, t⟩ - u.val ⟨x, t⟩)‖ + ‖φ h - φ 0‖ := by
          rw [hφ_diff]; exact norm_sub_le _ _
      _ ≤ 4 * ‖u.val‖ + (h * (2 * h) ^ (α : ℝ) * ‖u.hess‖) * h := add_le_add hval4 hmv_φ
      _ = 4 * ‖u.val‖ + h ^ 2 * (2 * h) ^ (α : ℝ) * ‖u.hess‖ := by ring
  have hh2_pos : 0 < h ^ 2 := sq_pos_of_pos hh_pos
  have hhess_le : ‖u.hess‖ ≤ ‖u‖ := by
    rw [ParabolicC2HolderSpace.norm_def]
    linarith [norm_nonneg u.val, norm_nonneg u.grad, norm_nonneg u.dt]
  calc ‖u.hess p v w‖ ≤ (2 * h) ^ (α : ℝ) * ‖u.hess‖ + (4 / h ^ 2) * ‖u.val‖ := by
        rw [← mul_le_mul_iff_right₀ hh2_pos]
        calc h ^ 2 * ‖u.hess p v w‖ ≤ 4 * ‖u.val‖ + h ^ 2 * (2 * h) ^ (α : ℝ) * ‖u.hess‖ :=
              hscaled
          _ = h ^ 2 * ((2 * h) ^ (α : ℝ) * ‖u.hess‖ + (4 / h ^ 2) * ‖u.val‖) := by
              field_simp; ring
    _ = ε * ‖u.hess‖ + C * ‖u.val‖ := by rw [h2h_pow]
    _ ≤ ε * ‖u‖ + C * ‖u.val‖ := by gcongr

end Interpolation

section SmoothCoefficients

/-- Bounded functions that are Lipschitz in space and Lipschitz in time belong to
`ParabolicHolderSpace α E t₀ t₁ F` (`α ≤ 1`) with norm at most `5 * M`
(`Lad`, Ch. I, §1). -/
theorem exists_parabolicHolderSpace_of_lipschitz
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ M : ℝ} {φ : E × ℝ → F}
    (hbound : ∀ x t, ‖φ (x, t)‖ ≤ M)
    (hlip_x : ∀ x y t, ‖φ (x, t) - φ (y, t)‖ ≤ M * ‖x - y‖)
    (hlip_t : ∀ x t s, ‖φ (x, t) - φ (x, s)‖ ≤ M * |t - s|) :
    ∃ g : ParabolicHolderSpace α E t₀ t₁ F,
      (∀ p : ParabolicSlab E t₀ t₁, g p = φ (p.space, p.time.1)) ∧ ‖g‖ ≤ 5 * M := by
  have hM : 0 ≤ M := (norm_nonneg (φ (0, 0))).trans (hbound 0 0)
  have hcont_xy : Continuous φ := by
    rw [Metric.continuous_iff]
    intro p ε hε
    refine ⟨ε / (2 * (M + 1)), by positivity, fun q hq => ?_⟩
    have hq1 : ‖q.1 - p.1‖ < ε / (2 * (M + 1)) := by
      rw [← dist_eq_norm]; exact (le_max_left _ _).trans_lt hq
    have hq2 : |q.2 - p.2| < ε / (2 * (M + 1)) := by
      rw [← Real.dist_eq]; exact (le_max_right _ _).trans_lt hq
    rw [dist_eq_norm]
    have htri : ‖φ q - φ p‖ ≤ ‖φ (q.1, q.2) - φ (p.1, q.2)‖ + ‖φ (p.1, q.2) - φ (p.1, p.2)‖ := by
      calc ‖φ q - φ p‖ = ‖(φ (q.1, q.2) - φ (p.1, q.2)) + (φ (p.1, q.2) - φ (p.1, p.2))‖ := by
            congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have h1 : ‖φ (q.1, q.2) - φ (p.1, q.2)‖ ≤ M * ‖q.1 - p.1‖ := hlip_x q.1 p.1 q.2
    have h2 : ‖φ (p.1, q.2) - φ (p.1, p.2)‖ ≤ M * |q.2 - p.2| := hlip_t p.1 q.2 p.2
    have hM1 : 0 < M + 1 := by linarith
    have hm1 : M * ‖q.1 - p.1‖ ≤ M * (ε / (2 * (M + 1))) :=
      mul_le_mul_of_nonneg_left hq1.le hM
    have hm2 : M * |q.2 - p.2| ≤ M * (ε / (2 * (M + 1))) :=
      mul_le_mul_of_nonneg_left hq2.le hM
    have hlt_eps : 2 * (M * (ε / (2 * (M + 1)))) < ε := by
      calc 2 * (M * (ε / (2 * (M + 1)))) = (M / (M + 1)) * ε := by field_simp
        _ < 1 * ε := mul_lt_mul_of_pos_right (div_lt_one hM1 |>.mpr (by linarith)) hε
        _ = ε := one_mul ε
    linarith
  have hcont : Continuous (fun p : ParabolicSlab E t₀ t₁ => φ (p.space, p.time.1)) :=
    hcont_xy.comp (ParabolicSlab.continuous_space.prodMk
      (continuous_subtype_val.comp ParabolicSlab.continuous_time))
  have hmin_rpow : ∀ {d β : ℝ}, 0 ≤ d → 0 ≤ β → β ≤ 1 →
      min (2 * M) (M * d) ≤ (2 * M) * d ^ β := fun {d β} hd hβ0 hβ1 => by
    by_cases hd1 : d ≤ 1
    · have hpow : d ≤ d ^ β := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hd hd1 hβ0 hβ1
      refine (min_le_right _ _).trans ?_
      calc M * d ≤ M * d ^ β := mul_le_mul_of_nonneg_left hpow hM
        _ ≤ (2 * M) * d ^ β :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hd _)
    · have hd1' : 1 ≤ d := (not_le.mp hd1).le
      have hpow : 1 ≤ d ^ β := Real.one_le_rpow hd1' hβ0
      refine (min_le_left _ _).trans ?_
      calc 2 * M = (2 * M) * 1 := (mul_one _).symm
        _ ≤ (2 * M) * d ^ β := mul_le_mul_of_nonneg_left hpow (by positivity)
  let C : ℝ≥0 := Real.toNNReal (2 * M)
  have hC : (C : ℝ) = 2 * M := Real.coe_toNNReal _ (by positivity)
  have hx : ∀ (t : Set.Icc t₀ t₁) (x y : E),
      dist (φ (x, t.1)) (φ (y, t.1)) ≤ (C : ℝ) * dist x y ^ (α : ℝ) := fun t x y => by
    rw [dist_eq_norm, dist_eq_norm, hC]
    have h2 : ‖φ (x, t.1) - φ (y, t.1)‖ ≤ 2 * M := (norm_sub_le _ _).trans (by
      linarith [hbound x t.1, hbound y t.1])
    exact (le_min h2 (hlip_x x y t.1)).trans
      (hmin_rpow (norm_nonneg (x - y)) α.coe_nonneg (by exact_mod_cast hα))
  have ht : ∀ (x : E) (t s : Set.Icc t₀ t₁),
      dist (φ (x, t.1)) (φ (x, s.1)) ≤ (C : ℝ) * dist t.1 s.1 ^ ((α : ℝ) / 2) := fun x t s => by
    rw [dist_eq_norm, Real.dist_eq, hC]
    have h2 : ‖φ (x, t.1) - φ (x, s.1)‖ ≤ 2 * M := (norm_sub_le _ _).trans (by
      linarith [hbound x t.1, hbound x s.1])
    have hα2 : (α : ℝ) / 2 ≤ 1 := by have : (α : ℝ) ≤ 1 := hα; linarith
    exact (le_min h2 (hlip_t x t.1 s.1)).trans (hmin_rpow (abs_nonneg _) (by positivity) hα2)
  refine ⟨ParabolicHolderSpace.ofSpatialTemporalHolder (Cx := C) (Ct := C)
      (fun p => φ (p.space, p.time.1)) hcont (fun p => hbound p.space p.time.1) hx ht,
    fun p => ParabolicHolderSpace.ofSpatialTemporalHolder_apply _ hcont _ hx ht p, ?_⟩
  have hnorm := ParabolicHolderSpace.norm_ofSpatialTemporalHolder_le hM
    (fun p => φ (p.space, p.time.1)) hcont (fun p => hbound p.space p.time.1) hx ht
  linarith [hC]

/-- Symmetry of the spatial Hessian `u.hess` for every `u : ParabolicC2HolderSpace α E t₀ t₁ F`. -/
theorem ParabolicC2HolderSpace.hess_symm
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} {t₀ t₁ : ℝ} (u : ParabolicC2HolderSpace α E t₀ t₁ F)
    (p : ParabolicSlab E t₀ t₁) (v w : E) :
    u.hess p v w = u.hess p w v := by
  let τ : Set.Icc t₀ t₁ := p.time
  let f : E → F := fun y => u.val ⟨y, τ⟩
  have hcd1 : ContDiff ℝ (1 : ℕ) (fun y => u.grad ⟨y, τ⟩) :=
    contDiff_one_iff_hasFDerivAt.mpr ⟨fun y => u.hess ⟨y, τ⟩,
      ((holderSpace_continuous u.hess).comp (ParabolicSlab.isometry_mk_space τ).continuous),
      fun y => u.hasFDeriv_grad τ y⟩
  have hcd2 : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) f := by
    rw [show ((2 : ℕ) : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_fderiv]
    refine ⟨fun y => (u.hasFDeriv_val τ y).differentiableAt, fun h => absurd h (by simp), ?_⟩
    rw [show fderiv ℝ f = fun y => u.grad ⟨y, τ⟩ from
      funext fun y => (u.hasFDeriv_val τ y).fderiv]
    exact hcd1
  have hsymm : IsSymmSndFDerivAt ℝ f p.space :=
    (hcd2.contDiffAt (x := p.space)).isSymmSndFDerivAt (by simp)
  have hfd : fderiv ℝ f = fun y => u.grad ⟨y, τ⟩ :=
    funext fun y => (u.hasFDeriv_val τ y).fderiv
  have hfd2 : fderiv ℝ (fderiv ℝ f) p.space = u.hess p := by
    rw [hfd]
    exact (u.hasFDeriv_grad τ p.space).fderiv
  simpa only [hfd2] using hsymm.eq v w

end SmoothCoefficients

end

end AnalysisBase.Holder
