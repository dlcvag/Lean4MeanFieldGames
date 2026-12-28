/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.ViscousHJRegularity
import PDEBase.Parabolic.ViscousHJLocalLambda

/-!
# The coefficients of the linearized Hamilton–Jacobi equation

Sixth file of the packet `TRAN-VISCOUS-HJ-REGULARITY` (plan in `ViscousHJRegularity.lean`).

Differentiating `u_t + λ u + H(x, Du) = ε Δu` in the direction `e` gives, for `w = ∂_e u`,
`w_t + λ w + b · Dw + c = ε Δw` with `b = ∇_p H(x, Du)` and `c = D_x H(x, Du) · e`.  This file
defines `b` and `c` from the jet `P = Du`, `Q = DP = D²u`, proves they are `C¹` in `x` with
derivatives given by the second derivatives of `H`, and checks the hypotheses `LinCoeff` of
`ViscousHJRegularity.lean`, with `B₀ = C₀ = sup |DH|` and `B₁ = C₁ = sup |D²H| · (1 + sup |D²u|)`
(on `ℝⁿ × B(0, sup |Du|)`).  The hypothesis `H ∈ C³` is used here.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Parabolic

section Coef

variable {n : ℕ} {H : Eucl n → Eucl n → ℝ}

/-- `M ↦ M ∘ inr`: the `p`-part of a linear form on `ℝⁿ × ℝⁿ`. -/
def restrInr (n : ℕ) : (Eucl n × Eucl n →L[ℝ] ℝ) →L[ℝ] (Eucl n →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ (Eucl n) (Eucl n × Eucl n) ℝ).flip
    (ContinuousLinearMap.inr ℝ (Eucl n) (Eucl n))

theorem restrInr_apply (M : Eucl n × Eucl n →L[ℝ] ℝ) :
    restrInr n M = M.comp (ContinuousLinearMap.inr ℝ (Eucl n) (Eucl n)) := rfl

theorem norm_restrInr_le : ‖restrInr n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M => ?_
  rw [restrInr_apply, one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  calc ‖M (0, v)‖ ≤ ‖M‖ * ‖((0 : Eucl n), v)‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖M‖ * ‖v‖ := by simp [Prod.norm_def]

/-- `b = ∇_p H(x, ∇u)`: the coefficient of `Dw` in the equation of `w = ∂_e u`. -/
def coefB (H : Eucl n → Eucl n → ℝ) (P : Eucl n × ℝ → (Eucl n →L[ℝ] ℝ)) :
    Eucl n × ℝ → Eucl n :=
  fun p => rieszSymm n (restrInr n (fderiv ℝ (hamF H) (p.1, rieszSymm n (P p))))

/-- `c = D_x H(x, ∇u) · e`. -/
def coefC (H : Eucl n → Eucl n → ℝ) (P : Eucl n × ℝ → (Eucl n →L[ℝ] ℝ)) (e : Eucl n) :
    Eucl n × ℝ → ℝ :=
  fun p => fderiv ℝ (hamF H) (p.1, rieszSymm n (P p)) (e, 0)

/-- The `x`-derivative of `coefB`, in terms of `P = Du`, `Q = DP`. -/
def coefBDeriv (H : Eucl n → Eucl n → ℝ) (x : Eucl n) (ℓ : Eucl n →L[ℝ] ℝ)
    (Qm : Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)) : Eucl n →L[ℝ] Eucl n :=
  ((rieszSymm n).comp (restrInr n)).comp
    ((fderiv ℝ (fderiv ℝ (hamF H)) (x, rieszSymm n ℓ)).comp (jacHam Qm))

/-- The `x`-derivative of `coefC`. -/
def coefCDeriv (H : Eucl n → Eucl n → ℝ) (e : Eucl n) (x : Eucl n) (ℓ : Eucl n →L[ℝ] ℝ)
    (Qm : Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)) : Eucl n →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ ((e, 0) : Eucl n × Eucl n)).comp
    ((fderiv ℝ (fderiv ℝ (hamF H)) (x, rieszSymm n ℓ)).comp (jacHam Qm))

theorem hasFDerivAt_coefB (hH : ContDiff ℝ 2 (hamF H)) {P : Eucl n × ℝ → (Eucl n →L[ℝ] ℝ)}
    {s : ℝ} {x : Eucl n} {Qm : Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)}
    (hP : HasFDerivAt (fun y => P (y, s)) Qm x) :
    HasFDerivAt (fun y => coefB H P (y, s)) (coefBDeriv H x (P (x, s)) Qm) x := by
  have hγ : HasFDerivAt (fun y : Eucl n => (y, rieszSymm n (P (y, s)))) (jacHam Qm) x :=
    (hasFDerivAt_id x).prodMk ((rieszSymm n).hasFDerivAt.comp x hP)
  have hD : HasFDerivAt (fderiv ℝ (hamF H))
      (fderiv ℝ (fderiv ℝ (hamF H)) (x, rieszSymm n (P (x, s)))) (x, rieszSymm n (P (x, s))) :=
    (((hH.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) _).hasFDerivAt
  exact ((rieszSymm n).comp (restrInr n)).hasFDerivAt.comp x (hD.comp x hγ)

theorem hasFDerivAt_coefC (hH : ContDiff ℝ 2 (hamF H)) {P : Eucl n × ℝ → (Eucl n →L[ℝ] ℝ)}
    {s : ℝ} {x : Eucl n} {Qm : Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)} (e : Eucl n)
    (hP : HasFDerivAt (fun y => P (y, s)) Qm x) :
    HasFDerivAt (fun y => coefC H P e (y, s)) (coefCDeriv H e x (P (x, s)) Qm) x := by
  have hγ : HasFDerivAt (fun y : Eucl n => (y, rieszSymm n (P (y, s)))) (jacHam Qm) x :=
    (hasFDerivAt_id x).prodMk ((rieszSymm n).hasFDerivAt.comp x hP)
  have hD : HasFDerivAt (fderiv ℝ (hamF H))
      (fderiv ℝ (fderiv ℝ (hamF H)) (x, rieszSymm n (P (x, s)))) (x, rieszSymm n (P (x, s))) :=
    (((hH.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) _).hasFDerivAt
  exact (ContinuousLinearMap.apply ℝ ℝ ((e, 0) : Eucl n × Eucl n)).hasFDerivAt.comp x
    (hD.comp x hγ)

section Bounds

variable {R C0 C1 C2 B : ℝ}

theorem norm_coefB_le (hb : HamBounds H R C0 C1 C2) {P : Eucl n × ℝ → (Eucl n →L[ℝ] ℝ)}
    {p : Eucl n × ℝ} (hP : ‖P p‖ ≤ R) : ‖coefB H P p‖ ≤ C1 := by
  unfold coefB
  rw [norm_rieszSymm]
  have h1 := (hb p.1 (rieszSymm n (P p)) (by rwa [norm_rieszSymm])).2.1
  calc ‖restrInr n (fderiv ℝ (hamF H) (p.1, rieszSymm n (P p)))‖
      ≤ ‖restrInr n‖ * ‖fderiv ℝ (hamF H) (p.1, rieszSymm n (P p))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * C1 := mul_le_mul norm_restrInr_le h1 (norm_nonneg _) zero_le_one
    _ = C1 := one_mul _

theorem norm_coefC_le (hb : HamBounds H R C0 C1 C2) {P : Eucl n × ℝ → (Eucl n →L[ℝ] ℝ)}
    {p : Eucl n × ℝ} (hP : ‖P p‖ ≤ R) (e : Eucl n) : ‖coefC H P e p‖ ≤ C1 * ‖e‖ := by
  unfold coefC
  have h1 := (hb p.1 (rieszSymm n (P p)) (by rwa [norm_rieszSymm])).2.1
  calc ‖fderiv ℝ (hamF H) (p.1, rieszSymm n (P p)) (e, 0)‖
      ≤ ‖fderiv ℝ (hamF H) (p.1, rieszSymm n (P p))‖ * ‖((e : Eucl n), (0 : Eucl n))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ C1 * ‖e‖ := by
        rw [Prod.norm_def]; simp only [norm_zero]
        rw [max_eq_left (norm_nonneg e)]
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

theorem norm_coefBDeriv_le (hb : HamBounds H R C0 C1 C2) (hB : 1 ≤ B) {x : Eucl n}
    {ℓ : Eucl n →L[ℝ] ℝ} {Qm : Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)} (hℓ : ‖ℓ‖ ≤ R) (hQ : ‖Qm‖ ≤ B) :
    ‖coefBDeriv H x ℓ Qm‖ ≤ C2 * B := by
  unfold coefBDeriv
  have h2 := (hb x (rieszSymm n ℓ) (by rwa [norm_rieszSymm])).2.2
  have hK : ‖(rieszSymm n).comp (restrInr n)‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖rieszSymm n‖ * ‖restrInr n‖ ≤ 1 * 1 :=
          mul_le_mul (norm_rieszSymm_le n) norm_restrInr_le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc ‖((rieszSymm n).comp (restrInr n)).comp
        ((fderiv ℝ (fderiv ℝ (hamF H)) (x, rieszSymm n ℓ)).comp (jacHam Qm))‖
      ≤ ‖(rieszSymm n).comp (restrInr n)‖ *
        ‖(fderiv ℝ (fderiv ℝ (hamF H)) (x, rieszSymm n ℓ)).comp (jacHam Qm)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖fderiv ℝ (fderiv ℝ (hamF H)) (x, rieszSymm n ℓ)‖ * ‖jacHam Qm‖) :=
        mul_le_mul hK (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (C2 * B) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul h2 (norm_jacHam_le hB hQ) (norm_nonneg _)
          ((norm_nonneg _).trans h2)) zero_le_one
    _ = C2 * B := one_mul _

theorem norm_coefCDeriv_le (hb : HamBounds H R C0 C1 C2) (hB : 1 ≤ B) {x : Eucl n}
    {ℓ : Eucl n →L[ℝ] ℝ} {Qm : Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)} (hℓ : ‖ℓ‖ ≤ R) (hQ : ‖Qm‖ ≤ B)
    (e : Eucl n) : ‖coefCDeriv H e x ℓ Qm‖ ≤ C2 * B * ‖e‖ := by
  unfold coefCDeriv
  have h2 := (hb x (rieszSymm n ℓ) (by rwa [norm_rieszSymm])).2.2
  have hA : ‖ContinuousLinearMap.apply ℝ ℝ ((e, 0) : Eucl n × Eucl n)‖ ≤ ‖e‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun M => ?_
    rw [ContinuousLinearMap.apply_apply]
    calc ‖M (e, 0)‖ ≤ ‖M‖ * ‖((e : Eucl n), (0 : Eucl n))‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖e‖ * ‖M‖ := by
          rw [Prod.norm_def]; simp only [norm_zero]
          rw [max_eq_left (norm_nonneg e)]; ring
  calc ‖(ContinuousLinearMap.apply ℝ ℝ ((e, 0) : Eucl n × Eucl n)).comp
        ((fderiv ℝ (fderiv ℝ (hamF H)) (x, rieszSymm n ℓ)).comp (jacHam Qm))‖
      ≤ ‖ContinuousLinearMap.apply ℝ ℝ ((e, 0) : Eucl n × Eucl n)‖ *
        ‖(fderiv ℝ (fderiv ℝ (hamF H)) (x, rieszSymm n ℓ)).comp (jacHam Qm)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖e‖ * (‖fderiv ℝ (fderiv ℝ (hamF H)) (x, rieszSymm n ℓ)‖ * ‖jacHam Qm‖) :=
        mul_le_mul hA (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (norm_nonneg _)
    _ ≤ ‖e‖ * (C2 * B) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul h2 (norm_jacHam_le hB hQ) (norm_nonneg _)
          ((norm_nonneg _).trans h2)) (norm_nonneg _)
    _ = C2 * B * ‖e‖ := by ring

end Bounds

theorem continuous_slice_of_continuousOn {α : Type*} [TopologicalSpace α] {G : Eucl n × ℝ → α}
    (hG : ContinuousOn G (univ ×ˢ Ioi 0)) {s : ℝ} (hs : 0 < s) :
    Continuous (fun y : Eucl n => G (y, s)) :=
  hG.comp_continuous (continuous_id.prodMk continuous_const) (fun y => ⟨trivial, hs⟩)

section Assemble

variable {ε R C0 C1 C2 B : ℝ} {P : Eucl n × ℝ → (Eucl n →L[ℝ] ℝ)}
  {Q : Eucl n × ℝ → (Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ))}

theorem continuousOn_fderivHam (hH : ContDiff ℝ 3 (hamF H)) (hPc : ContinuousOn P (univ ×ˢ Ioi 0)) :
    ContinuousOn (fun p : Eucl n × ℝ => fderiv ℝ (hamF H) (p.1, rieszSymm n (P p)))
      (univ ×ˢ Ioi 0) :=
  ((hH.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).continuous_fderiv
    (by norm_num)).comp_continuousOn
    (continuousOn_fst.prodMk ((rieszSymm n).continuous.comp_continuousOn hPc))

theorem continuousOn_coefBDeriv (hH : ContDiff ℝ 3 (hamF H)) (hPc : ContinuousOn P (univ ×ˢ Ioi 0))
    (hQc : ContinuousOn Q (univ ×ˢ Ioi 0)) :
    ContinuousOn (fun p : Eucl n × ℝ => coefBDeriv H p.1 (P p) (Q p)) (univ ×ˢ Ioi 0) := by
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ (hamF H))) :=
    (hH.fderiv_right (m := 2) (by norm_num)).continuous_fderiv (by norm_num)
  unfold coefBDeriv
  exact continuousOn_const.clm_comp ((hD2.comp_continuousOn
    (continuousOn_fst.prodMk ((rieszSymm n).continuous.comp_continuousOn hPc))).clm_comp
    (continuous_jacHam.comp_continuousOn hQc))

theorem continuousOn_coefCDeriv (hH : ContDiff ℝ 3 (hamF H)) (hPc : ContinuousOn P (univ ×ˢ Ioi 0))
    (hQc : ContinuousOn Q (univ ×ˢ Ioi 0)) (e : Eucl n) :
    ContinuousOn (fun p : Eucl n × ℝ => coefCDeriv H e p.1 (P p) (Q p)) (univ ×ˢ Ioi 0) := by
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ (hamF H))) :=
    (hH.fderiv_right (m := 2) (by norm_num)).continuous_fderiv (by norm_num)
  unfold coefCDeriv
  exact continuousOn_const.clm_comp ((hD2.comp_continuousOn
    (continuousOn_fst.prodMk ((rieszSymm n).continuous.comp_continuousOn hPc))).clm_comp
    (continuous_jacHam.comp_continuousOn hQc))

/-- The coefficients built from the jet `(P, Q) = (Du, D²u)` of a solution satisfy `LinCoeff`. -/
theorem linCoeff_of_jets (hε : 0 < ε) (hH : ContDiff ℝ 3 (hamF H)) (hb : HamBounds H R C0 C1 C2)
    (hB : 1 ≤ B) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hPc : ContinuousOn P (univ ×ˢ Ioi 0))
    (hQc : ContinuousOn Q (univ ×ˢ Ioi 0))
    (hPQ : ∀ x s, 0 < s → HasFDerivAt (fun y => P (y, s)) (Q (x, s)) x)
    (hPb : ∀ y s, 0 < s → ‖P (y, s)‖ ≤ R) (hQb : ∀ y s, 0 < s → ‖Q (y, s)‖ ≤ B)
    (e : Eucl n) (he : ‖e‖ ≤ 1) :
    LinCoeff ε (coefB H P) (coefC H P e) C1 (C2 * B) C1 (C2 * B) := by
  have hH2 : ContDiff ℝ 2 (hamF H) := hH.of_le (by norm_num)
  have hCB : 0 ≤ C2 * B := mul_nonneg hC2 (by linarith)
  have hbD := continuousOn_coefBDeriv hH hPc hQc
  have hcD := continuousOn_coefCDeriv hH hPc hQc e
  have hfd := continuousOn_fderivHam hH hPc
  refine
    { eps_pos := hε
      B0_nonneg := hC1
      B1_nonneg := hCB
      C0_nonneg := hC1
      C1_nonneg := hCB
      b_cont := ?_
      b_smooth := fun s hs => ?_
      b_dcont := ?_
      b_bound := fun y s hs => norm_coefB_le hb (hPb y s hs)
      b_dbound := fun y s hs => ?_
      c_cont := ?_
      c_smooth := fun s hs => ?_
      c_dcont := ?_
      c_bound := fun y s hs => ?_
      c_dbound := fun y s hs => ?_ }
  · exact (rieszSymm n).continuous.comp_continuousOn ((restrInr n).continuous.comp_continuousOn hfd)
  · rw [contDiff_one_iff_fderiv]
    refine ⟨fun y => (hasFDerivAt_coefB hH2 (hPQ y s hs)).differentiableAt, ?_⟩
    have : fderiv ℝ (fun y => coefB H P (y, s)) = fun y => coefBDeriv H y (P (y, s)) (Q (y, s)) :=
      funext fun y => (hasFDerivAt_coefB hH2 (hPQ y s hs)).fderiv
    rw [this]
    exact continuous_slice_of_continuousOn hbD hs
  · exact hbD.congr (fun p hp => (hasFDerivAt_coefB hH2 (hPQ p.1 p.2 hp.2)).fderiv)
  · show ‖fderiv ℝ (fun z => coefB H P (z, s)) y‖ ≤ C2 * B
    rw [(hasFDerivAt_coefB hH2 (hPQ y s hs)).fderiv]
    exact norm_coefBDeriv_le hb hB (hPb y s hs) (hQb y s hs)
  · exact (ContinuousLinearMap.apply ℝ ℝ ((e, 0) : Eucl n × Eucl n)).continuous.comp_continuousOn
      hfd
  · rw [contDiff_one_iff_fderiv]
    refine ⟨fun y => (hasFDerivAt_coefC hH2 e (hPQ y s hs)).differentiableAt, ?_⟩
    have : fderiv ℝ (fun y => coefC H P e (y, s)) =
        fun y => coefCDeriv H e y (P (y, s)) (Q (y, s)) :=
      funext fun y => (hasFDerivAt_coefC hH2 e (hPQ y s hs)).fderiv
    rw [this]
    exact continuous_slice_of_continuousOn hcD hs
  · exact hcD.congr (fun p hp => (hasFDerivAt_coefC hH2 e (hPQ p.1 p.2 hp.2)).fderiv)
  · refine (norm_coefC_le hb (hPb y s hs) e).trans ?_
    calc C1 * ‖e‖ ≤ C1 * 1 := mul_le_mul_of_nonneg_left he hC1
      _ = C1 := mul_one _
  · show ‖fderiv ℝ (fun z => coefC H P e (z, s)) y‖ ≤ C2 * B
    rw [(hasFDerivAt_coefC hH2 e (hPQ y s hs)).fderiv]
    refine (norm_coefCDeriv_le hb hB (hPb y s hs) (hQb y s hs) e).trans ?_
    calc C2 * B * ‖e‖ ≤ C2 * B * 1 := mul_le_mul_of_nonneg_left he hCB
      _ = C2 * B := mul_one _

end Assemble

end Coef

end PDEBase.Parabolic

end
