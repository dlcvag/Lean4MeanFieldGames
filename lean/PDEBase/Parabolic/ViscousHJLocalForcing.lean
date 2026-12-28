/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.HeatBoundedDuhamel
import PDEBase.Parabolic.HeatDuhamelForcing
import PDEBase.Spec.Parabolic.ViscousHJ

/-!
# Viscous Hamilton–Jacobi, local existence: the forcing `-H(x, Du)` and the space of jets

First of three files (`ViscousHJLocalForcing`, `ViscousHJLocalSpace`, `ViscousHJLocal`) proving
local existence and uniqueness of classical solutions of `u_t + H(x, Du) = ε Δu` on `ℝⁿ`
(Tran, *Hamilton–Jacobi Equations: Theory and Applications*, the text before Theorem 1.25,
`chapter1-HJ.tex` around line 1295), by a contraction for Duhamel's formula.  This file has the
bounds on `H`, the forcing `-H(x, Du)` and its derivative, and the complete space of triples
`(u, Du, D²u)`.  The hypothesis `C³` on `H` is stronger than the book's `C²`; the results here
need only `C²`.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators BoundedContinuousFunction

noncomputable section

namespace PDEBase.Parabolic

/-! ### The Hamiltonian -/

/-- Bounds `C0, C1, C2` of `H`, `DH`, `D²H` on `ℝⁿ × B(0, R)`. -/
def HamBounds {n : ℕ} (H : Eucl n → Eucl n → ℝ) (R C0 C1 C2 : ℝ) : Prop :=
  ∀ x p : Eucl n, ‖p‖ ≤ R →
    |H x p| ≤ C0 ∧ ‖fderiv ℝ (hamF H) (x, p)‖ ≤ C1 ∧
      ‖fderiv ℝ (fderiv ℝ (hamF H)) (x, p)‖ ≤ C2

theorem IsBoundedHamiltonian.exists_hamBounds {n : ℕ} {k : ℕ} (hk : 2 ≤ k)
    {H : Eucl n → Eucl n → ℝ} (hH : IsBoundedHamiltonian k H) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C0 C1 C2 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ HamBounds H R C0 C1 C2 := by
  obtain ⟨C, hC⟩ := hH.bounded R
  have h0 : 0 ≤ C := by
    have := hC 0 0 (by simpa using hR) 0 (Nat.zero_le _)
    exact (norm_nonneg _).trans this
  refine ⟨C, C, C, h0, h0, h0, fun x p hp => ⟨?_, ?_, ?_⟩⟩
  · have := hC x p hp 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at this
    simpa [hamF] using this
  · have := hC x p hp 1 (by omega)
    have e1 : ‖fderiv ℝ (hamF H) (x, p)‖ = ‖iteratedFDeriv ℝ 1 (hamF H) (x, p)‖ := by
      have := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := hamF H) (x := (x, p)) (n := 0)
      rwa [norm_iteratedFDeriv_zero] at this
    rwa [e1]
  · have := hC x p hp 2 hk
    have e2 : ‖fderiv ℝ (fderiv ℝ (hamF H)) (x, p)‖ = ‖iteratedFDeriv ℝ 2 (hamF H) (x, p)‖ := by
      have h1 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := fderiv ℝ (hamF H)) (x := (x, p))
        (n := 0)
      rw [norm_iteratedFDeriv_zero] at h1
      rw [h1]
      have h2 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := hamF H) (x := (x, p)) (n := 1)
      simpa using h2
    rwa [e2]

theorem rieszSymm_apply {n : ℕ} (ℓ : Eucl n →L[ℝ] ℝ) :
    rieszSymm n ℓ = (InnerProductSpace.toDual ℝ (Eucl n)).symm ℓ := rfl

theorem norm_rieszSymm {n : ℕ} (ℓ : Eucl n →L[ℝ] ℝ) : ‖rieszSymm n ℓ‖ = ‖ℓ‖ := by
  rw [rieszSymm_apply]; simp

theorem norm_rieszSymm_le (n : ℕ) : ‖rieszSymm n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun ℓ => by simp [norm_rieszSymm])

theorem rieszSymm_gradient {n : ℕ} (u : Eucl n → ℝ) (x : Eucl n) :
    rieszSymm n (fderiv ℝ u x) = gradient u x := rfl

section HamLemmas

variable {n : ℕ} {H : Eucl n → Eucl n → ℝ} {R C0 C1 C2 : ℝ}

theorem convex_ham_domain (R : ℝ) : Convex ℝ {z : Eucl n × Eucl n | ‖z.2‖ ≤ R} := by
  have : {z : Eucl n × Eucl n | ‖z.2‖ ≤ R} = (univ : Set (Eucl n)) ×ˢ closedBall (0 : Eucl n) R := by
    ext z; simp
  rw [this]; exact convex_univ.prod (convex_closedBall _ _)

theorem abs_ham_sub_le (hH : ContDiff ℝ 1 (hamF H)) (hb : HamBounds H R C0 C1 C2)
    (x : Eucl n) {p q : Eucl n} (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R) :
    |H x p - H x q| ≤ C1 * ‖p - q‖ := by
  have h := (convex_ham_domain (n := n) R).norm_image_sub_le_of_norm_fderiv_le (f := hamF H)
    (C := C1) (x := (x, q)) (y := (x, p))
    (fun z _ => (hH.differentiable (by norm_num)) z)
    (fun z hz => (hb z.1 z.2 hz).2.1) (show ‖(x, q).2‖ ≤ R from hq) (show ‖(x, p).2‖ ≤ R from hp)
  have e : ‖((x, p) : Eucl n × Eucl n) - (x, q)‖ = ‖p - q‖ := by simp [Prod.norm_def]
  rw [e] at h
  simpa [hamF, Real.norm_eq_abs] using h

theorem norm_fderiv_ham_sub_le (hH : ContDiff ℝ 2 (hamF H)) (hb : HamBounds H R C0 C1 C2)
    (x : Eucl n) {p q : Eucl n} (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R) :
    ‖fderiv ℝ (hamF H) (x, p) - fderiv ℝ (hamF H) (x, q)‖ ≤ C2 * ‖p - q‖ := by
  have hd : Differentiable ℝ (fderiv ℝ (hamF H)) :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h := (convex_ham_domain (n := n) R).norm_image_sub_le_of_norm_fderiv_le
    (f := fderiv ℝ (hamF H)) (C := C2) (x := (x, q)) (y := (x, p))
    (fun z _ => hd z) (fun z hz => (hb z.1 z.2 hz).2.2) (show ‖(x, q).2‖ ≤ R from hq)
    (show ‖(x, p).2‖ ≤ R from hp)
  have e : ‖((x, p) : Eucl n × Eucl n) - (x, q)‖ = ‖p - q‖ := by simp [Prod.norm_def]
  rw [e] at h
  exact h

end HamLemmas

/-! ### The forcing `-H(x, Du)` -/

/-- The forcing `-H(x, P)` where `P(x, s)` is the gradient (as a linear form). -/
def viscousForcing {n : ℕ} (H : Eucl n → Eucl n → ℝ)
    (P : Eucl n × ℝ → (Eucl n →L[ℝ] ℝ)) : Eucl n × ℝ → ℝ :=
  fun q => -H q.1 (rieszSymm n (P q))

/-- The Jacobian of `x ↦ (x, ι (P x))` when `D P = Q`. -/
def jacHam {n : ℕ} (Qm : Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)) : Eucl n →L[ℝ] (Eucl n × Eucl n) :=
  (ContinuousLinearMap.id ℝ (Eucl n)).prod ((rieszSymm n).comp Qm)

/-- The `x`-derivative of the forcing. -/
def forcingDeriv {n : ℕ} (H : Eucl n → Eucl n → ℝ) (x : Eucl n) (ℓ : Eucl n →L[ℝ] ℝ)
    (Qm : Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)) : Eucl n →L[ℝ] ℝ :=
  -((fderiv ℝ (hamF H) (x, rieszSymm n ℓ)).comp (jacHam Qm))

section Forcing

variable {n : ℕ} {H : Eucl n → Eucl n → ℝ} {R C0 C1 C2 B : ℝ}

theorem hasFDerivAt_viscousForcing (hH : ContDiff ℝ 1 (hamF H))
    {P : Eucl n × ℝ → (Eucl n →L[ℝ] ℝ)} {s : ℝ} {x : Eucl n}
    {Qm : Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)} (hP : HasFDerivAt (fun y => P (y, s)) Qm x) :
    HasFDerivAt (fun y => viscousForcing H P (y, s)) (forcingDeriv H x (P (x, s)) Qm) x := by
  have h1 : HasFDerivAt (fun y : Eucl n => (y, rieszSymm n (P (y, s)))) (jacHam Qm) x :=
    (hasFDerivAt_id x).prodMk ((rieszSymm n).hasFDerivAt.comp x hP)
  have h2 : HasFDerivAt (hamF H) (fderiv ℝ (hamF H) (x, rieszSymm n (P (x, s))))
      (x, rieszSymm n (P (x, s))) :=
    ((hH.differentiable (by norm_num)) _).hasFDerivAt
  exact (h2.comp x h1).neg

theorem continuous_jacHam : Continuous (jacHam : (Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)) →
    (Eucl n →L[ℝ] (Eucl n × Eucl n))) := by
  refine continuous_clm_apply.mpr fun v => ?_
  have : (fun Qm : Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ) => jacHam Qm v) =
      fun Qm => (v, rieszSymm n (Qm v)) := by
    funext Qm; simp [jacHam]
  rw [this]
  exact continuous_const.prodMk
    ((rieszSymm n).continuous.comp ((ContinuousLinearMap.apply ℝ _ v).continuous))

theorem continuous_forcingDeriv (hH : ContDiff ℝ 1 (hamF H)) {X : Type*} [TopologicalSpace X]
    {x : X → Eucl n} {ℓ : X → (Eucl n →L[ℝ] ℝ)} {Qm : X → (Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ))}
    (hx : Continuous x) (hℓ : Continuous ℓ) (hQ : Continuous Qm) :
    Continuous (fun p => forcingDeriv H (x p) (ℓ p) (Qm p)) := by
  unfold forcingDeriv
  exact (((hH.continuous_fderiv (by norm_num)).comp
    (hx.prodMk ((rieszSymm n).continuous.comp hℓ))).clm_comp
    (continuous_jacHam.comp hQ)).neg

theorem norm_jacHam_le (hB : 1 ≤ B) {Qm : Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)} (hQ : ‖Qm‖ ≤ B) :
    ‖jacHam Qm‖ ≤ B := by
  unfold jacHam
  rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  refine max_le (ContinuousLinearMap.norm_id_le.trans hB) ?_
  calc ‖(rieszSymm n).comp Qm‖ ≤ ‖rieszSymm n‖ * ‖Qm‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * B := mul_le_mul (norm_rieszSymm_le n) hQ (norm_nonneg _) zero_le_one
    _ = B := one_mul B

theorem norm_jacHam_sub_le (Qm Qm' : Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)) :
    ‖jacHam Qm - jacHam Qm'‖ ≤ ‖Qm - Qm'‖ := by
  have : jacHam Qm - jacHam Qm' =
      (0 : Eucl n →L[ℝ] Eucl n).prod ((rieszSymm n).comp (Qm - Qm')) := by
    ext v <;> simp [jacHam]
  rw [this, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  refine max_le (by simp) ?_
  calc ‖(rieszSymm n).comp (Qm - Qm')‖ ≤ ‖rieszSymm n‖ * ‖Qm - Qm'‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖Qm - Qm'‖ := mul_le_mul_of_nonneg_right (norm_rieszSymm_le n) (norm_nonneg _)
    _ = ‖Qm - Qm'‖ := one_mul _

theorem norm_forcingDeriv_le (hb : HamBounds H R C0 C1 C2) (hB : 1 ≤ B) {x : Eucl n}
    {ℓ : Eucl n →L[ℝ] ℝ} {Qm : Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)} (hℓ : ‖ℓ‖ ≤ R) (hQ : ‖Qm‖ ≤ B) :
    ‖forcingDeriv H x ℓ Qm‖ ≤ C1 * B := by
  unfold forcingDeriv
  rw [norm_neg]
  have h1 := (hb x (rieszSymm n ℓ) (by rwa [norm_rieszSymm])).2.1
  calc ‖(fderiv ℝ (hamF H) (x, rieszSymm n ℓ)).comp (jacHam Qm)‖
      ≤ ‖fderiv ℝ (hamF H) (x, rieszSymm n ℓ)‖ * ‖jacHam Qm‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C1 * B := mul_le_mul h1 (norm_jacHam_le hB hQ) (norm_nonneg _)
          ((norm_nonneg _).trans h1)

theorem norm_forcingDeriv_sub_le (hH : ContDiff ℝ 2 (hamF H)) (hb : HamBounds H R C0 C1 C2)
    (hB : 1 ≤ B) {x : Eucl n} {ℓ ℓ' : Eucl n →L[ℝ] ℝ}
    {Qm Qm' : Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)} (hℓ : ‖ℓ‖ ≤ R) (hℓ' : ‖ℓ'‖ ≤ R)
    (hQ : ‖Qm‖ ≤ B) (hQ' : ‖Qm'‖ ≤ B) :
    ‖forcingDeriv H x ℓ Qm - forcingDeriv H x ℓ' Qm'‖ ≤ C1 * ‖Qm - Qm'‖ + C2 * B * ‖ℓ - ℓ'‖ := by
  unfold forcingDeriv
  have hz := (hb x (rieszSymm n ℓ) (by rwa [norm_rieszSymm])).2.1
  have hz2 := norm_fderiv_ham_sub_le hH hb x (p := rieszSymm n ℓ) (q := rieszSymm n ℓ')
    (by rwa [norm_rieszSymm]) (by rwa [norm_rieszSymm])
  have key : (-((fderiv ℝ (hamF H) (x, rieszSymm n ℓ)).comp (jacHam Qm))) -
      (-((fderiv ℝ (hamF H) (x, rieszSymm n ℓ')).comp (jacHam Qm'))) =
      -(((fderiv ℝ (hamF H) (x, rieszSymm n ℓ)).comp (jacHam Qm - jacHam Qm')) +
        ((fderiv ℝ (hamF H) (x, rieszSymm n ℓ) - fderiv ℝ (hamF H) (x, rieszSymm n ℓ')).comp
          (jacHam Qm'))) := by
    ext v
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, map_sub]
    ring
  rw [key, norm_neg]
  have e1 : ‖(fderiv ℝ (hamF H) (x, rieszSymm n ℓ)).comp (jacHam Qm - jacHam Qm')‖ ≤
      C1 * ‖Qm - Qm'‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hz ((le_of_eq rfl).trans (norm_jacHam_sub_le Qm Qm')) (norm_nonneg _)
        ((norm_nonneg _).trans hz))
  have e2 : ‖(fderiv ℝ (hamF H) (x, rieszSymm n ℓ) - fderiv ℝ (hamF H) (x, rieszSymm n ℓ')).comp
      (jacHam Qm')‖ ≤ C2 * B * ‖ℓ - ℓ'‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h3 : ‖rieszSymm n ℓ - rieszSymm n ℓ'‖ = ‖ℓ - ℓ'‖ := by
      rw [← map_sub, norm_rieszSymm]
    rw [h3] at hz2
    calc _ ≤ (C2 * ‖ℓ - ℓ'‖) * B :=
          mul_le_mul hz2 (norm_jacHam_le hB hQ') (norm_nonneg _)
            ((norm_nonneg _).trans hz2)
      _ = C2 * B * ‖ℓ - ℓ'‖ := by ring
  exact (norm_add_le _ _).trans (add_le_add e1 e2)

theorem abs_viscousForcing_sub_le (hH : ContDiff ℝ 1 (hamF H)) (hb : HamBounds H R C0 C1 C2)
    {P P' : Eucl n × ℝ → (Eucl n →L[ℝ] ℝ)} {q : Eucl n × ℝ} (hP : ‖P q‖ ≤ R) (hP' : ‖P' q‖ ≤ R) :
    ‖viscousForcing H P q - viscousForcing H P' q‖ ≤ C1 * ‖P q - P' q‖ := by
  unfold viscousForcing
  have := abs_ham_sub_le hH hb q.1 (p := rieszSymm n (P q)) (q := rieszSymm n (P' q))
    (by rwa [norm_rieszSymm]) (by rwa [norm_rieszSymm])
  rw [← map_sub, norm_rieszSymm] at this
  rw [Real.norm_eq_abs]
  calc |-H q.1 (rieszSymm n (P q)) - -H q.1 (rieszSymm n (P' q))|
      = |H q.1 (rieszSymm n (P q)) - H q.1 (rieszSymm n (P' q))| := by
        rw [← abs_neg]; congr 1; ring
    _ ≤ _ := this

theorem isDuhamelForcing_viscous (hH : ContDiff ℝ 2 (hamF H)) (hb : HamBounds H R C0 C1 C2)
    (hB : 1 ≤ B) {P : Eucl n × ℝ → (Eucl n →L[ℝ] ℝ)}
    {Q : Eucl n × ℝ → (Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ))}
    (hPc : Continuous P) (hQc : Continuous Q)
    (hPQ : ∀ x s, HasFDerivAt (fun y => P (y, s)) (Q (x, s)) x)
    (hPb : ∀ p, ‖P p‖ ≤ R) (hQb : ∀ p, ‖Q p‖ ≤ B) :
    IsDuhamelForcing (viscousForcing H P) C0 (C1 * B) := by
  have hH1 : ContDiff ℝ 1 (hamF H) := hH.of_le (by norm_num)
  have hfd : ∀ p : Eucl n × ℝ, fderiv ℝ (fun y => viscousForcing H P (y, p.2)) p.1 =
      forcingDeriv H p.1 (P p) (Q p) := fun p =>
    (hasFDerivAt_viscousForcing hH1 (hPQ p.1 p.2)).fderiv
  have hcd : Continuous (fun p : Eucl n × ℝ => forcingDeriv H p.1 (P p) (Q p)) :=
    continuous_forcingDeriv hH1 continuous_fst hPc hQc
  refine
    { cont := ?_
      bound := fun p => ?_
      smooth := fun s => ?_
      dcont := ?_
      dbound := fun p => ?_ }
  · exact (hH.continuous.comp (continuous_fst.prodMk
      ((rieszSymm n).continuous.comp hPc))).neg
  · rw [Real.norm_eq_abs]
    unfold viscousForcing
    rw [abs_neg]
    exact (hb p.1 _ (by rw [norm_rieszSymm]; exact hPb p)).1
  · rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_viscousForcing hH1 (hPQ x s)).differentiableAt, ?_⟩
    have : fderiv ℝ (fun y => viscousForcing H P (y, s)) =
        fun x => forcingDeriv H x (P (x, s)) (Q (x, s)) :=
      funext fun x => (hasFDerivAt_viscousForcing hH1 (hPQ x s)).fderiv
    rw [this]
    exact continuous_forcingDeriv hH1 continuous_id
      (hPc.comp (continuous_id.prodMk continuous_const))
      (hQc.comp (continuous_id.prodMk continuous_const))
  · simp only [hfd]
    exact hcd
  · rw [hfd]
    exact norm_forcingDeriv_le hb hB (hPb p) (hQb p)

end Forcing

/-! ### The complete space of triples `(u, Du, D²u)` -/

/-- Triples `(u, P, Q)` of bounded continuous functions on `ℝⁿ × ℝ`, `P` valued in the dual of
`ℝⁿ` and `Q` in the bilinear forms. The norm is the maximum of the three supremum norms. -/
abbrev TripleSpace (n : ℕ) : Type :=
  (Eucl n × ℝ →ᵇ ℝ) × (Eucl n × ℝ →ᵇ (Eucl n →L[ℝ] ℝ)) ×
    (Eucl n × ℝ →ᵇ (Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)))

/-- The space of triples is complete (the product is assembled by hand, since the direct search
runs out of heartbeats). -/
instance completeSpace_tripleSpace (n : ℕ) : CompleteSpace (TripleSpace n) := by
  have h1 : CompleteSpace (Eucl n × ℝ →ᵇ ℝ) := inferInstance
  have h2 : CompleteSpace (Eucl n × ℝ →ᵇ (Eucl n →L[ℝ] ℝ)) := inferInstance
  have h3 : CompleteSpace (Eucl n × ℝ →ᵇ (Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ))) := inferInstance
  have h4 : CompleteSpace ((Eucl n × ℝ →ᵇ (Eucl n →L[ℝ] ℝ)) ×
      (Eucl n × ℝ →ᵇ (Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)))) := inferInstance
  exact inferInstance

/-- The triples which are the spatial jets of a function: constant in time after `τ`, `P = Du`,
`Q = DP`, with `‖P‖ ≤ R` and `‖Q‖ ≤ B`. -/
structure InSpace {n : ℕ} (τ R B : ℝ) (s : TripleSpace n) : Prop where
  time_u : ∀ x t, s.1 (x, t) = s.1 (x, clampTime τ t)
  time_P : ∀ x t, s.2.1 (x, t) = s.2.1 (x, clampTime τ t)
  time_Q : ∀ x t, s.2.2 (x, t) = s.2.2 (x, clampTime τ t)
  hasP : ∀ x t, HasFDerivAt (fun y => s.1 (y, t)) (s.2.1 (x, t)) x
  hasQ : ∀ x t, HasFDerivAt (fun y => s.2.1 (y, t)) (s.2.2 (x, t)) x
  boundP : ∀ x t, ‖s.2.1 (x, t)‖ ≤ R
  boundQ : ∀ x t, ‖s.2.2 (x, t)‖ ≤ B

theorem isClosed_inSpace {n : ℕ} (τ R B : ℝ) : IsClosed {s : TripleSpace n | InSpace τ R B s} := by
  refine isSeqClosed_iff_isClosed.mp fun seq s hseq hlim => ?_
  have hs : ∀ k, InSpace τ R B (seq k) := hseq
  have hu : Tendsto (fun k => (seq k).1) atTop (𝓝 s.1) := (continuous_fst.tendsto s).comp hlim
  have hP : Tendsto (fun k => (seq k).2.1) atTop (𝓝 s.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto s).comp hlim
  have hQ : Tendsto (fun k => (seq k).2.2) atTop (𝓝 s.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto s).comp hlim
  have hu' := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hu
  have hP' := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hP
  have hQ' := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hQ
  show InSpace τ R B s
  refine
    { time_u := fun x t => ?_
      time_P := fun x t => ?_
      time_Q := fun x t => ?_
      hasP := fun x t => ?_
      hasQ := fun x t => ?_
      boundP := fun x t => ?_
      boundQ := fun x t => ?_ }
  · exact tendsto_nhds_unique (hu'.tendsto_at (x, t))
      ((tendsto_congr fun k => (hs k).time_u x t).mpr (hu'.tendsto_at (x, clampTime τ t)))
  · exact tendsto_nhds_unique (hP'.tendsto_at (x, t))
      ((tendsto_congr fun k => (hs k).time_P x t).mpr (hP'.tendsto_at (x, clampTime τ t)))
  · exact tendsto_nhds_unique (hQ'.tendsto_at (x, t))
      ((tendsto_congr fun k => (hs k).time_Q x t).mpr (hQ'.tendsto_at (x, clampTime τ t)))
  · exact hasFDerivAt_of_tendstoUniformly (l := atTop)
      (f := fun k y => (seq k).1 (y, t)) (f' := fun k y => (seq k).2.1 (y, t))
      (g := fun y => s.1 (y, t)) (g' := fun y => s.2.1 (y, t))
      (hP'.comp (fun y => (y, t))) (fun k y => (hs k).hasP y t)
      (fun y => hu'.tendsto_at (y, t)) x
  · exact hasFDerivAt_of_tendstoUniformly (l := atTop)
      (f := fun k y => (seq k).2.1 (y, t)) (f' := fun k y => (seq k).2.2 (y, t))
      (g := fun y => s.2.1 (y, t)) (g' := fun y => s.2.2 (y, t))
      (hQ'.comp (fun y => (y, t))) (fun k y => (hs k).hasQ y t)
      (fun y => hP'.tendsto_at (y, t)) x
  · exact le_of_tendsto' (hP'.tendsto_at (x, t)).norm (fun k => (hs k).boundP x t)
  · exact le_of_tendsto' (hQ'.tendsto_at (x, t)).norm (fun k => (hs k).boundQ x t)

theorem inSpace_zero {n : ℕ} {τ R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) :
    InSpace τ R B (0 : TripleSpace n) where
  time_u := fun x t => by simp
  time_P := fun x t => by simp
  time_Q := fun x t => by simp
  hasP := fun x t => by simpa using hasFDerivAt_const (0 : ℝ) x
  hasQ := fun x t => by simpa using hasFDerivAt_const (0 : Eucl n →L[ℝ] ℝ) x
  boundP := fun x t => by simpa using hR
  boundQ := fun x t => by simpa using hB

end PDEBase.Parabolic

end
