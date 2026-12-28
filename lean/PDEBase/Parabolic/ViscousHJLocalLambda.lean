/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.HeatBoundedDuhamel
import PDEBase.Parabolic.HeatDuhamelForcing
import PDEBase.Parabolic.WholeSpaceComparison
import PDEBase.Parabolic.ViscousHJLocalForcing
import PDEBase.Parabolic.ViscousHJLocalSpace
import PDEBase.Parabolic.ViscousHJLocal
import PDEBase.Spec.Parabolic.ViscousHJ

/-!
# Viscous Hamilton–Jacobi with a zeroth-order term: local existence and uniqueness

The equation `u_t + λ u + H(x, Du) = ε Δu` on `ℝⁿ`, `λ ≥ 0` a real parameter (`λ = 0` is the book's
equation, treated in `ViscousHJLocal`).  This file repeats the contraction argument of
`ViscousHJLocal` with the forcing `-(λ u + H(x, Du))`: the term `λ u` is one more bounded
Lipschitz term in the contraction, the space of triples carries a bound for `u` itself, and the
time of existence depends on `λ` as well.  The fixed-point identity is
`u(t) = S(t) u₀ - ∫₀ᵗ S(t - s) [λ u(s) + H(·, Du(s))] ds`.

Uniqueness for `λ ≥ 0` uses `whole_space_maximum_principle_zeroth_order` from
`WholeSpaceComparison`, applied to the difference of two solutions with the drift vector built as in
`viscous_hj_comparison`.  (The private helper lemmas of that file are repeated here.)

The hypothesis `C³` on `H` is stronger than the book's `C²`; the results here use `C²` only.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators BoundedContinuousFunction

noncomputable section

namespace PDEBase.Parabolic

section ForcingLam

variable {n : ℕ} {lam : ℝ} {H : Eucl n → Eucl n → ℝ} {R C0 C1 C2 B : ℝ}

/-- The forcing `-(λ U + H(x, P))`, where `P` is the gradient of `U` (as a linear form). -/
def lamForcing {n : ℕ} (lam : ℝ) (H : Eucl n → Eucl n → ℝ) (U : Eucl n × ℝ → ℝ)
    (P : Eucl n × ℝ → (Eucl n →L[ℝ] ℝ)) : Eucl n × ℝ → ℝ :=
  fun q => -(lam * U q) + viscousForcing H P q

/-- The `x`-derivative of the forcing `lamForcing`. -/
def lamDeriv {n : ℕ} (lam : ℝ) (H : Eucl n → Eucl n → ℝ) (x : Eucl n) (ℓ : Eucl n →L[ℝ] ℝ)
    (Qm : Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)) : Eucl n →L[ℝ] ℝ :=
  -(lam • ℓ) + forcingDeriv H x ℓ Qm

theorem hasFDerivAt_lamForcing (lam : ℝ) (hH : ContDiff ℝ 1 (hamF H))
    {U : Eucl n × ℝ → ℝ} {P : Eucl n × ℝ → (Eucl n →L[ℝ] ℝ)} {s : ℝ} {x : Eucl n}
    {Qm : Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)} (hU : HasFDerivAt (fun y => U (y, s)) (P (x, s)) x)
    (hP : HasFDerivAt (fun y => P (y, s)) Qm x) :
    HasFDerivAt (fun y => lamForcing lam H U P (y, s)) (lamDeriv lam H x (P (x, s)) Qm) x :=
  ((hU.const_mul lam).neg).add (hasFDerivAt_viscousForcing hH hP)

theorem isDuhamelForcing_negMul {lam RU R : ℝ} (hlam : 0 ≤ lam) {U : Eucl n × ℝ → ℝ}
    {P : Eucl n × ℝ → (Eucl n →L[ℝ] ℝ)} (hUc : Continuous U) (hPc : Continuous P)
    (hUP : ∀ x s, HasFDerivAt (fun y => U (y, s)) (P (x, s)) x) (hUb : ∀ p, ‖U p‖ ≤ RU)
    (hPb : ∀ p, ‖P p‖ ≤ R) :
    IsDuhamelForcing (fun q => -(lam * U q)) (lam * RU) (lam * R) := by
  have hfd : ∀ p : Eucl n × ℝ, fderiv ℝ (fun y => -(lam * U (y, p.2))) p.1 = -(lam • P p) :=
    fun p => ((hUP p.1 p.2).const_mul lam).neg.fderiv
  have hcd : Continuous (fun p : Eucl n × ℝ => -(lam • P p)) := (hPc.const_smul lam).neg
  refine
    { cont := (continuous_const.mul hUc).neg
      bound := fun p => ?_
      smooth := fun s => ?_
      dcont := ?_
      dbound := fun p => ?_ }
  · rw [norm_neg, norm_mul, Real.norm_of_nonneg hlam]
    exact mul_le_mul_of_nonneg_left (hUb p) hlam
  · rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => ((hUP x s).const_mul lam).neg.differentiableAt, ?_⟩
    have : fderiv ℝ (fun y => -(lam * U (y, s))) = fun x => -(lam • P (x, s)) :=
      funext fun x => ((hUP x s).const_mul lam).neg.fderiv
    rw [this]
    exact ((hPc.comp (continuous_id.prodMk continuous_const)).const_smul lam).neg
  · simp only [hfd]
    exact hcd
  · rw [hfd, norm_neg, norm_smul, Real.norm_of_nonneg hlam]
    exact mul_le_mul_of_nonneg_left (hPb p) hlam

theorem isDuhamelForcing_add {f₁ f₂ : Eucl n × ℝ → ℝ} {M₁ L₁ M₂ L₂ : ℝ}
    (h₁ : IsDuhamelForcing f₁ M₁ L₁) (h₂ : IsDuhamelForcing f₂ M₂ L₂) :
    IsDuhamelForcing (fun p => f₁ p + f₂ p) (M₁ + M₂) (L₁ + L₂) := by
  have hfd : ∀ p : Eucl n × ℝ, fderiv ℝ (fun y => f₁ (y, p.2) + f₂ (y, p.2)) p.1 =
      fderiv ℝ (fun y => f₁ (y, p.2)) p.1 + fderiv ℝ (fun y => f₂ (y, p.2)) p.1 := fun p =>
    fderiv_fun_add ((h₁.smooth p.2).differentiable (by norm_num) p.1)
      ((h₂.smooth p.2).differentiable (by norm_num) p.1)
  refine
    { cont := h₁.cont.add h₂.cont
      bound := fun p => (norm_add_le _ _).trans (add_le_add (h₁.bound p) (h₂.bound p))
      smooth := fun s => (h₁.smooth s).add (h₂.smooth s)
      dcont := ?_
      dbound := fun p => ?_ }
  · simp only [hfd]
    exact h₁.dcont.add h₂.dcont
  · simp only [hfd]
    exact (norm_add_le _ _).trans (add_le_add (h₁.dbound p) (h₂.dbound p))

theorem isDuhamelForcing_lam (hlam : 0 ≤ lam) (hH : ContDiff ℝ 2 (hamF H))
    (hb : HamBounds H R C0 C1 C2) (hB : 1 ≤ B) {U : Eucl n × ℝ → ℝ} {RU : ℝ}
    {P : Eucl n × ℝ → (Eucl n →L[ℝ] ℝ)} {Q : Eucl n × ℝ → (Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ))}
    (hUc : Continuous U) (hPc : Continuous P) (hQc : Continuous Q)
    (hUP : ∀ x s, HasFDerivAt (fun y => U (y, s)) (P (x, s)) x)
    (hPQ : ∀ x s, HasFDerivAt (fun y => P (y, s)) (Q (x, s)) x)
    (hUb : ∀ p, ‖U p‖ ≤ RU) (hPb : ∀ p, ‖P p‖ ≤ R) (hQb : ∀ p, ‖Q p‖ ≤ B) :
    IsDuhamelForcing (lamForcing lam H U P) (lam * RU + C0) (lam * R + C1 * B) :=
  isDuhamelForcing_add (isDuhamelForcing_negMul hlam hUc hPc hUP hUb hPb)
    (isDuhamelForcing_viscous hH hb hB hPc hQc hPQ hPb hQb)

theorem fderiv_lamForcing {lam : ℝ} {U : Eucl n × ℝ → ℝ} {P : Eucl n × ℝ → (Eucl n →L[ℝ] ℝ)}
    {Q : Eucl n × ℝ → (Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ))} (hH : ContDiff ℝ 1 (hamF H))
    (hUP : ∀ x s, HasFDerivAt (fun y => U (y, s)) (P (x, s)) x)
    (hPQ : ∀ x s, HasFDerivAt (fun y => P (y, s)) (Q (x, s)) x) (p : Eucl n × ℝ) :
    fderiv ℝ (fun y => lamForcing lam H U P (y, p.2)) p.1 = lamDeriv lam H p.1 (P p) (Q p) :=
  (hasFDerivAt_lamForcing lam hH (hUP p.1 p.2) (hPQ p.1 p.2)).fderiv

theorem norm_lamDeriv_sub_le (hH : ContDiff ℝ 2 (hamF H)) (hb : HamBounds H R C0 C1 C2)
    (hB : 1 ≤ B) (hlam : 0 ≤ lam) {x : Eucl n} {ℓ ℓ' : Eucl n →L[ℝ] ℝ}
    {Qm Qm' : Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)} (hℓ : ‖ℓ‖ ≤ R) (hℓ' : ‖ℓ'‖ ≤ R)
    (hQ : ‖Qm‖ ≤ B) (hQ' : ‖Qm'‖ ≤ B) :
    ‖lamDeriv lam H x ℓ Qm - lamDeriv lam H x ℓ' Qm'‖ ≤
      lam * ‖ℓ - ℓ'‖ + (C1 * ‖Qm - Qm'‖ + C2 * B * ‖ℓ - ℓ'‖) := by
  unfold lamDeriv
  have key : (-(lam • ℓ) + forcingDeriv H x ℓ Qm) - (-(lam • ℓ') + forcingDeriv H x ℓ' Qm') =
      -(lam • (ℓ - ℓ')) + (forcingDeriv H x ℓ Qm - forcingDeriv H x ℓ' Qm') := by
    rw [smul_sub]; abel
  rw [key]
  refine (norm_add_le _ _).trans (add_le_add ?_
    (norm_forcingDeriv_sub_le hH hb hB hℓ hℓ' hQ hQ'))
  rw [norm_neg, norm_smul, Real.norm_of_nonneg hlam]

end ForcingLam

/-! ### The space with a bound for `u` -/

/-- The admissible triples with, in addition, `‖u‖ ≤ RU`. -/
structure InSpaceL {n : ℕ} (τ RU R B : ℝ) (s : TripleSpace n) : Prop where
  toIn : InSpace τ R B s
  boundU : ∀ x t, ‖s.1 (x, t)‖ ≤ RU

theorem isClosed_inSpaceL {n : ℕ} (τ RU R B : ℝ) :
    IsClosed {s : TripleSpace n | InSpaceL τ RU R B s} := by
  have h2 : IsClosed {s : TripleSpace n | ∀ x t, ‖s.1 (x, t)‖ ≤ RU} := by
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun t => isClosed_le ?_ continuous_const
    have hl : LipschitzWith 1 (fun f : Eucl n × ℝ →ᵇ ℝ => f (x, t)) :=
      LipschitzWith.of_dist_le_mul fun f g => by
        simpa using BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) (x, t)
    exact continuous_norm.comp (hl.continuous.comp continuous_fst)
  have : {s : TripleSpace n | InSpaceL τ RU R B s} =
      {s : TripleSpace n | InSpace τ R B s} ∩ {s : TripleSpace n | ∀ x t, ‖s.1 (x, t)‖ ≤ RU} := by
    ext s
    exact ⟨fun h => ⟨h.toIn, h.boundU⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [this]
  exact (isClosed_inSpace τ R B).inter h2

theorem inSpaceL_zero {n : ℕ} {τ RU R B : ℝ} (hU : 0 ≤ RU) (hR : 0 ≤ R) (hB : 0 ≤ B) :
    InSpaceL τ RU R B (0 : TripleSpace n) where
  toIn := inSpace_zero hR hB
  boundU := fun x t => by simpa using hU

/-! ### The time of existence -/

/-- The constant `K = 1 + C₀ + (C₁ + C₂)(A₂ + 1) + λ (A₀ + A₁ + 2)`. -/
def lamConst (lam A0 A1 A2 C0 C1 C2 : ℝ) : ℝ :=
  localConst A2 C0 C1 C2 + lam * (A0 + A1 + 2)

/-- The time of existence for a given constant `K`: `min (1/(2K)) (ε / (4 c₁ K)²)`, `c₁ = 2^{n/2}`. -/
def timeOf (n : ℕ) (ε K : ℝ) : ℝ := min (1 / (2 * K)) (ε / (4 * 2 ^ ((n : ℝ) / 2) * K) ^ 2)

/-- The time of existence with a zeroth-order term, depending on `n`, `ε`, `λ`, the bounds
`A₀, A₁, A₂` of the datum and `C₀, C₁, C₂` of `H` and its derivatives on `ℝⁿ × B(0, A₁ + 1)`. -/
def lamTime (n : ℕ) (ε lam A0 A1 A2 C0 C1 C2 : ℝ) : ℝ :=
  timeOf n ε (lamConst lam A0 A1 A2 C0 C1 C2)

theorem lamConst_zero (A0 A1 A2 C0 C1 C2 : ℝ) :
    lamConst 0 A0 A1 A2 C0 C1 C2 = localConst A2 C0 C1 C2 := by simp [lamConst]

/-- For `λ = 0` the time of existence is the one of `ViscousHJLocal`. -/
theorem lamTime_zero (n : ℕ) (ε A0 A1 A2 C0 C1 C2 : ℝ) :
    lamTime n ε 0 A0 A1 A2 C0 C1 C2 = localTime n ε A2 C0 C1 C2 := by
  simp [lamTime, timeOf, localTime, lamConst_zero]

theorem theta_le_timeOf {n : ℕ} {ε K t : ℝ} (hε : 0 < ε) (hK : 1 ≤ K) (ht0 : 0 ≤ t)
    (ht : t ≤ timeOf n ε K) : 2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) ≤ 1 / (2 * K) := by
  have hK0 : 0 < K := by linarith
  set c : ℝ := 2 ^ ((n : ℝ) / 2) with hc
  have hc1 : 1 ≤ c := Real.one_le_rpow (by norm_num) (by positivity)
  have hc0 : 0 < c := by linarith
  have h1 : t ≤ ε / (4 * c * K) ^ 2 := ht.trans (min_le_right _ _)
  have h2 : t / ε ≤ (1 / (4 * c * K)) ^ 2 := by
    rw [div_le_iff₀ hε]
    calc t ≤ ε / (4 * c * K) ^ 2 := h1
      _ = (1 / (4 * c * K)) ^ 2 * ε := by field_simp
  have h3 : √(t / ε) ≤ 1 / (4 * c * K) := by
    calc √(t / ε) ≤ √((1 / (4 * c * K)) ^ 2) := Real.sqrt_le_sqrt h2
      _ = 1 / (4 * c * K) := Real.sqrt_sq (by positivity)
  calc 2 * c * √(t / ε) ≤ 2 * c * (1 / (4 * c * K)) := by gcongr
    _ = 1 / (2 * K) := by
      first
        | (field_simp; ring)
        | field_simp

/-- The hypotheses of the local existence theorem with a zeroth-order term. -/
structure LamHyp {n : ℕ} (ε lam : ℝ) (u₀ : Eucl n → ℝ) (H : Eucl n → Eucl n → ℝ)
    (A0 A1 A2 C0 C1 C2 τ : ℝ) : Prop where
  hε : 0 < ε
  lam_nonneg : 0 ≤ lam
  datum : InitialDatum u₀ A0 A1 A2
  hamC : ContDiff ℝ 2 (hamF H)
  hamB : HamBounds H (A1 + 1) C0 C1 C2
  C0_nonneg : 0 ≤ C0
  C1_nonneg : 0 ≤ C1
  C2_nonneg : 0 ≤ C2
  hτ : τ = lamTime n ε lam A0 A1 A2 C0 C1 C2

section IterateLam

variable {n : ℕ} {ε lam : ℝ} {u₀ : Eucl n → ℝ} {H : Eucl n → Eucl n → ℝ}
  {A0 A1 A2 C0 C1 C2 τ : ℝ}

theorem LamHyp.K_ge (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) :
    1 ≤ lamConst lam A0 A1 A2 C0 C1 C2 := by
  have h := one_le_localConst hL.datum.nonneg.2.2 hL.C0_nonneg hL.C1_nonneg hL.C2_nonneg
  have := hL.datum.nonneg
  unfold lamConst
  nlinarith [mul_nonneg hL.lam_nonneg (by linarith [this.1, this.2.1] : (0 : ℝ) ≤ A0 + A1 + 2)]

theorem LamHyp.tau_pos (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) : 0 < τ := by
  rw [hL.hτ]
  have hK0 : 0 < lamConst lam A0 A1 A2 C0 C1 C2 := by linarith [hL.K_ge]
  unfold lamTime timeOf
  exact lt_min (by positivity) (by have := hL.hε; positivity)

theorem LamHyp.theta_le (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ τ) :
    2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) ≤ 1 / (2 * lamConst lam A0 A1 A2 C0 C1 C2) :=
  theta_le_timeOf hL.hε hL.K_ge ht0 (le_of_le_of_eq ht hL.hτ)

theorem LamHyp.tau_le (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) :
    τ ≤ 1 / (2 * lamConst lam A0 A1 A2 C0 C1 C2) := by
  rw [hL.hτ]; exact min_le_left _ _

theorem LamHyp.coeff_le (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) {θ C : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ 1 / (2 * lamConst lam A0 A1 A2 C0 C1 C2)) (hC0 : 0 ≤ C)
    (hC : C ≤ lamConst lam A0 A1 A2 C0 C1 C2) : θ * C ≤ 1 / 2 := by
  have hK0 : 0 < lamConst lam A0 A1 A2 C0 C1 C2 := by linarith [hL.K_ge]
  calc θ * C ≤ (1 / (2 * lamConst lam A0 A1 A2 C0 C1 C2)) * lamConst lam A0 A1 A2 C0 C1 C2 :=
        mul_le_mul hθ hC hC0 (by positivity)
    _ = 1 / 2 := by field_simp

/-- The bound `A₀ + 1` for `u`, which `‖S(t)u₀ + ∫ …‖` respects. -/
theorem LamHyp.nn (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) :
    0 ≤ A0 ∧ 0 ≤ A1 ∧ 0 ≤ A2 := hL.datum.nonneg

theorem LamHyp.M_le_K (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) :
    lam * (A0 + 1) + C0 ≤ lamConst lam A0 A1 A2 C0 C1 C2 := by
  have := hL.nn
  have h1 := hL.lam_nonneg
  unfold lamConst localConst
  nlinarith [mul_nonneg hL.lam_nonneg this.2.1, mul_nonneg (add_nonneg hL.C1_nonneg hL.C2_nonneg)
    (by linarith [this.2.2] : (0 : ℝ) ≤ A2 + 1)]

theorem LamHyp.L_le_K (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) :
    lam * (A1 + 1) + C1 * (A2 + 1) ≤ lamConst lam A0 A1 A2 C0 C1 C2 := by
  have := hL.nn
  unfold lamConst localConst
  nlinarith [hL.lam_nonneg, mul_nonneg hL.lam_nonneg this.1, mul_nonneg hL.C2_nonneg
    (by linarith [this.2.2] : (0 : ℝ) ≤ A2 + 1), hL.C0_nonneg]

theorem LamHyp.dM_le_K (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) :
    lam + C1 ≤ lamConst lam A0 A1 A2 C0 C1 C2 := by
  have := hL.nn
  unfold lamConst localConst
  nlinarith [hL.lam_nonneg, mul_nonneg hL.lam_nonneg this.1, mul_nonneg hL.lam_nonneg this.2.1,
    mul_nonneg hL.C1_nonneg this.2.2, mul_nonneg hL.C2_nonneg
    (by linarith [this.2.2] : (0 : ℝ) ≤ A2 + 1), hL.C0_nonneg, hL.C2_nonneg]

theorem LamHyp.dL_le_K (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) :
    lam + C1 + C2 * (A2 + 1) ≤ lamConst lam A0 A1 A2 C0 C1 C2 := by
  have := hL.nn
  unfold lamConst localConst
  nlinarith [hL.lam_nonneg, mul_nonneg hL.lam_nonneg this.1, mul_nonneg hL.lam_nonneg this.2.1,
    mul_nonneg hL.C1_nonneg this.2.2, hL.C0_nonneg, hL.C1_nonneg]

theorem LamHyp.forcing (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) {s : TripleSpace n}
    (hs : InSpaceL τ (A0 + 1) (A1 + 1) (A2 + 1) s) :
    IsDuhamelForcing (lamForcing lam H s.1 s.2.1) (lam * (A0 + 1) + C0)
      (lam * (A1 + 1) + C1 * (A2 + 1)) :=
  isDuhamelForcing_lam hL.lam_nonneg hL.hamC hL.hamB (by linarith [hL.datum.nonneg.2.2])
    s.1.continuous s.2.1.continuous s.2.2.continuous hs.toIn.hasP hs.toIn.hasQ
    (fun p => hs.boundU p.1 p.2) (fun p => hs.toIn.boundP p.1 p.2)
    (fun p => hs.toIn.boundQ p.1 p.2)

/-- The image `S(t) u₀ + ∫₀ᵗ S(t - s) (-(λ u + H(·, P(s)))) ds`. -/
def phiFunL (ε lam : ℝ) (u₀ : Eucl n → ℝ) (H : Eucl n → Eucl n → ℝ) (s : TripleSpace n) :
    Eucl n × ℝ → ℝ :=
  heatSemigroupDuhamel ε u₀ (lamForcing lam H s.1 s.2.1)

theorem LamHyp.phi_bound0 (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) {s : TripleSpace n}
    (hs : InSpaceL τ (A0 + 1) (A1 + 1) (A2 + 1) s) {t : ℝ} (ht : t ∈ Icc 0 τ) (x : Eucl n) :
    ‖phiFunL ε lam u₀ H s (x, t)‖ ≤ A0 + 1 := by
  have h := total_bound0 hL.hε hL.datum (hL.forcing hs) ht.1 x
  have hM0 : 0 ≤ lam * (A0 + 1) + C0 :=
    add_nonneg (mul_nonneg hL.lam_nonneg (by linarith [hL.nn.1])) hL.C0_nonneg
  have h1 : t * (lam * (A0 + 1) + C0) ≤ τ * (lam * (A0 + 1) + C0) :=
    mul_le_mul_of_nonneg_right ht.2 hM0
  have h2 : τ * (lam * (A0 + 1) + C0) ≤ 1 / 2 :=
    hL.coeff_le hL.tau_pos.le hL.tau_le hM0 hL.M_le_K
  exact h.trans (by linarith)

theorem LamHyp.phi_bound1 (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) {s : TripleSpace n}
    (hs : InSpaceL τ (A0 + 1) (A1 + 1) (A2 + 1) s) {t : ℝ} (ht : t ∈ Icc 0 τ) (x : Eucl n) :
    ‖dx1 (phiFunL ε lam u₀ H s) x t‖ ≤ A1 + 1 := by
  have h := total_bound1 hL.hε hL.datum (hL.forcing hs) ht.1 x
  have hθ := hL.theta_le ht.1 ht.2
  have hM0 : 0 ≤ lam * (A0 + 1) + C0 :=
    add_nonneg (mul_nonneg hL.lam_nonneg (by linarith [hL.nn.1])) hL.C0_nonneg
  have : 2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * (lam * (A0 + 1) + C0) ≤ 1 / 2 :=
    hL.coeff_le (by positivity) hθ hM0 hL.M_le_K
  exact h.trans (by linarith)

theorem LamHyp.phi_bound2 (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) {s : TripleSpace n}
    (hs : InSpaceL τ (A0 + 1) (A1 + 1) (A2 + 1) s) {t : ℝ} (ht : t ∈ Icc 0 τ) (x : Eucl n) :
    ‖dx2 (phiFunL ε lam u₀ H s) x t‖ ≤ A2 + 1 := by
  have h := total_bound2 hL.hε hL.datum (hL.forcing hs) ht.1 x
  have hθ := hL.theta_le ht.1 ht.2
  have hL0 : 0 ≤ lam * (A1 + 1) + C1 * (A2 + 1) :=
    add_nonneg (mul_nonneg hL.lam_nonneg (by linarith [hL.nn.2.1]))
      (mul_nonneg hL.C1_nonneg (by linarith [hL.nn.2.2]))
  have : 2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * (lam * (A1 + 1) + C1 * (A2 + 1)) ≤ 1 / 2 :=
    hL.coeff_le (by positivity) hθ hL0 hL.L_le_K
  exact h.trans (by linarith)

/-- The clamped image, as a function on `ℝⁿ × ℝ`. -/
def newUL (ε lam : ℝ) (u₀ : Eucl n → ℝ) (H : Eucl n → Eucl n → ℝ) (τ : ℝ) (s : TripleSpace n) :
    Eucl n × ℝ → ℝ := fun p => phiFunL ε lam u₀ H s (p.1, clampTime τ p.2)

def newPL (ε lam : ℝ) (u₀ : Eucl n → ℝ) (H : Eucl n → Eucl n → ℝ) (τ : ℝ) (s : TripleSpace n) :
    Eucl n × ℝ → (Eucl n →L[ℝ] ℝ) := fun p => dx1 (phiFunL ε lam u₀ H s) p.1 (clampTime τ p.2)

def newQL (ε lam : ℝ) (u₀ : Eucl n → ℝ) (H : Eucl n → Eucl n → ℝ) (τ : ℝ) (s : TripleSpace n) :
    Eucl n × ℝ → (Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)) :=
  fun p => dx2 (phiFunL ε lam u₀ H s) p.1 (clampTime τ p.2)

theorem LamHyp.newUL_continuous (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) {s : TripleSpace n}
    (hs : InSpaceL τ (A0 + 1) (A1 + 1) (A2 + 1) s) : Continuous (newUL ε lam u₀ H τ s) :=
  continuous_clamp_comp hL.tau_pos.le (total_continuousOn0 hL.hε hL.datum (hL.forcing hs) τ)

theorem LamHyp.newPL_continuous (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) {s : TripleSpace n}
    (hs : InSpaceL τ (A0 + 1) (A1 + 1) (A2 + 1) s) : Continuous (newPL ε lam u₀ H τ s) :=
  continuous_clamp_comp (G := fun p : Eucl n × ℝ => dx1 (phiFunL ε lam u₀ H s) p.1 p.2)
    hL.tau_pos.le (total_continuousOn1 hL.hε hL.datum (hL.forcing hs) τ)

theorem LamHyp.newQL_continuous (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) {s : TripleSpace n}
    (hs : InSpaceL τ (A0 + 1) (A1 + 1) (A2 + 1) s) : Continuous (newQL ε lam u₀ H τ s) :=
  continuous_clamp_comp (G := fun p : Eucl n × ℝ => dx2 (phiFunL ε lam u₀ H s) p.1 p.2)
    hL.tau_pos.le (total_continuousOn2 hL.hε hL.datum (hL.forcing hs) τ)

/-- The image triple. -/
def newTripleL (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) (s : TripleSpace n)
    (hs : InSpaceL τ (A0 + 1) (A1 + 1) (A2 + 1) s) : TripleSpace n :=
  (BoundedContinuousFunction.ofNormedAddCommGroup (newUL ε lam u₀ H τ s)
      (hL.newUL_continuous hs) (A0 + 1)
      (fun p => hL.phi_bound0 hs (clampTime_mem hL.tau_pos.le p.2) p.1),
    BoundedContinuousFunction.ofNormedAddCommGroup (newPL ε lam u₀ H τ s)
      (hL.newPL_continuous hs) (A1 + 1)
      (fun p => hL.phi_bound1 hs (clampTime_mem hL.tau_pos.le p.2) p.1),
    BoundedContinuousFunction.ofNormedAddCommGroup (newQL ε lam u₀ H τ s)
      (hL.newQL_continuous hs) (A2 + 1)
      (fun p => hL.phi_bound2 hs (clampTime_mem hL.tau_pos.le p.2) p.1))

theorem LamHyp.newTripleL_mem (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) {s : TripleSpace n}
    (hs : InSpaceL τ (A0 + 1) (A1 + 1) (A2 + 1) s) :
    InSpaceL τ (A0 + 1) (A1 + 1) (A2 + 1) (newTripleL hL s hs) := by
  have hτ := hL.tau_pos.le
  refine ⟨?_, fun x t => hL.phi_bound0 hs (clampTime_mem hτ t) x⟩
  refine
    { time_u := fun x t => ?_
      time_P := fun x t => ?_
      time_Q := fun x t => ?_
      hasP := fun x t => ?_
      hasQ := fun x t => ?_
      boundP := fun x t => ?_
      boundQ := fun x t => ?_ }
  · show newUL ε lam u₀ H τ s (x, t) = newUL ε lam u₀ H τ s (x, clampTime τ t)
    simp only [newUL, clampTime_idem hτ]
  · show newPL ε lam u₀ H τ s (x, t) = newPL ε lam u₀ H τ s (x, clampTime τ t)
    simp only [newPL, clampTime_idem hτ]
  · show newQL ε lam u₀ H τ s (x, t) = newQL ε lam u₀ H τ s (x, clampTime τ t)
    simp only [newQL, clampTime_idem hτ]
  · exact (total_diff1 hL.hε hL.datum (hL.forcing hs) (clampTime_mem hτ t).1 x).hasFDerivAt
  · exact (total_diff2 hL.hε hL.datum (hL.forcing hs) (clampTime_mem hτ t).1 x).hasFDerivAt
  · exact hL.phi_bound1 hs (clampTime_mem hτ t) x
  · exact hL.phi_bound2 hs (clampTime_mem hτ t) x

end IterateLam

/-! ### The contraction and the fixed point -/

section ContractionLam

variable {n : ℕ} {ε lam : ℝ} {u₀ : Eucl n → ℝ} {H : Eucl n → Eucl n → ℝ}
  {A0 A1 A2 C0 C1 C2 τ : ℝ}

theorem norm_U_sub_le (s s' : TripleSpace n) (p : Eucl n × ℝ) :
    ‖s.1 p - s'.1 p‖ ≤ dist s s' := by
  rw [← dist_eq_norm]
  calc dist (s.1 p) (s'.1 p) ≤ dist s.1 s'.1 := BoundedContinuousFunction.dist_coe_le_dist p
    _ ≤ dist s s' := by rw [Prod.dist_eq (x := s) (y := s')]; exact le_max_left _ _

theorem LamHyp.forcing_sub (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) {s s' : TripleSpace n}
    (hs : InSpaceL τ (A0 + 1) (A1 + 1) (A2 + 1) s)
    (hs' : InSpaceL τ (A0 + 1) (A1 + 1) (A2 + 1) s') :
    IsDuhamelForcing (fun p => lamForcing lam H s.1 s.2.1 p - lamForcing lam H s'.1 s'.2.1 p)
      ((lam + C1) * dist s s') ((lam + C1 + C2 * (A2 + 1)) * dist s s') := by
  have hH1 : ContDiff ℝ 1 (hamF H) := hL.hamC.of_le (by norm_num)
  have hB : 1 ≤ A2 + 1 := by linarith [hL.datum.nonneg.2.2]
  have hlam := hL.lam_nonneg
  refine isDuhamelForcing_sub (hL.forcing hs) (hL.forcing hs') (fun p => ?_) (fun p => ?_)
  · have e : lamForcing lam H s.1 s.2.1 p - lamForcing lam H s'.1 s'.2.1 p =
        -(lam * (s.1 p - s'.1 p)) + (viscousForcing H s.2.1 p - viscousForcing H s'.2.1 p) := by
      unfold lamForcing; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖-(lam * (s.1 p - s'.1 p))‖ ≤ lam * dist s s' := by
      rw [norm_neg, norm_mul, Real.norm_of_nonneg hlam]
      exact mul_le_mul_of_nonneg_left (norm_U_sub_le s s' p) hlam
    have h2 := (abs_viscousForcing_sub_le hH1 hL.hamB (hs.toIn.boundP p.1 p.2)
      (hs'.toIn.boundP p.1 p.2)).trans
      (mul_le_mul_of_nonneg_left (norm_P_sub_le s s' p) hL.C1_nonneg)
    linarith
  · rw [fderiv_lamForcing hH1 hs.toIn.hasP hs.toIn.hasQ p,
      fderiv_lamForcing hH1 hs'.toIn.hasP hs'.toIn.hasQ p]
    refine (norm_lamDeriv_sub_le hL.hamC hL.hamB hB hlam (hs.toIn.boundP p.1 p.2)
      (hs'.toIn.boundP p.1 p.2) (hs.toIn.boundQ p.1 p.2) (hs'.toIn.boundQ p.1 p.2)).trans ?_
    have h1 := norm_Q_sub_le s s' p
    have h2 := norm_P_sub_le s s' p
    have h3 : lam * ‖s.2.1 p - s'.2.1 p‖ ≤ lam * dist s s' := mul_le_mul_of_nonneg_left h2 hlam
    have h4 : C1 * ‖s.2.2 p - s'.2.2 p‖ ≤ C1 * dist s s' :=
      mul_le_mul_of_nonneg_left h1 hL.C1_nonneg
    have h5 : C2 * (A2 + 1) * ‖s.2.1 p - s'.2.1 p‖ ≤ C2 * (A2 + 1) * dist s s' :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hL.C2_nonneg (by linarith))
    linarith

theorem LamHyp.diff_estimates (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) {s s' : TripleSpace n}
    (hs : InSpaceL τ (A0 + 1) (A1 + 1) (A2 + 1) s)
    (hs' : InSpaceL τ (A0 + 1) (A1 + 1) (A2 + 1) s') {t : ℝ} (ht : t ∈ Icc 0 τ) (x : Eucl n) :
    ‖phiFunL ε lam u₀ H s (x, t) - phiFunL ε lam u₀ H s' (x, t)‖ ≤ 1 / 2 * dist s s' ∧
    ‖dx1 (phiFunL ε lam u₀ H s) x t - dx1 (phiFunL ε lam u₀ H s') x t‖ ≤ 1 / 2 * dist s s' ∧
    ‖dx2 (phiFunL ε lam u₀ H s) x t - dx2 (phiFunL ε lam u₀ H s') x t‖ ≤ 1 / 2 * dist s s' := by
  set d := dist s s' with hd
  have hd0 : 0 ≤ d := dist_nonneg
  have hδ := hL.forcing_sub hs hs'
  have hg := hL.forcing hs
  have hg' := hL.forcing hs'
  have hlam := hL.lam_nonneg
  have hV : (fun y => heatDuhamelBounded ε
      (fun p => lamForcing lam H s.1 s.2.1 p - lamForcing lam H s'.1 s'.2.1 p) y t) =
      fun y => heatDuhamelBounded ε (lamForcing lam H s.1 s.2.1) y t -
        heatDuhamelBounded ε (lamForcing lam H s'.1 s'.2.1) y t :=
    funext fun y => heatDuhamelBounded_sub hL.hε hg hg' y ht.1
  have hθ := hL.theta_le ht.1 ht.2
  have hθ0 : 0 ≤ 2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) := by positivity
  have hc1 : 0 ≤ lam + C1 := add_nonneg hlam hL.C1_nonneg
  have hc2 : 0 ≤ lam + C1 + C2 * (A2 + 1) :=
    add_nonneg hc1 (mul_nonneg hL.C2_nonneg (by linarith [hL.datum.nonneg.2.2]))
  refine ⟨?_, ?_, ?_⟩
  · have e : phiFunL ε lam u₀ H s (x, t) - phiFunL ε lam u₀ H s' (x, t) =
        heatDuhamelBounded ε
          (fun p => lamForcing lam H s.1 s.2.1 p - lamForcing lam H s'.1 s'.2.1 p) x t := by
      unfold phiFunL heatSemigroupDuhamel
      rw [heatDuhamelBounded_sub hL.hε hg hg' x ht.1]
      ring
    rw [e]
    refine (norm_heatDuhamelBounded_le hL.hε hδ.cont hδ.bound x ht.1).trans ?_
    have h1 : τ * (lam + C1) ≤ 1 / 2 := hL.coeff_le hL.tau_pos.le hL.tau_le hc1 hL.dM_le_K
    calc t * ((lam + C1) * d) ≤ τ * ((lam + C1) * d) :=
          mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hc1 hd0)
      _ = (τ * (lam + C1)) * d := by ring
      _ ≤ 1 / 2 * d := mul_le_mul_of_nonneg_right h1 hd0
  · have e : dx1 (phiFunL ε lam u₀ H s) x t - dx1 (phiFunL ε lam u₀ H s') x t =
        fderiv ℝ (fun y => heatDuhamelBounded ε
          (fun p => lamForcing lam H s.1 s.2.1 p - lamForcing lam H s'.1 s'.2.1 p) y t) x := by
      unfold phiFunL
      rw [total_dx1 hL.hε hL.datum hg ht.1, total_dx1 hL.hε hL.datum hg' ht.1, hV,
        fderiv_fun_sub (duhamel_diff hL.hε hg ht.1 x).1 (duhamel_diff hL.hε hg' ht.1 x).1]
      abel
    rw [e]
    refine (duhamel_diff hL.hε hδ ht.1 x).2.2.trans ?_
    have h1 := hL.coeff_le hθ0 hθ hc1 hL.dM_le_K
    calc 2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * ((lam + C1) * d)
        = (2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * (lam + C1)) * d := by ring
      _ ≤ 1 / 2 * d := mul_le_mul_of_nonneg_right h1 hd0
  · have e : dx2 (phiFunL ε lam u₀ H s) x t - dx2 (phiFunL ε lam u₀ H s') x t =
        fderiv ℝ (fderiv ℝ (fun y => heatDuhamelBounded ε
          (fun p => lamForcing lam H s.1 s.2.1 p - lamForcing lam H s'.1 s'.2.1 p) y t)) x := by
      have h3 : fderiv ℝ (fun y => heatDuhamelBounded ε (lamForcing lam H s.1 s.2.1) y t -
          heatDuhamelBounded ε (lamForcing lam H s'.1 s'.2.1) y t) =
          fun y => fderiv ℝ (fun y => heatDuhamelBounded ε (lamForcing lam H s.1 s.2.1) y t) y -
            fderiv ℝ (fun y => heatDuhamelBounded ε (lamForcing lam H s'.1 s'.2.1) y t) y :=
        funext fun y => fderiv_fun_sub (duhamel_diff hL.hε hg ht.1 y).1
          (duhamel_diff hL.hε hg' ht.1 y).1
      unfold phiFunL
      rw [total_dx2 hL.hε hL.datum hg ht.1, total_dx2 hL.hε hL.datum hg' ht.1, hV, h3,
        fderiv_fun_sub (duhamel_diff2 hL.hε hg ht.1 x).1 (duhamel_diff2 hL.hε hg' ht.1 x).1]
      abel
    rw [e]
    refine (duhamel_diff2 hL.hε hδ ht.1 x).2.trans ?_
    have h1 := hL.coeff_le hθ0 hθ hc2 hL.dL_le_K
    calc 2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * ((lam + C1 + C2 * (A2 + 1)) * d)
        = (2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * (lam + C1 + C2 * (A2 + 1))) * d := by ring
      _ ≤ 1 / 2 * d := mul_le_mul_of_nonneg_right h1 hd0

theorem LamHyp.newTripleL_dist_le (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ)
    {s s' : TripleSpace n} (hs : InSpaceL τ (A0 + 1) (A1 + 1) (A2 + 1) s)
    (hs' : InSpaceL τ (A0 + 1) (A1 + 1) (A2 + 1) s') :
    dist (newTripleL hL s hs) (newTripleL hL s' hs') ≤ 1 / 2 * dist s s' := by
  have h0 : 0 ≤ 1 / 2 * dist s s' := by positivity
  rw [Prod.dist_eq, Prod.dist_eq (x := (newTripleL hL s hs).2) (y := (newTripleL hL s' hs').2)]
  refine max_le ?_ (max_le ?_ ?_)
  · refine (BoundedContinuousFunction.dist_le h0).mpr fun p => ?_
    rw [dist_eq_norm]
    exact (hL.diff_estimates hs hs' (clampTime_mem hL.tau_pos.le p.2) p.1).1
  · refine (BoundedContinuousFunction.dist_le h0).mpr fun p => ?_
    rw [dist_eq_norm]
    exact (hL.diff_estimates hs hs' (clampTime_mem hL.tau_pos.le p.2) p.1).2.1
  · refine (BoundedContinuousFunction.dist_le h0).mpr fun p => ?_
    rw [dist_eq_norm]
    exact (hL.diff_estimates hs hs' (clampTime_mem hL.tau_pos.le p.2) p.1).2.2

/-- The map `s ↦ newTripleL s` on the closed set of admissible triples. -/
def phiMapL (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) :
    ↥{s : TripleSpace n | InSpaceL τ (A0 + 1) (A1 + 1) (A2 + 1) s} →
      ↥{s : TripleSpace n | InSpaceL τ (A0 + 1) (A1 + 1) (A2 + 1) s} :=
  fun s => ⟨newTripleL hL s.1 s.2, hL.newTripleL_mem s.2⟩

theorem LamHyp.phiMapL_contracting (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) :
    ContractingWith (2⁻¹ : NNReal) (phiMapL hL) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun s s' => ?_⟩
  · rw [← NNReal.coe_lt_coe]; norm_num
  · have h := hL.newTripleL_dist_le s.2 s'.2
    have e : (((2⁻¹ : NNReal)) : ℝ) = 1 / 2 := by norm_num
    rw [e]
    exact h

theorem LamHyp.exists_fixed (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) :
    ∃ s : TripleSpace n, ∃ hs : InSpaceL τ (A0 + 1) (A1 + 1) (A2 + 1) s,
      newTripleL hL s hs = s := by
  have hcl : IsClosed {s : TripleSpace n | InSpaceL τ (A0 + 1) (A1 + 1) (A2 + 1) s} :=
    isClosed_inSpaceL _ _ _ _
  haveI : CompleteSpace ↥{s : TripleSpace n | InSpaceL τ (A0 + 1) (A1 + 1) (A2 + 1) s} :=
    hcl.completeSpace_coe
  haveI : Nonempty ↥{s : TripleSpace n | InSpaceL τ (A0 + 1) (A1 + 1) (A2 + 1) s} :=
    ⟨⟨0, inSpaceL_zero (by linarith [hL.nn.1]) (by linarith [hL.nn.2.1])
      (by linarith [hL.nn.2.2])⟩⟩
  have hfix := ContractingWith.fixedPoint_isFixedPt hL.phiMapL_contracting
  exact ⟨_, (ContractingWith.fixedPoint (phiMapL hL) hL.phiMapL_contracting).2,
    congrArg Subtype.val hfix⟩

end ContractionLam

/-! ### Classical solutions with a zeroth-order term -/

section MainLam

variable {n : ℕ} {ε lam : ℝ} {u₀ : Eucl n → ℝ} {H : Eucl n → Eucl n → ℝ}
  {A0 A1 A2 C0 C1 C2 τ : ℝ}

theorem IsViscousHJSolutionL.mono {T T' : ℝ} {u : Eucl n × ℝ → ℝ} (hTT : T' ≤ T)
    (hu : IsViscousHJSolutionL ε lam H T u) : IsViscousHJSolutionL ε lam H T' u where
  x_smooth t ht := hu.x_smooth t ⟨ht.1, ht.2.trans hTT⟩
  t_smooth x := (hu.t_smooth x).mono (Ioc_subset_Ioc_right hTT)
  cont := hu.cont.mono (prod_mono subset_rfl (Icc_subset_Icc_right hTT))
  bdd := by
    obtain ⟨C, hC⟩ := hu.bdd
    exact ⟨C, fun p hp => hC p ⟨hp.1, hp.2.1, hp.2.2.trans hTT⟩⟩
  grad_bdd := by
    obtain ⟨G, hG⟩ := hu.grad_bdd
    exact ⟨G, fun p hp => hG p ⟨hp.1, hp.2.1, hp.2.2.trans hTT⟩⟩
  eq := fun p hp => by
    have hp' : p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T := ⟨hp.1, hp.2.1, hp.2.2.trans hTT⟩
    have hd : derivWithin (fun s => u (p.1, s)) (Ioc 0 T') p.2 =
        derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 :=
      ((((hu.t_smooth p.1).differentiableOn (by norm_num)) p.2 hp'.2).hasDerivWithinAt.mono
        (Ioc_subset_Ioc_right hTT)).derivWithin (uniqueDiffOn_Ioc 0 T' p.2 hp.2)
    rw [hd]
    exact hu.eq p hp'

/-- With `λ = 0` the equation is the one of `IsViscousHJSolution`. -/
theorem IsViscousHJSolutionL.toZero {T : ℝ} {u : Eucl n × ℝ → ℝ}
    (hu : IsViscousHJSolutionL ε 0 H T u) : IsViscousHJSolution ε H T u where
  x_smooth := hu.x_smooth
  t_smooth := hu.t_smooth
  cont := hu.cont
  bdd := hu.bdd
  grad_bdd := hu.grad_bdd
  eq := fun p hp => by simpa using hu.eq p hp

theorem IsViscousHJSolution.toL {T : ℝ} {u : Eucl n × ℝ → ℝ}
    (hu : IsViscousHJSolution ε H T u) : IsViscousHJSolutionL ε 0 H T u where
  x_smooth := hu.x_smooth
  t_smooth := hu.t_smooth
  cont := hu.cont
  bdd := hu.bdd
  grad_bdd := hu.grad_bdd
  eq := fun p hp => by simpa using hu.eq p hp

/-- The equation holds on all of `ℝⁿ × (0, T]` once it holds on `ℝⁿ × (0, T)`, by continuity. -/
theorem viscous_eqL_on_Ioc {T : ℝ} (hT : 0 < T) {u : Eucl n × ℝ → ℝ} (hreg : IsHeatRegular T u)
    (hHc : Continuous (hamF H))
    (hgrad : ContinuousOn (fun p : Eucl n × ℝ => fderiv ℝ (fun y => u (y, p.2)) p.1)
      (univ ×ˢ Ioc 0 T))
    (hucont : ContinuousOn u (univ ×ˢ Ioc 0 T))
    (heq : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioo (0 : ℝ) T,
      deriv (fun s => u (p.1, s)) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
        lam * u p + H p.1 (gradient (fun y => u (y, p.2)) p.1) = 0) :
    ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T,
      derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
        lam * u p + H p.1 (gradient (fun y => u (y, p.2)) p.1) = 0 := by
  have hHcont : ContinuousOn (fun p : Eucl n × ℝ => H p.1 (gradient (fun y => u (y, p.2)) p.1))
      (univ ×ˢ Ioc 0 T) :=
    hHc.comp_continuousOn (continuousOn_fst.prodMk
      ((rieszSymm n).continuous.comp_continuousOn hgrad))
  have hF : ContinuousOn (fun p : Eucl n × ℝ =>
      derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
        lam * u p + H p.1 (gradient (fun y => u (y, p.2)) p.1)) (univ ×ˢ Ioc 0 T) :=
    (((hreg.dt_cont.sub (continuousOn_const.mul
      (continuousOn_finset_sum _ fun i _ => hreg.dxx_cont i i))).add
      (continuousOn_const.mul hucont))).add hHcont
  have hsub : (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T ⊆
      closure ((univ : Set (Eucl n)) ×ˢ Ioo 0 T) := by
    rw [closure_prod_eq, closure_univ, closure_Ioo hT.ne]
    exact prod_mono subset_rfl Ioc_subset_Icc_self
  have hEq : EqOn (fun p : Eucl n × ℝ =>
      derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
        lam * u p + H p.1 (gradient (fun y => u (y, p.2)) p.1)) (fun _ => 0)
      (univ ×ˢ Ioo 0 T) := by
    intro p hp
    have := heq p hp
    rw [← derivWithin_of_mem_nhds (Ioc_mem_nhds hp.2.1 hp.2.2)] at this
    exact this
  exact fun p hp => (hEq.of_subset_closure hF continuousOn_const
    (prod_mono subset_rfl Ioo_subset_Ioc_self) hsub) hp

/-- **Uniform convergence to the initial datum.** -/
theorem LamHyp.tendstoUniformly_phi (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ)
    {s : TripleSpace n} (hs : InSpaceL τ (A0 + 1) (A1 + 1) (A2 + 1) s) :
    TendstoUniformly (fun t x => phiFunL ε lam u₀ H s (x, t)) u₀ (𝓝[>] 0) := by
  rw [Metric.tendstoUniformly_iff]
  intro η hη
  have hε := hL.hε
  have hu₀ := hL.datum
  have hA1 : 0 ≤ A1 := hu₀.nonneg.2.1
  have hlip : LipschitzWith (Real.toNNReal A1) u₀ :=
    lipschitzWith_of_nnnorm_fderiv_le (hu₀.contDiff.differentiable (by norm_num))
      (fun x => by
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hA1]; exact hu₀.bound1 x)
  obtain ⟨δ, hδ, hδ'⟩ := heatCauchy_sub_le_of_uniformContinuous hlip.uniformContinuous
    hu₀.bound0 (η := η / 4) (by positivity)
  have hM0 : 0 ≤ lam * (A0 + 1) + C0 :=
    add_nonneg (mul_nonneg hL.lam_nonneg (by linarith [hL.nn.1])) hL.C0_nonneg
  have hm : 0 < min (min (δ / ε) τ) (η / (4 * ((lam * (A0 + 1) + C0) + 1))) :=
    lt_min (lt_min (div_pos hδ hε) hL.tau_pos) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hm] with t ht x
  have ht0 : 0 < t := ht.1
  have h1 : t < δ / ε := ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h3 : t < η / (4 * ((lam * (A0 + 1) + C0) + 1)) := ht.2.trans_le (min_le_right _ _)
  have hεt : ε * t < δ := by rwa [lt_div_iff₀ hε, mul_comm] at h1
  have hS := hδ' (ε * t) (mul_pos hε ht0) hεt x
  have hV := norm_heatDuhamelBounded_le hε (hL.forcing hs).cont (hL.forcing hs).bound x ht0.le
  have hVt : t * (lam * (A0 + 1) + C0) < η / 4 := by
    have : t * ((lam * (A0 + 1) + C0) + 1) < η / 4 := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * ((lam * (A0 + 1) + C0) + 1))] at h3
      linarith
    nlinarith
  have e : phiFunL ε lam u₀ H s (x, t) - u₀ x =
      (heatCauchy u₀ x (ε * t) - u₀ x) +
        heatDuhamelBounded ε (lamForcing lam H s.1 s.2.1) x t := by
    show heatSemigroupExt ε u₀ (x, t) + heatDuhamelBounded ε (lamForcing lam H s.1 s.2.1) x t
      - u₀ x = _
    rw [heatSemigroupExt_of_pos ε u₀ x ht0]
    ring
  rw [dist_comm, dist_eq_norm, e]
  calc ‖(heatCauchy u₀ x (ε * t) - u₀ x) + heatDuhamelBounded ε (lamForcing lam H s.1 s.2.1) x t‖
      ≤ ‖heatCauchy u₀ x (ε * t) - u₀ x‖ +
        ‖heatDuhamelBounded ε (lamForcing lam H s.1 s.2.1) x t‖ := norm_add_le _ _
    _ < η := by linarith [hS, hV]

/-- **Local existence for the viscous Hamilton–Jacobi equation with a zeroth-order term**
(items 1 and 2 of the packet, for `u_t + λ u + H(x, Du) = ε Δu`). -/
theorem viscous_hj_local_existence_lam (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) :
    ∃ u : Eucl n × ℝ → ℝ,
      ContinuousOn u (univ ×ˢ Icc 0 τ) ∧
      (∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) τ, |u p| ≤ A0 + 1) ∧
      (∀ t ∈ Icc (0 : ℝ) τ, ContDiff ℝ 2 (fun x => u (x, t))) ∧
      ContinuousOn (fun p : Eucl n × ℝ => fderiv ℝ (fun y => u (y, p.2)) p.1) (univ ×ˢ Icc 0 τ) ∧
      ContinuousOn (fun p : Eucl n × ℝ => fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1)
        (univ ×ˢ Icc 0 τ) ∧
      (∀ x, ∀ t ∈ Icc (0 : ℝ) τ, ‖fderiv ℝ (fun y => u (y, t)) x‖ ≤ A1 + 1) ∧
      (∀ x, ∀ t ∈ Icc (0 : ℝ) τ, ‖fderiv ℝ (fderiv ℝ (fun y => u (y, t))) x‖ ≤ A2 + 1) ∧
      (∀ x, ∀ t ∈ Icc (0 : ℝ) τ, u (x, t) = heatSemigroupExt ε u₀ (x, t) -
        heatDuhamelBounded ε
          (fun q => lam * u q + H q.1 (gradient (fun y => u (y, q.2)) q.1)) x t) ∧
      IsHeatRegular τ u ∧ IsViscousHJSolutionL ε lam H τ u ∧ (∀ x, u (x, 0) = u₀ x) ∧
      TendstoUniformly (fun t x => u (x, t)) u₀ (𝓝[>] 0) := by
  obtain ⟨s, hs, hfix⟩ := hL.exists_fixed
  have hg := hL.forcing hs
  have hτ := hL.tau_pos
  have hε := hL.hε
  have hP : ∀ x, ∀ t ∈ Icc (0 : ℝ) τ, s.2.1 (x, t) = dx1 (phiFunL ε lam u₀ H s) x t := by
    intro x t ht
    have h1 : (newTripleL hL s hs).2.1 (x, t) = s.2.1 (x, t) :=
      congrArg (fun z : TripleSpace n => z.2.1 (x, t)) hfix
    have e : (newTripleL hL s hs).2.1 (x, t) = dx1 (phiFunL ε lam u₀ H s) x t := by
      show dx1 (phiFunL ε lam u₀ H s) x (clampTime τ t) = _
      rw [clampTime_of_mem ht]
    exact h1.symm.trans e
  have hU : ∀ x, ∀ t ∈ Icc (0 : ℝ) τ, s.1 (x, t) = phiFunL ε lam u₀ H s (x, t) := by
    intro x t ht
    have h1 : (newTripleL hL s hs).1 (x, t) = s.1 (x, t) :=
      congrArg (fun z : TripleSpace n => z.1 (x, t)) hfix
    have e : (newTripleL hL s hs).1 (x, t) = phiFunL ε lam u₀ H s (x, t) := by
      show phiFunL ε lam u₀ H s (x, clampTime τ t) = _
      rw [clampTime_of_mem ht]
    exact h1.symm.trans e
  have hcls := heatSemigroupDuhamel_classical (ε := ε) hε hτ hg.toOn
    hL.datum.contDiff.continuous hL.datum.bound0
  have hreg : IsHeatRegular τ (phiFunL ε lam u₀ H s) := hcls.1
  have hdx1c : ContinuousOn (fun p : Eucl n × ℝ =>
      fderiv ℝ (fun y => phiFunL ε lam u₀ H s (y, p.2)) p.1) (univ ×ˢ Icc 0 τ) :=
    total_continuousOn1 hε hL.datum hg τ
  have hc0 : ContinuousOn (phiFunL ε lam u₀ H s) (univ ×ˢ Icc 0 τ) :=
    total_continuousOn0 hε hL.datum hg τ
  have heq : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioo (0 : ℝ) τ,
      deriv (fun σ => phiFunL ε lam u₀ H s (p.1, σ)) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => phiFunL ε lam u₀ H s (y, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
        lam * phiFunL ε lam u₀ H s p +
        H p.1 (gradient (fun y => phiFunL ε lam u₀ H s (y, p.2)) p.1) = 0 := by
    rintro ⟨x, t⟩ hp
    have h := hcls.2 (x, t) hp
    have hpt : lamForcing lam H s.1 s.2.1 (x, t) =
        -(lam * phiFunL ε lam u₀ H s (x, t)) -
          H x (gradient (fun y => phiFunL ε lam u₀ H s (y, t)) x) := by
      unfold lamForcing viscousForcing
      rw [hP x t ⟨hp.2.1.le, hp.2.2.le⟩, hU x t ⟨hp.2.1.le, hp.2.2.le⟩]
      show -(lam * phiFunL ε lam u₀ H s (x, t)) + -H x (gradient _ x) = _
      ring
    rw [hpt] at h
    have h' : deriv (fun σ => phiFunL ε lam u₀ H s (x, σ)) t -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => phiFunL ε lam u₀ H s (y, t))) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
        -(lam * phiFunL ε lam u₀ H s (x, t)) -
          H x (gradient (fun y => phiFunL ε lam u₀ H s (y, t)) x) := h
    show deriv (fun σ => phiFunL ε lam u₀ H s (x, σ)) t -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => phiFunL ε lam u₀ H s (y, t))) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
        lam * phiFunL ε lam u₀ H s (x, t) +
        H x (gradient (fun y => phiFunL ε lam u₀ H s (y, t)) x) = 0
    linarith
  have hsol : IsViscousHJSolutionL ε lam H τ (phiFunL ε lam u₀ H s) :=
    { x_smooth := fun t ht => total_contDiff2 hε hL.datum hg ht.1.le
      t_smooth := hreg.t_smooth
      cont := hc0
      bdd := ⟨A0 + 1, fun p hp => by
        have h := hL.phi_bound0 hs (t := p.2) ⟨hp.2.1, hp.2.2⟩ p.1
        rw [Real.norm_eq_abs] at h
        exact h⟩
      grad_bdd := ⟨A1 + 1, fun p hp => by
        rw [← rieszSymm_gradient, norm_rieszSymm]
        exact hL.phi_bound1 hs (t := p.2) ⟨hp.2.1.le, hp.2.2⟩ p.1⟩
      eq := viscous_eqL_on_Ioc hτ hreg hL.hamC.continuous
        (hdx1c.mono (prod_mono subset_rfl Ioc_subset_Icc_self))
        (hc0.mono (prod_mono subset_rfl Ioc_subset_Icc_self)) heq }
  refine ⟨phiFunL ε lam u₀ H s, hc0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hreg, hsol, ?_,
    hL.tendstoUniformly_phi hs⟩
  · intro p hp
    have h := hL.phi_bound0 hs (t := p.2) ⟨hp.2.1, hp.2.2⟩ p.1
    rw [Real.norm_eq_abs] at h
    exact h
  · intro t ht
    exact total_contDiff2 hε hL.datum hg ht.1
  · exact hdx1c
  · exact total_continuousOn2 hε hL.datum hg τ
  · intro x t ht
    exact hL.phi_bound1 hs ht x
  · intro x t ht
    exact hL.phi_bound2 hs ht x
  · intro x t ht
    have e1 : heatDuhamelBounded ε (lamForcing lam H s.1 s.2.1) x t =
        heatDuhamelBounded ε (fun p : Eucl n × ℝ =>
          -(lam * phiFunL ε lam u₀ H s p +
            H p.1 (gradient (fun y => phiFunL ε lam u₀ H s (y, p.2)) p.1))) x t := by
      refine heatDuhamelBounded_congr ht.1 x (fun σ hσ y => ?_)
      have hσ' : σ ∈ Icc (0 : ℝ) τ := ⟨hσ.1, hσ.2.trans ht.2⟩
      show -(lam * s.1 (y, σ)) + -H y (rieszSymm n (s.2.1 (y, σ))) =
        -(lam * phiFunL ε lam u₀ H s (y, σ) +
          H y (gradient (fun z => phiFunL ε lam u₀ H s (z, σ)) y))
      rw [hP y σ hσ', hU y σ hσ']
      show -(lam * phiFunL ε lam u₀ H s (y, σ)) + -H y (gradient _ y) = _
      ring
    have e2 : heatDuhamelBounded ε (fun p : Eucl n × ℝ =>
          -(lam * phiFunL ε lam u₀ H s p +
            H p.1 (gradient (fun y => phiFunL ε lam u₀ H s (y, p.2)) p.1))) x t =
        -heatDuhamelBounded ε (fun q : Eucl n × ℝ =>
          lam * phiFunL ε lam u₀ H s q +
            H q.1 (gradient (fun y => phiFunL ε lam u₀ H s (y, q.2)) q.1)) x t :=
      heatDuhamelBounded_neg (fun q : Eucl n × ℝ =>
        lam * phiFunL ε lam u₀ H s q +
          H q.1 (gradient (fun y => phiFunL ε lam u₀ H s (y, q.2)) q.1)) x t
    show heatSemigroupExt ε u₀ (x, t) + heatDuhamelBounded ε (lamForcing lam H s.1 s.2.1) x t = _
    rw [e1, e2]
    ring
  · intro x
    simp [phiFunL, heatSemigroupDuhamel, heatSemigroupExt, heatDuhamelBounded]

end MainLam

end PDEBase.Parabolic

end
