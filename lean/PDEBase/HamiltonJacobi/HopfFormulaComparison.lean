/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Comparison for Lipschitz viscosity solutions of `u_t + H(Du) = 0` that may be unbounded

For a Hamiltonian `H : ℝⁿ → ℝ` that is Lipschitz and depends on the gradient only, a viscosity
subsolution and a viscosity supersolution that are Lipschitz in space-time, and not necessarily
bounded, are ordered if they are ordered at time `0`. This is the comparison principle needed for
Tran's Theorem 3.14 (the Hopf formula), whose data are Lipschitz but unbounded.

The proof is the doubling of variables, with the penalization
`β (e^{λ t} + 1) (1 + |x|²)` that makes the doubled function coercive in space, and whose time
derivative beats `C |D|` because `H` is Lipschitz with constant `C` and `λ = 4 C + 1`.
-/

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- The Riesz representative of a functional with a prescribed value. -/
theorem toDual_symm_eq_of_apply {n : ℕ} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (g : EuclideanSpace ℝ (Fin n)) (h : ∀ v, L v = ⟪g, v⟫) :
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L = g := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext v
  simp [InnerProductSpace.toDual_apply_apply, h v]

/-- Derivatives of a test function of the form `F(t) + Q(x) + a(t) R(x)`. -/
theorem testfun_deriv {n : ℕ} {F a : ℝ → ℝ} {F' a' : ℝ}
    {Q R : EuclideanSpace ℝ (Fin n) → ℝ} {gq gr : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : HasDerivAt F F' t) (ha : HasDerivAt a a' t)
    (hQ : HasFDerivAt Q (innerSL ℝ gq) x) (hR : HasFDerivAt R (innerSL ℝ gr) x) :
    fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => F p.1 + Q p.2 + a p.1 * R p.2) (t, x)
        (1, 0) = F' + a' * R x ∧
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        ((fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => F p.1 + Q p.2 + a p.1 * R p.2)
          (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) =
        gq + a t • gr := by
  have h1 : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin n) => F p.1)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) F').comp
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n)))) (t, x) :=
    HasFDerivAt.comp (g := F) (t, x) hF.hasFDerivAt (hasFDerivAt_fst)
  have h2 : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin n) => Q p.2)
      ((innerSL ℝ gq).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))) (t, x) :=
    HasFDerivAt.comp (g := Q) (t, x) hQ (hasFDerivAt_snd)
  have h3 : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin n) => a p.1)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a').comp
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n)))) (t, x) :=
    HasFDerivAt.comp (g := a) (t, x) ha.hasFDerivAt (hasFDerivAt_fst)
  have h4 : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin n) => R p.2)
      ((innerSL ℝ gr).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))) (t, x) :=
    HasFDerivAt.comp (g := R) (t, x) hR (hasFDerivAt_snd)
  have h : HasFDerivAt
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => F p.1 + Q p.2 + a p.1 * R p.2) _ (t, x) :=
    (h1.add h2).add (h3.mul h4)
  have hd := h.fderiv
  constructor
  · rw [hd]
    simp
    ring
  · apply toDual_symm_eq_of_apply
    intro v
    rw [hd]
    simp [inner_add_left, inner_smul_left]

/-- The gradient of `z ↦ k ‖z - c‖²`. -/
theorem hasFDerivAt_mul_normSq_sub {n : ℕ} (k : ℝ) (c z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z' : EuclideanSpace ℝ (Fin n) => k * ‖z' - c‖ ^ 2)
      (innerSL ℝ ((2 * k) • (z - c))) z := by
  have h := ((hasFDerivAt_id z).sub_const c).norm_sq.const_mul k
  refine h.congr_fderiv ?_
  ext v
  simp [inner_smul_left]
  ring

/-- The gradient of `z ↦ 1 + ‖z‖²`. -/
theorem hasFDerivAt_one_add_normSq {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z' : EuclideanSpace ℝ (Fin n) => 1 + ‖z'‖ ^ 2)
      (innerSL ℝ ((2 : ℝ) • z)) z := by
  have h := (hasFDerivAt_mul_normSq_sub (1 : ℝ) 0 z).const_add 1
  simpa using h

/-- The `C¹` test functions `F(t) + Q(x) + a(t) R(x)` are of class `C¹`. -/
theorem contDiff_testfun {n : ℕ} {F a : ℝ → ℝ} {Q R : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContDiff ℝ 1 F) (ha : ContDiff ℝ 1 a) (hQ : ContDiff ℝ 1 Q) (hR : ContDiff ℝ 1 R) :
    ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) => F p.1 + Q p.2 + a p.1 * R p.2) :=
  ((hF.comp contDiff_fst).add (hQ.comp contDiff_snd)).add
    ((ha.comp contDiff_fst).mul (hR.comp contDiff_snd))

/-- The time penalization `B e^{κ (t - T₁)} + μ t²`. -/
def timePen (B κ μ T₁ t : ℝ) : ℝ := B * Real.exp (κ * (t - T₁)) + μ * t ^ 2

theorem hasDerivAt_timePen (B κ μ T₁ t : ℝ) :
    HasDerivAt (timePen B κ μ T₁) (B * κ * Real.exp (κ * (t - T₁)) + 2 * μ * t) t := by
  have h1 : HasDerivAt (fun t => κ * (t - T₁)) κ t := by
    simpa using ((hasDerivAt_id t).sub_const T₁).const_mul κ
  have h2 := (h1.exp).const_mul B
  have h3 := ((hasDerivAt_id t).pow 2).const_mul μ
  have h := h2.add h3
  unfold timePen
  refine h.congr_deriv ?_
  simp
  ring

theorem contDiff_timePen (B κ μ T₁ : ℝ) : ContDiff ℝ 1 (timePen B κ μ T₁) := by
  unfold timePen
  fun_prop

/-- The doubled function. -/
def dblPhi {n : ℕ} (u v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (ε β lam B κ μ T₁ : ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  u (t, x) - v (s, y) - (‖x - y‖ ^ 2 + (t - s) ^ 2) / (2 * ε) -
    β * (Real.exp (lam * t) + 1) * (1 + ‖x‖ ^ 2) - timePen B κ μ T₁ t - timePen B κ μ T₁ s

theorem hasDerivAt_sq_div {ε : ℝ} (hε : 0 < ε) (s t : ℝ) :
    HasDerivAt (fun t' : ℝ => (t' - s) ^ 2 / (2 * ε)) ((t - s) / ε) t := by
  have h := (((hasDerivAt_id t).sub_const s).pow 2).div_const (2 * ε)
  refine h.congr_deriv ?_
  field_simp
  simp

theorem hasDerivAt_exp_mul_const (lam t : ℝ) :
    HasDerivAt (fun t' : ℝ => Real.exp (lam * t') + 1) (Real.exp (lam * t) * lam) t := by
  have h1 : HasDerivAt (fun t' : ℝ => lam * t') lam t := by
    simpa using (hasDerivAt_id t).const_mul lam
  simpa using h1.exp.add_const 1

/-- **Contradiction at a maximum of the doubled function.** If the doubled function has a global
maximum at `(t, x, s, y)` with `t, s ∈ (0, T)`, the sub- and supersolution inequalities at the two
points are incompatible. -/
theorem doubling_contradiction {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hH : ∀ p q, |H p - H q| ≤ C * ‖p - q‖) {T : ℝ}
    {u v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hsub : IsViscositySubsolution (Ioo 0 T)
      (fun _ _ q => H ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) u)
    (hsup : IsViscositySupersolution (Ioo 0 T)
      (fun _ _ q => H ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) v)
    {ε β B κ μ T₁ : ℝ} (hε : 0 < ε) (hβ : 0 < β) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hμ : 0 ≤ μ)
    {t s : ℝ} {x y : EuclideanSpace ℝ (Fin n)} (ht : t ∈ Ioo 0 T) (hs : s ∈ Ioo 0 T)
    (hmax : ∀ t' x' s' y',
      dblPhi u v ε β (4 * C + 1) B κ μ T₁ t' x' s' y' ≤
        dblPhi u v ε β (4 * C + 1) B κ μ T₁ t x s y) : False := by
  set lam : ℝ := 4 * C + 1 with hlam
  set G := timePen B κ μ T₁ with hG
  have hε' : ε ≠ 0 := hε.ne'
  -- the subsolution inequality
  have hsubI : (t - s) / ε + (B * κ * Real.exp (κ * (t - T₁)) + 2 * μ * t) +
      β * (Real.exp (lam * t) * lam) * (1 + ‖x‖ ^ 2) +
      H ((2 * (1 / (2 * ε))) • (x - y) + (β * (Real.exp (lam * t) + 1)) • ((2 : ℝ) • x)) ≤ 0 := by
    have hF : HasDerivAt (fun t' : ℝ => v (s, y) + G s + (t' - s) ^ 2 / (2 * ε) + G t')
        ((t - s) / ε + (B * κ * Real.exp (κ * (t - T₁)) + 2 * μ * t)) t :=
      (((hasDerivAt_sq_div hε s t).const_add _).add (hasDerivAt_timePen B κ μ T₁ t))
    have ha := (hasDerivAt_exp_mul_const lam t).const_mul β
    have hQ := hasFDerivAt_mul_normSq_sub (1 / (2 * ε)) y x
    have hR := hasFDerivAt_one_add_normSq x
    obtain ⟨h1, h2⟩ := testfun_deriv hF ha hQ hR
    have hψ := contDiff_testfun
      (F := fun t' : ℝ => v (s, y) + G s + (t' - s) ^ 2 / (2 * ε) + G t')
      (a := fun t' : ℝ => β * (Real.exp (lam * t') + 1))
      (Q := fun x' : EuclideanSpace ℝ (Fin n) => 1 / (2 * ε) * ‖x' - y‖ ^ 2)
      (R := fun x' : EuclideanSpace ℝ (Fin n) => 1 + ‖x'‖ ^ 2)
      (by
        have := contDiff_timePen B κ μ T₁
        have h2 : ContDiff ℝ 1 (fun t' : ℝ => (t' - s) ^ 2 / (2 * ε)) := by fun_prop
        exact (contDiff_const.add h2).add this)
      (by fun_prop)
      (by
        have : ContDiff ℝ 1 (fun x' : EuclideanSpace ℝ (Fin n) => ‖x' - y‖ ^ 2) :=
          (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
        exact contDiff_const.mul this)
      (by exact contDiff_const.add (contDiff_norm_sq ℝ))
    have hloc : IsLocalMaxOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p - (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
          (v (s, y) + G s + (p.1 - s) ^ 2 / (2 * ε) + G p.1) + 1 / (2 * ε) * ‖p.2 - y‖ ^ 2 +
            β * (Real.exp (lam * p.1) + 1) * (1 + ‖p.2‖ ^ 2)) p)
        (Ioo 0 T ×ˢ univ) (t, x) := by
      refine IsMaxOn.isLocalMaxOn ?_
      rw [isMaxOn_iff]
      intro p _
      have := hmax p.1 p.2 s y
      simp only [dblPhi, hG] at this ⊢
      have e1 : ∀ (t' : ℝ) (x' : EuclideanSpace ℝ (Fin n)),
          u (t', x') - ((v (s, y) + timePen B κ μ T₁ s + (t' - s) ^ 2 / (2 * ε) +
            timePen B κ μ T₁ t') + 1 / (2 * ε) * ‖x' - y‖ ^ 2 +
            β * (Real.exp (lam * t') + 1) * (1 + ‖x'‖ ^ 2)) =
          u (t', x') - v (s, y) - (‖x' - y‖ ^ 2 + (t' - s) ^ 2) / (2 * ε) -
            β * (Real.exp (lam * t') + 1) * (1 + ‖x'‖ ^ 2) - timePen B κ μ T₁ t' -
              timePen B κ μ T₁ s := fun t' x' => by ring
      have e2 := e1 p.1 p.2
      have e3 := e1 t x
      change u p - _ ≤ u (t, x) - _
      rw [show u p = u (p.1, p.2) from rfl, e2, e3]
      exact this
    have := hsub _ hψ t ht x hloc
    dsimp only at this
    rw [h1, h2] at this
    exact this
  -- the supersolution inequality
  have hsupI : 0 ≤ -((s - t) / ε) - (B * κ * Real.exp (κ * (s - T₁)) + 2 * μ * s) +
      H ((2 * (-1 / (2 * ε))) • (y - x)) := by
    have hF : HasDerivAt (fun s' : ℝ => (u (t, x) - β * (Real.exp (lam * t) + 1) * (1 + ‖x‖ ^ 2) -
          G t) - (s' - t) ^ 2 / (2 * ε) - G s')
        (-((s - t) / ε) - (B * κ * Real.exp (κ * (s - T₁)) + 2 * μ * s)) s :=
      (((hasDerivAt_sq_div hε t s).const_sub _)).sub (hasDerivAt_timePen B κ μ T₁ s)
    have ha : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 s := hasDerivAt_const _ _
    have hQ := hasFDerivAt_mul_normSq_sub (-1 / (2 * ε)) x y
    have hR : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ))
        (innerSL ℝ (0 : EuclideanSpace ℝ (Fin n))) y := by
      simpa using hasFDerivAt_const (0 : ℝ) y
    obtain ⟨h1, h2⟩ := testfun_deriv hF ha hQ hR
    have hψ := contDiff_testfun
      (F := fun s' : ℝ => (u (t, x) - β * (Real.exp (lam * t) + 1) * (1 + ‖x‖ ^ 2) -
          G t) - (s' - t) ^ 2 / (2 * ε) - G s')
      (a := fun _ : ℝ => (0 : ℝ))
      (Q := fun y' : EuclideanSpace ℝ (Fin n) => -1 / (2 * ε) * ‖y' - x‖ ^ 2)
      (R := fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ))
      (by
        have := contDiff_timePen B κ μ T₁
        have h2 : ContDiff ℝ 1 (fun s' : ℝ => (s' - t) ^ 2 / (2 * ε)) := by fun_prop
        exact (contDiff_const.sub h2).sub this)
      contDiff_const
      (by
        have : ContDiff ℝ 1 (fun y' : EuclideanSpace ℝ (Fin n) => ‖y' - x‖ ^ 2) :=
          (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
        exact contDiff_const.mul this)
      contDiff_const
    have hloc : IsLocalMinOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) => v p -
          (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
            ((u (t, x) - β * (Real.exp (lam * t) + 1) * (1 + ‖x‖ ^ 2) - G t) -
              (p.1 - t) ^ 2 / (2 * ε) - G p.1) + -1 / (2 * ε) * ‖p.2 - x‖ ^ 2 + 0 * 0) p)
        (Ioo 0 T ×ˢ univ) (s, y) := by
      refine IsMinOn.isLocalMinOn ?_
      rw [isMinOn_iff]
      intro p _
      have hm := hmax t x p.1 p.2
      have key : ∀ q : ℝ × EuclideanSpace ℝ (Fin n),
          v q - (((u (t, x) - β * (Real.exp (lam * t) + 1) * (1 + ‖x‖ ^ 2) - G t) -
            (q.1 - t) ^ 2 / (2 * ε) - G q.1) + -1 / (2 * ε) * ‖q.2 - x‖ ^ 2 + 0 * 0) =
          -(dblPhi u v ε β lam B κ μ T₁ t x q.1 q.2) := fun q => by
        simp only [dblPhi, hG]
        rw [norm_sub_rev x q.2]
        ring
      have k1 := key (s, y)
      have k2 := key p
      beta_reduce
      simp only [] at k1 k2 ⊢
      linarith
    have := hsup _ hψ s hs y hloc
    dsimp only at this
    rw [h1, h2] at this
    simpa using this
  -- the algebra
  have hE1 : 1 ≤ Real.exp (lam * t) := Real.one_le_exp (by rw [hlam]; nlinarith [ht.1])
  set E := Real.exp (lam * t) with hE
  have hG1 : 0 ≤ B * κ * Real.exp (κ * (t - T₁)) + 2 * μ * t := by
    have := ht.1
    positivity
  have hG2 : 0 ≤ B * κ * Real.exp (κ * (s - T₁)) + 2 * μ * s := by
    have := hs.1
    positivity
  set g1 := (2 * (1 / (2 * ε))) • (x - y) + (β * (E + 1)) • ((2 : ℝ) • x) with hg1
  set g2 := (2 * (-1 / (2 * ε))) • (y - x) with hg2
  have hdiff : g1 - g2 = (β * (E + 1)) • ((2 : ℝ) • x) := by
    have hc : 2 * (-1 / (2 * ε)) = -(2 * (1 / (2 * ε))) := by ring
    rw [hg1, hg2, hc]
    module
  have hnorm : ‖g1 - g2‖ = β * (E + 1) * (2 * ‖x‖) := by
    rw [hdiff, norm_smul, norm_smul]
    simp [abs_of_pos hβ, abs_of_pos (by linarith : 0 < E + 1)]
  have hHd := hH g1 g2
  rw [hnorm] at hHd
  have hHd' := (abs_le.mp hHd).1
  set a := ‖x‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  have hts : (t - s) / ε = -((s - t) / ε) := by ring
  have hPos : 0 < β * E := by positivity
  have key : β * E * (lam * (1 + a ^ 2)) ≤ β * E * (4 * C * a) := by
    have h1 : β * (E * lam) * (1 + a ^ 2) ≤ C * (β * (E + 1) * (2 * a)) := by
      linarith
    have h2 : C * (β * (E + 1) * (2 * a)) ≤ β * E * (4 * C * a) := by
      have : 0 ≤ C * β * a := by positivity
      nlinarith
    nlinarith
  have key2 : lam * (1 + a ^ 2) ≤ 4 * C * a := le_of_mul_le_mul_left key hPos
  rw [hlam] at key2
  nlinarith [sq_nonneg (a - 1), mul_nonneg hC (sq_nonneg (a - 1)), sq_nonneg a]

/-- A continuous function of four variables that is bounded above by a coercive quadratic
attains its maximum. -/
theorem exists_max_of_quadratic_bound {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) =>
      f p.1 p.2.1 p.2.2.1 p.2.2.2) {M m : ℝ} (hm : 0 < m)
    (hb : ∀ t x s y, f t x s y ≤ M - m * (t ^ 2 + ‖x‖ ^ 2 + s ^ 2 + ‖x - y‖ ^ 2)) :
    ∃ t x s y, ∀ t' x' s' y', f t' x' s' y' ≤ f t x s y := by
  set c := f 0 0 0 0 with hc
  set A := max ((M - c) / m) 0 with hA
  have hA0 : 0 ≤ A := le_max_right _ _
  set R := 2 * A + 3 with hR
  have hmem : ∀ p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n),
      c ≤ f p.1 p.2.1 p.2.2.1 p.2.2.2 → p ∈ closedBall (0 : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ×
        EuclideanSpace ℝ (Fin n)) R := by
    rintro ⟨t, x, s, y⟩ hp
    have h1 := hb t x s y
    have hQ : t ^ 2 + ‖x‖ ^ 2 + s ^ 2 + ‖x - y‖ ^ 2 ≤ A := by
      have : m * (t ^ 2 + ‖x‖ ^ 2 + s ^ 2 + ‖x - y‖ ^ 2) ≤ M - c := by simp only at hp; linarith
      have h2 : t ^ 2 + ‖x‖ ^ 2 + s ^ 2 + ‖x - y‖ ^ 2 ≤ (M - c) / m := by
        rw [le_div_iff₀ hm]; linarith
      exact h2.trans (le_max_left _ _)
    have hy : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
      calc ‖y‖ = ‖x - (x - y)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
    have sq : ∀ r : ℝ, 0 ≤ r → r ^ 2 ≤ A → r ≤ A + 1 := fun r _ h => by
      nlinarith [sq_nonneg (r - 1 / 2)]
    have ht :=
        sq |t| (abs_nonneg _)
        (by rw [sq_abs]; nlinarith [sq_nonneg ‖x‖, sq_nonneg s, sq_nonneg ‖x - y‖])
    have hx := sq ‖x‖ (norm_nonneg _) (by nlinarith [sq_nonneg t, sq_nonneg s, sq_nonneg ‖x - y‖])
    have hs :=
        sq |s| (abs_nonneg _)
        (by rw [sq_abs]; nlinarith [sq_nonneg ‖x‖, sq_nonneg t, sq_nonneg ‖x - y‖])
    have hxy := sq ‖x - y‖ (norm_nonneg _) (by nlinarith [sq_nonneg t, sq_nonneg s, sq_nonneg ‖x‖])
    rw [mem_closedBall_zero_iff]
    simp only [Prod.norm_def, Real.norm_eq_abs]
    refine max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
  have hcomp : IsCompact (closedBall (0 : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ×
        EuclideanSpace ℝ (Fin n)) R) := isCompact_closedBall _ _
  have h0 : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) ∈
      closedBall (0 : ℝ × EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n)) R := by
    rw [mem_closedBall_zero_iff]
    have : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) =
      0 := rfl
    rw [this, norm_zero]; linarith
  obtain ⟨p1, hp1, hmax⟩ := hcomp.exists_isMaxOn ⟨_, h0⟩ hf.continuousOn
  refine ⟨p1.1, p1.2.1, p1.2.2.1, p1.2.2.2, fun t' x' s' y' => ?_⟩
  by_cases hle : c ≤ f t' x' s' y'
  · exact hmax (hmem (t', x', s', y') hle)
  · push_neg at hle
    have : f 0 0 0 0 ≤ f p1.1 p1.2.1 p1.2.2.1 p1.2.2.2 := hmax h0
    simp only [hc] at hle
    linarith

theorem amgm_aux {c d a : ℝ} (hc : 0 < c) : d * a ≤ c / 2 * a ^ 2 + d ^ 2 / (2 * c) := by
  have h := sq_nonneg (c * a - d)
  have h2 : 0 ≤ (c * a - d) ^ 2 / (2 * c) := by positivity
  have : (c * a - d) ^ 2 / (2 * c) = c / 2 * a ^ 2 + d ^ 2 / (2 * c) - d * a := by
    field_simp
    ring
  linarith

theorem timePen_nonneg {B κ μ T₁ : ℝ} (hB : 0 ≤ B) (hμ : 0 ≤ μ) (t : ℝ) :
    0 ≤ timePen B κ μ T₁ t := by
  unfold timePen
  positivity

/-- Upper bound for the doubled function, from the Lipschitz bounds of `u` and `v`. -/
theorem dblPhi_le {n : ℕ} {u v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hu : ∀ p q : ℝ × EuclideanSpace ℝ (Fin n), |u p - u q| ≤ K * (|p.1 - q.1| + ‖p.2 - q.2‖))
    (hv : ∀ p q : ℝ × EuclideanSpace ℝ (Fin n), |v p - v q| ≤ K * (|p.1 - q.1| + ‖p.2 - q.2‖))
    {ε β lam B κ μ T₁ : ℝ} (hε : 0 < ε) (hβ : 0 < β) (hμ : 0 < μ) (hB : 0 ≤ B)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    dblPhi u v ε β lam B κ μ T₁ t x s y ≤
      ((u (0, 0) - v (0, 0)) + K ^ 2 / μ + 2 * K ^ 2 / β + K ^ 2 * ε) -
        min (min (μ / 2) (β / 2)) (1 / (4 * ε)) * (t ^ 2 + ‖x‖ ^ 2 + s ^ 2 + ‖x - y‖ ^ 2) -
        B * Real.exp (κ * (t - T₁)) - B * Real.exp (κ * (s - T₁)) := by
  have h1 := (abs_le.mp (hu (t, x) (0, 0))).2
  have h2 := (abs_le.mp (hv (s, y) (0, 0))).1
  simp only [sub_zero] at h1 h2
  have hy : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
    calc ‖y‖ = ‖x - (x - y)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
  have a1 := amgm_aux (c := μ) (d := K) (a := |t|) hμ
  have a2 := amgm_aux (c := μ) (d := K) (a := |s|) hμ
  have a3 := amgm_aux (c := β) (d := 2 * K) (a := ‖x‖) hβ
  have a4 := amgm_aux (c := 1 / (2 * ε)) (d := K) (a := ‖x - y‖) (by positivity)
  rw [sq_abs] at a1 a2
  have e1 : (2 * K) ^ 2 / (2 * β) = 2 * K ^ 2 / β := by field_simp
  have e2 : K ^ 2 / (2 * μ) * 2 = K ^ 2 / μ := by field_simp
  have e3 : K ^ 2 / (2 * (1 / (2 * ε))) = K ^ 2 * ε := by field_simp
  rw [e1] at a3
  rw [e3] at a4
  have hm1 : min (min (μ / 2) (β / 2)) (1 / (4 * ε)) ≤ μ / 2 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : min (min (μ / 2) (β / 2)) (1 / (4 * ε)) ≤ β / 2 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : min (min (μ / 2) (β / 2)) (1 / (4 * ε)) ≤ 1 / (4 * ε) := min_le_right _ _
  have hexp : 0 < Real.exp (lam * t) := Real.exp_pos _
  have hq : 0 ≤ (t - s) ^ 2 / (2 * ε) := by positivity
  have hq2 : ‖x - y‖ ^ 2 / (2 * ε) = 1 / (2 * ε) * ‖x - y‖ ^ 2 := by ring
  have hpen : β * ‖x‖ ^ 2 ≤ β * (Real.exp (lam * t) + 1) * (1 + ‖x‖ ^ 2) := by
    have : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    nlinarith [mul_pos hβ hexp, mul_nonneg hβ.le this, mul_nonneg (mul_pos hβ hexp).le this]
  have hsum : (‖x - y‖ ^ 2 + (t - s) ^ 2) / (2 * ε) =
      ‖x - y‖ ^ 2 / (2 * ε) + (t - s) ^ 2 / (2 * ε) := by ring
  have hmQ : min (min (μ / 2) (β / 2)) (1 / (4 * ε)) * (t ^ 2 + ‖x‖ ^ 2 + s ^ 2 + ‖x - y‖ ^ 2) ≤
      μ / 2 * t ^ 2 + β / 2 * ‖x‖ ^ 2 + μ / 2 * s ^ 2 + 1 / (4 * ε) * ‖x - y‖ ^ 2 := by
    have := sq_nonneg t
    have := sq_nonneg ‖x‖
    have := sq_nonneg s
    have := sq_nonneg ‖x - y‖
    nlinarith [mul_le_mul_of_nonneg_right hm1 (sq_nonneg t),
      mul_le_mul_of_nonneg_right hm2 (sq_nonneg ‖x‖),
      mul_le_mul_of_nonneg_right hm1 (sq_nonneg s),
      mul_le_mul_of_nonneg_right hm3 (sq_nonneg ‖x - y‖)]
  unfold dblPhi timePen
  have hz : 1 / (2 * ε) * ‖x - y‖ ^ 2 = 1 / (4 * ε) * ‖x - y‖ ^ 2 + 1 / (4 * ε) * ‖x - y‖ ^ 2 := by
    ring
  have ha4 : K * ‖x - y‖ ≤ 1 / (4 * ε) * ‖x - y‖ ^ 2 + K ^ 2 * ε := by
    have : 1 / (2 * ε) / 2 = 1 / (4 * ε) := by field_simp; ring
    rw [this] at a4
    exact a4
  have hKy := mul_le_mul_of_nonneg_left hy hK
  have hQ2 : ‖x - y‖ ^ 2 / (2 * ε) = 2 * (1 / (4 * ε) * ‖x - y‖ ^ 2) := by ring
  have hb2 : 2 * K ^ 2 / β = 2 * K ^ 2 / β := rfl
  have hK2 : K ^ 2 / (2 * μ) + K ^ 2 / (2 * μ) = K ^ 2 / μ := by field_simp; ring
  rw [hsum, hQ2]
  linarith

/-- At a point with `t ≤ 0` or `s ≤ 0` the doubled function is at most `K² ε`. -/
theorem dblPhi_boundary {n : ℕ} {u v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hu : ∀ p q : ℝ × EuclideanSpace ℝ (Fin n), |u p - u q| ≤ K * (|p.1 - q.1| + ‖p.2 - q.2‖))
    (hv : ∀ p q : ℝ × EuclideanSpace ℝ (Fin n), |v p - v q| ≤ K * (|p.1 - q.1| + ‖p.2 - q.2‖))
    (hu0 : ∀ t ≤ 0, ∀ x, u (t, x) = u (0, x)) (hv0 : ∀ t ≤ 0, ∀ x, v (t, x) = v (0, x))
    (hinit : ∀ x, u (0, x) ≤ v (0, x))
    {ε β lam B κ μ T₁ : ℝ} (hε : 0 < ε) (hβ : 0 < β) (hμ : 0 ≤ μ) (hB : 0 ≤ B)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (hts : t ≤ 0 ∨ s ≤ 0) :
    dblPhi u v ε β lam B κ μ T₁ t x s y ≤ K ^ 2 * ε := by
  have hdiff : u (t, x) - v (s, y) ≤ K * (|t - s| + ‖x - y‖) := by
    have hxy : 0 ≤ ‖x - y‖ := norm_nonneg _
    rcases hts with ht | hs
    · have h1 : u (t, x) ≤ v (0, x) := by rw [hu0 t ht x]; exact hinit x
      have h2 := (abs_le.mp (hv (0, x) (s, y))).1
      simp only at h2
      rcases le_or_gt s 0 with hs | hs
      · have h3 := (abs_le.mp (hv (0, x) (0, y))).2
        rw [hv0 s hs y]
        simp only [sub_self, abs_zero, zero_add] at h3
        have : K * ‖x - y‖ ≤ K * (|t - s| + ‖x - y‖) := by
          have := abs_nonneg (t - s)
          nlinarith
        linarith
      · have habs : |0 - s| ≤ |t - s| := by
          rw [abs_of_neg (by linarith : 0 - s < 0), abs_of_neg (by linarith : t - s < 0)]
          linarith
        have h4 : v (0, x) - v (s, y) ≤ K * (|0 - s| + ‖x - y‖) := (abs_le.mp (hv (0, x) (s, y))).2
        have : K * (|0 - s| + ‖x - y‖) ≤ K * (|t - s| + ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (by linarith) hK
        linarith
    · rw [hv0 s hs y]
      have h1 : u (0, y) ≤ v (0, y) := hinit y
      rcases le_or_gt t 0 with ht | ht
      · have h3 := (abs_le.mp (hu (t, x) (0, y))).2
        rw [hu0 t ht x] at h3 ⊢
        simp only [sub_self, abs_zero, zero_add] at h3
        have : K * ‖x - y‖ ≤ K * (|t - s| + ‖x - y‖) := by
          have := abs_nonneg (t - s)
          nlinarith
        have h5 := (abs_le.mp (hu (0, x) (0, y))).2
        simp only [sub_self, abs_zero, zero_add] at h5
        linarith
      · have h4 : u (t, x) - u (0, y) ≤ K * (|t - 0| + ‖x - y‖) := (abs_le.mp (hu (t, x) (0, y))).2
        have habs : |t - 0| ≤ |t - s| := by
          rw [abs_of_pos (by linarith : 0 < t - 0), abs_of_pos (by linarith : 0 < t - s)]
          linarith
        have : K * (|t - 0| + ‖x - y‖) ≤ K * (|t - s| + ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (by linarith) hK
        linarith
  have a1 := amgm_aux (c := 1 / ε) (d := K) (a := ‖x - y‖) (by positivity)
  have a2 := amgm_aux (c := 1 / ε) (d := K) (a := |t - s|) (by positivity)
  rw [sq_abs] at a2
  have e : K ^ 2 / (2 * (1 / ε)) = K ^ 2 * ε / 2 := by field_simp
  rw [e] at a1 a2
  have hp1 : 0 ≤ β * (Real.exp (lam * t) + 1) * (1 + ‖x‖ ^ 2) := by positivity
  have hp2 := timePen_nonneg (κ := κ) (T₁ := T₁) hB hμ t
  have hp3 := timePen_nonneg (κ := κ) (T₁ := T₁) hB hμ s
  have hq : (‖x - y‖ ^ 2 + (t - s) ^ 2) / (2 * ε) =
      1 / ε / 2 * ‖x - y‖ ^ 2 + 1 / ε / 2 * (t - s) ^ 2 := by ring
  unfold dblPhi
  rw [hq]
  nlinarith

theorem continuous_of_lipschitz_bound {n : ℕ} {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ}
    (hK : 0 ≤ K)
    (hu : ∀ p q : ℝ × EuclideanSpace ℝ (Fin n), |u p - u q| ≤ K * (|p.1 - q.1| + ‖p.2 - q.2‖)) :
    Continuous u := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [Metric.continuousAt_iff]
  intro e he
  refine ⟨e / (2 * K + 2), by positivity, fun q hq => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hq
  rw [Real.dist_eq]
  have h1 := hu q p
  rw [Real.dist_eq] at hq
  have h2 : |q.1 - p.1| < e / (2 * K + 2) := hq.1.trans_le' le_rfl |>.trans_le le_rfl
  have h3 : ‖q.2 - p.2‖ < e / (2 * K + 2) := by
    have := hq.2
    rwa [dist_eq_norm] at this
  have h4 : K * (|q.1 - p.1| + ‖q.2 - p.2‖) ≤ K * (2 * (e / (2 * K + 2))) :=
    mul_le_mul_of_nonneg_left (by linarith) hK
  have h5 : K * (2 * (e / (2 * K + 2))) < e := by
    rw [mul_div_assoc', ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **Comparison for Lipschitz viscosity solutions, core form.** Let `H` be Lipschitz with
constant `C`. Let `u` be a viscosity subsolution and `v` a viscosity supersolution of
`w_t + H(Dw) = 0` on `(0, T) × ℝⁿ`, both globally Lipschitz in `(t, x)` with constant `K`, constant
in time for `t ≤ 0`, and with `u(0, ·) ≤ v(0, ·)`. Then `u ≤ v` on `(0, T) × ℝⁿ`. No boundedness
is assumed. -/
theorem lipschitz_comparison_core {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hH : ∀ p q, |H p - H q| ≤ C * ‖p - q‖) {T K : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    {u v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ p q : ℝ × EuclideanSpace ℝ (Fin n), |u p - u q| ≤ K * (|p.1 - q.1| + ‖p.2 - q.2‖))
    (hv : ∀ p q : ℝ × EuclideanSpace ℝ (Fin n), |v p - v q| ≤ K * (|p.1 - q.1| + ‖p.2 - q.2‖))
    (hu0 : ∀ t ≤ 0, ∀ x, u (t, x) = u (0, x)) (hv0 : ∀ t ≤ 0, ∀ x, v (t, x) = v (0, x))
    (hsub : IsViscositySubsolution (Ioo 0 T)
      (fun _ _ q => H ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) u)
    (hsup : IsViscositySupersolution (Ioo 0 T)
      (fun _ _ q => H ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) v)
    (hinit : ∀ x, u (0, x) ≤ v (0, x)) :
    ∀ t ∈ Ioo 0 T, ∀ x, u (t, x) ≤ v (t, x) := by
  intro tb htb xb
  by_contra hcon
  push_neg at hcon
  have hucont := continuous_of_lipschitz_bound hK hu
  have hvcont := continuous_of_lipschitz_bound hK hv
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = u (tb, xb) - v (tb, xb) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact sub_pos.mpr hcon
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = 4 * C + 1 := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁def⟩ : ∃ T₁ : ℝ, T₁ = (tb + T) / 2 := ⟨_, rfl⟩
  have hT₁a : tb < T₁ := by rw [hT₁def]; linarith [htb.2]
  have hT₁b : T₁ < T := by rw [hT₁def]; linarith [htb.2]
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = δ / (4 * (K ^ 2 + 1)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hKε : K ^ 2 * ε < δ / 4 := by
    rw [hεdef, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg K]
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ,
      β = δ / (8 * (Real.exp (lam * tb) + 1) * (1 + ‖xb‖ ^ 2)) := ⟨_, rfl⟩
  have hβ : 0 < β := by rw [hβdef]; positivity
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = δ / (16 * (tb ^ 2 + 1)) := ⟨_, rfl⟩
  have hμ : 0 < μ := by rw [hμdef]; positivity
  obtain ⟨M₁, hM₁def⟩ : ∃ M₁ : ℝ,
      M₁ = (u (0, 0) - v (0, 0)) + K ^ 2 / μ + 2 * K ^ 2 / β + K ^ 2 * ε := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = max M₁ 0 + 1 := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hBdef]; linarith [le_max_right M₁ 0]
  have hB : 0 ≤ B := by linarith
  have hBM : M₁ - B ≤ -1 := by rw [hBdef]; linarith [le_max_left M₁ 0]
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = (16 * B / δ + 1) / (T₁ - tb) := ⟨_, rfl⟩
  have hκ : 0 ≤ κ := by
    rw [hκdef]
    have : 0 < T₁ - tb := by linarith
    positivity
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = min (min (μ / 2) (β / 2)) (1 / (4 * ε)) := ⟨_, rfl⟩
  have hm : 0 < m := by
    rw [hmdef]; exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hbound := fun t x s y => dblPhi_le (lam := lam) (B := B) (κ := κ) (T₁ := T₁) hK hu hv hε hβ
    hμ hB t x s y
  -- the maximum of the doubled function
  have hcont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) =>
      dblPhi u v ε β lam B κ μ T₁ p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    unfold dblPhi timePen
    fun_prop
  obtain ⟨t, x, s, y, hmax⟩ := exists_max_of_quadratic_bound hcont (M := M₁) hm (by
    intro t x s y
    have h := hbound t x s y
    rw [← hmdef] at h
    have h1 := mul_nonneg hB (Real.exp_pos (κ * (t - T₁))).le
    have h2 := mul_nonneg hB (Real.exp_pos (κ * (s - T₁))).le
    linarith)
  -- the value at the diagonal point
  have hbase : 5 * δ / 8 ≤ dblPhi u v ε β lam B κ μ T₁ tb xb tb xb := by
    unfold dblPhi timePen
    have e1 : β * (Real.exp (lam * tb) + 1) * (1 + ‖xb‖ ^ 2) = δ / 8 := by
      rw [hβdef]; field_simp
    have e2 : 2 * (μ * tb ^ 2) ≤ δ / 8 := by
      rw [hμdef]
      have h1 : tb ^ 2 / (tb ^ 2 + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      calc 2 * (δ / (16 * (tb ^ 2 + 1)) * tb ^ 2) = δ / 8 * (tb ^ 2 / (tb ^ 2 + 1)) := by
            field_simp; ring
        _ ≤ δ / 8 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = δ / 8 := by ring
    have e3 : 2 * (B * Real.exp (κ * (tb - T₁))) ≤ δ / 8 := by
      have hd : T₁ - tb ≠ 0 := by linarith
      have hk : κ * (tb - T₁) = -(16 * B / δ + 1) := by
        rw [hκdef]; field_simp; ring
      rw [hk]
      have hw := Real.add_one_le_exp (16 * B / δ + 1)
      have hq0 := Real.exp_pos (-(16 * B / δ + 1))
      have hprod : Real.exp (-(16 * B / δ + 1)) * Real.exp (16 * B / δ + 1) = 1 := by
        rw [← Real.exp_add]; simp
      have hq : Real.exp (-(16 * B / δ + 1)) * (16 * B / δ + 1 + 1) ≤ 1 := by
        calc _ ≤ Real.exp (-(16 * B / δ + 1)) * Real.exp (16 * B / δ + 1) :=
              mul_le_mul_of_nonneg_left hw hq0.le
          _ = 1 := hprod
      set q := Real.exp (-(16 * B / δ + 1))
      have h2 : q * (16 * B + 2 * δ) ≤ δ := by
        have := mul_le_mul_of_nonneg_right hq hδ.le
        have e : q * (16 * B / δ + 1 + 1) * δ = q * (16 * B + 2 * δ) := by field_simp; ring
        linarith
      nlinarith
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, zero_div]
    rw [← hδdef]
    linarith
  have hlow := hbase.trans (hmax tb xb tb xb)
  have hpos : 0 < t ∧ 0 < s := by
    by_contra hneg
    have hts : t ≤ 0 ∨ s ≤ 0 := by
      by_contra h
      push_neg at h
      exact hneg ⟨h.1, h.2⟩
    have := dblPhi_boundary (lam := lam) (B := B) (κ := κ) (T₁ := T₁) hK hu hv hu0 hv0 hinit
      hε hβ hμ.le hB t x s y hts
    linarith
  have hlt : t < T₁ ∧ s < T₁ := by
    by_contra hneg
    have h := hbound t x s y
    rw [← hmdef] at h
    have hQ : 0 ≤ m * (t ^ 2 + ‖x‖ ^ 2 + s ^ 2 + ‖x - y‖ ^ 2) := by positivity
    have h1 := mul_nonneg hB (Real.exp_pos (κ * (t - T₁))).le
    have h2 := mul_nonneg hB (Real.exp_pos (κ * (s - T₁))).le
    have hge : B ≤ B * Real.exp (κ * (t - T₁)) ∨ B ≤ B * Real.exp (κ * (s - T₁)) := by
      by_cases hc : T₁ ≤ t
      · left
        exact le_mul_of_one_le_right hB (Real.one_le_exp (mul_nonneg hκ (sub_nonneg.mpr hc)))
      · right
        have hc' : T₁ ≤ s := by
          by_contra h'
          exact hneg ⟨not_le.mp hc, not_le.mp h'⟩
        exact le_mul_of_one_le_right hB (Real.one_le_exp (mul_nonneg hκ (sub_nonneg.mpr hc')))
    rcases hge with hg | hg <;> linarith
  subst hlam
  exact doubling_contradiction hC hH hsub hsup hε hβ hB hκ hμ.le ⟨hpos.1, by linarith [hlt.1]⟩
    ⟨hpos.2, by linarith [hlt.2]⟩ hmax

/-- Clamping the time variable to `[0, T]`. -/
def hopfClampT (T t : ℝ) : ℝ := max 0 (min t T)

theorem hopfClampT_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : hopfClampT T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

theorem hopfClampT_of_mem {T t : ℝ} (ht : t ∈ Icc 0 T) : hopfClampT T t = t := by
  unfold hopfClampT
  rw [min_eq_left ht.2, max_eq_right ht.1]

theorem abs_hopfClampT_sub_le (T t t' : ℝ) : |hopfClampT T t - hopfClampT T t'| ≤ |t - t'| := by
  unfold hopfClampT
  have h1 : |min t T - min t' T| ≤ |t - t'| := by
    rw [abs_le]
    constructor <;> cases le_total t T <;> cases le_total t' T <;>
      simp_all [min_eq_left, min_eq_right] <;> cases abs_cases (t - t') <;> linarith
  have h2 : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := by
    intro a b
    rw [abs_le]
    constructor <;> cases le_total 0 a <;> cases le_total 0 b <;>
      simp_all [max_eq_left, max_eq_right] <;> cases abs_cases (a - b) <;> linarith
  exact (h2 _ _).trans h1

/-- **Comparison for Lipschitz viscosity solutions of `w_t + H(Dw) = 0`.** Let `H` be Lipschitz.
Let `u` be a viscosity subsolution and `v` a viscosity supersolution on `(0, T) × ℝⁿ`, both
Lipschitz in `(t, x)` on `[0, T] × ℝⁿ`, and not assumed bounded. If `u(0, ·) ≤ v(0, ·)`, then
`u ≤ v` on `(0, T) × ℝⁿ`. -/
theorem lipschitz_comparison {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hH : ∀ p q, |H p - H q| ≤ C * ‖p - q‖) {T K : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    {u v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ p ∈ Icc 0 T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
      ∀ q ∈ Icc 0 T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
        |u p - u q| ≤ K * (|p.1 - q.1| + ‖p.2 - q.2‖))
    (hv : ∀ p ∈ Icc 0 T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
      ∀ q ∈ Icc 0 T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
        |v p - v q| ≤ K * (|p.1 - q.1| + ‖p.2 - q.2‖))
    (hsub : IsViscositySubsolution (Ioo 0 T)
      (fun _ _ q => H ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) u)
    (hsup : IsViscositySupersolution (Ioo 0 T)
      (fun _ _ q => H ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) v)
    (hinit : ∀ x, u (0, x) ≤ v (0, x)) :
    ∀ t ∈ Ioo 0 T, ∀ x, u (t, x) ≤ v (t, x) := by
  set u' : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p => u (hopfClampT T p.1, p.2) with hu'
  set v' : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p => v (hopfClampT T p.1, p.2) with hv'
  have hmem : ∀ p : ℝ × EuclideanSpace ℝ (Fin n), (hopfClampT T p.1, p.2) ∈
      Icc 0 T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) :=
    fun p => ⟨hopfClampT_mem hT.le p.1, trivial⟩
  have hu'L : ∀ p q : ℝ × EuclideanSpace ℝ (Fin n),
      |u' p - u' q| ≤ K * (|p.1 - q.1| + ‖p.2 - q.2‖) := by
    intro p q
    have h := hu _ (hmem p) _ (hmem q)
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hK)
    have := abs_hopfClampT_sub_le T p.1 q.1
    simp only at h ⊢
    linarith
  have hv'L : ∀ p q : ℝ × EuclideanSpace ℝ (Fin n),
      |v' p - v' q| ≤ K * (|p.1 - q.1| + ‖p.2 - q.2‖) := by
    intro p q
    have h := hv _ (hmem p) _ (hmem q)
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hK)
    have := abs_hopfClampT_sub_le T p.1 q.1
    simp only at h ⊢
    linarith
  have hclamp0 : ∀ t : ℝ, t ≤ 0 → hopfClampT T t = 0 := fun t ht => by
    unfold hopfClampT
    rw [max_eq_left]
    exact (min_le_left _ _).trans ht
  have hcl : ∀ p ∈ Ioo 0 T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))), hopfClampT T p.1 = p.1 :=
    fun p hp => hopfClampT_of_mem ⟨hp.1.1.le, hp.1.2.le⟩
  have hsub' : IsViscositySubsolution (Ioo 0 T)
      (fun _ _ q => H ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) u' := by
    intro φ hφ t₀ ht₀ x₀ hloc
    refine hsub φ hφ t₀ ht₀ x₀ ?_
    unfold IsLocalMaxOn at hloc ⊢
    filter_upwards [hloc, self_mem_nhdsWithin] with p hp hps
    have h1 := hcl p hps
    have h2 := hcl (t₀, x₀) ⟨ht₀, trivial⟩
    simp only [hu', h1, h2] at hp
    simpa [Prod.mk.eta] using hp
  have hsup' : IsViscositySupersolution (Ioo 0 T)
      (fun _ _ q => H ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) v' := by
    intro φ hφ t₀ ht₀ x₀ hloc
    refine hsup φ hφ t₀ ht₀ x₀ ?_
    unfold IsLocalMinOn at hloc ⊢
    filter_upwards [hloc, self_mem_nhdsWithin] with p hp hps
    have h1 := hcl p hps
    have h2 := hcl (t₀, x₀) ⟨ht₀, trivial⟩
    simp only [hv', h1, h2] at hp
    simpa [Prod.mk.eta] using hp
  intro t ht x
  have key := lipschitz_comparison_core hC hH hT hK hu'L hv'L
    (fun t ht x => by simp only [hu', hclamp0 t ht, hclamp0 0 le_rfl])
    (fun t ht x => by simp only [hv', hclamp0 t ht, hclamp0 0 le_rfl])
    hsub' hsup' (fun x => by
      simp only [hu', hv', hclamp0 0 le_rfl]
      exact hinit x) t ht x
  have h := hcl (t, x) ⟨ht, trivial⟩
  simpa [hu', hv', h] using key

end PDEBase.HamiltonJacobi

end
