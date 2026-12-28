/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.ViscousHJLocalLambdaUnique
import PDEBase.Parabolic.ViscousHJBernstein

/-!
# Bernstein's gradient bound with a zeroth-order term (packet BD)

Fifth file of the packet `TRAN-BERNSTEIN-CAUCHY` (plan in `ViscousHJBernsteinCalculus.lean`).

The a priori bound of Bernstein's method for `u_t + λ u + H(x, Du) = ε Δu`, `λ > 0`, with
`u(·, 0) = 0`, which is used for the static equation `λ u + H(x, Du) = ε Δu`.  This is not an item
of Tran's book (`λ = 0` there); the proof follows the same two steps.

* Step 1 (bounds of `u` and `u_t`).  With `h₀ ≥ |H(x, 0)|`, the comparison principle with a
  zeroth-order term (`viscous_hj_comparison_lam`) and the spatially constant barriers
  `±(a + b t)` give `|u| ≤ a + b t` whenever `a, b ≥ 0` and `h₀ ≤ b + λ a`; in particular
  `|u| ≤ h₀ / λ` and `|u| ≤ h₀ t`.  Comparing `u(·, · + h)` with `u` (the equation does not depend
  on `t`) gives `|u(x, t + h) - u(x, t)| ≤ h₀ h`, hence `|u_t| ≤ h₀` and
  `|u_t + λ u| ≤ 2 h₀`.  This differs from the planner's route (differentiate the equation in time
  and use a maximum principle for `u_t + λ u`), which would need `u_t ∈ C²` in `x`, not provided
  by the regularity packet.
* Step 2 (`bernstein_psi_le`) with `Z = 2 h₀`: if `Φ(x, p) ≥ 4 h₀²` for `|p| ≥ R` then
  `|Du| ≤ R`.  The term `2 λ ψ ≥ 0` of `bernstein_pointwise` is dropped.

The constants `h₀`, `R` do not depend on `ε` (`ε n ≤ 1`), `λ > 0` or `T`.

## Main declarations

* `bd_barrier_bound`, `bd_time_translate`: the comparison bounds.
* `viscous_hj_bernstein_discounted`: the bound.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Parabolic

section Barrier

variable {n : ℕ} {ε lam : ℝ} {H : Eucl n → Eucl n → ℝ}

/-- The operator `wₜ - ε Δw + λ w + H(x, Dw)` on the barrier `c₀ + c₁ t`. -/
theorem const_barrier_operator {T : ℝ} (c0 c1 : ℝ) {p : Eucl n × ℝ}
    (hp : p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T) :
    derivWithin (fun s => c0 + c1 * s) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun _ : Eucl n => c0 + c1 * p.2)) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
      lam * (c0 + c1 * p.2) + H p.1 (gradient (fun _ : Eucl n => c0 + c1 * p.2) p.1) =
      c1 + lam * (c0 + c1 * p.2) + H p.1 0 := by
  have hd : derivWithin (fun s : ℝ => c0 + c1 * s) (Ioc 0 T) p.2 = c1 := by
    have : HasDerivWithinAt (fun s : ℝ => c0 + c1 * s) (c1 * 1) (Ioc 0 T) p.2 :=
      ((hasDerivWithinAt_id p.2 (Ioc 0 T)).const_mul c1).const_add c0
    rw [this.derivWithin (uniqueDiffOn_Ioc 0 T _ hp.2)]
    ring
  have hg : gradient (fun _ : Eucl n => c0 + c1 * p.2) p.1 = 0 := by
    simp [gradient]
  rw [hd, hg]
  simp

end Barrier

section Compare

variable {n : ℕ} {ε lam : ℝ} {H : Eucl n → Eucl n → ℝ}

/-- **Spatially constant barriers.**  Let `u` be a bounded classical solution of
`u_t + λ u + H(x, Du) = ε Δu` on `ℝⁿ × (0, T]`, `λ ≥ 0`, with bounded gradient and `u(·, 0) = 0`,
and `|H(x, 0)| ≤ h₀`.  If `a, b ≥ 0` and `h₀ ≤ b + λ a`, then `|u| ≤ a + b t`. -/
theorem bd_barrier_bound {T : ℝ} (hT : 0 < T) (hε : 0 < ε) (hlam : 0 ≤ lam)
    (hH : ∀ R : ℝ, ∃ L : ℝ, ∀ x : Eucl n, ∀ p ∈ closedBall (0 : Eucl n) R,
      ∀ q ∈ closedBall (0 : Eucl n) R, |H x p - H x q| ≤ L * ‖p - q‖)
    {u : Eucl n × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hut : ∀ x : Eucl n, ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T))
    (huc : ContinuousOn u (univ ×ˢ Icc 0 T))
    (hu_bdd : ∃ C : ℝ, ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T, |u p| ≤ C)
    (hu_grad : ∃ G : ℝ, ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T,
      ‖gradient (fun y => u (y, p.2)) p.1‖ ≤ G)
    (hu_eq : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T,
      derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
        lam * u p + H p.1 (gradient (fun y => u (y, p.2)) p.1) = 0)
    (hinit : ∀ x : Eucl n, u (x, 0) = 0) {h0 : ℝ} (hh0 : ∀ x : Eucl n, |H x 0| ≤ h0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : h0 ≤ b + lam * a) :
    ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T, |u p| ≤ a + b * p.2 := by
  have hbar : ∀ σ : ℝ, (∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T,
      |σ * (a + b * p.2)| ≤ |σ| * (a + b * T)) := by
    intro σ p hp
    rw [abs_mul, abs_of_nonneg (by have := hp.2.1; positivity : 0 ≤ a + b * p.2)]
    exact mul_le_mul_of_nonneg_left (by have := hp.2.2; nlinarith) (abs_nonneg σ)
  have hcw : ∀ σ : ℝ, ContDiffOn ℝ 1 (fun t : ℝ => σ * (a + b * t)) (Ioc 0 T) := fun σ =>
    (contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)))
  have hcx : ∀ (σ t : ℝ), ContDiff ℝ 2 (fun x : Eucl n => σ * (a + b * (x, t).2)) :=
    fun σ t => contDiff_const (c := σ * (a + b * t))
  have hcc : ∀ σ : ℝ, ContinuousOn (fun q : Eucl n × ℝ => σ * (a + b * q.2))
      (univ ×ˢ Icc 0 T) := fun σ => (by fun_prop : Continuous
        (fun q : Eucl n × ℝ => σ * (a + b * q.2))).continuousOn
  have hgrad0 : ∀ (σ : ℝ) (p : Eucl n × ℝ),
      ‖gradient (fun y : Eucl n => σ * (a + b * p.2)) p.1‖ ≤ 0 := fun σ p => by
    simp [gradient]
  have hconst : ∀ (σ : ℝ), ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T,
      derivWithin (fun s => σ * (a + b * s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun _ : Eucl n => σ * (a + b * p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
      lam * (σ * (a + b * p.2)) + H p.1 (gradient (fun _ : Eucl n => σ * (a + b * p.2)) p.1) =
      σ * b + lam * (σ * a + σ * b * p.2) + H p.1 0 := by
    intro σ p hp
    have := const_barrier_operator (ε := ε) (lam := lam) (H := H) (T := T) (σ * a) (σ * b) hp
    have e1 : (fun s : ℝ => σ * (a + b * s)) = fun s => σ * a + σ * b * s := by
      funext s; ring
    have e2 : (fun _ : Eucl n => σ * (a + b * p.2)) = fun _ => σ * a + σ * b * p.2 := by
      funext y; ring
    rw [e1, e2]
    rw [show σ * (a + b * p.2) = σ * a + σ * b * p.2 by ring]
    exact this
  obtain ⟨Cu, hCu⟩ := hu_bdd
  obtain ⟨Gu, hGu⟩ := hu_grad
  have hupper := viscous_hj_comparison_lam hT hε hlam hH (u := u)
    (v := fun q => 1 * (a + b * q.2)) hux hut huc (fun t _ => hcx 1 t)
    (fun x => hcw 1) (hcc 1) ⟨Cu, hCu⟩
    ⟨|1| * (a + b * T), fun p hp => hbar 1 p hp⟩ ⟨Gu, hGu⟩ ⟨0, fun p _ => hgrad0 1 p⟩
    (fun p hp => (hu_eq p hp).le)
    (fun p hp => by
      have := hconst 1 p hp
      simp only at this ⊢
      rw [this]
      have h1 : 0 ≤ lam * (1 * b * p.2) := by
        have := hp.2.1; positivity
      have h2 := (abs_le.mp (hh0 p.1)).1
      nlinarith)
    (M := 0) (fun x => by simp [hinit x, ha])
  have hlower := viscous_hj_comparison_lam hT hε hlam hH (u := fun q => (-1) * (a + b * q.2))
    (v := u) (fun t _ => hcx (-1) t) (fun x => hcw (-1)) (hcc (-1)) hux hut huc
    ⟨|(-1 : ℝ)| * (a + b * T), fun p hp => hbar (-1) p hp⟩ ⟨Cu, hCu⟩ ⟨0, fun p _ => hgrad0 (-1) p⟩
    ⟨Gu, hGu⟩
    (fun p hp => by
      have := hconst (-1) p hp
      simp only at this ⊢
      rw [this]
      have h1 : 0 ≤ lam * (b * p.2) := by
        have := hp.2.1; positivity
      have h2 := (abs_le.mp (hh0 p.1)).2
      nlinarith)
    (fun p hp => (hu_eq p hp).ge)
    (M := 0) (fun x => by simp [hinit x, ha])
  intro p hp
  have h1 := hupper p hp
  have h2 := hlower p hp
  simp only [max_self] at h1 h2
  rw [abs_le]
  constructor <;> linarith

private theorem derivWithin_Ioc_mono' {f : ℝ → ℝ} {T T' t : ℝ} (hTT : T ≤ T') (ht : t ∈ Ioc 0 T)
    (hf : DifferentiableWithinAt ℝ f (Ioc 0 T') t) :
    derivWithin f (Ioc 0 T) t = derivWithin f (Ioc 0 T') t :=
  (hf.hasDerivWithinAt.mono (Ioc_subset_Ioc_right hTT)).derivWithin (uniqueDiffOn_Ioc 0 T _ ht)

/-- **Comparison with the time translate, with a zeroth-order term.**  Under the hypotheses of
`bd_barrier_bound`, for `0 ≤ h < T` and `0 ≤ t ≤ T - h`, `|u(x, t + h) - u(x, t)| ≤ h₀ h`.
(The analogue, for `u(·, 0) = 0`, of `viscous_hj_time_translate`.) -/
theorem bd_time_translate {T : ℝ} (hT : 0 < T) (hε : 0 < ε) (hlam : 0 ≤ lam)
    (hH : ∀ R : ℝ, ∃ L : ℝ, ∀ x : Eucl n, ∀ p ∈ closedBall (0 : Eucl n) R,
      ∀ q ∈ closedBall (0 : Eucl n) R, |H x p - H x q| ≤ L * ‖p - q‖)
    {u : Eucl n × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hut : ∀ x : Eucl n, ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T))
    (huc : ContinuousOn u (univ ×ˢ Icc 0 T))
    (hu_bdd : ∃ C : ℝ, ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T, |u p| ≤ C)
    (hu_grad : ∃ G : ℝ, ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T,
      ‖gradient (fun y => u (y, p.2)) p.1‖ ≤ G)
    (hu_eq : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T,
      derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
        lam * u p + H p.1 (gradient (fun y => u (y, p.2)) p.1) = 0)
    (hinit : ∀ x : Eucl n, u (x, 0) = 0) {h0 : ℝ} (hh0 : ∀ x : Eucl n, |H x 0| ≤ h0)
    {h : ℝ} (hh : 0 ≤ h) (hhT : h < T) :
    ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) (T - h), |u (x, t + h) - u (x, t)| ≤ h0 * h := by
  have hS : 0 < T - h := by linarith
  have h0nn : 0 ≤ h0 := (abs_nonneg _).trans (hh0 0)
  have hbar := bd_barrier_bound hT hε hlam hH hux hut huc hu_bdd hu_grad hu_eq hinit hh0
    (a := 0) (b := h0) le_rfl h0nn (by simp)
  have hmem : ∀ t ∈ Ioc (0 : ℝ) (T - h), t + h ∈ Ioc (0 : ℝ) T := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmemc : ∀ t ∈ Icc (0 : ℝ) (T - h), t + h ∈ Icc (0 : ℝ) T := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨Cb, hCb⟩ := hu_bdd
  obtain ⟨Gb, hGb⟩ := hu_grad
  have hsd : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) (T - h),
      derivWithin (fun s => u (p.1, s + h)) (Ioc 0 (T - h)) p.2 =
        derivWithin (fun s => u (p.1, s)) (Ioc 0 T) (p.2 + h) := by
    intro p hp
    have hp2 := hmem p.2 hp.2
    have hd0 : HasDerivWithinAt (fun s => u (p.1, s))
        (derivWithin (fun s => u (p.1, s)) (Ioc 0 T) (p.2 + h)) (Ioc 0 T) (p.2 + h) :=
      ((hut p.1).differentiableOn one_ne_zero (p.2 + h) hp2).hasDerivWithinAt
    have hshift : HasDerivWithinAt (fun s : ℝ => s + h) 1 (Ioc 0 (T - h)) p.2 :=
      (hasDerivWithinAt_id p.2 (Ioc 0 (T - h))).add_const h
    have hcomp := HasDerivWithinAt.comp p.2 hd0 hshift (fun s hs => hmem s hs)
    have e : (fun s => u (p.1, s + h)) = (fun s => u (p.1, s)) ∘ fun s => s + h := rfl
    rw [e, hcomp.derivWithin (uniqueDiffOn_Ioc 0 (T - h) _ hp.2)]
    simp
  have hux' : ∀ t ∈ Ioc (0 : ℝ) (T - h), ContDiff ℝ 2 (fun x => u (x, t)) := fun t ht =>
    hux t ⟨ht.1, ht.2.trans (by linarith)⟩
  have hut' : ∀ x : Eucl n, ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 (T - h)) := fun x =>
    (hut x).mono (Ioc_subset_Ioc_right (by linarith))
  have huc' : ContinuousOn u (univ ×ˢ Icc 0 (T - h)) :=
    huc.mono (prod_mono subset_rfl (Icc_subset_Icc_right (by linarith)))
  have huS : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) (T - h),
      derivWithin (fun s => u (p.1, s)) (Ioc 0 (T - h)) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
        lam * u p + H p.1 (gradient (fun y => u (y, p.2)) p.1) = 0 := fun p hp => by
    have hp' : p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T :=
      ⟨mem_univ _, hp.2.1, hp.2.2.trans (by linarith)⟩
    have := hu_eq p hp'
    rw [derivWithin_Ioc_mono' (T := T - h) (T' := T) (by linarith) hp.2
      (((hut p.1).differentiableOn one_ne_zero p.2 hp'.2))]
    exact this
  have hshE : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) (T - h),
      derivWithin (fun s => u (p.1, s + h)) (Ioc 0 (T - h)) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2 + h))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
        lam * u (p.1, p.2 + h) + H p.1 (gradient (fun y => u (y, p.2 + h)) p.1) = 0 :=
    fun p hp => by
      have := hu_eq (p.1, p.2 + h) ⟨mem_univ _, hmem p.2 hp.2⟩
      simp only at this
      rw [hsd p hp]
      exact this
  have hM1 : ∀ x : Eucl n, u (x, 0 + h) - u (x, 0) ≤ h0 * h := fun x => by
    have := hbar (x, h) ⟨mem_univ _, hh, hhT.le⟩
    simp only [zero_add] at this ⊢
    rw [hinit x]
    have := (abs_le.mp this).2
    linarith
  have hM2 : ∀ x : Eucl n, u (x, 0) - u (x, 0 + h) ≤ h0 * h := fun x => by
    have := hbar (x, h) ⟨mem_univ _, hh, hhT.le⟩
    simp only [zero_add] at this ⊢
    rw [hinit x]
    have := (abs_le.mp this).1
    linarith
  have hmx : max (h0 * h) 0 = h0 * h := max_eq_left (mul_nonneg h0nn hh)
  have hup := viscous_hj_comparison_lam (T := T - h) hS hε hlam hH
    (u := fun q => u (q.1, q.2 + h)) (v := u)
    (fun t ht => hux (t + h) (hmem t ht))
    (fun x => (hut x).comp (contDiffOn_id.add contDiffOn_const) (fun s hs => hmem s hs))
    (huc.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
      (fun q hq => ⟨mem_univ _, hmemc q.2 hq.2⟩))
    hux' hut' huc'
    ⟨Cb, fun p hp => hCb _ ⟨mem_univ _, hmemc p.2 hp.2⟩⟩
    ⟨Cb, fun p hp => hCb p ⟨mem_univ _, hp.2.1, hp.2.2.trans (by linarith)⟩⟩
    ⟨Gb, fun p hp => hGb (p.1, p.2 + h) ⟨mem_univ _, hmem p.2 hp.2⟩⟩
    ⟨Gb, fun p hp => hGb p ⟨mem_univ _, hp.2.1, hp.2.2.trans (by linarith)⟩⟩
    (fun p hp => (hshE p hp).le) (fun p hp => (huS p hp).ge) (M := h0 * h) hM1
  have hlo := viscous_hj_comparison_lam (T := T - h) hS hε hlam hH
    (u := u) (v := fun q => u (q.1, q.2 + h))
    hux' hut' huc'
    (fun t ht => hux (t + h) (hmem t ht))
    (fun x => (hut x).comp (contDiffOn_id.add contDiffOn_const) (fun s hs => hmem s hs))
    (huc.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
      (fun q hq => ⟨mem_univ _, hmemc q.2 hq.2⟩))
    ⟨Cb, fun p hp => hCb p ⟨mem_univ _, hp.2.1, hp.2.2.trans (by linarith)⟩⟩
    ⟨Cb, fun p hp => hCb _ ⟨mem_univ _, hmemc p.2 hp.2⟩⟩
    ⟨Gb, fun p hp => hGb p ⟨mem_univ _, hp.2.1, hp.2.2.trans (by linarith)⟩⟩
    ⟨Gb, fun p hp => hGb (p.1, p.2 + h) ⟨mem_univ _, hmem p.2 hp.2⟩⟩
    (fun p hp => (huS p hp).le) (fun p hp => (hshE p hp).ge) (M := h0 * h) hM2
  intro x t ht
  have h1 := hup (x, t) ⟨mem_univ _, ht⟩
  have h2 := hlo (x, t) ⟨mem_univ _, ht⟩
  simp only [hmx] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- **`|u_t| ≤ h₀`** for the discounted equation with `u(·, 0) = 0`: the derivative bound from
`bd_time_translate`. -/
theorem bd_time_derivative_bound {T : ℝ} (hT : 0 < T) (hε : 0 < ε) (hlam : 0 ≤ lam)
    (hH : ∀ R : ℝ, ∃ L : ℝ, ∀ x : Eucl n, ∀ p ∈ closedBall (0 : Eucl n) R,
      ∀ q ∈ closedBall (0 : Eucl n) R, |H x p - H x q| ≤ L * ‖p - q‖)
    {u : Eucl n × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hut : ∀ x : Eucl n, ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T))
    (huc : ContinuousOn u (univ ×ˢ Icc 0 T))
    (hu_bdd : ∃ C : ℝ, ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T, |u p| ≤ C)
    (hu_grad : ∃ G : ℝ, ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T,
      ‖gradient (fun y => u (y, p.2)) p.1‖ ≤ G)
    (hu_eq : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T,
      derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
        lam * u p + H p.1 (gradient (fun y => u (y, p.2)) p.1) = 0)
    (hinit : ∀ x : Eucl n, u (x, 0) = 0) {h0 : ℝ} (hh0 : ∀ x : Eucl n, |H x 0| ≤ h0)
    {x : Eucl n} {t d : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (hd : HasDerivAt (fun s => u (x, s)) d t) :
    |d| ≤ h0 := by
  have hslope : Tendsto (fun s => |slope (fun r => u (x, r)) t s|) (𝓝[>] t) (𝓝 |d|) :=
    ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono t fun y hy => ne_of_gt hy)).abs
  refine le_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
  have hh : 0 ≤ s - t := by linarith [hs.1]
  have hhT : s - t < T := by linarith [hs.2, ht.1]
  have key := bd_time_translate hT hε hlam hH hux hut huc hu_bdd hu_grad hu_eq hinit hh0 hh hhT
    x t ⟨ht.1.le, by linarith [hs.2]⟩
  rw [slope_def_field, abs_div, abs_of_pos (by linarith [hs.1] : 0 < s - t),
    div_le_iff₀ (by linarith [hs.1] : 0 < s - t)]
  rw [show t + (s - t) = s by ring] at key
  linarith

end Compare

section Main

variable {n : ℕ} {ε lam : ℝ} {H : Eucl n → Eucl n → ℝ}

/-- **Bernstein's gradient bound with a zeroth-order term (packet BD).**
Not an item of Tran's book (which has `λ = 0`); the same two steps (see the module docstring).
Let `λ > 0`, `0 < ε`, `ε n ≤ 1`, `H ∈ C³` bounded (`IsBoundedHamiltonian 3`) with `|H(x, 0)| ≤ h₀`,
and `u` a regular solution of `u_t + λ u + H(x, Du) = ε Δu` on `ℝⁿ × (0, T]` with `Du` continuous
on `ℝⁿ × [0, T]` and `u(·, 0) = 0`.  If `R ≥ 0` is such that `Φ(x, p) ≥ 4 h₀²` for `|p| ≥ R`,
`Φ = ½ H² + D_xH · p`, then on `ℝⁿ × (0, T)`: `|u| ≤ h₀ / λ`, `|u_t| ≤ h₀`, and `|Du| ≤ R` on
`ℝⁿ × [0, T]`.  The constants `h₀`, `R` do not depend on `ε`, `λ` or `T`.
(Unlike the planner's route, `|u_t + λ u| ≤ 2 h₀` is obtained from the comparison principle with
the time translate, since `u_t` is not known to be `C²` in `x`.) -/
theorem viscous_hj_bernstein_discounted (hn : 0 < n) (hε : 0 < ε) (hlam : 0 < lam)
    (hεn : ε * n ≤ 1) (hH : IsBoundedHamiltonian 3 H) {T A0 A1 A2 : ℝ} (hT : 0 < T)
    {u : Eucl n × ℝ → ℝ} (hu : IsRegularHJSolution ε lam H T u A0 A1 A2)
    (hcont : ContinuousOn (fun p : Eucl n × ℝ => dx1 u p.1 p.2) (univ ×ˢ Icc 0 T))
    (hinit : ∀ x : Eucl n, u (x, 0) = 0) {h0 : ℝ} (hh0 : ∀ x : Eucl n, |H x 0| ≤ h0)
    {R : ℝ} (hR : 0 ≤ R) (hcoer : ∀ x p : Eucl n, R ≤ ‖p‖ → (2 * h0) ^ 2 ≤ hjPhi H x p) :
    (∀ x : Eucl n, ∀ t ∈ Ioo (0 : ℝ) T, |u (x, t)| ≤ h0 / lam) ∧
      (∀ x : Eucl n, ∀ t ∈ Ioo (0 : ℝ) T, |deriv (fun s => u (x, s)) t| ≤ h0) ∧
      ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T, ‖gradient (fun y => u (y, t)) x‖ ≤ R := by
  have hT0 : (T : ℝ) ∈ Ioc (0 : ℝ) T := ⟨hT, le_rfl⟩
  have hA1 : 0 ≤ A1 := (norm_nonneg _).trans (hu.bound1 0 T hT0)
  have hA0 : 0 ≤ A0 := (norm_nonneg _).trans (hu.bound0 0 T hT0)
  have h0nn : 0 ≤ h0 := (abs_nonneg _).trans (hh0 0)
  obtain ⟨C0, C1, C2, -, hC1, hC2, hb⟩ := hH.exists_hamBounds (k := 3) (by norm_num) hA1
  -- the comparison bounds on `[0, T']`, `T' < T`
  have hbounds : ∀ x : Eucl n, ∀ t ∈ Ioo (0 : ℝ) T,
      |u (x, t)| ≤ h0 / lam ∧ |deriv (fun s => u (x, s)) t| ≤ h0 := by
    intro x t ht
    set T' : ℝ := (t + T) / 2 with hT'
    have hT'0 : 0 < T' := by rw [hT']; linarith [ht.1, ht.2]
    have htT' : t < T' := by rw [hT']; linarith [ht.2]
    have hT'T : T' < T := by rw [hT']; linarith [ht.2]
    have hIoc : Ioc (0 : ℝ) T' ⊆ Ioc 0 T := Ioc_subset_Ioc_right hT'T.le
    have hux : ∀ t ∈ Ioc 0 T', ContDiff ℝ 2 (fun x => u (x, t)) := fun t ht' =>
      hu.smooth t (hIoc ht')
    have hut : ∀ x : Eucl n, ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T') := fun x =>
      (hu.heat.t_smooth x).mono hIoc
    have huc : ContinuousOn u (univ ×ˢ Icc 0 T') :=
      hu.heat.cont.mono (prod_mono (subset_refl _) (Icc_subset_Icc_right hT'T.le))
    have hbdd : ∃ C : ℝ, ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T', |u p| ≤ C := by
      refine ⟨A0, fun p hp => ?_⟩
      rcases eq_or_lt_of_le hp.2.1 with h0' | h0'
      · have : p = (p.1, 0) := Prod.ext rfl h0'.symm
        rw [this, hinit]; simpa using hA0
      · have := hu.bound0 p.1 p.2 ⟨h0', hp.2.2.trans hT'T.le⟩
        rwa [Real.norm_eq_abs] at this
    have hgrad : ∃ G : ℝ, ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T',
        ‖gradient (fun y => u (y, p.2)) p.1‖ ≤ G := by
      refine ⟨A1, fun p hp => ?_⟩
      rw [norm_gradient_eq]
      exact hu.bound1 p.1 p.2 ⟨hp.2.1, hp.2.2.trans hT'T.le⟩
    have heq : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T',
        derivWithin (fun s => u (p.1, s)) (Ioc 0 T') p.2 -
          ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
          lam * u p + H p.1 (gradient (fun y => u (y, p.2)) p.1) = 0 := by
      intro p hp
      have hpT : p.2 ∈ Ioo (0 : ℝ) T := ⟨hp.2.1, lt_of_le_of_lt hp.2.2 hT'T⟩
      have h := hu.eq p ⟨trivial, hpT⟩
      have hdiff : DifferentiableAt ℝ (fun s => u (p.1, s)) p.2 :=
        (((hu.heat.t_smooth p.1).differentiableOn (by norm_num)) p.2
          ⟨hpT.1, hpT.2.le⟩).differentiableAt (Ioc_mem_nhds hpT.1 hpT.2)
      rw [hdiff.derivWithin (uniqueDiffOn_Ioc 0 T' _ hp.2)]
      exact h
    have hLip := hH.lipschitz_ball
    have hd : HasDerivAt (fun s => u (x, s)) (deriv (fun s => u (x, s)) t) t := by
      have h1 := (hu.heat.t_smooth x).contDiffAt (Ioc_mem_nhds ht.1 ht.2)
      exact (h1.differentiableAt one_ne_zero).hasDerivAt
    refine ⟨?_, bd_time_derivative_bound hT'0 hε hlam.le hLip hux hut huc hbdd hgrad heq hinit hh0
      ⟨ht.1, htT'⟩ hd⟩
    have := bd_barrier_bound hT'0 hε hlam.le hLip hux hut huc hbdd hgrad heq hinit hh0
      (a := h0 / lam) (b := 0) (div_nonneg h0nn hlam.le) le_rfl
      (by rw [zero_add, mul_div_cancel₀ _ hlam.ne']) (x, t) ⟨trivial, ht.1.le, htT'.le⟩
    simpa using this
  have hdx0 : ∀ x : Eucl n, dx1 u x 0 = 0 := fun x => by
    have : (fun y => u (y, 0)) = fun _ => 0 := funext fun y => hinit y
    simp [dx1, this]
  have hZ : ∀ x : Eucl n, ∀ t ∈ Ioo (0 : ℝ) T,
      |deriv (fun s => u (x, s)) t + lam * u (x, t)| ≤ 2 * h0 := by
    intro x t ht
    obtain ⟨h1, h2⟩ := hbounds x t ht
    have h3 : lam * |u (x, t)| ≤ h0 := by
      calc lam * |u (x, t)| ≤ lam * (h0 / lam) := mul_le_mul_of_nonneg_left h1 hlam.le
        _ = h0 := by field_simp
    calc |deriv (fun s => u (x, s)) t + lam * u (x, t)|
        ≤ |deriv (fun s => u (x, s)) t| + |lam * u (x, t)| := abs_add_le _ _
      _ ≤ h0 + h0 := by
        rw [abs_mul, abs_of_pos hlam]; linarith
      _ = 2 * h0 := by ring
  have hmain := bernstein_psi_le hn hε hlam.le hH hT hu hb hC1 hC2 hεn (Z := 2 * h0) (R := R)
    (G := 0) hR hZ hcoer hcont (fun x => by rw [hdx0]; simp)
  refine ⟨fun x t ht => (hbounds x t ht).1, fun x t ht => (hbounds x t ht).2, ?_⟩
  intro x t ht
  rw [norm_gradient_eq]
  have := hmain x t ht
  rwa [max_eq_right hR] at this

end Main

end PDEBase.Parabolic

end
