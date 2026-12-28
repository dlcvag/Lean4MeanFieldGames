/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.ViscousHJRegularityCoef
import PDEBase.Parabolic.ViscousHJLocal
import PDEBase.Spec.Parabolic.ViscousHJ

/-!
# Regularity for positive time of classical solutions of the viscous Hamilton–Jacobi equation

Seventh file of the packet `TRAN-VISCOUS-HJ-REGULARITY` (plan in `ViscousHJRegularity.lean`).

Let `u` be a classical solution of `u_t + λ u + H(x, Du) = ε Δu` on `ℝⁿ × (0, T]` with `Du`, `D²u`
bounded and continuous (the class produced by `viscous_hj_local_existence_lam`) and `H ∈ C³` with
bounded derivatives (`IsBoundedHamiltonian 3`).  For every direction `e`, `w = ∂_e u` is a mild
solution of the linearized equation
`w_t + λ w + b · Dw + c = ε Δw`, `b = ∇_p H(x, Du)`, `c = D_x H(x, Du) · e`,
restarted at every `τ₀ ∈ (0, T)`; `ViscousHJRegularity.lean` then gives `D²w = ∂_e D²u` continuous
on `ℝⁿ × (0, T]` with the weighted bound.  This is the regularity used in Step 2 of the proof of
Theorem 1.25 (`chapter1-HJ.tex`, lines 1297–1395): `ψ = ½|Du|²` is `C²` in `x`.

## Main declarations

* `IsRegularHJSolution`: the class of solutions.
* `IsHeatRegular.shift`: restarting a classical solution at `τ₀ > 0`.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Parabolic

section Shift

variable {n : ℕ}

/-- Restarting a classical solution at `τ₀ > 0`. -/
theorem IsHeatRegular.shift {T τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hτ₀T : τ₀ < T) {u : Eucl n × ℝ → ℝ}
    (hu : IsHeatRegular T u) : IsHeatRegular (T - τ₀) (fun p => u (p.1, τ₀ + p.2)) := by
  have hφ : Continuous (fun p : Eucl n × ℝ => (p.1, τ₀ + p.2)) :=
    continuous_fst.prodMk (continuous_const.add continuous_snd)
  have hmI : ∀ s ∈ Ioc (0 : ℝ) (T - τ₀), τ₀ + s ∈ Ioc (0 : ℝ) T := fun s hs =>
    ⟨by have := hs.1; linarith, by have := hs.2; linarith⟩
  have hmC : ∀ s ∈ Icc (0 : ℝ) (T - τ₀), τ₀ + s ∈ Icc (0 : ℝ) T := fun s hs =>
    ⟨by have := hs.1; linarith, by have := hs.2; linarith⟩
  have hmapI : MapsTo (fun p : Eucl n × ℝ => (p.1, τ₀ + p.2)) (univ ×ˢ Ioc 0 (T - τ₀))
      (univ ×ˢ Ioc 0 T) := fun p hp => ⟨trivial, hmI p.2 hp.2⟩
  have hmapC : MapsTo (fun p : Eucl n × ℝ => (p.1, τ₀ + p.2)) (univ ×ˢ Icc 0 (T - τ₀))
      (univ ×ˢ Icc 0 T) := fun p hp => ⟨trivial, hmC p.2 hp.2⟩
  refine ⟨fun t ht => hu.x_smooth (τ₀ + t) (hmI t ht), fun x => ?_, fun i => ?_, fun i j => ?_,
    ?_, hu.cont.comp hφ.continuousOn hmapC⟩
  · exact (hu.t_smooth x).comp (contDiff_const.add contDiff_id).contDiffOn hmI
  · exact (hu.dx_cont i).comp hφ.continuousOn hmapI
  · exact (hu.dxx_cont i j).comp hφ.continuousOn hmapI
  · have hder : ∀ (x : Eucl n), ∀ s ∈ Ioc (0 : ℝ) (T - τ₀),
        derivWithin (fun s' => u (x, τ₀ + s')) (Ioc 0 (T - τ₀)) s =
          derivWithin (fun t => u (x, t)) (Ioc 0 T) (τ₀ + s) := by
      intro x s hs
      have hd : DifferentiableWithinAt ℝ (fun t => u (x, t)) (Ioc 0 T) (τ₀ + s) :=
        ((hu.t_smooth x).differentiableOn (by norm_num)) _ (hmI s hs)
      have h1 := hd.hasDerivWithinAt
      have h2 : HasDerivWithinAt (fun s' : ℝ => τ₀ + s') 1 (Ioc 0 (T - τ₀)) s :=
        ((hasDerivAt_id s).const_add τ₀).hasDerivWithinAt
      have h3 := h1.scomp s h2 (fun s' hs' => hmI s' hs')
      rw [one_smul] at h3
      exact h3.derivWithin (uniqueDiffOn_Ioc 0 (T - τ₀) s hs)
    refine (hu.dt_cont.comp hφ.continuousOn hmapI).congr (fun p hp => ?_)
    exact hder p.1 p.2 hp.2

end Shift

section Algebra

variable {n : ℕ} {H : Eucl n → Eucl n → ℝ}

theorem inner_rieszSymm (L : Eucl n →L[ℝ] ℝ) (v : Eucl n) : inner ℝ (rieszSymm n L) v = L v := by
  rw [rieszSymm_apply, InnerProductSpace.toDual_symm_apply]

/-- The `x`-derivative of the forcing `-(λ u + H(x, Du))`, in the direction `e`, is the forcing of
the linearized equation of `w = ∂_e u`: `-(λ w + b · Dw + c)` with `Dw = D²u · e`, by the symmetry
of `D²u`. -/
theorem lamDeriv_apply_eq (lam : ℝ) (x : Eucl n) (ℓ : Eucl n →L[ℝ] ℝ)
    (Qm : Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)) (hsymm : ∀ e e' : Eucl n, Qm e e' = Qm e' e)
    (e : Eucl n) :
    lamDeriv lam H x ℓ Qm e =
      -(lam * ℓ e + Qm.flip e (rieszSymm n (restrInr n (fderiv ℝ (hamF H) (x, rieszSymm n ℓ)))) +
        fderiv ℝ (hamF H) (x, rieszSymm n ℓ) (e, 0)) := by
  set M := fderiv ℝ (hamF H) (x, rieszSymm n ℓ) with hM
  have h1 : lamDeriv lam H x ℓ Qm e = -(lam * ℓ e) - M (e, rieszSymm n (Qm e)) := by
    unfold lamDeriv forcingDeriv
    simp [jacHam, hM]
    ring
  have h2 : M (e, rieszSymm n (Qm e)) = M (e, 0) + M (0, rieszSymm n (Qm e)) := by
    rw [← map_add]; simp
  have h3 : Qm.flip e (rieszSymm n (restrInr n M)) = M (0, rieszSymm n (Qm e)) := by
    rw [ContinuousLinearMap.flip_apply, hsymm, ← inner_rieszSymm (Qm e), real_inner_comm,
      inner_rieszSymm, restrInr_apply]
    simp
  rw [h1, h2, h3]
  ring

end Algebra

section Mild

variable {n : ℕ} {ε lam : ℝ} {H : Eucl n → Eucl n → ℝ}

theorem symm_dx2 {u : Eucl n × ℝ → ℝ} {t : ℝ} (h : ContDiff ℝ 2 (fun x => u (x, t)))
    (x e e' : Eucl n) :
    dx2 u x t e e' = dx2 u x t e' e :=
  (h.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) e e'

theorem hasFDerivAt_dx1_dir {u : Eucl n × ℝ → ℝ} {t : ℝ} (h : ContDiff ℝ 2 (fun x => u (x, t)))
    (x e : Eucl n) :
    HasFDerivAt (fun y => dx1 u y t e) ((dx2 u x t).flip e) x := by
  have hP : HasFDerivAt (fun y => dx1 u y t) (dx2 u x t) x :=
    (((h.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x).hasFDerivAt
  have := hP.clm_apply (hasFDerivAt_const e x)
  simpa using this

/-- **Mild form of the equation of `∂_e u`.** -/
theorem hj_mild_dir (hn : 0 < n) (hε : 0 < ε) (hlam : 0 ≤ lam) (hH : IsBoundedHamiltonian 3 H)
    {T' A0 A1 A2 : ℝ} (hT' : 0 < T') {u : Eucl n × ℝ → ℝ}
    (hu : IsClosedHJSolution ε lam H T' u A0 A1 A2) (e : Eucl n) :
    IsMildLinear ε lam (coefB H (fun p => dx1 u p.1 (clampTime T' p.2)))
      (coefC H (fun p => dx1 u p.1 (clampTime T' p.2)) e)
      (heatSemigroupExt ε (fun y => dx1 u y 0 e)) (fun p => dx1 u p.1 p.2 e) T' := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T' := ⟨le_rfl, hT'.le⟩
  have hA0 : 0 ≤ A0 := (norm_nonneg _).trans (hu.bound0 0 0 h0)
  have hA1 : 0 ≤ A1 := (norm_nonneg _).trans (hu.bound1 0 0 h0)
  have hA2 : 0 ≤ A2 := (norm_nonneg _).trans (hu.bound2 0 0 h0)
  have hH2 : ContDiff ℝ 2 (hamF H) := hH.contDiff.of_le (by norm_num)
  have hH1 : ContDiff ℝ 1 (hamF H) := hH.contDiff.of_le (by norm_num)
  obtain ⟨C0, C1, C2, hC0, hC1, hC2, hb⟩ := hH.exists_hamBounds (by norm_num : 2 ≤ 3) hA1
  have hUc : Continuous (fun p : Eucl n × ℝ => u (p.1, clampTime T' p.2)) :=
    continuous_clamp_comp hT'.le hu.heat.cont
  have hPc : Continuous (fun p : Eucl n × ℝ => dx1 u p.1 (clampTime T' p.2)) :=
    continuous_clamp_comp (G := fun p : Eucl n × ℝ => dx1 u p.1 p.2) hT'.le hu.dx1_cont
  have hQc : Continuous (fun p : Eucl n × ℝ => dx2 u p.1 (clampTime T' p.2)) :=
    continuous_clamp_comp (G := fun p : Eucl n × ℝ => dx2 u p.1 p.2) hT'.le hu.dx2_cont
  have hcm := clampTime_mem hT'.le
  have hUP : ∀ x s, HasFDerivAt (fun y : Eucl n => u (y, clampTime T' s))
      (dx1 u x (clampTime T' s)) x := fun x s =>
    ((hu.smooth _ (hcm s)).differentiable (by norm_num) x).hasFDerivAt
  have hPQ : ∀ x s, HasFDerivAt (fun y : Eucl n => dx1 u y (clampTime T' s))
      (dx2 u x (clampTime T' s)) x := fun x s =>
    (((hu.smooth _ (hcm s)).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
      x).hasFDerivAt
  have hcl := isDuhamelForcing_lam (lam := lam) (H := H) hlam hH2 hb (B := A2 + 1)
    (by linarith) (U := fun p : Eucl n × ℝ => u (p.1, clampTime T' p.2)) (RU := A0)
    (P := fun p : Eucl n × ℝ => dx1 u p.1 (clampTime T' p.2))
    (Q := fun p : Eucl n × ℝ => dx2 u p.1 (clampTime T' p.2)) hUc hPc hQc hUP hPQ
    (fun p => hu.bound0 p.1 _ (hcm p.2)) (fun p => hu.bound1 p.1 _ (hcm p.2))
    (fun p => (hu.bound2 p.1 _ (hcm p.2)).trans (by linarith))
  set fcl := lamForcing lam H (fun p : Eucl n × ℝ => u (p.1, clampTime T' p.2))
    (fun p : Eucl n × ℝ => dx1 u p.1 (clampTime T' p.2)) with hfcl
  have hg : ContDiff ℝ 2 (fun y => u (y, 0)) := hu.smooth 0 h0
  have hpde : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioo (0 : ℝ) T',
      deriv (fun s => u (p.1, s)) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = fcl p := by
    intro p hp
    have h := hu.eq p hp
    have hc : clampTime T' p.2 = p.2 := clampTime_of_mem ⟨hp.2.1.le, hp.2.2.le⟩
    have e1 : fcl p = -(lam * u p) + -H p.1 (gradient (fun y => u (y, p.2)) p.1) := by
      simp only [hfcl, lamForcing, viscousForcing, hc]
      rfl
    rw [e1]
    linarith [h]
  have hrep := heat_viscous_duhamel_representation hn hε hT' hcl.toOn (g := fun y => u (y, 0))
    hg.continuous (fun y => hu.bound0 y 0 h0) hu.heat hpde (fun x => rfl)
    (B := A0) (fun x t ht => by
      rw [← Real.norm_eq_abs]; exact hu.bound0 x t ht)
  have hdx : ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) T', dx1 u x t e =
      heatCauchy (fun y => fderiv ℝ (fun y => u (y, 0)) y e) x (ε * t) +
        heatDuhamelBounded ε (dirDeriv fcl e) x t := by
    intro x t ht
    have hεt : 0 < ε * t := mul_pos hε ht.1
    have hfun : (fun z => u (z, t)) = fun z => heatCauchy (fun y => u (y, 0)) z (ε * t) +
        heatDuhamelBounded ε fcl z t := funext fun z => hrep z t ht
    have hU : HasFDerivAt (fun z => u (z, t)) (dx1 u x t) x :=
      ((hu.smooth t ⟨ht.1.le, ht.2⟩).differentiable (by norm_num) x).hasFDerivAt
    have hfd := fderiv_heatCauchy_eq (hg.of_le (by norm_num)) (fun y => hu.bound0 y 0 h0)
      (fun y => hu.bound1 y 0 h0) x hεt
    have hS : HasFDerivAt (fun z => heatCauchy (fun y => u (y, 0)) z (ε * t))
        (fderiv ℝ (fun z => heatCauchy (fun y => u (y, 0)) z (ε * t)) x) x :=
      hfd.1.hasFDerivAt
    have hD : HasFDerivAt (fun z => heatDuhamelBounded ε fcl z t)
        (heatDuhamelBoundedGrad ε fcl x t) x :=
      hasFDerivAt_heatDuhamelBounded hε hcl.cont hcl.bound x ht.1
    rw [hfun] at hU
    have huniq := hU.unique (hS.add hD)
    have := congrArg (fun L : Eucl n →L[ℝ] ℝ => L e) huniq
    simp only [ContinuousLinearMap.add_apply] at this
    rw [this, hfd.2.1 e, heatDuhamelBoundedGrad_apply hε hcl x ht.1 e]
  have hdir : ∀ (y : Eucl n), ∀ s ∈ Ioc (0 : ℝ) T', dirDeriv fcl e (y, s) =
      linForce lam (coefB H (fun p => dx1 u p.1 (clampTime T' p.2)))
        (coefC H (fun p => dx1 u p.1 (clampTime T' p.2)) e) (fun p => dx1 u p.1 p.2 e)
        (fun p => dx1 (fun p => dx1 u p.1 p.2 e) p.1 p.2) (y, s) := by
    intro y s hs
    have hsC : clampTime T' s = s := clampTime_of_mem ⟨hs.1.le, hs.2⟩
    have hsm : ContDiff ℝ 2 (fun x => u (x, s)) := hu.smooth s ⟨hs.1.le, hs.2⟩
    have hd1 : dirDeriv fcl e (y, s) =
        lamDeriv lam H y (dx1 u y (clampTime T' s)) (dx2 u y (clampTime T' s)) e := by
      have := fderiv_lamForcing (lam := lam) (H := H) hH1
        (U := fun p : Eucl n × ℝ => u (p.1, clampTime T' p.2))
        (P := fun p : Eucl n × ℝ => dx1 u p.1 (clampTime T' p.2))
        (Q := fun p : Eucl n × ℝ => dx2 u p.1 (clampTime T' p.2)) hUP hPQ (y, s)
      show fderiv ℝ (fun z => fcl (z, s)) y e = _
      rw [hfcl]
      exact congrArg (fun L : Eucl n →L[ℝ] ℝ => L e) this
    rw [hd1, hsC, lamDeriv_apply_eq lam y _ _ (fun e1 e2 => symm_dx2 hsm y e1 e2) e]
    have hdw : dx1 (fun p => dx1 u p.1 p.2 e) y s = (dx2 u y s).flip e :=
      (hasFDerivAt_dx1_dir hsm y e).fderiv
    simp only [linForce, coefB, coefC, hsC, hdw]
  intro x t ht
  show dx1 u x t e = heatSemigroupExt ε (fun y => dx1 u y 0 e) (x, t) +
    heatDuhamelBounded ε _ x t
  rw [heatSemigroupExt_of_pos ε _ x ht.1, hdx x t ht]
  congr 1
  exact heatDuhamelBounded_congr' ht.1.le (fun y s hs hst => hdir y s ⟨hs, hst.trans ht.2⟩) x

end Mild

section Final

variable {n : ℕ} {ε lam : ℝ} {H : Eucl n → Eucl n → ℝ}

/-- A classical solution on `ℝⁿ × (0, T]` with `Du`, `D²u` continuous and bounded there. -/
structure IsRegularHJSolution (ε lam : ℝ) (H : Eucl n → Eucl n → ℝ) (T : ℝ)
    (u : Eucl n × ℝ → ℝ) (A0 A1 A2 : ℝ) : Prop where
  heat : IsHeatRegular T u
  smooth : ∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 2 (fun x => u (x, t))
  eq : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioo (0 : ℝ) T,
    deriv (fun s => u (p.1, s)) p.2 -
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
      lam * u p + H p.1 (gradient (fun y => u (y, p.2)) p.1) = 0
  dx1_cont : ContinuousOn (fun p : Eucl n × ℝ => dx1 u p.1 p.2) (univ ×ˢ Ioc 0 T)
  dx2_cont : ContinuousOn (fun p : Eucl n × ℝ => dx2 u p.1 p.2) (univ ×ˢ Ioc 0 T)
  bound0 : ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) T, ‖u (x, t)‖ ≤ A0
  bound1 : ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) T, ‖dx1 u x t‖ ≤ A1
  bound2 : ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) T, ‖dx2 u x t‖ ≤ A2

theorem hj_eq_shift {T A0 A1 A2 τ₀ : ℝ} {u : Eucl n × ℝ → ℝ}
    (hu : IsRegularHJSolution ε lam H T u A0 A1 A2) (hτ₀ : 0 < τ₀) (hτ₀T : τ₀ < T)
    (p : Eucl n × ℝ) (hp : p ∈ (univ : Set (Eucl n)) ×ˢ Ioo (0 : ℝ) (T - τ₀)) :
    deriv (fun s => u (p.1, τ₀ + s)) p.2 -
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, τ₀ + p.2))) p.1
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
      lam * u (p.1, τ₀ + p.2) + H p.1 (gradient (fun y => u (y, τ₀ + p.2)) p.1) = 0 := by
  have h := hu.eq (p.1, τ₀ + p.2) ⟨trivial, by have := hp.2.1; linarith,
    by have := hp.2.2; linarith⟩
  have hd : deriv (fun s => u (p.1, τ₀ + s)) p.2 = deriv (fun s => u (p.1, s)) (τ₀ + p.2) :=
    deriv_comp_const_add (f := fun s => u (p.1, s)) τ₀ p.2
  rw [hd]
  exact h

theorem IsRegularHJSolution.shift {T A0 A1 A2 τ₀ : ℝ} {u : Eucl n × ℝ → ℝ}
    (hu : IsRegularHJSolution ε lam H T u A0 A1 A2) (hτ₀ : 0 < τ₀) (hτ₀T : τ₀ < T) :
    IsClosedHJSolution ε lam H (T - τ₀) (fun p => u (p.1, τ₀ + p.2)) A0 A1 A2 := by
  have hmC : ∀ s ∈ Icc (0 : ℝ) (T - τ₀), τ₀ + s ∈ Ioc (0 : ℝ) T := fun s hs =>
    ⟨by have := hs.1; linarith, by have := hs.2; linarith⟩
  have hφ : Continuous (fun p : Eucl n × ℝ => (p.1, τ₀ + p.2)) :=
    continuous_fst.prodMk (continuous_const.add continuous_snd)
  have hmapC : MapsTo (fun p : Eucl n × ℝ => (p.1, τ₀ + p.2)) (univ ×ˢ Icc 0 (T - τ₀))
      (univ ×ˢ Ioc 0 T) := fun p hp => ⟨trivial, hmC p.2 hp.2⟩
  have h1 : ContinuousOn (fun p : Eucl n × ℝ =>
      dx1 (fun q : Eucl n × ℝ => u (q.1, τ₀ + q.2)) p.1 p.2) (univ ×ˢ Icc 0 (T - τ₀)) :=
    hu.dx1_cont.comp hφ.continuousOn hmapC
  have h2 : ContinuousOn (fun p : Eucl n × ℝ =>
      dx2 (fun q : Eucl n × ℝ => u (q.1, τ₀ + q.2)) p.1 p.2) (univ ×ˢ Icc 0 (T - τ₀)) :=
    hu.dx2_cont.comp hφ.continuousOn hmapC
  have h3 := hu.heat.shift hτ₀ hτ₀T
  have h4 : ∀ t ∈ Icc (0 : ℝ) (T - τ₀),
      ContDiff ℝ 2 (fun x => u (x, τ₀ + t)) := fun t ht => hu.smooth (τ₀ + t) (hmC t ht)
  have h5 := fun p hp => hj_eq_shift hu hτ₀ hτ₀T p hp
  have h6 : ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) (T - τ₀), ‖u (x, τ₀ + t)‖ ≤ A0 :=
    fun x t ht => hu.bound0 x (τ₀ + t) (hmC t ht)
  have h7 : ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) (T - τ₀), ‖dx1 u x (τ₀ + t)‖ ≤ A1 :=
    fun x t ht => hu.bound1 x (τ₀ + t) (hmC t ht)
  have h8 : ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) (T - τ₀), ‖dx2 u x (τ₀ + t)‖ ≤ A2 :=
    fun x t ht => hu.bound2 x (τ₀ + t) (hmC t ht)
  exact ⟨h3, h4, h5, h1, h2, h6, h7, h8⟩

/-- The solutions of stage 2 (`IsHeatRegular`, `IsViscousHJSolutionL`, with the jets continuous
and bounded) are regular solutions in the sense of this file. -/
theorem IsRegularHJSolution.of_solutionL {T A0 A1 A2 : ℝ} {u : Eucl n × ℝ → ℝ}
    (hreg : IsHeatRegular T u) (hsol : IsViscousHJSolutionL ε lam H T u)
    (hdx1 : ContinuousOn (fun p : Eucl n × ℝ => dx1 u p.1 p.2) (univ ×ˢ Ioc 0 T))
    (hdx2 : ContinuousOn (fun p : Eucl n × ℝ => dx2 u p.1 p.2) (univ ×ˢ Ioc 0 T))
    (h0 : ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) T, ‖u (x, t)‖ ≤ A0)
    (h1 : ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) T, ‖dx1 u x t‖ ≤ A1)
    (h2 : ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) T, ‖dx2 u x t‖ ≤ A2) :
    IsRegularHJSolution ε lam H T u A0 A1 A2 where
  heat := hreg
  smooth := hsol.x_smooth
  eq := fun p hp => by
    have h := hsol.eq p ⟨trivial, hp.2.1, hp.2.2.le⟩
    rwa [derivWithin_of_mem_nhds (Ioc_mem_nhds hp.2.1 hp.2.2)] at h
  dx1_cont := hdx1
  dx2_cont := hdx2
  bound0 := h0
  bound1 := h1
  bound2 := h2

/-- Changing the coefficients off `ℝⁿ × (0, T]` does not change a mild solution on `(0, T]`. -/
theorem IsMildLinear.congr_coef {b₁ b₂ : Eucl n × ℝ → Eucl n} {c₁ c₂ : Eucl n × ℝ → ℝ}
    {σ w : Eucl n × ℝ → ℝ} {T : ℝ} (hb : ∀ y s, 0 < s → s ≤ T → b₁ (y, s) = b₂ (y, s))
    (hc : ∀ y s, 0 < s → s ≤ T → c₁ (y, s) = c₂ (y, s))
    (h : IsMildLinear ε lam b₁ c₁ σ w T) : IsMildLinear ε lam b₂ c₂ σ w T := by
  intro x t ht
  rw [h x t ht]
  congr 1
  refine heatDuhamelBounded_congr' ht.1.le (fun y s hs hst => ?_) x
  simp only [linForce]
  rw [hb y s hs (hst.trans ht.2), hc y s hs (hst.trans ht.2)]

end Final

section Regularity

variable {n : ℕ} {ε lam : ℝ} {H : Eucl n → Eucl n → ℝ}

theorem norm_dx1_dir_le {u : Eucl n × ℝ → ℝ} {t : ℝ} {x e : Eucl n} {A2 : ℝ}
    (hQ : ‖dx2 u x t‖ ≤ A2) (he : ‖e‖ ≤ 1) : ‖(dx2 u x t).flip e‖ ≤ A2 := by
  have hA2 : 0 ≤ A2 := (norm_nonneg _).trans hQ
  refine ContinuousLinearMap.opNorm_le_bound _ hA2 fun v => ?_
  rw [ContinuousLinearMap.flip_apply]
  calc ‖dx2 u x t v e‖ ≤ ‖dx2 u x t v‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖dx2 u x t‖ * ‖v‖) * 1 :=
        mul_le_mul (ContinuousLinearMap.le_opNorm _ _) he (norm_nonneg _) (by positivity)
    _ ≤ A2 * ‖v‖ := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_right hQ (norm_nonneg _)

/-- **Regularity of a viscous Hamilton–Jacobi solution for positive time (item 1 of stage 3).**
Let `u` be a classical solution on `ℝⁿ × (0, T]` with `Du`, `D²u` continuous and bounded by
`A₁`, `A₂`, `H ∈ C³` with `‖DH‖ ≤ C₁`, `‖D²H‖ ≤ C₂` on `ℝⁿ × B(0, A₁)`.  Then for every direction
`e`, `‖e‖ ≤ 1`, the function `w = ∂_e u` is `C²` in `x` for every `t ∈ (0, T]` (so `u(·, t) ∈ C³`),
`D²w = ∂_e D²u` is continuous on `ℝⁿ × (0, T]`, and
`‖D²w(x, t)‖ ≤ c₁ ε^{-1/2} A₂ (min (t, τ*)/2)^{-1/2} + K` with `τ* = linTime`, `K = linBound`.
Source: Step 2 of the proof of Tran's Theorem 1.25, `chapter1-HJ.tex` lines 1297–1395, which needs
`ψ = ½|Du|² ∈ C²`; the book assumes `H ∈ C²` and the solution smooth enough. -/
theorem hj_regularity_positive_time (hn : 0 < n) (hε : 0 < ε) (hlam : 0 ≤ lam)
    (hH : IsBoundedHamiltonian 3 H) {T A0 A1 A2 : ℝ} (hT : 0 < T) {u : Eucl n × ℝ → ℝ}
    (hu : IsRegularHJSolution ε lam H T u A0 A1 A2) {C0 C1 C2 : ℝ} (hb : HamBounds H A1 C0 C1 C2)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (e : Eucl n) (he : ‖e‖ ≤ 1) :
    ContinuousOn (fun p : Eucl n × ℝ => dx2 (fun q : Eucl n × ℝ => dx1 u q.1 q.2 e) p.1 p.2)
        (univ ×ˢ Ioc 0 T) ∧
      (∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 2 (fun y => dx1 u y t e) ∧
        ∀ x : Eucl n, ‖dx2 (fun q : Eucl n × ℝ => dx1 u q.1 q.2 e) x t‖ ≤
          2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * A2 *
              (min t (linTime n ε (|lam| + C1 + C2 * (A2 + 1))) / 2) ^ (-(1 / 2 : ℝ)) +
            linBound n ε lam A1 A2 (2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * A2) C1 (C2 * (A2 + 1))
              C1 (C2 * (A2 + 1)) (linTime n ε (|lam| + C1 + C2 * (A2 + 1)))) ∧
    ∀ x : Eucl n, ContDiffOn ℝ 1 (fun t => dx1 u x t e) (Ioc 0 T) ∧
      ∀ t ∈ Ioo (0 : ℝ) T, deriv (fun s => dx1 u x s e) t -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => dx1 u y t e)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
        linForce lam (coefB H (fun p => dx1 u p.1 (min p.2 T)))
          (coefC H (fun p => dx1 u p.1 (min p.2 T)) e) (fun q => dx1 u q.1 q.2 e)
          (fun q => dx1 (fun r : Eucl n × ℝ => dx1 u r.1 r.2 e) q.1 q.2) (x, t) := by
  have hT0 : (T : ℝ) ∈ Ioc (0 : ℝ) T := ⟨hT, le_rfl⟩
  have hA1 : 0 ≤ A1 := (norm_nonneg _).trans (hu.bound1 0 T hT0)
  have hA2 : 0 ≤ A2 := (norm_nonneg _).trans (hu.bound2 0 T hT0)
  have hmin : ∀ s : ℝ, 0 < s → min s T ∈ Ioc (0 : ℝ) T := fun s hs =>
    ⟨lt_min hs hT, min_le_right _ _⟩
  have hφ : Continuous (fun p : Eucl n × ℝ => (p.1, min p.2 T)) :=
    continuous_fst.prodMk (continuous_snd.min continuous_const)
  have hmaps : MapsTo (fun p : Eucl n × ℝ => (p.1, min p.2 T)) (univ ×ˢ Ioi 0) (univ ×ˢ Ioc 0 T) :=
    fun p hp => ⟨trivial, hmin p.2 hp.2⟩
  set Pg : Eucl n × ℝ → (Eucl n →L[ℝ] ℝ) := fun p => dx1 u p.1 (min p.2 T) with hPg
  set Qg : Eucl n × ℝ → (Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)) := fun p => dx2 u p.1 (min p.2 T)
    with hQg
  have hPc : ContinuousOn Pg (univ ×ˢ Ioi 0) := hu.dx1_cont.comp hφ.continuousOn hmaps
  have hQc : ContinuousOn Qg (univ ×ˢ Ioi 0) := hu.dx2_cont.comp hφ.continuousOn hmaps
  have hPQ : ∀ x s, 0 < s → HasFDerivAt (fun y => Pg (y, s)) (Qg (x, s)) x := fun x s hs =>
    (((hu.smooth _ (hmin s hs)).fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num) x).hasFDerivAt
  have hLC := linCoeff_of_jets hε hH.contDiff hb (B := A2 + 1) (by linarith) hC1 hC2 hPc hQc hPQ
    (fun y s hs => hu.bound1 y _ (hmin s hs))
    (fun y s hs => (hu.bound2 y _ (hmin s hs)).trans (by linarith)) e he
  have hsm := hu.smooth
  have hwcont : ContinuousOn (fun q : Eucl n × ℝ => dx1 u q.1 q.2 e) (univ ×ˢ Ioc 0 T) :=
    hu.dx1_cont.clm_apply continuousOn_const
  have hdw : ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) T,
      dx1 (fun q : Eucl n × ℝ => dx1 u q.1 q.2 e) x t = (dx2 u x t).flip e :=
    fun x t ht => (hasFDerivAt_dx1_dir (hsm t ht) x e).fderiv
  have hdcont : ContinuousOn (fun p : Eucl n × ℝ =>
      dx1 (fun q : Eucl n × ℝ => dx1 u q.1 q.2 e) p.1 p.2) (univ ×ˢ Ioc 0 T) := by
    have h1 : ContinuousOn (fun p : Eucl n × ℝ => (dx2 u p.1 p.2).flip e) (univ ×ˢ Ioc 0 T) := by
      refine continuousOn_clm_apply.mpr fun e'' => ?_
      exact (hu.dx2_cont.clm_apply continuousOn_const).clm_apply continuousOn_const
    exact h1.congr (fun p hp => hdw p.1 p.2 hp.2)
  have hbd : ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) T, ‖dx1 u x t e‖ ≤ A1 := fun x t ht =>
    (ContinuousLinearMap.le_opNorm _ _).trans
      (by nlinarith [hu.bound1 x t ht, norm_nonneg (dx1 u x t), norm_nonneg e])
  have hdbd : ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) T,
      ‖dx1 (fun q : Eucl n × ℝ => dx1 u q.1 q.2 e) x t‖ ≤ A2 := fun x t ht => by
    rw [hdw x t ht]; exact norm_dx1_dir_le (hu.bound2 x t ht) he
  have hdiff : ∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 1 (fun y => dx1 u y t e) := fun t ht =>
    ((hsm t ht).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hmild : ∀ τ₀ ∈ Ioo (0 : ℝ) T,
      IsMildLinear ε lam (fun p => coefB H Pg (p.1, τ₀ + p.2))
        (fun p => coefC H Pg e (p.1, τ₀ + p.2))
        (heatSemigroupExt ε (fun y => dx1 u y τ₀ e))
        (fun p => dx1 u p.1 (τ₀ + p.2) e) (T - τ₀) := by
    intro τ₀ hτ₀
    have hT' : 0 < T - τ₀ := by linarith [hτ₀.2]
    have hm := hj_mild_dir hn hε hlam hH hT' (hu.shift hτ₀.1 hτ₀.2) e
    have hσ : (fun y => dx1 (fun p : Eucl n × ℝ => u (p.1, τ₀ + p.2)) y 0 e) =
        fun y => dx1 u y τ₀ e := by
      funext y
      show dx1 u y (τ₀ + 0) e = dx1 u y τ₀ e
      rw [add_zero]
    rw [hσ] at hm
    refine hm.congr_coef (fun y s hs hst => ?_) (fun y s hs hst => ?_)
    · have e1 : clampTime (T - τ₀) s = s := clampTime_of_mem ⟨hs.le, hst⟩
      have e2 : min (τ₀ + s) T = τ₀ + s := min_eq_left (by linarith)
      show rieszSymm n (restrInr n (fderiv ℝ (hamF H) (y, rieszSymm n
          (dx1 u y (τ₀ + clampTime (T - τ₀) s))))) =
        rieszSymm n (restrInr n (fderiv ℝ (hamF H) (y, rieszSymm n
          (dx1 u y (min (τ₀ + s) T)))))
      rw [e1, e2]
    · have e1 : clampTime (T - τ₀) s = s := clampTime_of_mem ⟨hs.le, hst⟩
      have e2 : min (τ₀ + s) T = τ₀ + s := min_eq_left (by linarith)
      show fderiv ℝ (hamF H) (y, rieszSymm n (dx1 u y (τ₀ + clampTime (T - τ₀) s))) (e, 0) =
        fderiv ℝ (hamF H) (y, rieszSymm n (dx1 u y (min (τ₀ + s) T))) (e, 0)
      rw [e1, e2]
  obtain ⟨hD2c, hmain⟩ :=
    lin_regularity_positive_time lam hLC hT hwcont hdcont hbd hdbd hdiff hmild
  exact ⟨hD2c, hmain, lin_time_regularity lam hLC hT hwcont hdcont hbd hdbd hdiff hmild⟩

theorem flip_coef_sum (Qm : Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)) (hsymm : ∀ e e' : Eucl n,
    Qm e e' = Qm e' e) (M : Eucl n × Eucl n →L[ℝ] ℝ) (e : Eucl n) :
    Qm.flip e (rieszSymm n (restrInr n M)) + M (e, 0) = M (e, rieszSymm n (Qm e)) := by
  have h2 : M (e, rieszSymm n (Qm e)) = M (e, 0) + M (0, rieszSymm n (Qm e)) := by
    rw [← map_add]; simp
  have h3 : Qm.flip e (rieszSymm n (restrInr n M)) = M (0, rieszSymm n (Qm e)) := by
    rw [ContinuousLinearMap.flip_apply, hsymm, ← inner_rieszSymm (Qm e), real_inner_comm,
      inner_rieszSymm, restrInr_apply]
    simp
  rw [h2, h3]
  ring

/-- **`u(·, t) ∈ C³` for `t > 0`.** -/
theorem hj_contDiff_three (hn : 0 < n) (hε : 0 < ε) (hlam : 0 ≤ lam)
    (hH : IsBoundedHamiltonian 3 H) {T A0 A1 A2 : ℝ} (hT : 0 < T) {u : Eucl n × ℝ → ℝ}
    (hu : IsRegularHJSolution ε lam H T u A0 A1 A2) {C0 C1 C2 : ℝ} (hb : HamBounds H A1 C0 C1 C2)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) :
    ContDiff ℝ 3 (fun y => u (y, t)) := by
  have h2 := hu.smooth t ht
  have h3 : (3 : WithTop ℕ∞) = 2 + 1 := by norm_num
  rw [h3, contDiff_succ_iff_fderiv]
  refine ⟨h2.differentiable (by norm_num), by simp, ?_⟩
  rw [contDiff_clm_apply_iff]
  intro e
  by_cases he : e = 0
  · subst he
    simp only [map_zero]
    exact contDiff_const
  · have hne : 0 < ‖e‖ := norm_pos_iff.mpr he
    set e₀ : Eucl n := ‖e‖⁻¹ • e with he₀
    have hn₀ : ‖e₀‖ ≤ 1 := by
      rw [he₀, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne.ne']
    have hd := ((hj_regularity_positive_time hn hε hlam hH hT hu hb hC1 hC2 e₀ hn₀).2.1 t ht).1
    have hfun : (fun y => fderiv ℝ (fun y => u (y, t)) y e) =
        fun y => ‖e‖ • dx1 u y t e₀ := by
      funext y
      have : e = ‖e‖ • e₀ := by rw [he₀, smul_smul, mul_inv_cancel₀ hne.ne', one_smul]
      conv_lhs => rw [this]
      rw [map_smul]
      rfl
    rw [hfun]
    exact hd.const_smul ‖e‖

/-- **The linearized equation, in the natural form.**  For every direction `e`, `t ∈ (0, T)`:
`∂_t (∂_e u) - ε Δ(∂_e u) + λ ∂_e u + D H(x, Du) · (e, ∇ ∂_e u) = 0`, i.e. `∂_e` of the equation. -/
theorem hj_dir_equation (hn : 0 < n) (hε : 0 < ε) (hlam : 0 ≤ lam)
    (hH : IsBoundedHamiltonian 3 H) {T A0 A1 A2 : ℝ} (hT : 0 < T) {u : Eucl n × ℝ → ℝ}
    (hu : IsRegularHJSolution ε lam H T u A0 A1 A2) {C0 C1 C2 : ℝ} (hb : HamBounds H A1 C0 C1 C2)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (e : Eucl n) (he : ‖e‖ ≤ 1) (x : Eucl n) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) T) :
    deriv (fun s => dx1 u x s e) t -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => dx1 u y t e)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) + lam * dx1 u x t e +
      fderiv ℝ (hamF H) (x, rieszSymm n (dx1 u x t)) (e, rieszSymm n (dx2 u x t e)) = 0 := by
  have h := ((hj_regularity_positive_time hn hε hlam hH hT hu hb hC1 hC2 e he).2.2 x).2 t ht
  have htI : t ∈ Ioc (0 : ℝ) T := ⟨ht.1, ht.2.le⟩
  have hmin : min t T = t := min_eq_left ht.2.le
  have hsm := hu.smooth t htI
  have hdw : dx1 (fun q : Eucl n × ℝ => dx1 u q.1 q.2 e) x t = (dx2 u x t).flip e :=
    (hasFDerivAt_dx1_dir hsm x e).fderiv
  have hsum := flip_coef_sum (dx2 u x t) (fun e1 e2 => symm_dx2 hsm x e1 e2)
    (fderiv ℝ (hamF H) (x, rieszSymm n (dx1 u x t))) e
  simp only [linForce, coefB, coefC, hmin, hdw] at h
  linarith [h, hsum]

end Regularity

end PDEBase.Parabolic

end
