/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusWeakDerivative

/-!
# Conservation of Hamiltonian Energy for Potential Mean-Field Games

This file proves conservation of the Hamiltonian energy functional (Proposition 6.14, printed
p. 67) from Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems*
(2016), for classical spatially periodic solutions of the time-dependent mean-field game system
`(6.15)` on the unit torus modeled via `euclideanCell d`.

## Main result

* `MFG.Potential.hamiltonian_energy_conservation`: for smooth solutions `(u, m)` of `(6.15)` on
  `[0, T] × ℝ^d` that are `ℤ^d`-periodic in space, the spatial energy integral
  `s ↦ ∫_{(0,1]^d} (H(x, Du(s, x)) m(s, x) - Φ(m(s, x)) + ε Du(s, x) · Dm(s, x)) dx`
  has `HasDerivAt ... 0 t` at every `t ∈ [0, T]`.
-/

open MeasureTheory Set AnalysisBase.Domains
open scoped ContDiff

namespace MFG.Potential

noncomputable section

private lemma measurableSet_euclideanCell (d : ℕ) : MeasurableSet (euclideanCell d) :=
  (MeasurableSet.univ_pi' fun _ : Fin d =>
    (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))).preimage
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable

private lemma contDiff_partialDeriv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin d) : ContDiff ℝ ∞ (partialDeriv i f) := by
  change ContDiff ℝ ∞
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) ∘ fderiv ℝ f)
  exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp (contDiff_infty_iff_fderiv.mp hf).2

private lemma contDiff_fun_sum {α ι : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x => ∑ i ∈ s, f i x) :=
  ContDiff.sum hf

private lemma cell_integral_add {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in euclideanCell d, (f x + g x)) =
      (∫ x in euclideanCell d, f x) + ∫ x in euclideanCell d, g x :=
  integral_add (integrableOn_euclideanCell hf) (integrableOn_euclideanCell hg)

private lemma cell_integral_sub {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in euclideanCell d, (f x - g x)) =
      (∫ x in euclideanCell d, f x) - ∫ x in euclideanCell d, g x :=
  integral_sub (integrableOn_euclideanCell hf) (integrableOn_euclideanCell hg)

private lemma cell_integral_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ x in euclideanCell d, ∑ i ∈ s, f i x) =
      ∑ i ∈ s, ∫ x in euclideanCell d, f i x :=
  integral_finsetSum s fun i hi => integrableOn_euclideanCell (hf i hi)

private lemma hasDerivAt_uncurry_fst {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s => u s x)
      (fderiv ℝ (Function.uncurry u) (t, x) (1, 0)) t := by
  have hpair : HasDerivAt (fun s : ℝ => (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact ((hu.differentiable (by decide) (t, x)).hasFDerivAt).comp_hasDerivAt t hpair

private lemma contDiff_uncurry_timeDeriv {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) :
    ContDiff ℝ ∞ (Function.uncurry fun t x => deriv (fun s => u s x) t) := by
  have heq : (Function.uncurry fun t x => deriv (fun s => u s x) t) =
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))) ∘
        fderiv ℝ (Function.uncurry u) := by
    ext ⟨t, x⟩
    exact (hasDerivAt_uncurry_fst hu t x).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp (contDiff_infty_iff_fderiv.mp hu).2

private lemma partialDeriv_eq_fderiv_uncurry {d : ℕ} {α : Type*}
    [NormedAddCommGroup α] [NormedSpace ℝ α]
    {u : α → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (i : Fin d) (a : α)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (u a) x =
      fderiv ℝ (Function.uncurry u) (a, x) (0, EuclideanSpace.single i 1) := by
  unfold partialDeriv
  have hinr : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => (a, y))
      (ContinuousLinearMap.inr ℝ α (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_const a x).prodMk (hasFDerivAt_id x)
  have hcomp : HasFDerivAt (u a)
      ((fderiv ℝ (Function.uncurry u) (a, x)).comp
        (ContinuousLinearMap.inr ℝ α (EuclideanSpace ℝ (Fin d)))) x :=
    ((hu.differentiable (by decide) (a, x)).hasFDerivAt).comp x hinr
  rw [hcomp.fderiv]
  rfl

private lemma contDiff_uncurry_partialDeriv {d : ℕ} {α : Type*}
    [NormedAddCommGroup α] [NormedSpace ℝ α]
    {u : α → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (i : Fin d) :
    ContDiff ℝ ∞ (Function.uncurry fun a x => partialDeriv i (u a) x) := by
  have heq : (Function.uncurry fun a x => partialDeriv i (u a) x) =
      (ContinuousLinearMap.apply ℝ ℝ ((0 : α), EuclideanSpace.single i (1 : ℝ))) ∘
        fderiv ℝ (Function.uncurry u) := by
    ext ⟨a, x⟩
    exact partialDeriv_eq_fderiv_uncurry hu i a x
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp (contDiff_infty_iff_fderiv.mp hu).2

private lemma contDiff_slice {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (t : ℝ) : ContDiff ℝ ∞ (u t) :=
  hu.comp (contDiff_const.prodMk contDiff_id)

private lemma deriv_partialDeriv_comm {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (i : Fin d) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s => partialDeriv i (u s) x) t =
      partialDeriv i (fun y => deriv (fun s => u s y) t) x := by
  let vt : ℝ × EuclideanSpace ℝ (Fin d) := (1, 0)
  let vi : ℝ × EuclideanSpace ℝ (Fin d) := (0, EuclideanSpace.single i 1)
  have hu' : ContDiff ℝ ∞ (fderiv ℝ (Function.uncurry u)) :=
    (contDiff_infty_iff_fderiv.mp hu).2
  have hL : deriv (fun s => partialDeriv i (u s) x) t =
      fderiv ℝ (fderiv ℝ (Function.uncurry u)) (t, x) vt vi := by
    have hfun : (fun s => partialDeriv i (u s) x) =
        fun s => fderiv ℝ (Function.uncurry u) (s, x) vi :=
      funext fun s => partialDeriv_eq_fderiv_uncurry hu i s x
    rw [hfun]
    have hpair : HasDerivAt (fun s : ℝ => (s, x)) vt t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hcomp : HasFDerivAt (fun p => fderiv ℝ (Function.uncurry u) p vi)
        ((ContinuousLinearMap.apply ℝ ℝ vi).comp
          (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (t, x))) (t, x) :=
      (ContinuousLinearMap.apply ℝ ℝ vi).hasFDerivAt.comp (t, x)
        (hu'.differentiable (by decide) (t, x)).hasFDerivAt
    exact (hcomp.comp_hasDerivAt t hpair).deriv
  have hR : partialDeriv i (fun y => deriv (fun s => u s y) t) x =
      fderiv ℝ (fderiv ℝ (Function.uncurry u)) (t, x) vi vt := by
    have hfun : (fun y => deriv (fun s => u s y) t) =
        fun y => fderiv ℝ (Function.uncurry u) (t, y) vt :=
      funext fun y => (hasDerivAt_uncurry_fst hu t y).deriv
    rw [hfun]
    unfold partialDeriv
    have hinr : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => (t, y))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hcomp : HasFDerivAt (fun p => fderiv ℝ (Function.uncurry u) p vt)
        ((ContinuousLinearMap.apply ℝ ℝ vt).comp
          (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (t, x))) (t, x) :=
      (ContinuousLinearMap.apply ℝ ℝ vt).hasFDerivAt.comp (t, x)
        (hu'.differentiable (by decide) (t, x)).hasFDerivAt
    have hd : HasFDerivAt (fun y => fderiv ℝ (Function.uncurry u) (t, y) vt)
        (((ContinuousLinearMap.apply ℝ ℝ vt).comp
          (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (t, x))).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) x :=
      hcomp.comp x hinr
    rw [hd.fderiv]
    rfl
  rw [hL, hR]
  exact hu.contDiffAt.isSymmSndFDerivAt (by simp) vt vi

private lemma hasDerivAt_cell_integral {d : ℕ}
    (Ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hΨ : ContDiff ℝ ∞ (Function.uncurry Ψ)) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in euclideanCell d, Ψ s x)
      (∫ x in euclideanCell d, deriv (fun s => Ψ s x) t) t := by
  let Ψ' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x => deriv (fun r => Ψ r x) s
  have hΨ' : ContDiff ℝ ∞ (Function.uncurry Ψ') := contDiff_uncurry_timeDeriv hΨ
  let Kt : Set ℝ := Icc (t - 1) (t + 1)
  let Kx : Set (EuclideanSpace ℝ (Fin d)) :=
    (WithLp.toLp 2) '' Set.pi Set.univ (fun _ : Fin d => Icc (0 : ℝ) 1)
  have hK : IsCompact (Kt ×ˢ Kx) :=
    isCompact_Icc.prod
      ((isCompact_univ_pi fun _ => isCompact_Icc).image
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous)
  obtain ⟨M, hM⟩ := hK.bddAbove_image hΨ'.continuous.norm.continuousOn
  have hbound : ∀ x ∈ euclideanCell d, ∀ s ∈ Metric.ball t 1, ‖Ψ' s x‖ ≤ M := by
    intro x hx s hs
    apply hM
    refine ⟨(s, x), ⟨?_, ?_⟩, rfl⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      exact ⟨by linarith, by linarith⟩
    · refine ⟨WithLp.ofLp x, ?_, rfl⟩
      intro i _
      exact ⟨(hx i).1.le, (hx i).2⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball t 1) (μ := volume.restrict (euclideanCell d))
    (F := Ψ) (F' := Ψ') (bound := fun _ => M)
    (Metric.ball_mem_nhds t zero_lt_one)
    (Filter.Eventually.of_forall fun s =>
      (contDiff_slice hΨ s).continuous.aestronglyMeasurable)
    (integrableOn_euclideanCell (contDiff_slice hΨ t).continuous)
    (contDiff_slice hΨ' t).continuous.aestronglyMeasurable
    ((ae_restrict_mem (measurableSet_euclideanCell d)).mono fun x hx s hs => hbound x hx s hs)
    (integrableOn_euclideanCell continuous_const)
    (Filter.Eventually.of_forall fun x s _ =>
      (hasDerivAt_uncurry_fst hΨ s x).congr_deriv
        (hasDerivAt_uncurry_fst hΨ s x).deriv.symm)).2

private lemma hasDerivAt_H_grad {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_smooth : ContDiff ℝ ∞ (Function.uncurry H))
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_smooth : ContDiff ℝ ∞ (Function.uncurry u))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt
      (fun s => H x (WithLp.toLp 2 fun i => partialDeriv i (u s) x))
      (∑ i : Fin d,
        partialDeriv i (H x) (WithLp.toLp 2 fun j => partialDeriv j (u t) x) *
          deriv (fun s => partialDeriv i (u s) x) t) t := by
  let L : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap
  have hpi : HasDerivAt (fun s => fun i : Fin d => partialDeriv i (u s) x)
      (fun i : Fin d => deriv (fun s => partialDeriv i (u s) x) t) t := by
    rw [hasDerivAt_pi]
    intro i
    exact (hasDerivAt_uncurry_fst (contDiff_uncurry_partialDeriv hu_smooth i) t x).congr_deriv
      (hasDerivAt_uncurry_fst (contDiff_uncurry_partialDeriv hu_smooth i) t x).deriv.symm
  have hgrad : HasDerivAt (fun s => WithLp.toLp 2 fun i => partialDeriv i (u s) x)
      (WithLp.toLp 2 fun i => deriv (fun s => partialDeriv i (u s) x) t) t :=
    L.hasFDerivAt.comp_hasDerivAt t hpi
  have hHx : ContDiff ℝ ∞ (H x) := hH_smooth.comp (contDiff_const.prodMk contDiff_id)
  let p0 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j => partialDeriv j (u t) x
  let v : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i => deriv (fun s => partialDeriv i (u s) x) t
  have hcomp : HasDerivAt (fun s => H x (WithLp.toLp 2 fun i => partialDeriv i (u s) x))
      (fderiv ℝ (H x) p0 v) t :=
    ((hHx.differentiable (by decide) p0).hasFDerivAt).comp_hasDerivAt t hgrad
  have hv_sum : v = ∑ i : Fin d,
      deriv (fun s => partialDeriv i (u s) x) t • EuclideanSpace.single i (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
  refine hcomp.congr_deriv ?_
  rw [hv_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- **Conservation of Hamiltonian energy** (`GPV`, Proposition 6.14, printed p. 67, for system
`(6.15)`).

For smooth `u, m` that are `ℤ^d`-periodic in space on `[0, T]` and solve `(6.15)`, the spatial
Hamiltonian energy `s ↦ ∫_{(0,1]^d} (H(x, Du) m - Φ(m) + ε Du · Dm) dx` is differentiable at every
`t ∈ [0, T]` with time derivative `0`.

The conclusion uses `HasDerivAt ... 0 t` rather than bare `deriv ... t = 0` so differentiability
of the spatial integral in time is certified directly rather than holding vacuously when `deriv`
returns `0`. Monotonicity of `Φ` and `ε ≥ 0` are not needed in the proof and are omitted. -/
theorem hamiltonian_energy_conservation {d : ℕ} (T ε : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : ℝ → ℝ) (u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hH_smooth : ContDiff ℝ ∞ (Function.uncurry H))
    (hH_per : ∀ (k : Fin d → ℤ) x p,
      H (x + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H x p)
    (hΦ_smooth : ContDiff ℝ ∞ Φ)
    (hu_smooth : ContDiff ℝ ∞ (Function.uncurry u))
    (hm_smooth : ContDiff ℝ ∞ (Function.uncurry m))
    (hu_per : ∀ t ∈ Icc 0 T, IsPeriodic (u t))
    (hm_per : ∀ t ∈ Icc 0 T, IsPeriodic (m t))
    (hhj : ∀ t ∈ Icc 0 T, ∀ x,
      -deriv (fun s => u s x) t +
          H x (WithLp.toLp 2 fun i => partialDeriv i (u t) x) =
        ε * (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) + deriv Φ (m t x))
    (hfp : ∀ t ∈ Icc 0 T, ∀ x,
      deriv (fun s => m s x) t -
          (∑ i : Fin d, partialDeriv i
            (fun y => partialDeriv i (H y)
              (WithLp.toLp 2 fun j => partialDeriv j (u t) y) * m t y) x) =
        ε * (∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x)) :
    ∀ t ∈ Icc 0 T,
      HasDerivAt
        (fun s => ∫ x in euclideanCell d,
          (H x (WithLp.toLp 2 fun i => partialDeriv i (u s) x) * m s x - Φ (m s x) +
            ε * ∑ i : Fin d, partialDeriv i (u s) x * partialDeriv i (m s) x))
        0 t := by
  let L : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap
  have hgrad_uncurry : ContDiff ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        WithLp.toLp 2 fun i => partialDeriv i (u p.1) p.2) :=
    L.contDiff.comp (contDiff_pi.mpr fun i => contDiff_uncurry_partialDeriv hu_smooth i)
  let E : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x =>
    H x (WithLp.toLp 2 fun i => partialDeriv i (u s) x) * m s x - Φ (m s x) +
      ε * ∑ i : Fin d, partialDeriv i (u s) x * partialDeriv i (m s) x
  have hE_smooth : ContDiff ℝ ∞ (Function.uncurry E) := by
    have hHm : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        H p.2 (WithLp.toLp 2 fun i => partialDeriv i (u p.1) p.2) * m p.1 p.2) :=
      (hH_smooth.comp (contDiff_snd.prodMk hgrad_uncurry)).mul hm_smooth
    have hΦm : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin d) => Φ (m p.1 p.2)) :=
      hΦ_smooth.comp hm_smooth
    have hDuDm : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        ε * ∑ i : Fin d, partialDeriv i (u p.1) p.2 * partialDeriv i (m p.1) p.2) :=
      contDiff_const.mul (contDiff_fun_sum Finset.univ fun i _ =>
        (contDiff_uncurry_partialDeriv hu_smooth i).mul
          (contDiff_uncurry_partialDeriv hm_smooth i))
    exact (hHm.sub hΦm).add hDuDm
  intro t ht
  have hd := hasDerivAt_cell_integral E hE_smooth t
  suffices hzero : (∫ x in euclideanCell d, deriv (fun s => E s x) t) = 0 by
    rwa [hzero] at hd
  let ut : EuclideanSpace ℝ (Fin d) → ℝ := fun x => deriv (fun s => u s x) t
  let mt : EuclideanSpace ℝ (Fin d) → ℝ := fun x => deriv (fun s => m s x) t
  let du : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x => WithLp.toLp 2 fun j => partialDeriv j (u t) x
  have hut_slice : ContDiff ℝ ∞ (u t) := contDiff_slice hu_smooth t
  have hmt_slice : ContDiff ℝ ∞ (m t) := contDiff_slice hm_smooth t
  have hut_sm : ContDiff ℝ ∞ ut := contDiff_slice (contDiff_uncurry_timeDeriv hu_smooth) t
  have hmt_sm : ContDiff ℝ ∞ mt := contDiff_slice (contDiff_uncurry_timeDeriv hm_smooth) t
  have hdu_sm : ContDiff ℝ ∞ du :=
    L.contDiff.comp (contDiff_pi.mpr fun j => contDiff_partialDeriv hut_slice j)
  have hdu_per : IsPeriodic du := by
    intro k x
    ext j
    exact ((hu_per t ht).partialDeriv j) k x
  have hDpH_sm : ∀ i : Fin d,
      ContDiff ℝ ∞ (fun y => partialDeriv i (H y) (du y)) := by
    intro i
    exact (contDiff_uncurry_partialDeriv hH_smooth i).comp (contDiff_id.prodMk hdu_sm)
  have hDpH_per : ∀ i : Fin d,
      IsPeriodic (fun y => partialDeriv i (H y) (du y)) := by
    intro i k x
    dsimp only
    have hHx_eq : H (x + WithLp.toLp 2 (fun j => (k j : ℝ))) = H x :=
      funext (hH_per k x)
    rw [hHx_eq, hdu_per k x]
  have hut_per : IsPeriodic ut := by
    have heq : ut = fun x =>
        H x (du x) - ε * (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) -
          deriv Φ (m t x) := by
      ext x
      linarith [hhj t ht x]
    rw [heq]
    intro k x
    dsimp only
    have hlap_eq : (∑ i : Fin d,
        partialDeriv i (partialDeriv i (u t))
          (x + WithLp.toLp 2 (fun j => (k j : ℝ)))) =
        ∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x :=
      Finset.sum_congr rfl fun i _ => (((hu_per t ht).partialDeriv i).partialDeriv i) k x
    rw [hdu_per k x, hH_per k x (du x), hlap_eq, hm_per t ht k x]
  have hmt_per : IsPeriodic mt := by
    have heq : mt = fun x =>
        (∑ i : Fin d, partialDeriv i (fun y => partialDeriv i (H y) (du y) * m t y) x) +
          ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x := by
      ext x
      linarith [hfp t ht x]
    rw [heq]
    intro k x
    dsimp only
    have hdiv_eq : (∑ i : Fin d,
        partialDeriv i (fun y => partialDeriv i (H y) (du y) * m t y)
          (x + WithLp.toLp 2 (fun j => (k j : ℝ)))) =
        ∑ i : Fin d, partialDeriv i (fun y => partialDeriv i (H y) (du y) * m t y) x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hflux_per : IsPeriodic (fun y => partialDeriv i (H y) (du y) * m t y) := by
        intro k' y
        have h1 : partialDeriv i (H (y + WithLp.toLp 2 (fun j => (k' j : ℝ))))
            (du (y + WithLp.toLp 2 (fun j => (k' j : ℝ)))) =
            partialDeriv i (H y) (du y) := hDpH_per i k' y
        dsimp only
        rw [h1, hm_per t ht k' y]
      exact (hflux_per.partialDeriv i) k x
    have hlap_eq : (∑ i : Fin d,
        partialDeriv i (partialDeriv i (m t))
          (x + WithLp.toLp 2 (fun j => (k j : ℝ)))) =
        ∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x :=
      Finset.sum_congr rfl fun i _ => (((hm_per t ht).partialDeriv i).partialDeriv i) k x
    rw [hdiv_eq, hlap_eq]
  have hpt : ∀ x, deriv (fun s => E s x) t =
      (H x (du x) - deriv Φ (m t x)) * mt x +
        (∑ i : Fin d, (partialDeriv i (H x) (du x) * m t x) * partialDeriv i ut x) +
        ε * (∑ i : Fin d, partialDeriv i ut x * partialDeriv i (m t) x) +
        ε * (∑ i : Fin d, partialDeriv i (u t) x * partialDeriv i mt x) := by
    intro x
    have hH_d := hasDerivAt_H_grad hH_smooth hu_smooth t x
    have hm_d : HasDerivAt (fun s => m s x) (mt x) t :=
      (hasDerivAt_uncurry_fst hm_smooth t x).congr_deriv
        (hasDerivAt_uncurry_fst hm_smooth t x).deriv.symm
    have hΦ_d : HasDerivAt (fun s => Φ (m s x)) (deriv Φ (m t x) * mt x) t :=
      ((hΦ_smooth.differentiable (by decide) (m t x)).hasDerivAt).comp t hm_d
    have hsum_d : HasDerivAt
        (fun s => ∑ i : Fin d, partialDeriv i (u s) x * partialDeriv i (m s) x)
        (∑ i : Fin d, (partialDeriv i ut x * partialDeriv i (m t) x +
          partialDeriv i (u t) x * partialDeriv i mt x)) t := by
      rw [show (fun s => ∑ i : Fin d, partialDeriv i (u s) x * partialDeriv i (m s) x) =
          ∑ i ∈ (Finset.univ : Finset (Fin d)),
            fun s => partialDeriv i (u s) x * partialDeriv i (m s) x by ext s; simp]
      exact HasDerivAt.sum fun i _ => by
        have hdu_i : HasDerivAt (fun s => partialDeriv i (u s) x) (partialDeriv i ut x) t :=
          (hasDerivAt_uncurry_fst (contDiff_uncurry_partialDeriv hu_smooth i) t x).congr_deriv
            ((hasDerivAt_uncurry_fst (contDiff_uncurry_partialDeriv hu_smooth i) t x).deriv.symm
              |>.trans (deriv_partialDeriv_comm hu_smooth i t x))
        have hdm_i : HasDerivAt (fun s => partialDeriv i (m s) x) (partialDeriv i mt x) t :=
          (hasDerivAt_uncurry_fst (contDiff_uncurry_partialDeriv hm_smooth i) t x).congr_deriv
            ((hasDerivAt_uncurry_fst (contDiff_uncurry_partialDeriv hm_smooth i) t x).deriv.symm
              |>.trans (deriv_partialDeriv_comm hm_smooth i t x))
        exact hdu_i.mul hdm_i
    have hE_d : HasDerivAt (fun s => E s x)
        (((∑ i : Fin d, partialDeriv i (H x) (du x) *
              deriv (fun s => partialDeriv i (u s) x) t) * m t x +
            H x (du x) * mt x) -
          deriv Φ (m t x) * mt x +
          ε * ∑ i : Fin d, (partialDeriv i ut x * partialDeriv i (m t) x +
            partialDeriv i (u t) x * partialDeriv i mt x)) t :=
      (((hH_d.mul hm_d).sub hΦ_d).add (hsum_d.const_mul ε))
    rw [hE_d.deriv]
    have hcomm_sum :
        (∑ i : Fin d, partialDeriv i (H x) (du x) *
            deriv (fun s => partialDeriv i (u s) x) t) * m t x =
          ∑ i : Fin d, (partialDeriv i (H x) (du x) * m t x) * partialDeriv i ut x := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [deriv_partialDeriv_comm hu_smooth i t x]
      ring
    rw [hcomm_sum, Finset.sum_add_distrib]
    ring
  have h1_cont : Continuous (fun x => (H x (du x) - deriv Φ (m t x)) * mt x) :=
    (((hH_smooth.comp (contDiff_id.prodMk hdu_sm)).sub
      ((contDiff_infty_iff_deriv.mp hΦ_smooth).2.comp hmt_slice)).mul hmt_sm).continuous
  have h2_cont : Continuous
      (fun x => ∑ i : Fin d, (partialDeriv i (H x) (du x) * m t x) * partialDeriv i ut x) :=
    (contDiff_fun_sum Finset.univ fun i _ =>
      ((hDpH_sm i).mul hmt_slice).mul (contDiff_partialDeriv hut_sm i)).continuous
  have h3_cont : Continuous
      (fun x => ε * ∑ i : Fin d, partialDeriv i ut x * partialDeriv i (m t) x) :=
    continuous_const.mul (contDiff_fun_sum Finset.univ fun i _ =>
      (contDiff_partialDeriv hut_sm i).mul (contDiff_partialDeriv hmt_slice i)).continuous
  have h4_cont : Continuous
      (fun x => ε * ∑ i : Fin d, partialDeriv i (u t) x * partialDeriv i mt x) :=
    continuous_const.mul (contDiff_fun_sum Finset.univ fun i _ =>
      (contDiff_partialDeriv hut_slice i).mul (contDiff_partialDeriv hmt_sm i)).continuous
  have hibp_flux :
      (∫ x in euclideanCell d,
        ∑ i : Fin d, (partialDeriv i (H x) (du x) * m t x) * partialDeriv i ut x) =
        -(∫ x in euclideanCell d,
          (∑ i : Fin d, partialDeriv i
            (fun y => partialDeriv i (H y) (du y) * m t y) x) * ut x) := by
    rw [cell_integral_sum Finset.univ (fun i _ =>
      (((hDpH_sm i).mul hmt_slice).mul (contDiff_partialDeriv hut_sm i)).continuous)]
    have hR : (fun x => (∑ i : Fin d, partialDeriv i
          (fun y => partialDeriv i (H y) (du y) * m t y) x) * ut x) =
        fun x => ∑ i : Fin d,
          partialDeriv i (fun y => partialDeriv i (H y) (du y) * m t y) x * ut x := by
      ext x; exact Finset.sum_mul _ _ _
    rw [hR, cell_integral_sum Finset.univ (fun i _ =>
      ((contDiff_partialDeriv ((hDpH_sm i).mul hmt_slice) i).mul hut_sm).continuous),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hflux_per : IsPeriodic (fun y => partialDeriv i (H y) (du y) * m t y) := by
      intro k y
      have h1 : partialDeriv i (H (y + WithLp.toLp 2 (fun j => (k j : ℝ))))
          (du (y + WithLp.toLp 2 (fun j => (k j : ℝ)))) =
          partialDeriv i (H y) (du y) := hDpH_per i k y
      dsimp only
      rw [h1, hm_per t ht k y]
    have hibp := periodic_cell_integration_by_parts
      ((hDpH_sm i).mul hmt_slice) hut_sm hflux_per hut_per i
    linarith
  have hibp_utm :
      (∫ x in euclideanCell d,
        ε * ∑ i : Fin d, partialDeriv i ut x * partialDeriv i (m t) x) =
        -(∫ x in euclideanCell d,
          (ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) * ut x) := by
    rw [integral_const_mul, cell_integral_sum Finset.univ (fun i _ =>
      ((contDiff_partialDeriv hut_sm i).mul (contDiff_partialDeriv hmt_slice i)).continuous)]
    have hR : (fun x => (ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) * ut x) =
        fun x => ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x * ut x := by
      ext x; rw [mul_assoc, Finset.sum_mul]
    rw [hR, integral_const_mul,
      cell_integral_sum Finset.univ (fun i _ =>
        ((contDiff_partialDeriv (contDiff_partialDeriv hmt_slice i) i).mul hut_sm).continuous)]
    have hsum_eq : (∑ i : Fin d,
        ∫ x in euclideanCell d, partialDeriv i ut x * partialDeriv i (m t) x) =
        -(∑ i : Fin d,
          ∫ x in euclideanCell d, partialDeriv i (partialDeriv i (m t)) x * ut x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hibp := periodic_cell_integration_by_parts hut_sm (contDiff_partialDeriv hmt_slice i)
        hut_per ((hm_per t ht).partialDeriv i) i
      have hc : (∫ x in euclideanCell d, ut x * partialDeriv i (partialDeriv i (m t)) x) =
          ∫ x in euclideanCell d, partialDeriv i (partialDeriv i (m t)) x * ut x :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
      linarith
    rw [hsum_eq, mul_neg]
  have hibp_umt :
      (∫ x in euclideanCell d,
        ε * ∑ i : Fin d, partialDeriv i (u t) x * partialDeriv i mt x) =
        -(∫ x in euclideanCell d,
          (ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) * mt x) := by
    rw [integral_const_mul, cell_integral_sum Finset.univ (fun i _ =>
      ((contDiff_partialDeriv hut_slice i).mul (contDiff_partialDeriv hmt_sm i)).continuous)]
    have hR : (fun x => (ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) * mt x) =
        fun x => ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x * mt x := by
      ext x; rw [mul_assoc, Finset.sum_mul]
    rw [hR, integral_const_mul,
      cell_integral_sum Finset.univ (fun i _ =>
        ((contDiff_partialDeriv (contDiff_partialDeriv hut_slice i) i).mul hmt_sm).continuous)]
    have hsum_eq : (∑ i : Fin d,
        ∫ x in euclideanCell d, partialDeriv i (u t) x * partialDeriv i mt x) =
        -(∑ i : Fin d,
          ∫ x in euclideanCell d, partialDeriv i (partialDeriv i (u t)) x * mt x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hibp := periodic_cell_integration_by_parts (contDiff_partialDeriv hut_slice i) hmt_sm
        ((hu_per t ht).partialDeriv i) hmt_per i
      linarith
    rw [hsum_eq, mul_neg]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    cell_integral_add (by exact (h1_cont.add h2_cont).add h3_cont) h4_cont,
    cell_integral_add (by exact h1_cont.add h2_cont) h3_cont,
    cell_integral_add h1_cont h2_cont,
    hibp_flux, hibp_utm, hibp_umt]
  have hfp_combine :
      -(∫ x in euclideanCell d,
          (∑ i : Fin d, partialDeriv i
            (fun y => partialDeriv i (H y) (du y) * m t y) x) * ut x) +
        -(∫ x in euclideanCell d,
          (ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) * ut x) =
        -(∫ x in euclideanCell d, ut x * mt x) := by
    have hadd :
        (∫ x in euclideanCell d,
          ((∑ i : Fin d, partialDeriv i
              (fun y => partialDeriv i (H y) (du y) * m t y) x) * ut x +
            (ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) * ut x)) =
          (∫ x in euclideanCell d,
            (∑ i : Fin d, partialDeriv i
              (fun y => partialDeriv i (H y) (du y) * m t y) x) * ut x) +
          ∫ x in euclideanCell d,
            (ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) * ut x :=
      cell_integral_add
        (((contDiff_fun_sum Finset.univ fun i _ =>
          contDiff_partialDeriv ((hDpH_sm i).mul hmt_slice) i).mul hut_sm).continuous)
        (((contDiff_const.mul (contDiff_fun_sum Finset.univ fun i _ =>
          contDiff_partialDeriv (contDiff_partialDeriv hmt_slice i) i)).mul hut_sm).continuous)
    have hcongr :
        (∫ x in euclideanCell d,
          ((∑ i : Fin d, partialDeriv i
              (fun y => partialDeriv i (H y) (du y) * m t y) x) * ut x +
            (ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) * ut x)) =
          ∫ x in euclideanCell d, ut x * mt x := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have hx := hfp t ht x
      dsimp only [mt, du] at hx ⊢
      have hmt_eq : (∑ i : Fin d, partialDeriv i
            (fun y => partialDeriv i (H y)
              (WithLp.toLp 2 fun j => partialDeriv j (u t) y) * m t y) x) +
          ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x =
          deriv (fun s => m s x) t := by linarith
      calc
        (∑ i : Fin d, partialDeriv i
            (fun y => partialDeriv i (H y)
              (WithLp.toLp 2 fun j => partialDeriv j (u t) y) * m t y) x) * ut x +
          (ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) * ut x
          = ((∑ i : Fin d, partialDeriv i
                (fun y => partialDeriv i (H y)
                  (WithLp.toLp 2 fun j => partialDeriv j (u t) y) * m t y) x) +
              ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) * ut x := by ring
        _ = deriv (fun s => m s x) t * ut x := by rw [hmt_eq]
        _ = ut x * deriv (fun s => m s x) t := mul_comm _ _
    linarith
  have hcombine_all :
      (∫ x in euclideanCell d, (H x (du x) - deriv Φ (m t x)) * mt x) +
        -(∫ x in euclideanCell d, ut x * mt x) +
        -(∫ x in euclideanCell d,
          (ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) * mt x) = 0 := by
    have hsub1 :
        (∫ x in euclideanCell d,
          ((H x (du x) - deriv Φ (m t x)) * mt x - ut x * mt x)) =
          (∫ x in euclideanCell d, (H x (du x) - deriv Φ (m t x)) * mt x) -
          ∫ x in euclideanCell d, ut x * mt x :=
      cell_integral_sub h1_cont (hut_sm.mul hmt_sm).continuous
    have hsub2 :
        (∫ x in euclideanCell d,
          (((H x (du x) - deriv Φ (m t x)) * mt x - ut x * mt x) -
            (ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) * mt x)) =
          (∫ x in euclideanCell d,
            ((H x (du x) - deriv Φ (m t x)) * mt x - ut x * mt x)) -
          ∫ x in euclideanCell d,
            (ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) * mt x :=
      cell_integral_sub
        (h1_cont.sub (hut_sm.mul hmt_sm).continuous)
        (((contDiff_const.mul (contDiff_fun_sum Finset.univ fun i _ =>
          contDiff_partialDeriv (contDiff_partialDeriv hut_slice i) i)).mul hmt_sm).continuous)
    have hzero_int :
        (∫ x in euclideanCell d,
          (((H x (du x) - deriv Φ (m t x)) * mt x - ut x * mt x) -
            (ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) * mt x)) = 0 := by
      have hcongr :
          (fun x => ((H x (du x) - deriv Φ (m t x)) * mt x - ut x * mt x) -
            (ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) * mt x) =
            fun _ => (0 : ℝ) := by
        ext x
        have hx := hhj t ht x
        dsimp only [ut, du] at hx ⊢
        have hhj_zero : (H x (WithLp.toLp 2 fun i => partialDeriv i (u t) x) -
            deriv Φ (m t x) - deriv (fun s => u s x) t -
            ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) = 0 := by linarith
        calc
          ((H x (WithLp.toLp 2 fun i => partialDeriv i (u t) x) - deriv Φ (m t x)) * mt x -
              deriv (fun s => u s x) t * mt x) -
            (ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) * mt x
            = (H x (WithLp.toLp 2 fun i => partialDeriv i (u t) x) -
                deriv Φ (m t x) - deriv (fun s => u s x) t -
                ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) * mt x := by ring
          _ = 0 * mt x := by rw [hhj_zero]
          _ = 0 := zero_mul _
      rw [hcongr, integral_zero]
    linarith
  linarith

end

end MFG.Potential
