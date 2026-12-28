/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusWeakDerivative

/-!
# Second-Order Energy Estimate for Time-Dependent Mean-Field Games

This file proves the periodic second-order energy estimate (Proposition 6.10, printed p. 65)
from Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016),
for classical solutions of the time-dependent mean-field game system `(6.2)`–`(6.3)` on the
unit torus modeled via periodic Euclidean lifts on `euclideanCell d`.

## Main result

* `MFG.TimeDependentExistence.timeDependent_second_order_energy_bound`: for fixed horizon `T > 0`
  and smooth periodic data `V, uT, m0` with `∫ m0 = 1`, there exists `C > 0` independent of
  `ε`, `F`, and `(u, m)` bounding `∫_0^T ∫_{(0,1]^d} (|D²u|² m + F'(m)|Dm|²) dx dt` by
  `C + C * ∫_{(0,1]^d} |u(0, x)| dx`.
-/

open MeasureTheory Set AnalysisBase.Domains
open scoped ContDiff

namespace MFG.TimeDependentExistence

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

private lemma partialDeriv_add {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun y => f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  unfold partialDeriv
  have h : HasFDerivAt (fun y => f y + g y) (fderiv ℝ f x + fderiv ℝ g x) x :=
    (hf.differentiable (by decide) x).hasFDerivAt.add
      (hg.differentiable (by decide) x).hasFDerivAt
  rw [h.fderiv]
  rfl

private lemma partialDeriv_sub {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun y => f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  unfold partialDeriv
  have h : HasFDerivAt (fun y => f y - g y) (fderiv ℝ f x - fderiv ℝ g x) x :=
    (hf.differentiable (by decide) x).hasFDerivAt.sub
      (hg.differentiable (by decide) x).hasFDerivAt
  rw [h.fderiv]
  rfl

private lemma partialDeriv_neg {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun y => -f y) x = -partialDeriv i f x := by
  unfold partialDeriv
  have h : HasFDerivAt (fun y => -f y) (-fderiv ℝ f x) x :=
    (hf.differentiable (by decide) x).hasFDerivAt.neg
  rw [h.fderiv]
  rfl

private lemma partialDeriv_const_mul {d : ℕ} (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun y => c * f y) x = c * partialDeriv i f x := by
  unfold partialDeriv
  have h : HasFDerivAt (fun y => c * f y) (c • fderiv ℝ f x) x :=
    (hf.differentiable (by decide) x).hasFDerivAt.const_mul c
  rw [h.fderiv]
  rfl

private lemma partialDeriv_mul {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun y => f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  unfold partialDeriv
  rw [fderiv_fun_mul (hf.differentiable (by decide) x) (hg.differentiable (by decide) x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma partialDeriv_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ j ∈ s, ContDiff ℝ ∞ (f j))
    (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun y => ∑ j ∈ s, f j y) x = ∑ j ∈ s, partialDeriv i (f j) x := by
  unfold partialDeriv
  have h : HasFDerivAt (fun y => ∑ j ∈ s, f j y) (∑ j ∈ s, fderiv ℝ (f j) x) x := by
    rw [show (fun y => ∑ j ∈ s, f j y) = ∑ j ∈ s, f j by ext y; simp]
    exact HasFDerivAt.sum fun j hj => ((hf j hj).differentiable (by decide) x).hasFDerivAt
  rw [h.fderiv, FunLike.coe_sum, Finset.sum_apply]

private lemma partialDeriv_comm {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
  have h1 : partialDeriv i (partialDeriv j f) x = fderiv ℝ (fderiv ℝ f) x ei ej := by
    unfold partialDeriv
    have hcomp : HasFDerivAt (fun y => fderiv ℝ f y ej)
        ((ContinuousLinearMap.apply ℝ ℝ ej).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ ej).hasFDerivAt.comp x
        (hf'.differentiable (by decide) x).hasFDerivAt
    rw [hcomp.fderiv]
    rfl
  have h2 : partialDeriv j (partialDeriv i f) x = fderiv ℝ (fderiv ℝ f) x ej ei := by
    unfold partialDeriv
    have hcomp : HasFDerivAt (fun y => fderiv ℝ f y ei)
        ((ContinuousLinearMap.apply ℝ ℝ ei).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ ei).hasFDerivAt.comp x
        (hf'.differentiable (by decide) x).hasFDerivAt
    rw [hcomp.fderiv]
    rfl
  rw [h1, h2]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) ei ej

private def laplacian {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, partialDeriv i (partialDeriv i f) x

private lemma contDiff_laplacian {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (laplacian f) :=
  contDiff_fun_sum Finset.univ fun i _ => contDiff_partialDeriv (contDiff_partialDeriv hf i) i

private lemma isPeriodic_laplacian {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfp : IsPeriodic f) : IsPeriodic (laplacian f) := by
  intro k x
  unfold laplacian
  exact Finset.sum_congr rfl fun i _ => ((hfp.partialDeriv i).partialDeriv i) k x

private lemma laplacian_add {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : EuclideanSpace ℝ (Fin d)) :
    laplacian (fun y => f y + g y) x = laplacian f x + laplacian g x := by
  unfold laplacian
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : partialDeriv i (fun y => f y + g y) =
      fun y => partialDeriv i f y + partialDeriv i g y :=
    funext (partialDeriv_add hf hg i)
  rw [h1, partialDeriv_add (contDiff_partialDeriv hf i) (contDiff_partialDeriv hg i) i]

private lemma laplacian_sub {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : EuclideanSpace ℝ (Fin d)) :
    laplacian (fun y => f y - g y) x = laplacian f x - laplacian g x := by
  unfold laplacian
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : partialDeriv i (fun y => f y - g y) =
      fun y => partialDeriv i f y - partialDeriv i g y :=
    funext (partialDeriv_sub hf hg i)
  rw [h1, partialDeriv_sub (contDiff_partialDeriv hf i) (contDiff_partialDeriv hg i) i]

private lemma laplacian_neg {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : EuclideanSpace ℝ (Fin d)) :
    laplacian (fun y => -f y) x = -laplacian f x := by
  unfold laplacian
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : partialDeriv i (fun y => -f y) = fun y => -partialDeriv i f y :=
    funext (partialDeriv_neg hf i)
  rw [h1, partialDeriv_neg (contDiff_partialDeriv hf i) i]

private lemma laplacian_const_mul {d : ℕ} (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : EuclideanSpace ℝ (Fin d)) :
    laplacian (fun y => c * f y) x = c * laplacian f x := by
  unfold laplacian
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : partialDeriv i (fun y => c * f y) = fun y => c * partialDeriv i f y :=
    funext (partialDeriv_const_mul c hf i)
  rw [h1, partialDeriv_const_mul c (contDiff_partialDeriv hf i) i]

private lemma laplacian_grad_sq_div_two {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : EuclideanSpace ℝ (Fin d)) :
    laplacian (fun y => (∑ j : Fin d, partialDeriv j f y ^ 2) / 2) x =
      (∑ i : Fin d, ∑ j : Fin d, partialDeriv i (partialDeriv j f) x ^ 2) +
        ∑ j : Fin d, partialDeriv j f x * partialDeriv j (laplacian f) x := by
  have hfirst : ∀ i : Fin d,
      partialDeriv i (fun y => (∑ j : Fin d, partialDeriv j f y ^ 2) / 2) =
        fun y => ∑ j : Fin d, partialDeriv j f y * partialDeriv i (partialDeriv j f) y := by
    intro i
    ext y
    have hdiv : (fun z => (∑ j : Fin d, partialDeriv j f z ^ 2) / 2) =
        fun z => (1 / 2 : ℝ) * ∑ j : Fin d, (partialDeriv j f z * partialDeriv j f z) := by
      ext z; simp [sq]; ring
    rw [hdiv, partialDeriv_const_mul (1 / 2) (contDiff_fun_sum Finset.univ fun j _ =>
      (contDiff_partialDeriv hf j).mul (contDiff_partialDeriv hf j)) i y]
    rw [partialDeriv_sum Finset.univ (fun j _ =>
      (contDiff_partialDeriv hf j).mul (contDiff_partialDeriv hf j)) i y]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [partialDeriv_mul (contDiff_partialDeriv hf j) (contDiff_partialDeriv hf j) i y]
    ring
  unfold laplacian
  have hstep : ∀ i : Fin d,
      partialDeriv i (partialDeriv i (fun y => (∑ j : Fin d, partialDeriv j f y ^ 2) / 2)) x =
        (∑ j : Fin d, partialDeriv i (partialDeriv j f) x ^ 2) +
          ∑ j : Fin d, partialDeriv j f x *
            partialDeriv j (partialDeriv i (partialDeriv i f)) x := by
    intro i
    rw [hfirst i, partialDeriv_sum Finset.univ (fun j _ =>
      (contDiff_partialDeriv hf j).mul
        (contDiff_partialDeriv (contDiff_partialDeriv hf j) i)) i x]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [partialDeriv_mul (contDiff_partialDeriv hf j)
      (contDiff_partialDeriv (contDiff_partialDeriv hf j) i) i x]
    have hcomm1 : partialDeriv i (partialDeriv j f) = partialDeriv j (partialDeriv i f) :=
      funext (partialDeriv_comm hf i j)
    have hcomm2 : partialDeriv i (partialDeriv i (partialDeriv j f)) x =
        partialDeriv j (partialDeriv i (partialDeriv i f)) x := by
      rw [hcomm1, partialDeriv_comm (contDiff_partialDeriv hf i) i j x]
    rw [hcomm2]
    ring
  simp_rw [hstep]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, partialDeriv_sum Finset.univ
    (fun i _ => contDiff_partialDeriv (contDiff_partialDeriv hf i) i) j x]

private lemma laplacian_comp_pos {d : ℕ} {F : ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (Ioi 0))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ ∞ g) (hg_pos : ∀ y, 0 < g y)
    (x : EuclideanSpace ℝ (Fin d)) :
    laplacian (fun y => F (g y)) x =
      ∑ i : Fin d, partialDeriv i (fun y => deriv F (g y) * partialDeriv i g y) x := by
  have hF_diff : DifferentiableOn ℝ F (Ioi 0) :=
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hF).1
  have hfirst : ∀ i : Fin d,
      partialDeriv i (fun y => F (g y)) =
        fun y => deriv F (g y) * partialDeriv i g y := by
    intro i
    ext y
    unfold partialDeriv
    have hFy : HasDerivAt F (deriv F (g y)) (g y) :=
      (hF_diff.differentiableAt (isOpen_Ioi.mem_nhds (hg_pos y))).hasDerivAt
    have hgy : HasFDerivAt g (fderiv ℝ g y) y := (hg.differentiable (by decide) y).hasFDerivAt
    have hcomp : HasFDerivAt (fun z => F (g z))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv F (g y))).comp (fderiv ℝ g y)) y :=
      hFy.hasFDerivAt.comp y hgy
    rw [hcomp.fderiv]
    simp [mul_comm]
  unfold laplacian
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hfirst i]

private lemma integral_mul_laplacian_eq {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfp : IsPeriodic f) (hgp : IsPeriodic g) :
    (∫ x in euclideanCell d, f x * laplacian g x) =
      ∫ x in euclideanCell d, laplacian f x * g x := by
  unfold laplacian
  have hL : (fun x => f x * ∑ i : Fin d, partialDeriv i (partialDeriv i g) x) =
      fun x => ∑ i : Fin d, f x * partialDeriv i (partialDeriv i g) x := by
    ext x; exact Finset.mul_sum _ _ _
  have hR : (fun x => (∑ i : Fin d, partialDeriv i (partialDeriv i f) x) * g x) =
      fun x => ∑ i : Fin d, partialDeriv i (partialDeriv i f) x * g x := by
    ext x; exact Finset.sum_mul _ _ _
  rw [hL, hR,
    cell_integral_sum Finset.univ (fun i _ =>
      (hf.mul (contDiff_partialDeriv (contDiff_partialDeriv hg i) i)).continuous),
    cell_integral_sum Finset.univ (fun i _ =>
      ((contDiff_partialDeriv (contDiff_partialDeriv hf i) i).mul hg).continuous)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := periodic_cell_integration_by_parts (contDiff_partialDeriv hg i) hf
    (hgp.partialDeriv i) hfp i
  have h2 := periodic_cell_integration_by_parts (contDiff_partialDeriv hf i) hg
    (hfp.partialDeriv i) hgp i
  have hc1 : (∫ x in euclideanCell d, f x * partialDeriv i (partialDeriv i g) x) =
      ∫ x in euclideanCell d, partialDeriv i (partialDeriv i g) x * f x :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  have hc2 : (∫ x in euclideanCell d, partialDeriv i g x * partialDeriv i f x) =
      ∫ x in euclideanCell d, partialDeriv i f x * partialDeriv i g x :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  linarith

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

private lemma partialDeriv_eq_fderiv_uncurry {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (i : Fin d) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (u t) x =
      fderiv ℝ (Function.uncurry u) (t, x) (0, EuclideanSpace.single i 1) := by
  unfold partialDeriv
  have hinr : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => (t, y))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hcomp : HasFDerivAt (u t)
      ((fderiv ℝ (Function.uncurry u) (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) x :=
    ((hu.differentiable (by decide) (t, x)).hasFDerivAt).comp x hinr
  rw [hcomp.fderiv]
  rfl

private lemma contDiff_uncurry_partialDeriv {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (i : Fin d) :
    ContDiff ℝ ∞ (Function.uncurry fun t x => partialDeriv i (u t) x) := by
  have heq : (Function.uncurry fun t x => partialDeriv i (u t) x) =
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))) ∘
        fderiv ℝ (Function.uncurry u) := by
    ext ⟨t, x⟩
    exact partialDeriv_eq_fderiv_uncurry hu i t x
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp (contDiff_infty_iff_fderiv.mp hu).2

private lemma contDiff_uncurry_laplacian {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) :
    ContDiff ℝ ∞ (Function.uncurry fun t x => laplacian (u t) x) := by
  have heq : (Function.uncurry fun t x => laplacian (u t) x) =
      fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        ∑ i : Fin d, partialDeriv i (partialDeriv i (u p.1)) p.2 := by
    ext ⟨t, x⟩; rfl
  rw [heq]
  exact contDiff_fun_sum Finset.univ fun i _ =>
    contDiff_uncurry_partialDeriv (contDiff_uncurry_partialDeriv hu i) i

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

private lemma deriv_laplacian_comm {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s => laplacian (u s) x) t =
      laplacian (fun y => deriv (fun s => u s y) t) x := by
  unfold laplacian
  have hsum : HasDerivAt (fun s => ∑ i : Fin d, partialDeriv i (partialDeriv i (u s)) x)
      (∑ i : Fin d, deriv (fun s => partialDeriv i (partialDeriv i (u s)) x) t) t := by
    rw [show (fun s => ∑ i : Fin d, partialDeriv i (partialDeriv i (u s)) x) =
        ∑ i ∈ (Finset.univ : Finset (Fin d)),
          fun s => partialDeriv i (partialDeriv i (u s)) x by ext s; simp]
    exact HasDerivAt.sum fun i _ =>
      (hasDerivAt_uncurry_fst
        (contDiff_uncurry_partialDeriv (contDiff_uncurry_partialDeriv hu i) i) t x).congr_deriv
        (hasDerivAt_uncurry_fst
          (contDiff_uncurry_partialDeriv (contDiff_uncurry_partialDeriv hu i) i) t x).deriv.symm
  rw [hsum.deriv]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [deriv_partialDeriv_comm (contDiff_uncurry_partialDeriv hu i) i t x]
  have hinner : (fun y => deriv (fun s => partialDeriv i (u s) y) t) =
      partialDeriv i (fun y => deriv (fun s => u s y) t) :=
    funext fun y => deriv_partialDeriv_comm hu i t y
  rw [hinner]

private lemma hasDerivAt_cell_integral {d : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hΦ : ContDiff ℝ ∞ (Function.uncurry Φ)) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in euclideanCell d, Φ s x)
      (∫ x in euclideanCell d, deriv (fun s => Φ s x) t) t := by
  let Φ' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x => deriv (fun r => Φ r x) s
  have hΦ' : ContDiff ℝ ∞ (Function.uncurry Φ') := contDiff_uncurry_timeDeriv hΦ
  let Kt : Set ℝ := Icc (t - 1) (t + 1)
  let Kx : Set (EuclideanSpace ℝ (Fin d)) :=
    (WithLp.toLp 2) '' Set.pi Set.univ (fun _ : Fin d => Icc (0 : ℝ) 1)
  have hK : IsCompact (Kt ×ˢ Kx) :=
    isCompact_Icc.prod
      ((isCompact_univ_pi fun _ => isCompact_Icc).image
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous)
  obtain ⟨M, hM⟩ := hK.bddAbove_image hΦ'.continuous.norm.continuousOn
  have hbound : ∀ x ∈ euclideanCell d, ∀ s ∈ Metric.ball t 1, ‖Φ' s x‖ ≤ M := by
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
    (F := Φ) (F' := Φ') (bound := fun _ => M)
    (Metric.ball_mem_nhds t zero_lt_one)
    (Filter.Eventually.of_forall fun s =>
      (contDiff_slice hΦ s).continuous.aestronglyMeasurable)
    (integrableOn_euclideanCell (contDiff_slice hΦ t).continuous)
    (contDiff_slice hΦ' t).continuous.aestronglyMeasurable
    ((ae_restrict_mem (measurableSet_euclideanCell d)).mono fun x hx s hs => hbound x hx s hs)
    (integrableOn_euclideanCell continuous_const)
    (Filter.Eventually.of_forall fun x s _ =>
      (hasDerivAt_uncurry_fst hΦ s x).congr_deriv
        (hasDerivAt_uncurry_fst hΦ s x).deriv.symm)).2

private lemma continuous_cell_integral {d : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hΦ : ContDiff ℝ ∞ (Function.uncurry Φ)) :
    Continuous (fun s => ∫ x in euclideanCell d, Φ s x) :=
  Differentiable.continuous fun s => (hasDerivAt_cell_integral Φ hΦ s).differentiableAt

private lemma mass_conservation {d : ℕ} {T ε : ℝ}
    {u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_smooth : ContDiff ℝ ∞ (Function.uncurry u))
    (hm_smooth : ContDiff ℝ ∞ (Function.uncurry m))
    (hu_per : ∀ t ∈ Icc 0 T, IsPeriodic (u t))
    (hm_per : ∀ t ∈ Icc 0 T, IsPeriodic (m t))
    (hfp : ∀ t ∈ Icc 0 T, ∀ x,
      deriv (fun s => m s x) t -
          ε * (∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) -
        (∑ i : Fin d, partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x) = 0)
    {m0 : SmoothPeriodic d} (hm_init : ∀ x, m 0 x = m0 x)
    (hm0_mass : (∫ x in euclideanCell d, m0 x) = 1)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x in euclideanCell d, m t x) = 1 := by
  have hderiv_zero : ∀ s ∈ Icc 0 T,
      HasDerivAt (fun r => ∫ x in euclideanCell d, m r x) 0 s := by
    intro s hs
    have hd := hasDerivAt_cell_integral m hm_smooth s
    have hint_zero : (∫ x in euclideanCell d, deriv (fun r => m r x) s) = 0 := by
      have heq : (fun x => deriv (fun r => m r x) s) =
          fun x => ε * (∑ i : Fin d, partialDeriv i (partialDeriv i (m s)) x) +
            ∑ i : Fin d, partialDeriv i (fun y => m s y * partialDeriv i (u s) y) x := by
        ext x
        linarith [hfp s hs x]
      rw [heq]
      have h1 : (∫ x in euclideanCell d,
          ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (m s)) x) = 0 := by
        rw [integral_const_mul,
          cell_integral_sum Finset.univ (fun i _ =>
            (contDiff_partialDeriv (contDiff_partialDeriv (contDiff_slice hm_smooth s) i)
              i).continuous)]
        simp [integral_partialDeriv_eq_zero
          (contDiff_partialDeriv (contDiff_slice hm_smooth s) _) ((hm_per s hs).partialDeriv _)]
      have h2 : (∫ x in euclideanCell d,
          ∑ i : Fin d, partialDeriv i (fun y => m s y * partialDeriv i (u s) y) x) = 0 := by
        rw [cell_integral_sum Finset.univ (fun i _ =>
          (contDiff_partialDeriv ((contDiff_slice hm_smooth s).mul
            (contDiff_partialDeriv (contDiff_slice hu_smooth s) i)) i).continuous)]
        refine Finset.sum_eq_zero fun i _ => integral_partialDeriv_eq_zero
          ((contDiff_slice hm_smooth s).mul
            (contDiff_partialDeriv (contDiff_slice hu_smooth s) i)) ?_ i
        intro k x
        dsimp only
        rw [hm_per s hs k x, ((hu_per s hs).partialDeriv i) k x]
      rw [cell_integral_add
        (by exact continuous_const.mul (contDiff_laplacian (contDiff_slice hm_smooth s)).continuous)
        (contDiff_fun_sum Finset.univ fun i _ =>
          contDiff_partialDeriv ((contDiff_slice hm_smooth s).mul
            (contDiff_partialDeriv (contDiff_slice hu_smooth s) i)) i).continuous,
        h1, h2, add_zero]
    rwa [hint_zero] at hd
  have hsub : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hderiv_zero s (hsub hs)) (continuous_const.intervalIntegrable 0 t)
  simp only [intervalIntegral.integral_zero] at hftc
  have h0 : (∫ x in euclideanCell d, m 0 x) = 1 := by
    rw [show m 0 = m0 from funext hm_init]
    exact hm0_mass
  linarith

/-- **Second-order energy estimate for time-dependent mean-field games** (`GPV`, Proposition 6.10,
printed p. 65, for classical solutions of `(6.2)`–`(6.3)` on printed p. 61).

For horizon `T > 0` and smooth `ℤ^d`-periodic data `V`, `uT`, `m0` with `∫ m0 = 1`, there exists
a constant `C > 0` independent of `ε`, `F`, and the classical solution `(u, m)` such that
`∫_0^T ∫_{(0,1]^d} (|D²u|² m + F'(m) |Dm|²) dx dt ≤ C + C * ∫_{(0,1]^d} |u(0, x)| dx`.

Following page 61 of the source, classical solutions and periodic data are modeled as `C^∞`
(`SmoothPeriodic d`), and the local coupling `F` is assumed `C^∞` on `(0, ∞)` (`Ioi 0`), while the
constant `C` constructed in the proof depends only on uniform bounds for `ΔV`, `ΔuT`, and `Δm0`.
Neither `ε ≥ 0` nor `F' ≥ 0` is needed for the identity and bound, so those sign assumptions are
omitted. -/
theorem timeDependent_second_order_energy_bound {d : ℕ} {T : ℝ} (hT : 0 < T)
    (V uT m0 : SmoothPeriodic d)
    (hm0_mass : (∫ x in euclideanCell d, m0 x) = 1) :
    ∃ C > 0, ∀ (ε : ℝ) (F : ℝ → ℝ) (u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiffOn ℝ ∞ F (Ioi 0) →
      ContDiff ℝ ∞ (Function.uncurry u) →
      ContDiff ℝ ∞ (Function.uncurry m) →
      (∀ t ∈ Icc 0 T, IsPeriodic (u t)) →
      (∀ t ∈ Icc 0 T, IsPeriodic (m t)) →
      (∀ t ∈ Icc 0 T, ∀ x, 0 < m t x) →
      (∀ t ∈ Icc 0 T, ∀ x,
        -deriv (fun s => u s x) t -
            ε * (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) +
          (∑ i : Fin d, partialDeriv i (u t) x ^ 2) / 2 + V x = F (m t x)) →
      (∀ t ∈ Icc 0 T, ∀ x,
        deriv (fun s => m s x) t -
            ε * (∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) -
          (∑ i : Fin d, partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x) = 0) →
      (∀ x, u T x = uT x) →
      (∀ x, m 0 x = m0 x) →
      ∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
          ((∑ i : Fin d, ∑ j : Fin d, partialDeriv i (partialDeriv j (u t)) x ^ 2) * m t x +
            deriv F (m t x) * (∑ i : Fin d, partialDeriv i (m t) x ^ 2)) ≤
        C + C * ∫ x in euclideanCell d, |u 0 x| := by
  obtain ⟨MV0, hMV0⟩ := continuous_boundedOn_cell (contDiff_laplacian V.smooth).continuous
  obtain ⟨MuT0, hMuT0⟩ := continuous_boundedOn_cell (contDiff_laplacian uT.smooth).continuous
  obtain ⟨Mm00, hMm00⟩ := continuous_boundedOn_cell (contDiff_laplacian m0.smooth).continuous
  let MV : ℝ := max MV0 0
  let MuT : ℝ := max MuT0 0
  let Mm0 : ℝ := max Mm00 0
  let C : ℝ := max 1 (max (T * MV + MuT) Mm0)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  refine ⟨C, hC_pos, ?_⟩
  intro ε F u m hF_smooth hu_smooth hm_smooth hu_per hm_per hm_pos hhj hfp hu_term hm_init
  let Ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x => m s x * laplacian (u s) x
  have hΨ_smooth : ContDiff ℝ ∞ (Function.uncurry Ψ) :=
    hm_smooth.mul (contDiff_uncurry_laplacian hu_smooth)
  let ψ : ℝ → ℝ := fun s => ∫ x in euclideanCell d, Ψ s x
  let ψ' : ℝ → ℝ := fun s => ∫ x in euclideanCell d, deriv (fun r => Ψ r x) s
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s := hasDerivAt_cell_integral Ψ hΨ_smooth
  have hψ'_cont : Continuous ψ' :=
    continuous_cell_integral _ (contDiff_uncurry_timeDeriv hΨ_smooth)
  let G : ℝ → ℝ := fun t => ∫ x in euclideanCell d,
    ((∑ i : Fin d, ∑ j : Fin d, partialDeriv i (partialDeriv j (u t)) x ^ 2) * m t x +
      deriv F (m t x) * (∑ i : Fin d, partialDeriv i (m t) x ^ 2))
  let vTerm : ℝ → ℝ := fun t => -(∫ x in euclideanCell d, laplacian V x * m t x)
  have hvTerm_cont : Continuous vTerm := by
    refine Continuous.neg ?_
    exact continuous_cell_integral (fun s x => laplacian V x * m s x)
      (((contDiff_laplacian V.smooth).comp contDiff_snd).mul hm_smooth)
  have hG_eq : ∀ t ∈ Icc 0 T, G t = vTerm t + ψ' t := by
    intro t ht
    have hut : ContDiff ℝ ∞ (u t) := contDiff_slice hu_smooth t
    have hmt : ContDiff ℝ ∞ (m t) := contDiff_slice hm_smooth t
    have hut_t : ContDiff ℝ ∞ (fun y => deriv (fun s => u s y) t) :=
      contDiff_slice (contDiff_uncurry_timeDeriv hu_smooth) t
    have hF'_smooth : ContDiffOn ℝ ∞ (deriv F) (Ioi 0) :=
      ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hF_smooth).2
    have hF'm : ContDiff ℝ ∞ (fun y => deriv F (m t y)) :=
      hF'_smooth.comp_contDiff hmt (hm_pos t ht)
    have hlap_hj : ∀ x,
        -deriv (fun s => laplacian (u s) x) t - ε * laplacian (laplacian (u t)) x +
          ((∑ i : Fin d, ∑ j : Fin d, partialDeriv i (partialDeriv j (u t)) x ^ 2) +
            ∑ i : Fin d, partialDeriv i (u t) x * partialDeriv i (laplacian (u t)) x) +
          laplacian V x =
        ∑ i : Fin d, partialDeriv i (fun y => deriv F (m t y) * partialDeriv i (m t) y) x := by
      intro x
      have hfun_eq : (fun y => -deriv (fun s => u s y) t - ε * laplacian (u t) y +
          (∑ i : Fin d, partialDeriv i (u t) y ^ 2) / 2 + V y) =
          (fun y => F (m t y)) := funext (hhj t ht)
      have hlap := congrArg (fun g => laplacian g x) hfun_eq
      have hgrad_sm : ContDiff ℝ ∞ (fun y => (∑ i : Fin d, partialDeriv i (u t) y ^ 2) / 2) := by
        have hsq : ContDiff ℝ ∞ (fun y => ∑ i : Fin d, partialDeriv i (u t) y ^ 2) :=
          contDiff_fun_sum Finset.univ fun i _ => (contDiff_partialDeriv hut i).pow 2
        exact hsq.div_const 2
      have h1 : ContDiff ℝ ∞ (fun y => -deriv (fun s => u s y) t - ε * laplacian (u t) y) :=
        hut_t.neg.sub (contDiff_const.mul (contDiff_laplacian hut))
      have h2 : ContDiff ℝ ∞ (fun y => -deriv (fun s => u s y) t - ε * laplacian (u t) y +
          (∑ i : Fin d, partialDeriv i (u t) y ^ 2) / 2) := h1.add hgrad_sm
      rw [laplacian_add h2 V.smooth x, laplacian_add h1 hgrad_sm x,
        laplacian_sub hut_t.neg (contDiff_const.mul (contDiff_laplacian hut)) x,
        laplacian_neg hut_t x, laplacian_const_mul ε (contDiff_laplacian hut) x,
        ← deriv_laplacian_comm hu_smooth t x, laplacian_grad_sq_div_two hut x,
        laplacian_comp_pos hF_smooth hmt (hm_pos t ht) x] at hlap
      exact hlap
    have hpt : ∀ x,
        (∑ i : Fin d, ∑ j : Fin d, partialDeriv i (partialDeriv j (u t)) x ^ 2) * m t x +
          deriv F (m t x) * (∑ i : Fin d, partialDeriv i (m t) x ^ 2) =
        m t x * deriv (fun s => laplacian (u s) x) t +
          ε * (m t x * laplacian (laplacian (u t)) x) -
          (∑ i : Fin d, (m t x * partialDeriv i (u t) x) * partialDeriv i (laplacian (u t)) x) -
          laplacian V x * m t x +
          ∑ i : Fin d, (partialDeriv i
            (fun y => deriv F (m t y) * partialDeriv i (m t) y) x * m t x +
            deriv F (m t x) * partialDeriv i (m t) x ^ 2) := by
      intro x
      have hx := hlap_hj x
      have hmul_x := congrArg (fun r => r * m t x) hx
      have hs1 : (∑ i : Fin d, partialDeriv i (u t) x * partialDeriv i (laplacian (u t)) x) *
          m t x = ∑ i : Fin d,
            (m t x * partialDeriv i (u t) x) * partialDeriv i (laplacian (u t)) x := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hs2 : (∑ i : Fin d, partialDeriv i
            (fun y => deriv F (m t y) * partialDeriv i (m t) y) x) * m t x +
          deriv F (m t x) * (∑ i : Fin d, partialDeriv i (m t) x ^ 2) =
          ∑ i : Fin d, (partialDeriv i
            (fun y => deriv F (m t y) * partialDeriv i (m t) y) x * m t x +
            deriv F (m t x) * partialDeriv i (m t) x ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      linarith
    have hF_ibp : (∫ x in euclideanCell d,
        ∑ i : Fin d, (partialDeriv i
          (fun y => deriv F (m t y) * partialDeriv i (m t) y) x * m t x +
          deriv F (m t x) * partialDeriv i (m t) x ^ 2)) = 0 := by
      rw [cell_integral_sum Finset.univ (fun i _ =>
        (((contDiff_partialDeriv (hF'm.mul (contDiff_partialDeriv hmt i)) i).mul hmt).add
          (hF'm.mul ((contDiff_partialDeriv hmt i).pow 2))).continuous)]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hper_flux : IsPeriodic (fun y => deriv F (m t y) * partialDeriv i (m t) y) := by
        intro k x
        dsimp only
        rw [hm_per t ht k x, ((hm_per t ht).partialDeriv i) k x]
      have hibp := periodic_cell_integration_by_parts
        (hF'm.mul (contDiff_partialDeriv hmt i)) hmt hper_flux (hm_per t ht) i
      rw [cell_integral_add
        ((contDiff_partialDeriv (hF'm.mul (contDiff_partialDeriv hmt i)) i).mul hmt).continuous
        (hF'm.mul ((contDiff_partialDeriv hmt i).pow 2)).continuous]
      have hsq : (∫ x in euclideanCell d, deriv F (m t x) * partialDeriv i (m t) x ^ 2) =
          ∫ x in euclideanCell d,
            (deriv F (m t x) * partialDeriv i (m t) x) * partialDeriv i (m t) x :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
      linarith
    have hdiff_ibp : (∫ x in euclideanCell d, ε * (m t x * laplacian (laplacian (u t)) x)) =
        ∫ x in euclideanCell d, (ε * laplacian (m t) x) * laplacian (u t) x := by
      rw [integral_const_mul,
        integral_mul_laplacian_eq hmt (contDiff_laplacian hut) (hm_per t ht)
          (isPeriodic_laplacian (hu_per t ht)),
        ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    have hdrift_ibp : -(∫ x in euclideanCell d,
        ∑ i : Fin d, (m t x * partialDeriv i (u t) x) * partialDeriv i (laplacian (u t)) x) =
        ∫ x in euclideanCell d,
          (∑ i : Fin d, partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x) *
            laplacian (u t) x := by
      rw [cell_integral_sum Finset.univ (fun i _ =>
        ((hmt.mul (contDiff_partialDeriv hut i)).mul
          (contDiff_partialDeriv (contDiff_laplacian hut) i)).continuous),
        ← Finset.sum_neg_distrib]
      have hR_sum : (fun x => (∑ i : Fin d, partialDeriv i
            (fun y => m t y * partialDeriv i (u t) y) x) * laplacian (u t) x) =
          fun x => ∑ i : Fin d, partialDeriv i
            (fun y => m t y * partialDeriv i (u t) y) x * laplacian (u t) x := by
        ext x; exact Finset.sum_mul _ _ _
      rw [hR_sum, cell_integral_sum Finset.univ (fun i _ =>
        ((contDiff_partialDeriv (hmt.mul (contDiff_partialDeriv hut i)) i).mul
          (contDiff_laplacian hut)).continuous)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hper_mu : IsPeriodic (fun y => m t y * partialDeriv i (u t) y) := by
        intro k x
        dsimp only
        rw [hm_per t ht k x, ((hu_per t ht).partialDeriv i) k x]
      have hibp := periodic_cell_integration_by_parts
        (hmt.mul (contDiff_partialDeriv hut i)) (contDiff_laplacian hut)
        hper_mu (isPeriodic_laplacian (hu_per t ht)) i
      have hcomm : (∫ x in euclideanCell d,
          (m t x * partialDeriv i (u t) x) * partialDeriv i (laplacian (u t)) x) =
          ∫ x in euclideanCell d,
            (fun y => m t y * partialDeriv i (u t) y) x *
              partialDeriv i (laplacian (u t)) x := rfl
      linarith
    have hψ'_t : ψ' t = ∫ x in euclideanCell d,
        (deriv (fun s => m s x) t * laplacian (u t) x +
          m t x * deriv (fun s => laplacian (u s) x) t) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have hm_d := (hasDerivAt_uncurry_fst hm_smooth t x).congr_deriv
        (hasDerivAt_uncurry_fst hm_smooth t x).deriv.symm
      have hlu_d := (hasDerivAt_uncurry_fst (contDiff_uncurry_laplacian hu_smooth) t x).congr_deriv
        (hasDerivAt_uncurry_fst (contDiff_uncurry_laplacian hu_smooth) t x).deriv.symm
      exact (hm_d.mul hlu_d).deriv
    have hA_cont : Continuous (fun x => m t x * deriv (fun s => laplacian (u s) x) t) :=
      hmt.continuous.mul
        (contDiff_slice (contDiff_uncurry_timeDeriv (contDiff_uncurry_laplacian hu_smooth))
          t).continuous
    have hB_cont : Continuous (fun x => ε * (m t x * laplacian (laplacian (u t)) x)) :=
      continuous_const.mul (hmt.continuous.mul
        (contDiff_laplacian (contDiff_laplacian hut)).continuous)
    have hC_cont : Continuous (fun x =>
        ∑ i : Fin d, (m t x * partialDeriv i (u t) x) * partialDeriv i (laplacian (u t)) x) :=
      (contDiff_fun_sum Finset.univ fun i _ =>
        (hmt.mul (contDiff_partialDeriv hut i)).mul
          (contDiff_partialDeriv (contDiff_laplacian hut) i)).continuous
    have hD_cont : Continuous (fun x => laplacian V x * m t x) :=
      (contDiff_laplacian V.smooth).continuous.mul hmt.continuous
    have hE_cont : Continuous (fun x => ∑ i : Fin d, (partialDeriv i
        (fun y => deriv F (m t y) * partialDeriv i (m t) y) x * m t x +
        deriv F (m t x) * partialDeriv i (m t) x ^ 2)) :=
      (contDiff_fun_sum Finset.univ fun i _ =>
        ((contDiff_partialDeriv (hF'm.mul (contDiff_partialDeriv hmt i)) i).mul hmt).add
          (hF'm.mul ((contDiff_partialDeriv hmt i).pow 2))).continuous
    have hG_split : G t =
        (∫ x in euclideanCell d, m t x * deriv (fun s => laplacian (u s) x) t) +
          (∫ x in euclideanCell d, ε * (m t x * laplacian (laplacian (u t)) x)) -
          (∫ x in euclideanCell d,
            ∑ i : Fin d, (m t x * partialDeriv i (u t) x) *
              partialDeriv i (laplacian (u t)) x) -
          (∫ x in euclideanCell d, laplacian V x * m t x) +
          (∫ x in euclideanCell d, ∑ i : Fin d, (partialDeriv i
            (fun y => deriv F (m t y) * partialDeriv i (m t) y) x * m t x +
            deriv F (m t x) * partialDeriv i (m t) x ^ 2)) := by
      unfold G
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
        cell_integral_add (by exact ((hA_cont.add hB_cont).sub hC_cont).sub hD_cont) hE_cont,
        cell_integral_sub (by exact (hA_cont.add hB_cont).sub hC_cont) hD_cont,
        cell_integral_sub (by exact hA_cont.add hB_cont) hC_cont,
        cell_integral_add hA_cont hB_cont]
    rw [hG_split, hF_ibp, add_zero, hdiff_ibp]
    have hfp_int :
        (∫ x in euclideanCell d, (ε * laplacian (m t) x) * laplacian (u t) x) +
          (∫ x in euclideanCell d,
            (∑ i : Fin d, partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x) *
              laplacian (u t) x) =
          ∫ x in euclideanCell d, deriv (fun s => m s x) t * laplacian (u t) x := by
      rw [← cell_integral_add
        ((contDiff_const.mul (contDiff_laplacian hmt)).mul (contDiff_laplacian hut)).continuous
        ((contDiff_fun_sum Finset.univ fun i _ =>
          contDiff_partialDeriv (hmt.mul (contDiff_partialDeriv hut i)) i).mul
            (contDiff_laplacian hut)).continuous]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have hx := hfp t ht x
      unfold laplacian at *
      linarith [show (ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x +
            ∑ i : Fin d, partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x) *
          (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) =
          deriv (fun s => m s x) t * (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) by
        rw [show ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x +
            ∑ i : Fin d, partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x =
            deriv (fun s => m s x) t by linarith]]
    have hψ'_split : ψ' t =
        (∫ x in euclideanCell d, deriv (fun s => m s x) t * laplacian (u t) x) +
          (∫ x in euclideanCell d, m t x * deriv (fun s => laplacian (u s) x) t) := by
      rw [hψ'_t, cell_integral_add
        ((contDiff_slice (contDiff_uncurry_timeDeriv hm_smooth) t).mul
          (contDiff_laplacian hut)).continuous
        hA_cont]
    unfold vTerm
    linarith
  have h_int_eq : (∫ t in (0 : ℝ)..T, G t) =
      (∫ t in (0 : ℝ)..T, vTerm t) + (ψ T - ψ 0) := by
    have hcongr : ∫ t in (0 : ℝ)..T, G t = ∫ t in (0 : ℝ)..T, (vTerm t + ψ' t) := by
      refine intervalIntegral.integral_congr fun t ht => hG_eq t ?_
      rwa [uIcc_of_le hT.le] at ht
    rw [hcongr,
      intervalIntegral.integral_add (hvTerm_cont.intervalIntegrable 0 T)
        (hψ'_cont.intervalIntegrable 0 T),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hψ_deriv s)
        (hψ'_cont.intervalIntegrable 0 T)]
  have hv_bound : (∫ t in (0 : ℝ)..T, vTerm t) ≤ T * MV := by
    have hv_pt : ∀ t ∈ Icc 0 T, vTerm t ≤ MV := by
      intro t ht
      unfold vTerm
      have hmass_t := mass_conservation hu_smooth hm_smooth hu_per hm_per hfp
        hm_init hm0_mass ht
      have hle : -(∫ x in euclideanCell d, laplacian V x * m t x) ≤
          ∫ x in euclideanCell d, MV * m t x := by
        rw [← integral_neg]
        refine setIntegral_mono_on
          (integrableOn_euclideanCell
            ((contDiff_laplacian V.smooth).continuous.mul
              (contDiff_slice hm_smooth t).continuous)).neg
          (integrableOn_euclideanCell
            (continuous_const.mul (contDiff_slice hm_smooth t).continuous))
          (measurableSet_euclideanCell d) fun x hx => ?_
        have hpos_x : 0 ≤ m t x := (hm_pos t ht x).le
        have hVx : -laplacian V x ≤ MV := by
          have h1 : ‖laplacian V x‖ ≤ MV0 := hMV0 x hx
          rw [Real.norm_eq_abs] at h1
          exact (neg_le_abs _).trans (h1.trans (le_max_left MV0 0))
        nlinarith
      rwa [integral_const_mul, hmass_t, mul_one] at hle
    rw [intervalIntegral.integral_of_le hT.le]
    have hmono : (∫ t in Ioc 0 T, vTerm t) ≤ ∫ _ in Ioc 0 T, MV := setIntegral_mono_on
      (hvTerm_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((continuous_const : Continuous fun _ : ℝ => MV).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
      measurableSet_Ioc (fun t ht => hv_pt t (Ioc_subset_Icc_self ht))
    simpa [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT.le, max_eq_left hT.le,
      mul_comm] using hmono
  have hψT_bound : ψ T ≤ MuT := by
    unfold ψ Ψ
    have huT_eq : u T = uT := funext hu_term
    rw [huT_eq]
    have hmass_T := mass_conservation hu_smooth hm_smooth hu_per hm_per hfp
      hm_init hm0_mass ⟨hT.le, le_rfl⟩
    have hle : (∫ x in euclideanCell d, m T x * laplacian uT x) ≤
        ∫ x in euclideanCell d, MuT * m T x := by
      refine setIntegral_mono_on
        (integrableOn_euclideanCell
          ((contDiff_slice hm_smooth T).continuous.mul
            (contDiff_laplacian uT.smooth).continuous))
        (integrableOn_euclideanCell
          (continuous_const.mul (contDiff_slice hm_smooth T).continuous))
        (measurableSet_euclideanCell d) fun x hx => ?_
      have hpos_x : 0 ≤ m T x := (hm_pos T ⟨hT.le, le_rfl⟩ x).le
      have huTx : laplacian uT x ≤ MuT := by
        have h1 : ‖laplacian uT x‖ ≤ MuT0 := hMuT0 x hx
        rw [Real.norm_eq_abs] at h1
        exact (le_abs_self _).trans (h1.trans (le_max_left MuT0 0))
      nlinarith
    rwa [integral_const_mul, hmass_T, mul_one] at hle
  have hψ0_bound : -ψ 0 ≤ Mm0 * ∫ x in euclideanCell d, |u 0 x| := by
    unfold ψ Ψ
    have hm0_eq : m 0 = m0 := funext hm_init
    rw [hm0_eq,
      integral_mul_laplacian_eq m0.smooth (contDiff_slice hu_smooth 0) m0.periodic
        (hu_per 0 ⟨le_rfl, hT.le⟩),
      ← integral_neg, ← integral_const_mul]
    refine setIntegral_mono_on
      (integrableOn_euclideanCell
        ((contDiff_laplacian m0.smooth).continuous.mul
          (contDiff_slice hu_smooth 0).continuous)).neg
      (integrableOn_euclideanCell
        (continuous_const.mul (contDiff_slice hu_smooth 0).continuous.abs))
      (measurableSet_euclideanCell d) fun x hx => ?_
    have hm0x : |laplacian m0 x| ≤ Mm0 := by
      have h1 : ‖laplacian m0 x‖ ≤ Mm00 := hMm00 x hx
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left Mm00 0)
    calc
      -(laplacian m0 x * u 0 x) ≤ |laplacian m0 x * u 0 x| := neg_le_abs _
      _ = |laplacian m0 x| * |u 0 x| := abs_mul _ _
      _ ≤ Mm0 * |u 0 x| := mul_le_mul_of_nonneg_right hm0x (abs_nonneg _)
  have hu0_nonneg : 0 ≤ ∫ x in euclideanCell d, |u 0 x| :=
    integral_nonneg fun x => abs_nonneg _
  have hC1 : T * MV + MuT ≤ C :=
    (le_max_left (T * MV + MuT) Mm0).trans (le_max_right 1 _)
  have hC2 : Mm0 ≤ C :=
    (le_max_right (T * MV + MuT) Mm0).trans (le_max_right 1 _)
  have hmul_C : Mm0 * (∫ x in euclideanCell d, |u 0 x|) ≤
      C * ∫ x in euclideanCell d, |u 0 x| :=
    mul_le_mul_of_nonneg_right hC2 hu0_nonneg
  change ∫ t in (0 : ℝ)..T, G t ≤ C + C * ∫ x in euclideanCell d, |u 0 x|
  linarith

end

end MFG.TimeDependentExistence
