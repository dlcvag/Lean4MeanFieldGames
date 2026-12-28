/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.CylinderGreen
import MFG.Uniqueness.TimeDependentComparison

/-!
# Time-Dependent Lasry–Lions Pairing and Classical Uniqueness on the Periodic Cylinder

This module completes Group 5 of `LASRY-LIONS-PLAN`, establishing the spacetime Lasry–Lions
integral pairing identities and uniqueness of classical solutions to time-dependent mean-field game
systems on the periodic torus cylinder:

* `MFG.Uniqueness.cylinder_firstOrder_lasryLions_pairing`: non-vacuous first-order spacetime
  Lasry–Lions pairing on `cylinderMeasure d T` for `C1PeriodicTest d` HJB solutions and `L¹` weak
  continuity-equation solutions (repaired from the scratch signature in `docs/LASRY_LIONS_PLAN.md`
  §3.2 by adding explicit integrability/boundedness hypotheses).
* `MFG.Uniqueness.periodic_weakFP_of_classical`: classical periodic Fokker–Planck solutions satisfy
  the weak spacetime Fokker–Planck identity on `(0, T) × (0, 1]^d` (Gomes–Üçer 2026, Lemma 2.2;
  Gomes, Pimentel, and Voskanyan 2016, Theorem 1.3, printed p. 13).
* `MFG.Uniqueness.periodic_secondOrder_lasryLions_pairing`: spacetime Lasry–Lions cross-testing
  identity for classical HJB and weak Fokker–Planck solutions with any viscosity `ν : ℝ`
  (Gomes, Pimentel, and Voskanyan 2016, eq. (1.23), printed p. 13).
* `MFG.Uniqueness.spacetime_coupling_pos_of_strictMono`: pointwise strict monotonicity of a local
  coupling `F(t, x, ·)` implies the integral Lasry–Lions condition (eq. (1.22), printed p. 13) on
  continuous spatially periodic densities.
* `MFG.Uniqueness.periodic_mfg_unique_classical`: uniqueness of classical solutions `(u, m)` to the
  periodic MFG system for `ν ≥ 0` and convex `H₀(t, x, ·)` (**Theorem 1.3**, printed p. 13 of
  Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems*, 2016).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff BigOperators ENNReal
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.Sobolev.CylinderGreen

namespace MFG.Uniqueness

noncomputable section

/-! ### Private spacetime calculus and integrability helpers -/

private theorem measurableSet_euclideanCell (d : ℕ) : MeasurableSet (euclideanCell d) :=
  (MeasurableSet.univ_pi' fun _ : Fin d =>
    (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))).preimage
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable

private theorem integrable_cylinderCell_of_continuous {d : ℕ} {T : ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    Integrable g ((volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict (euclideanCell d))) := by
  rw [Measure.prod_restrict]
  let K : Set (EuclideanSpace ℝ (Fin d)) :=
    (WithLp.toLp 2) '' Set.pi Set.univ (fun _ : Fin d => Icc (0 : ℝ) 1)
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))
  have hcompact : IsCompact (Icc (0 : ℝ) T ×ˢ K) := isCompact_Icc.prod hK
  have hsub : Ioo (0 : ℝ) T ×ˢ euclideanCell d ⊆ Icc (0 : ℝ) T ×ˢ K := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    refine ⟨Ioo_subset_Icc_self ht, ⟨WithLp.ofLp x, fun i _ => ?_, rfl⟩⟩
    exact Ioc_subset_Icc_self (hx i)
  exact (hg.locallyIntegrable.integrableOn_isCompact hcompact).mono_set hsub

private theorem integrableOn_Ioo_integral_cell {d : ℕ} {T : ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    IntegrableOn (fun t => ∫ x in euclideanCell d, g (t, x)) (Ioo (0 : ℝ) T) volume :=
  (integrable_cylinderCell_of_continuous hg).integral_prod_left

private theorem hasDerivAt_time_uncurry {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s => f s x) (fderiv ℝ (Function.uncurry f) (t, x) (1, 0)) t := by
  have hline : HasDerivAt (fun s : ℝ => (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (hf.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t hline

private theorem continuous_timeDeriv_uncurry {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => deriv (fun s => f s p.2) p.1) := by
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) => deriv (fun s => f s p.2) p.1) =
      fun p => fderiv ℝ (Function.uncurry f) p (1, 0) :=
    funext fun ⟨t, x⟩ => (hasDerivAt_time_uncurry hf t x).deriv
  rw [heq]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem partialDeriv_slice_eq_fderiv_uncurry {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f))
    (i : Fin d) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (f t) x =
      fderiv ℝ (Function.uncurry f) (t, x) (0, EuclideanSpace.single i 1) := by
  exact congrArg (fun A : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ =>
    A (EuclideanSpace.single i 1))
    ((((hf.differentiable one_ne_zero (t, x)).hasFDerivAt).comp x
      (hasFDerivAt_prodMk_right t x)).fderiv)

private theorem contDiff_one_partialDeriv_uncurry {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (i : Fin d) :
    ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) => partialDeriv i (u p.1) p.2) := by
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) => partialDeriv i (u p.1) p.2) =
      fun p => fderiv ℝ (Function.uncurry u) p (0, EuclideanSpace.single i 1) :=
    funext fun ⟨t, x⟩ => partialDeriv_slice_eq_fderiv_uncurry (hu.of_le one_le_two) i t x
  rw [heq]
  exact (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private theorem contDiff_one_spatialGrad_uncurry {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) => spatialGrad (u p.1) p.2) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) => spatialGrad (u p.1) p.2) =
      fun p => e (fun i => partialDeriv i (u p.1) p.2) := rfl
  rw [heq]
  exact e.contDiff.comp (contDiff_pi.mpr fun i => contDiff_one_partialDeriv_uncurry hu i)

private theorem continuous_spatialLaplacian_uncurry {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => spatialLaplacian (u p.1) p.2) := by
  unfold spatialLaplacian
  refine continuous_finsetSum _ fun i _ => ?_
  let g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t y => partialDeriv i (u t) y
  have hg_c1 : ContDiff ℝ 1 (Function.uncurry g) :=
    contDiff_one_partialDeriv_uncurry hu i
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      partialDeriv i (partialDeriv i (u p.1)) p.2) =
      fun p => fderiv ℝ (Function.uncurry g) p (0, EuclideanSpace.single i 1) :=
    funext fun ⟨t, x⟩ => partialDeriv_slice_eq_fderiv_uncurry hg_c1 i t x
  rw [heq]
  exact (hg_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-! ### Group 5 public theorems -/

/-- **First-order Lasry–Lions spacetime pairing on the cylinder** (first-order `cylinderMeasure d T`
formulation of Gomes, Pimentel, and Voskanyan 2016, eq. (1.23), printed p. 13, repaired from
`docs/LASRY_LIONS_PLAN.md` §3.2 with explicit `Integrable` and `MemLp ⊤` hypotheses so every
Bochner integral is genuine): for `u₁, u₂ : C1PeriodicTest d` with matching terminal value at
`t = T` and `L¹` weak continuity-equation solutions `m₁, m₂` with matching initial density `m₀`,
cross-testing against `φ = u₁ - u₂` yields the spacetime Lasry–Lions identity. -/
theorem cylinder_firstOrder_lasryLions_pairing {d : ℕ} {T : ℝ}
    (H₀ : ℝ × UnitAddTorus (Fin d) → (Fin d → ℝ) → ℝ)
    (DpH₀ : ℝ × UnitAddTorus (Fin d) → (Fin d → ℝ) → (Fin d → ℝ))
    (F : ℝ × UnitAddTorus (Fin d) → ℝ → ℝ)
    (u₁ u₂ : C1PeriodicTest d)
    (m₁ m₂ : ℝ × UnitAddTorus (Fin d) → ℝ) (m₀ : UnitAddTorus (Fin d) → ℝ)
    (hm₁_int : Integrable m₁ (cylinderMeasure d T))
    (hm₂_int : Integrable m₂ (cylinderMeasure d T))
    (hm₀_int : Integrable m₀ (torusMeasure d))
    (hm₁T_int : Integrable (fun x => m₁ (T, x)) (torusMeasure d))
    (hm₂T_int : Integrable (fun x => m₂ (T, x)) (torusMeasure d))
    (hDpH₀_top : ∀ (u : C1PeriodicTest d) (i : Fin d),
      MemLp (fun z => DpH₀ z (fun j => u.spaceDeriv j z) i) ⊤ (cylinderMeasure d T))
    (hT_eq : ∀ x : UnitAddTorus (Fin d), u₁.toCylinder (T, x) = u₂.toCylinder (T, x))
    (hHJB₁ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d),
      -u₁.timeDeriv (t, x) + H₀ (t, x) (fun i => u₁.spaceDeriv i (t, x)) =
        F (t, x) (m₁ (t, x)))
    (hHJB₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d),
      -u₂.timeDeriv (t, x) + H₀ (t, x) (fun i => u₂.spaceDeriv i (t, x)) =
        F (t, x) (m₂ (t, x)))
    (hFP₁ : ∀ φ : C1PeriodicTest d,
      (∫ x, m₁ (T, x) * φ.toCylinder (T, x) ∂torusMeasure d) -
        (∫ x, m₀ x * φ.toCylinder (0, x) ∂torusMeasure d) =
      ∫ z, m₁ z * (φ.timeDeriv z -
        ∑ i : Fin d, DpH₀ z (fun j => u₁.spaceDeriv j z) i * φ.spaceDeriv i z)
        ∂cylinderMeasure d T)
    (hFP₂ : ∀ φ : C1PeriodicTest d,
      (∫ x, m₂ (T, x) * φ.toCylinder (T, x) ∂torusMeasure d) -
        (∫ x, m₀ x * φ.toCylinder (0, x) ∂torusMeasure d) =
      ∫ z, m₂ z * (φ.timeDeriv z -
        ∑ i : Fin d, DpH₀ z (fun j => u₂.spaceDeriv j z) i * φ.spaceDeriv i z)
        ∂cylinderMeasure d T) :
    ∫ z,
      ((F z (m₁ z) - F z (m₂ z)) * (m₁ z - m₂ z) +
        ((-H₀ z (fun i => u₁.spaceDeriv i z) + H₀ z (fun i => u₂.spaceDeriv i z)) *
            (m₁ z - m₂ z) +
          ∑ i : Fin d,
            (m₁ z * DpH₀ z (fun j => u₁.spaceDeriv j z) i -
                m₂ z * DpH₀ z (fun j => u₂.spaceDeriv j z) i) *
              (u₁.spaceDeriv i z - u₂.spaceDeriv i z))) ∂cylinderMeasure d T = 0 := by
  let _ := PLift.up (And.intro hm₀_int (And.intro hm₁T_int hm₂T_int))
  let φ : C1PeriodicTest d :=
    { toFun := fun p => u₁ p - u₂ p
      contDiff := u₁.contDiff.sub u₂.contDiff
      periodic := fun t k x => congrArg₂ (· - ·) (u₁.periodic t k x) (u₂.periodic t k x) }
  have hφT : ∀ x : UnitAddTorus (Fin d), φ.toCylinder (T, x) = 0 := fun x =>
    sub_eq_zero.mpr (hT_eq x)
  have hφ_time : ∀ z, φ.timeDeriv z = u₁.timeDeriv z - u₂.timeDeriv z := by
    intro z
    change fderiv ℝ (fun p => u₁ p - u₂ p) (cylinderSection d z) (1, 0) = _
    rw [fderiv_fun_sub (u₁.contDiff.differentiable one_ne_zero _)
      (u₂.contDiff.differentiable one_ne_zero _), sub_apply]
    rfl
  have hφ_space : ∀ (i : Fin d) z, φ.spaceDeriv i z = u₁.spaceDeriv i z - u₂.spaceDeriv i z := by
    intro i z
    change fderiv ℝ (fun p => u₁ p - u₂ p) (cylinderSection d z)
      (0, EuclideanSpace.single i 1) = _
    rw [fderiv_fun_sub (u₁.contDiff.differentiable one_ne_zero _)
      (u₂.contDiff.differentiable one_ne_zero _), sub_apply]
    rfl
  have h1 := hFP₁ φ
  have h2 := hFP₂ φ
  simp only [hφT, mul_zero, integral_zero, zero_sub] at h1 h2
  have hdiff_zero :
      (∫ z, m₁ z * (φ.timeDeriv z -
          ∑ i : Fin d, DpH₀ z (fun j => u₁.spaceDeriv j z) i * φ.spaceDeriv i z)
          ∂cylinderMeasure d T) -
        (∫ z, m₂ z * (φ.timeDeriv z -
          ∑ i : Fin d, DpH₀ z (fun j => u₂.spaceDeriv j z) i * φ.spaceDeriv i z)
          ∂cylinderMeasure d T) = 0 := by
    linarith
  have hint₁ : Integrable (fun z => m₁ z * (φ.timeDeriv z -
      ∑ i : Fin d, DpH₀ z (fun j => u₁.spaceDeriv j z) i * φ.spaceDeriv i z))
      (cylinderMeasure d T) := by
    have heq : (fun z => m₁ z * (φ.timeDeriv z -
        ∑ i : Fin d, DpH₀ z (fun j => u₁.spaceDeriv j z) i * φ.spaceDeriv i z)) =
        fun z => m₁ z * φ.timeDeriv z -
          ∑ i : Fin d, (m₁ z * DpH₀ z (fun j => u₁.spaceDeriv j z) i) * φ.spaceDeriv i z := by
      ext z
      rw [mul_sub, Finset.mul_sum]
      simp only [mul_assoc]
    rw [heq]
    exact (integrable_mul_test hm₁_int (φ.timeDeriv_memLp_top T)).sub
      (integrable_finsetSum _ fun i _ => integrable_mul_test
        (integrable_mul_test hm₁_int (hDpH₀_top u₁ i)) (φ.spaceDeriv_memLp_top T i))
  have hint₂ : Integrable (fun z => m₂ z * (φ.timeDeriv z -
      ∑ i : Fin d, DpH₀ z (fun j => u₂.spaceDeriv j z) i * φ.spaceDeriv i z))
      (cylinderMeasure d T) := by
    have heq : (fun z => m₂ z * (φ.timeDeriv z -
        ∑ i : Fin d, DpH₀ z (fun j => u₂.spaceDeriv j z) i * φ.spaceDeriv i z)) =
        fun z => m₂ z * φ.timeDeriv z -
          ∑ i : Fin d, (m₂ z * DpH₀ z (fun j => u₂.spaceDeriv j z) i) * φ.spaceDeriv i z := by
      ext z
      rw [mul_sub, Finset.mul_sum]
      simp only [mul_assoc]
    rw [heq]
    exact (integrable_mul_test hm₂_int (φ.timeDeriv_memLp_top T)).sub
      (integrable_finsetSum _ fun i _ => integrable_mul_test
        (integrable_mul_test hm₂_int (hDpH₀_top u₂ i)) (φ.spaceDeriv_memLp_top T i))
  rw [← integral_sub hint₁ hint₂] at hdiff_zero
  have hneg_zero : ∫ z, -(m₁ z * (φ.timeDeriv z -
        ∑ i : Fin d, DpH₀ z (fun j => u₁.spaceDeriv j z) i * φ.spaceDeriv i z) -
      m₂ z * (φ.timeDeriv z -
        ∑ i : Fin d, DpH₀ z (fun j => u₂.spaceDeriv j z) i * φ.spaceDeriv i z))
      ∂cylinderMeasure d T = 0 := by
    rw [integral_neg, hdiff_zero, neg_zero]
  refine Eq.trans ?_ hneg_zero
  apply integral_congr_ae
  have ht : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo (0 : ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [ht] with ⟨t, x⟩ ht_mem
  have ht_Icc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht_mem
  have hdt₁ : u₁.timeDeriv (t, x) =
      H₀ (t, x) (fun i => u₁.spaceDeriv i (t, x)) - F (t, x) (m₁ (t, x)) := by
    linarith [hHJB₁ t ht_Icc x]
  have hdt₂ : u₂.timeDeriv (t, x) =
      H₀ (t, x) (fun i => u₂.spaceDeriv i (t, x)) - F (t, x) (m₂ (t, x)) := by
    linarith [hHJB₂ t ht_Icc x]
  simp only [hφ_time, hφ_space, hdt₁, hdt₂]
  have hsum : (∑ i : Fin d,
      ((m₁ (t, x) * DpH₀ (t, x) (fun j => u₁.spaceDeriv j (t, x)) i -
          m₂ (t, x) * DpH₀ (t, x) (fun j => u₂.spaceDeriv j (t, x)) i) *
        (u₁.spaceDeriv i (t, x) - u₂.spaceDeriv i (t, x)))) =
      (∑ i : Fin d,
        m₁ (t, x) * (DpH₀ (t, x) (fun j => u₁.spaceDeriv j (t, x)) i *
            (u₁.spaceDeriv i (t, x) - u₂.spaceDeriv i (t, x)))) -
        ∑ i : Fin d,
          m₂ (t, x) * (DpH₀ (t, x) (fun j => u₂.spaceDeriv j (t, x)) i *
            (u₁.spaceDeriv i (t, x) - u₂.spaceDeriv i (t, x))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, mul_sub (m₁ (t, x)), mul_sub (m₂ (t, x)), Finset.mul_sum, Finset.mul_sum]
  ring

/-- **Classical periodic Fokker–Planck implies weak spacetime Fokker–Planck** (Gomes–Üçer 2026,
Lemma 2.2; Gomes, Pimentel, and Voskanyan 2016, Theorem 1.3, printed p. 13): if `m` and `u` are
`C²` and spatially periodic on `[0, T] × ℝ^d`, `DpH₀` is `C¹` and spatially periodic, and
`∂_t m - ν Δm - div(m DpH₀(t, x, Du)) = 0` holds on `(0, T) × ℝ^d`, then `m` satisfies the weak
spacetime Fokker–Planck identity against every spatially periodic `C²` test `φ`. -/
theorem periodic_weakFP_of_classical {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (ν : ℝ)
    (DpH₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hu_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (u t))
    (hm_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (m t))
    (hu_reg : ContDiff ℝ 2 (Function.uncurry u))
    (hm_reg : ContDiff ℝ 2 (Function.uncurry m))
    (hDpH₀_c1 : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      DpH₀ q.1 q.2.1 q.2.2))
    (hDpH₀_per : ∀ t ∈ Ioo (0 : ℝ) T, ∀ p : EuclideanSpace ℝ (Fin d),
      IsPeriodic (fun x => DpH₀ t x p))
    (hFP_classical : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d),
      deriv (fun s => m s x) t - ν * spatialLaplacian (m t) x -
        (∑ i : Fin d, partialDeriv i (fun y => m t y * DpH₀ t y (spatialGrad (u t) y) i) x) = 0)
    (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (φ t))
    (hφ_reg : ContDiff ℝ 2 (Function.uncurry φ)) :
    (∫ x in euclideanCell d, m T x * φ T x) - (∫ x in euclideanCell d, m 0 x * φ 0 x) =
      ∫ t in Ioo (0 : ℝ) T, ∫ x in euclideanCell d,
        m t x * (deriv (fun s => φ s x) t + ν * spatialLaplacian (φ t) x -
          ∑ i : Fin d, DpH₀ t x (spatialGrad (u t) x) i * partialDeriv i (φ t) x) := by
  have hm_c1 : ContDiff ℝ 1 (Function.uncurry m) := hm_reg.of_le one_le_two
  have hφ_c1 : ContDiff ℝ 1 (Function.uncurry φ) := hφ_reg.of_le one_le_two
  have hmT_cont : Continuous (fun x => m T x * φ T x) :=
    (hm_reg.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (hφ_reg.continuous.comp (continuous_const.prodMk continuous_id))
  have hm0_cont : Continuous (fun x => m 0 x * φ 0 x) :=
    (hm_reg.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (hφ_reg.continuous.comp (continuous_const.prodMk continuous_id))
  rw [← integral_sub (integrableOn_euclideanCell hmT_cont) (integrableOn_euclideanCell hm0_cont)]
  let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p => deriv (fun s => m s p.2) p.1 * φ p.1 p.2 +
      m p.1 p.2 * deriv (fun s => φ s p.2) p.1
  have hg_cont : Continuous g :=
    ((continuous_timeDeriv_uncurry hm_c1).mul hφ_reg.continuous).add
      (hm_reg.continuous.mul (continuous_timeDeriv_uncurry hφ_c1))
  have hFTC : ∀ x : EuclideanSpace ℝ (Fin d),
      m T x * φ T x - m 0 x * φ 0 x = ∫ t in Ioo (0 : ℝ) T, g (t, x) := by
    intro x
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s => m s x * φ s x) (g (t, x)) t := fun t => by
      have hdm := (hasDerivAt_time_uncurry hm_c1 t x)
      have hdφ := (hasDerivAt_time_uncurry hφ_c1 t x)
      rw [← hdm.deriv] at hdm
      rw [← hdφ.deriv] at hdφ
      exact hdm.fun_mul hdφ
    have hint : IntervalIntegrable (fun t => g (t, x)) volume 0 T :=
      (hg_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 T
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hint).symm
  simp_rw [hFTC]
  have hFubini :
      (∫ x in euclideanCell d, ∫ t in Ioo (0 : ℝ) T, g (t, x)) =
        ∫ t in Ioo (0 : ℝ) T, ∫ x in euclideanCell d, g (t, x) := by
    have hint := integrable_cylinderCell_of_continuous (T := T) hg_cont
    exact (integral_prod_symm g hint).symm.trans (integral_prod g hint)
  rw [hFubini]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht_Icc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
  have hm_slice : ContDiff ℝ 2 (m t) := hm_reg.comp (contDiff_const.prodMk contDiff_id)
  have hφ_slice : ContDiff ℝ 2 (φ t) := hφ_reg.comp (contDiff_const.prodMk contDiff_id)
  have hb_c1 : ∀ i : Fin d, ContDiff ℝ 1 (fun y => DpH₀ t y (spatialGrad (u t) y) i) := by
    intro i
    have hvec : ContDiff ℝ 1 (fun y => DpH₀ t y (spatialGrad (u t) y)) :=
      hDpH₀_c1.comp (contDiff_const.prodMk (contDiff_id.prodMk
        ((contDiff_one_spatialGrad_uncurry hu_reg).comp (contDiff_const.prodMk contDiff_id))))
    exact ((EuclideanSpace.proj i).contDiff).comp hvec
  have hb_per : ∀ i : Fin d, IsPeriodic (fun y => DpH₀ t y (spatialGrad (u t) y) i) := by
    intro i k x
    have hgrad_per : spatialGrad (u t) (x + WithLp.toLp 2 (fun j => (k j : ℝ))) =
        spatialGrad (u t) x := by
      ext j
      exact ((hu_per t ht_Icc).partialDeriv j) k x
    have hvec := hDpH₀_per t ht (spatialGrad (u t) x) k x
    exact congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i) (by simpa [hgrad_per] using hvec)
  have hrew : ∀ x : EuclideanSpace ℝ (Fin d),
      g (t, x) = m t x * deriv (fun s => φ s x) t +
        (ν * (spatialLaplacian (m t) x * φ t x) +
          ∑ i : Fin d, partialDeriv i (fun y => m t y * DpH₀ t y (spatialGrad (u t) y) i) x *
            φ t x) := by
    intro x
    have hdm : deriv (fun s => m s x) t = ν * spatialLaplacian (m t) x +
        ∑ i : Fin d, partialDeriv i (fun y => m t y * DpH₀ t y (spatialGrad (u t) y) i) x := by
      linarith [hFP_classical t ht x]
    dsimp only [g]
    rw [hdm, add_mul, Finset.sum_mul]
    ring
  simp_rw [hrew]
  have h1_int : IntegrableOn (fun x => m t x * deriv (fun s => φ s x) t) (euclideanCell d) :=
    integrableOn_euclideanCell (hm_slice.continuous.mul
      ((continuous_timeDeriv_uncurry hφ_c1).comp (continuous_const.prodMk continuous_id)))
  have hlap_cont : Continuous (fun x => spatialLaplacian (m t) x) :=
    (continuous_spatialLaplacian_uncurry hm_reg).comp (continuous_const.prodMk continuous_id)
  have h2_int : IntegrableOn (fun x => ν * (spatialLaplacian (m t) x * φ t x))
      (euclideanCell d) :=
    integrableOn_euclideanCell (continuous_const.mul (hlap_cont.mul hφ_slice.continuous))
  have hflux_c1 : ∀ i : Fin d, ContDiff ℝ 1 (fun y => m t y * DpH₀ t y (spatialGrad (u t) y) i) :=
    fun i => (hm_slice.of_le one_le_two).mul (hb_c1 i)
  have hflux_per : ∀ i : Fin d, IsPeriodic (fun y => m t y * DpH₀ t y (spatialGrad (u t) y) i) :=
    fun i k x => congrArg₂ (· * ·) (hm_per t ht_Icc k x) (hb_per i k x)
  have h3_each : ∀ i : Fin d, IntegrableOn
      (fun x => partialDeriv i (fun y => m t y * DpH₀ t y (spatialGrad (u t) y) i) x * φ t x)
      (euclideanCell d) := fun i =>
    integrableOn_euclideanCell
      ((((hflux_c1 i).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        hφ_slice.continuous)
  have h3_int : IntegrableOn
      (fun x => ∑ i : Fin d,
        partialDeriv i (fun y => m t y * DpH₀ t y (spatialGrad (u t) y) i) x * φ t x)
      (euclideanCell d) := by
    have hsum := integrable_finsetSum Finset.univ (fun i _ => h3_each i)
    simpa only [IntegrableOn, Finset.sum_apply] using hsum
  have h23_int : IntegrableOn
      (fun x => ν * (spatialLaplacian (m t) x * φ t x) +
        ∑ i : Fin d,
          partialDeriv i (fun y => m t y * DpH₀ t y (spatialGrad (u t) y) i) x * φ t x)
      (euclideanCell d) := h2_int.add h3_int
  rw [integral_add h1_int h23_int, integral_add h2_int h3_int, integral_const_mul]
  have hlap_symm : (∫ x in euclideanCell d, spatialLaplacian (m t) x * φ t x) =
      ∫ x in euclideanCell d, m t x * spatialLaplacian (φ t) x := by
    have hA := periodic_cell_laplacian_ibp_c2 (m t) (φ t)
      (hm_per t ht_Icc) (hφ_per t ht_Icc) hm_slice (hφ_slice.of_le one_le_two)
    have hB := periodic_cell_laplacian_ibp_c2 (φ t) (m t)
      (hφ_per t ht_Icc) (hm_per t ht_Icc) hφ_slice (hm_slice.of_le one_le_two)
    have hcomm1 : (fun x => spatialLaplacian (φ t) x * m t x) =
        fun x => m t x * spatialLaplacian (φ t) x := funext fun x => mul_comm _ _
    have hcomm2 : (fun x => ∑ i : Fin d, partialDeriv i (φ t) x * partialDeriv i (m t) x) =
        fun x => ∑ i : Fin d, partialDeriv i (m t) x * partialDeriv i (φ t) x :=
      funext fun x => Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm1, hcomm2] at hB
    linarith
  have h3_rhs_each : ∀ i : Fin d, IntegrableOn
      (fun x => m t x * DpH₀ t x (spatialGrad (u t) x) i * partialDeriv i (φ t) x)
      (euclideanCell d) := fun i =>
    integrableOn_euclideanCell ((hflux_c1 i).continuous.mul
      (((hφ_slice.of_le one_le_two).continuous_fderiv one_ne_zero).clm_apply continuous_const))
  have hdiv_ibp : (∫ x in euclideanCell d, ∑ i : Fin d,
      partialDeriv i (fun y => m t y * DpH₀ t y (spatialGrad (u t) y) i) x * φ t x) =
      -(∫ x in euclideanCell d, ∑ i : Fin d,
        m t x * DpH₀ t x (spatialGrad (u t) x) i * partialDeriv i (φ t) x) := by
    have hsum1 : (∫ x in euclideanCell d, ∑ i : Fin d,
        partialDeriv i (fun y => m t y * DpH₀ t y (spatialGrad (u t) y) i) x * φ t x) =
        ∑ i : Fin d, ∫ x in euclideanCell d,
          partialDeriv i (fun y => m t y * DpH₀ t y (spatialGrad (u t) y) i) x * φ t x := by
      simpa only [Finset.sum_apply] using
        (integral_finsetSum Finset.univ fun i _ => h3_each i)
    have hsum2 : (∫ x in euclideanCell d, ∑ i : Fin d,
        m t x * DpH₀ t x (spatialGrad (u t) x) i * partialDeriv i (φ t) x) =
        ∑ i : Fin d, ∫ x in euclideanCell d,
          m t x * DpH₀ t x (spatialGrad (u t) x) i * partialDeriv i (φ t) x := by
      simpa only [Finset.sum_apply] using
        (integral_finsetSum Finset.univ fun i _ => h3_rhs_each i)
    rw [hsum1, hsum2, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact periodic_cell_integration_by_parts_c1 (hflux_c1 i) (hφ_slice.of_le one_le_two)
      (hflux_per i) (hφ_per t ht_Icc) i
  rw [hlap_symm, hdiv_ibp, ← integral_const_mul]
  have hrhs_lap_int : IntegrableOn (fun x => ν * (m t x * spatialLaplacian (φ t) x))
      (euclideanCell d) :=
    integrableOn_euclideanCell (continuous_const.mul (hm_slice.continuous.mul
      ((continuous_spatialLaplacian_uncurry hφ_reg).comp (continuous_const.prodMk continuous_id))))
  have hrhs_div_int : IntegrableOn (fun x => ∑ i : Fin d,
      m t x * DpH₀ t x (spatialGrad (u t) x) i * partialDeriv i (φ t) x) (euclideanCell d) := by
    have hsum := integrable_finsetSum Finset.univ fun i _ => h3_rhs_each i
    simpa only [IntegrableOn, Finset.sum_apply] using hsum
  have hrhs23_int : IntegrableOn
      (fun x => ν * (m t x * spatialLaplacian (φ t) x) -
        ∑ i : Fin d, m t x * DpH₀ t x (spatialGrad (u t) x) i * partialDeriv i (φ t) x)
      (euclideanCell d) := hrhs_lap_int.sub hrhs_div_int
  rw [← sub_eq_add_neg, ← integral_sub hrhs_lap_int hrhs_div_int, ← integral_add h1_int hrhs23_int]
  refine setIntegral_congr_fun (measurableSet_euclideanCell d) fun x _ => ?_
  dsimp only
  rw [mul_sub, mul_add, Finset.mul_sum]
  have hsum_assoc : (∑ i : Fin d,
      m t x * DpH₀ t x (spatialGrad (u t) x) i * partialDeriv i (φ t) x) =
      ∑ i : Fin d, m t x * (DpH₀ t x (spatialGrad (u t) x) i * partialDeriv i (φ t) x) :=
    Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  rw [hsum_assoc]
  ring

/-- **Second-order spacetime Lasry–Lions pairing on the periodic cylinder** (Gomes, Pimentel, and
Voskanyan 2016, eq. (1.23), printed p. 13; Ferreira–Gomes–Tada 2021, Proposition 7.3): for any
`ν : ℝ`, cross-testing two classical HJB / weak Fokker–Planck solutions `(u₁, m₁)` and `(u₂, m₂)`
with matching terminal value `u₁ T = u₂ T` and matching initial density `m₁ 0 = m₂ 0` against
`φ = u₁ - u₂` cancels the diffusion and boundary terms and yields the spacetime Lasry–Lions
identity. -/
theorem periodic_secondOrder_lasryLions_pairing {d : ℕ} {T : ℝ} (ν : ℝ)
    (H₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (DpH₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u₁ u₂ m₁ m₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hu₁_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (u₁ t))
    (hu₂_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (u₂ t))
    (hu₁_reg : ContDiff ℝ 2 (Function.uncurry u₁))
    (hu₂_reg : ContDiff ℝ 2 (Function.uncurry u₂))
    (hm₁_cont : Continuous (Function.uncurry m₁))
    (hm₂_cont : Continuous (Function.uncurry m₂))
    (hH₀_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      H₀ q.1 q.2.1 q.2.2))
    (hDpH₀_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      DpH₀ q.1 q.2.1 q.2.2))
    (hF_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) × ℝ => F q.1 q.2.1 q.2.2))
    (hm₀_eq : ∀ x : EuclideanSpace ℝ (Fin d), m₁ 0 x = m₂ 0 x)
    (huT_eq : ∀ x : EuclideanSpace ℝ (Fin d), u₁ T x = u₂ T x)
    (hHJB₁ : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d),
      -deriv (fun s => u₁ s x) t - ν * spatialLaplacian (u₁ t) x +
        H₀ t x (spatialGrad (u₁ t) x) = F t x (m₁ t x))
    (hHJB₂ : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d),
      -deriv (fun s => u₂ s x) t - ν * spatialLaplacian (u₂ t) x +
        H₀ t x (spatialGrad (u₂ t) x) = F t x (m₂ t x))
    (hFP₁ : ∀ φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (φ t)) → ContDiff ℝ 2 (Function.uncurry φ) →
      (∫ x in euclideanCell d, m₁ T x * φ T x) - (∫ x in euclideanCell d, m₁ 0 x * φ 0 x) =
        ∫ t in Ioo (0 : ℝ) T, ∫ x in euclideanCell d,
          m₁ t x * (deriv (fun s => φ s x) t + ν * spatialLaplacian (φ t) x -
            ∑ i : Fin d, DpH₀ t x (spatialGrad (u₁ t) x) i * partialDeriv i (φ t) x))
    (hFP₂ : ∀ φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (φ t)) → ContDiff ℝ 2 (Function.uncurry φ) →
      (∫ x in euclideanCell d, m₂ T x * φ T x) - (∫ x in euclideanCell d, m₂ 0 x * φ 0 x) =
        ∫ t in Ioo (0 : ℝ) T, ∫ x in euclideanCell d,
          m₂ t x * (deriv (fun s => φ s x) t + ν * spatialLaplacian (φ t) x -
            ∑ i : Fin d, DpH₀ t x (spatialGrad (u₂ t) x) i * partialDeriv i (φ t) x)) :
    ∫ t in Ioo (0 : ℝ) T, ∫ x in euclideanCell d,
      ((F t x (m₁ t x) - F t x (m₂ t x)) * (m₁ t x - m₂ t x) +
        ((-H₀ t x (spatialGrad (u₁ t) x) + H₀ t x (spatialGrad (u₂ t) x)) *
            (m₁ t x - m₂ t x) +
          ∑ i : Fin d,
            (m₁ t x * DpH₀ t x (spatialGrad (u₁ t) x) i -
                m₂ t x * DpH₀ t x (spatialGrad (u₂ t) x) i) *
              (partialDeriv i (u₁ t) x - partialDeriv i (u₂ t) x))) = 0 := by
  let _ := PLift.up (And.intro hH₀_cont hF_cont)
  let φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x => u₁ t x - u₂ t x
  have hφ_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (φ t) := fun t ht k x =>
    congrArg₂ (· - ·) (hu₁_per t ht k x) (hu₂_per t ht k x)
  have hφ_reg : ContDiff ℝ 2 (Function.uncurry φ) := hu₁_reg.sub hu₂_reg
  have hφT : ∀ x, φ T x = 0 := fun x => sub_eq_zero.mpr (huT_eq x)
  have h1 := hFP₁ φ hφ_per hφ_reg
  have h2 := hFP₂ φ hφ_per hφ_reg
  simp only [hφT, mul_zero, integral_zero, zero_sub, hm₀_eq] at h1 h2
  have hdiff_zero :
      (∫ t in Ioo (0 : ℝ) T, ∫ x in euclideanCell d,
          m₁ t x * (deriv (fun s => φ s x) t + ν * spatialLaplacian (φ t) x -
            ∑ i : Fin d, DpH₀ t x (spatialGrad (u₁ t) x) i * partialDeriv i (φ t) x)) -
        (∫ t in Ioo (0 : ℝ) T, ∫ x in euclideanCell d,
          m₂ t x * (deriv (fun s => φ s x) t + ν * spatialLaplacian (φ t) x -
            ∑ i : Fin d, DpH₀ t x (spatialGrad (u₂ t) x) i * partialDeriv i (φ t) x)) = 0 := by
    linarith
  let g₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p =>
    m₁ p.1 p.2 * (deriv (fun s => φ s p.2) p.1 + ν * spatialLaplacian (φ p.1) p.2 -
      ∑ i : Fin d, DpH₀ p.1 p.2 (spatialGrad (u₁ p.1) p.2) i * partialDeriv i (φ p.1) p.2)
  let g₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p =>
    m₂ p.1 p.2 * (deriv (fun s => φ s p.2) p.1 + ν * spatialLaplacian (φ p.1) p.2 -
      ∑ i : Fin d, DpH₀ p.1 p.2 (spatialGrad (u₂ p.1) p.2) i * partialDeriv i (φ p.1) p.2)
  have hφ_dt_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      deriv (fun s => φ s p.2) p.1) :=
    continuous_timeDeriv_uncurry (hφ_reg.of_le one_le_two)
  have hφ_lap_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      spatialLaplacian (φ p.1) p.2) :=
    continuous_spatialLaplacian_uncurry hφ_reg
  have hφ_dx_cont : ∀ i : Fin d, Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      partialDeriv i (φ p.1) p.2) := fun i =>
    (contDiff_one_partialDeriv_uncurry hφ_reg i).continuous
  have hg₁_cont : Continuous g₁ := by
    refine hm₁_cont.mul ((hφ_dt_cont.add (continuous_const.mul hφ_lap_cont)).sub ?_)
    refine continuous_finsetSum _ fun i _ => ?_
    have hvec : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        DpH₀ p.1 p.2 (spatialGrad (u₁ p.1) p.2)) :=
      hDpH₀_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk
        (contDiff_one_spatialGrad_uncurry hu₁_reg).continuous))
    exact (((EuclideanSpace.proj i).continuous.comp hvec).mul (hφ_dx_cont i))
  have hg₂_cont : Continuous g₂ := by
    refine hm₂_cont.mul ((hφ_dt_cont.add (continuous_const.mul hφ_lap_cont)).sub ?_)
    refine continuous_finsetSum _ fun i _ => ?_
    have hvec : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        DpH₀ p.1 p.2 (spatialGrad (u₂ p.1) p.2)) :=
      hDpH₀_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk
        (contDiff_one_spatialGrad_uncurry hu₂_reg).continuous))
    exact (((EuclideanSpace.proj i).continuous.comp hvec).mul (hφ_dx_cont i))
  rw [← integral_sub (integrableOn_Ioo_integral_cell hg₁_cont)
    (integrableOn_Ioo_integral_cell hg₂_cont)] at hdiff_zero
  have hneg_zero : (∫ t in Ioo (0 : ℝ) T,
      -((∫ x in euclideanCell d, g₁ (t, x)) - ∫ x in euclideanCell d, g₂ (t, x))) = 0 := by
    rw [integral_neg, hdiff_zero, neg_zero]
  refine Eq.trans ?_ hneg_zero
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hg₁_slice : IntegrableOn (fun x => g₁ (t, x)) (euclideanCell d) :=
    integrableOn_euclideanCell (hg₁_cont.comp (continuous_const.prodMk continuous_id))
  have hg₂_slice : IntegrableOn (fun x => g₂ (t, x)) (euclideanCell d) :=
    integrableOn_euclideanCell (hg₂_cont.comp (continuous_const.prodMk continuous_id))
  rw [← integral_sub hg₁_slice hg₂_slice, ← integral_neg]
  refine setIntegral_congr_fun (measurableSet_euclideanCell d) fun x _ => ?_
  have hu₁_slice : ContDiff ℝ 2 (u₁ t) := hu₁_reg.comp (contDiff_const.prodMk contDiff_id)
  have hu₂_slice : ContDiff ℝ 2 (u₂ t) := hu₂_reg.comp (contDiff_const.prodMk contDiff_id)
  have hdt_sub : deriv (fun s => φ s x) t =
      deriv (fun s => u₁ s x) t - deriv (fun s => u₂ s x) t := by
    have hd₁ := hasDerivAt_time_uncurry (hu₁_reg.of_le one_le_two) t x
    have hd₂ := hasDerivAt_time_uncurry (hu₂_reg.of_le one_le_two) t x
    rw [← hd₁.deriv] at hd₁
    rw [← hd₂.deriv] at hd₂
    exact (hd₁.fun_sub hd₂).deriv
  have hlap_sub : spatialLaplacian (φ t) x =
      spatialLaplacian (u₁ t) x - spatialLaplacian (u₂ t) x :=
    spatialLaplacian_fun_sub hu₁_slice hu₂_slice x
  have hdx_sub : ∀ i : Fin d,
      partialDeriv i (φ t) x = partialDeriv i (u₁ t) x - partialDeriv i (u₂ t) x := fun i =>
    partialDeriv_fun_sub (hu₁_slice.of_le one_le_two) (hu₂_slice.of_le one_le_two) i x
  have heq₁ : deriv (fun s => u₁ s x) t + ν * spatialLaplacian (u₁ t) x =
      H₀ t x (spatialGrad (u₁ t) x) - F t x (m₁ t x) := by
    linarith [hHJB₁ t ht x]
  have heq₂ : deriv (fun s => u₂ s x) t + ν * spatialLaplacian (u₂ t) x =
      H₀ t x (spatialGrad (u₂ t) x) - F t x (m₂ t x) := by
    linarith [hHJB₂ t ht x]
  have hcomb : deriv (fun s => φ s x) t + ν * spatialLaplacian (φ t) x =
      (H₀ t x (spatialGrad (u₁ t) x) - F t x (m₁ t x)) -
        (H₀ t x (spatialGrad (u₂ t) x) - F t x (m₂ t x)) := by
    rw [hdt_sub, hlap_sub]
    linarith
  dsimp only [g₁, g₂]
  rw [hcomb]
  simp only [hdx_sub]
  have hsum : (∑ i : Fin d,
      ((m₁ t x * DpH₀ t x (spatialGrad (u₁ t) x) i -
          m₂ t x * DpH₀ t x (spatialGrad (u₂ t) x) i) *
        (partialDeriv i (u₁ t) x - partialDeriv i (u₂ t) x))) =
      (∑ i : Fin d,
        m₁ t x * (DpH₀ t x (spatialGrad (u₁ t) x) i *
            (partialDeriv i (u₁ t) x - partialDeriv i (u₂ t) x))) -
        ∑ i : Fin d,
          m₂ t x * (DpH₀ t x (spatialGrad (u₂ t) x) i *
            (partialDeriv i (u₁ t) x - partialDeriv i (u₂ t) x)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, mul_sub (m₁ t x), mul_sub (m₂ t x), Finset.mul_sum, Finset.mul_sum]
  ring

/-- **Pointwise strict monotonicity of a local coupling implies the spacetime Lasry–Lions
positivity condition** (connecting local strict monotonicity `StrictMono (F t x)` to eq. (1.22),
printed p. 13 of Gomes, Pimentel, and Voskanyan 2016): for `T > 0`, continuous `F`, and continuous
spatially periodic densities `m₁, m₂`, if `m₁ t₀ x₀ ≠ m₂ t₀ x₀` for some `t₀ ∈ [0, T]` and `x₀`,
then the spacetime coupling integral on `(0, T) × (0, 1]^d` is strictly positive. -/
theorem spacetime_coupling_pos_of_strictMono {d : ℕ} {T : ℝ} (hT : 0 < T)
    (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (m₁ m₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hm₁_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (m₁ t))
    (hm₂_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (m₂ t))
    (hm₁_cont : Continuous (Function.uncurry m₁))
    (hm₂_cont : Continuous (Function.uncurry m₂))
    (hF_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) × ℝ => F q.1 q.2.1 q.2.2))
    (hF_mono : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), StrictMono (F t x))
    (hdiff : ∃ t ∈ Icc (0 : ℝ) T, ∃ x : EuclideanSpace ℝ (Fin d), m₁ t x ≠ m₂ t x) :
    0 < ∫ t in Ioo (0 : ℝ) T, ∫ x in euclideanCell d,
      (F t x (m₁ t x) - F t x (m₂ t x)) * (m₁ t x - m₂ t x) := by
  let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p => (F p.1 p.2 (m₁ p.1 p.2) - F p.1 p.2 (m₂ p.1 p.2)) * (m₁ p.1 p.2 - m₂ p.1 p.2)
  have hg_cont : Continuous g := by
    have hFm₁ : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => F p.1 p.2 (m₁ p.1 p.2)) :=
      hF_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk hm₁_cont))
    have hFm₂ : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => F p.1 p.2 (m₂ p.1 p.2)) :=
      hF_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk hm₂_cont))
    exact (hFm₁.sub hFm₂).mul (hm₁_cont.sub hm₂_cont)
  have hg_nonneg : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ g (t, x) := by
    intro t ht x
    rcases lt_trichotomy (m₁ t x) (m₂ t x) with hlt | heq | hgt
    · have hFlt := hF_mono t ht x hlt
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hFlt.le) (sub_nonpos.mpr hlt.le)
    · simp [g, heq]
    · have hFgt := hF_mono t ht x hgt
      exact mul_nonneg (sub_nonneg.mpr hFgt.le) (sub_nonneg.mpr hgt.le)
  have hg_int := integrable_cylinderCell_of_continuous (T := T) hg_cont
  have hprod : (∫ t in Ioo (0 : ℝ) T, ∫ x in euclideanCell d, g (t, x)) =
      ∫ p, g p ∂((volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict (euclideanCell d))) :=
    (integral_prod g hg_int).symm
  change 0 < ∫ t in Ioo (0 : ℝ) T, ∫ x in euclideanCell d, g (t, x)
  rw [hprod]
  let μ := (volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict (euclideanCell d))
  have hae_nonneg : 0 ≤ᵐ[μ] g := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    refine (ae_restrict_iff' (measurableSet_Ioo.prod (measurableSet_euclideanCell d))).mpr ?_
    exact Eventually.of_forall fun ⟨t, x⟩ ⟨ht, _⟩ => hg_nonneg t ht x
  have hint_nonneg : 0 ≤ ∫ p, g p ∂μ := integral_nonneg_of_ae hae_nonneg
  refine lt_of_le_of_ne hint_nonneg ?_
  intro hzero_symm
  have hae_zero : g =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hae_nonneg hg_int).mp hzero_symm.symm
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    (WithLp.ofLp) ⁻¹' Set.pi Set.univ (fun _ : Fin d => Ioo (0 : ℝ) 1)
  have hU_open : IsOpen U :=
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).preimage (PiLp.continuous_ofLp 2 _)
  let W : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Ioo (0 : ℝ) T ×ˢ U
  have hW_open : IsOpen W := isOpen_Ioo.prod hU_open
  have hW_sub : W ⊆ Ioo (0 : ℝ) T ×ˢ euclideanCell d := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨ht, fun i => Ioo_subset_Ioc_self (hx i (mem_univ i))⟩
  have hae_W : g =ᵐ[(volume.prod volume).restrict W] 0 := by
    dsimp only [μ] at hae_zero
    rw [Measure.prod_restrict] at hae_zero
    exact ae_mono (Measure.restrict_mono hW_sub le_rfl) hae_zero
  have hm_eq_W : ∀ p ∈ W, m₁ p.1 p.2 = m₂ p.1 p.2 := by
    rintro ⟨t, x⟩ hpW
    have hg0 : g (t, x) = 0 := by
      by_contra hne
      have hpos : 0 < g (t, x) := lt_of_le_of_ne (hg_nonneg t hpW.1 x) (Ne.symm hne)
      let V : Set (ℝ × EuclideanSpace ℝ (Fin d)) := W ∩ {q | 0 < g q}
      have hV_open : IsOpen V := hW_open.inter (isOpen_lt continuous_const hg_cont)
      have hV_ne : V.Nonempty := ⟨(t, x), hpW, hpos⟩
      have hV_pos : 0 < (volume.prod volume) V := hV_open.measure_pos (volume.prod volume) hV_ne
      have hV_zero : (volume.prod volume) V = 0 := by
        have hae_vol : ∀ᵐ q ∂(volume.prod volume), q ∈ W → g q = 0 :=
          (ae_restrict_iff' hW_open.measurableSet).mp hae_W
        have hnull : (volume.prod volume) {q | ¬(q ∈ W → g q = 0)} = 0 := ae_iff.mp hae_vol
        refine measure_mono_null (fun q hq => ?_) hnull
        intro hq0
        have hgt : 0 < g q := hq.2
        exact hgt.ne' (hq0 hq.1)
      exact hV_pos.ne' hV_zero
    rcases lt_trichotomy (m₁ t x) (m₂ t x) with hlt | heq | hgt
    · have hFlt := hF_mono t hpW.1 x hlt
      have hpos : 0 < g (t, x) :=
        mul_pos_of_neg_of_neg (sub_neg.mpr hFlt) (sub_neg.mpr hlt)
      exact (hpos.ne' hg0).elim
    · exact heq
    · have hFgt := hF_mono t hpW.1 x hgt
      have hpos : 0 < g (t, x) := mul_pos (sub_pos.mpr hFgt) (sub_pos.mpr hgt)
      exact (hpos.ne' hg0).elim
  obtain ⟨t₀, ht₀, x₀, hne₀⟩ := hdiff
  let k : Fin d → ℤ := fun i => -⌊x₀ i⌋
  let z₀ : EuclideanSpace ℝ (Fin d) := x₀ + WithLp.toLp 2 (fun i => (k i : ℝ))
  have hz₀_box : ∀ i : Fin d, z₀ i ∈ Icc (0 : ℝ) 1 := by
    intro i
    change x₀ i + ((-⌊x₀ i⌋ : ℤ) : ℝ) ∈ Icc (0 : ℝ) 1
    push_cast
    exact ⟨by linarith [Int.floor_le (x₀ i)], by linarith [Int.lt_floor_add_one (x₀ i)]⟩
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  let seq : ℕ → ℝ × EuclideanSpace ℝ (Fin d) := fun n =>
    ((1 - δ n) * t₀ + δ n * (T / 2),
      WithLp.toLp 2 (fun i => (1 - δ n) * z₀ i + δ n * (1 / 2)))
  have hseq_W : ∀ n : ℕ, seq n ∈ W := by
    intro n
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hδ_pos : 0 < δ n := div_pos one_pos hn2
    have hδ_lt : δ n < 1 :=
      (div_lt_one hn2).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp only [seq, W]
    refine ⟨⟨by nlinarith [ht₀.1], by nlinarith [ht₀.2]⟩, fun i _ => ?_⟩
    change (1 - δ n) * z₀ i + δ n * (1 / 2) ∈ Ioo (0 : ℝ) 1
    exact ⟨by nlinarith [(hz₀_box i).1], by nlinarith [(hz₀_box i).2]⟩
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    have heq : δ = fun n : ℕ => 1 / ((↑(n + 1) : ℝ) + 1) := by
      ext n; dsimp [δ]; push_cast; ring
    rw [heq]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hseq_tendsto : Tendsto seq atTop (𝓝 (t₀, z₀)) := by
    refine Tendsto.prodMk_nhds ?_ ?_
    · have ht_lim : Tendsto (fun n : ℕ => (1 - δ n) * t₀ + δ n * (T / 2))
          atTop (𝓝 ((1 - 0) * t₀ + 0 * (T / 2))) :=
        (((tendsto_const_nhds.sub hδ_tendsto).mul tendsto_const_nhds).add
          (hδ_tendsto.mul tendsto_const_nhds))
      simpa using ht_lim
    · have hpi : Tendsto (fun n : ℕ => fun i : Fin d => (1 - δ n) * z₀ i + δ n * (1 / 2))
          atTop (𝓝 (WithLp.ofLp z₀)) := by
        rw [tendsto_pi_nhds]
        intro i
        have hi_lim : Tendsto (fun n : ℕ => (1 - δ n) * z₀ i + δ n * (1 / 2))
            atTop (𝓝 ((1 - 0) * z₀ i + 0 * (1 / 2))) :=
          (((tendsto_const_nhds.sub hδ_tendsto).mul tendsto_const_nhds).add
            (hδ_tendsto.mul tendsto_const_nhds))
        simpa using hi_lim
      exact ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).tendsto (WithLp.ofLp z₀)).comp hpi
  have hz₀_eq : m₁ t₀ z₀ = m₂ t₀ z₀ := by
    have hdiff_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        m₁ p.1 p.2 - m₂ p.1 p.2) := hm₁_cont.sub hm₂_cont
    have hseq_zero : ∀ n : ℕ, m₁ (seq n).1 (seq n).2 - m₂ (seq n).1 (seq n).2 = 0 :=
      fun n => sub_eq_zero.mpr (hm_eq_W (seq n) (hseq_W n))
    exact sub_eq_zero.mp (tendsto_nhds_unique
      ((hdiff_cont.tendsto (t₀, z₀)).comp hseq_tendsto)
      (by simpa only [Function.comp_def, hseq_zero] using tendsto_const_nhds))
  rw [hm₁_per t₀ ht₀ k x₀, hm₂_per t₀ ht₀ k x₀] at hz₀_eq
  exact hne₀ hz₀_eq

/-- **Uniqueness of classical solutions to the time-dependent periodic MFG system** (Gomes,
Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems*, 2016, Theorem 1.3,
printed p. 13, generalized to convex `H₀(t, x, ·)` and `ν ≥ 0`): if `(u₁, m₁)` and `(u₂, m₂)` are
classical `C²` spatially periodic solutions of `-∂_t u - ν Δu + H₀(t, x, Du) = F(t, x, m)` and
`∂_t m - ν Δm - div(m DpH₀(t, x, Du)) = 0` on `[0, T] × ℝ^d` with nonnegative densities, matching
initial density `m₁ 0 = m₂ 0`, matching terminal value `u₁ T = u₂ T`, convex `H₀(t, x, ·)` with
supporting gradient `DpH₀`, and Lasry–Lions monotone coupling `F`, then `u₁ = u₂` and `m₁ = m₂`
throughout `[0, T] × ℝ^d`. -/
theorem periodic_mfg_unique_classical {d : ℕ} {T ν : ℝ} (hT : 0 < T) (hν : 0 ≤ ν)
    (H₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (DpH₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u₁ u₂ m₁ m₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hu₁_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (u₁ t))
    (hu₂_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (u₂ t))
    (hm₁_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (m₁ t))
    (hm₂_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (m₂ t))
    (hu₁_reg : ContDiff ℝ 2 (Function.uncurry u₁))
    (hu₂_reg : ContDiff ℝ 2 (Function.uncurry u₂))
    (hm₁_reg : ContDiff ℝ 2 (Function.uncurry m₁))
    (hm₂_reg : ContDiff ℝ 2 (Function.uncurry m₂))
    (hm₁_nonneg : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ m₁ t x)
    (hm₂_nonneg : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ m₂ t x)
    (hm₀_eq : ∀ x : EuclideanSpace ℝ (Fin d), m₁ 0 x = m₂ 0 x)
    (huT_eq : ∀ x : EuclideanSpace ℝ (Fin d), u₁ T x = u₂ T x)
    (hH₀_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      H₀ q.1 q.2.1 q.2.2))
    (hDpH₀_c1 : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      DpH₀ q.1 q.2.1 q.2.2))
    (hDpH₀_per : ∀ t ∈ Ioo (0 : ℝ) T, ∀ p : EuclideanSpace ℝ (Fin d),
      IsPeriodic (fun x => DpH₀ t x p))
    (hF_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) × ℝ => F q.1 q.2.1 q.2.2))
    (hH₀_conv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x p q : EuclideanSpace ℝ (Fin d),
      0 ≤ H₀ t x q - H₀ t x p - ∑ i : Fin d, DpH₀ t x p i * (q i - p i))
    (hF_strict : (∃ t ∈ Icc (0 : ℝ) T, ∃ x : EuclideanSpace ℝ (Fin d), m₁ t x ≠ m₂ t x) →
      0 < ∫ t in Ioo (0 : ℝ) T, ∫ x in euclideanCell d,
        (F t x (m₁ t x) - F t x (m₂ t x)) * (m₁ t x - m₂ t x))
    (hHJB₁ : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d),
      -deriv (fun s => u₁ s x) t - ν * spatialLaplacian (u₁ t) x +
        H₀ t x (spatialGrad (u₁ t) x) = F t x (m₁ t x))
    (hHJB₂ : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d),
      -deriv (fun s => u₂ s x) t - ν * spatialLaplacian (u₂ t) x +
        H₀ t x (spatialGrad (u₂ t) x) = F t x (m₂ t x))
    (hFP₁ : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d),
      deriv (fun s => m₁ s x) t - ν * spatialLaplacian (m₁ t) x -
        (∑ i : Fin d, partialDeriv i (fun y => m₁ t y * DpH₀ t y (spatialGrad (u₁ t) y) i) x) = 0)
    (hFP₂ : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d),
      deriv (fun s => m₂ s x) t - ν * spatialLaplacian (m₂ t) x -
        (∑ i : Fin d, partialDeriv i (fun y => m₂ t y * DpH₀ t y (spatialGrad (u₂ t) y) i) x) =
          0) :
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), u₁ t x = u₂ t x) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), m₁ t x = m₂ t x) := by
  have hFP₁_weak := fun φ hφ_per hφ_reg =>
    periodic_weakFP_of_classical hT.le ν DpH₀ u₁ m₁ hu₁_per hm₁_per hu₁_reg hm₁_reg
      hDpH₀_c1 hDpH₀_per hFP₁ φ hφ_per hφ_reg
  have hFP₂_weak := fun φ hφ_per hφ_reg =>
    periodic_weakFP_of_classical hT.le ν DpH₀ u₂ m₂ hu₂_per hm₂_per hu₂_reg hm₂_reg
      hDpH₀_c1 hDpH₀_per hFP₂ φ hφ_per hφ_reg
  have hpair := periodic_secondOrder_lasryLions_pairing ν H₀ DpH₀ F u₁ u₂ m₁ m₂
    hu₁_per hu₂_per hu₁_reg hu₂_reg hm₁_reg.continuous hm₂_reg.continuous
    hH₀_cont hDpH₀_c1.continuous hF_cont hm₀_eq huT_eq
    (fun t ht x => hHJB₁ t ⟨ht.1.le, ht.2⟩ x)
    (fun t ht x => hHJB₂ t ⟨ht.1.le, ht.2⟩ x)
    hFP₁_weak hFP₂_weak
  have hm_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), m₁ t x = m₂ t x := by
    by_contra hnot
    have hnot' : ∃ t ∈ Icc (0 : ℝ) T, ∃ x : EuclideanSpace ℝ (Fin d), m₁ t x ≠ m₂ t x := by
      simpa only [not_forall, exists_prop] using hnot
    have hcoup_pos : 0 < ∫ t in Ioo (0 : ℝ) T, ∫ x in euclideanCell d,
        (F t x (m₁ t x) - F t x (m₂ t x)) * (m₁ t x - m₂ t x) := hF_strict hnot'
    let fcoup : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p => (F p.1 p.2 (m₁ p.1 p.2) - F p.1 p.2 (m₂ p.1 p.2)) * (m₁ p.1 p.2 - m₂ p.1 p.2)
    have hfcoup_cont : Continuous fcoup := by
      have hFm₁ : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => F p.1 p.2 (m₁ p.1 p.2)) :=
        hF_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk hm₁_reg.continuous))
      have hFm₂ : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => F p.1 p.2 (m₂ p.1 p.2)) :=
        hF_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk hm₂_reg.continuous))
      exact (hFm₁.sub hFm₂).mul (hm₁_reg.continuous.sub hm₂_reg.continuous)
    let fbreg' : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p => (-H₀ p.1 p.2 (spatialGrad (u₁ p.1) p.2) +
          H₀ p.1 p.2 (spatialGrad (u₂ p.1) p.2)) * (m₁ p.1 p.2 - m₂ p.1 p.2) +
        ∑ i : Fin d,
          (m₁ p.1 p.2 * DpH₀ p.1 p.2 (spatialGrad (u₁ p.1) p.2) i -
              m₂ p.1 p.2 * DpH₀ p.1 p.2 (spatialGrad (u₂ p.1) p.2) i) *
            (partialDeriv i (u₁ p.1) p.2 - partialDeriv i (u₂ p.1) p.2)
    have hfbreg_cont : Continuous fbreg' := by
      have hH₁ : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
          H₀ p.1 p.2 (spatialGrad (u₁ p.1) p.2)) :=
        hH₀_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk
          (contDiff_one_spatialGrad_uncurry hu₁_reg).continuous))
      have hH₂ : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
          H₀ p.1 p.2 (spatialGrad (u₂ p.1) p.2)) :=
        hH₀_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk
          (contDiff_one_spatialGrad_uncurry hu₂_reg).continuous))
      have hDp₁ : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
          DpH₀ p.1 p.2 (spatialGrad (u₁ p.1) p.2)) :=
        hDpH₀_c1.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk
          (contDiff_one_spatialGrad_uncurry hu₁_reg).continuous))
      have hDp₂ : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
          DpH₀ p.1 p.2 (spatialGrad (u₂ p.1) p.2)) :=
        hDpH₀_c1.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk
          (contDiff_one_spatialGrad_uncurry hu₂_reg).continuous))
      refine ((hH₁.neg.add hH₂).mul (hm₁_reg.continuous.sub hm₂_reg.continuous)).add ?_
      refine continuous_finsetSum _ fun i _ => ?_
      exact ((hm₁_reg.continuous.mul ((EuclideanSpace.proj i).continuous.comp hDp₁)).sub
        (hm₂_reg.continuous.mul ((EuclideanSpace.proj i).continuous.comp hDp₂))).mul
        ((contDiff_one_partialDeriv_uncurry hu₁_reg i).continuous.sub
          (contDiff_one_partialDeriv_uncurry hu₂_reg i).continuous)
    have hsplit : (∫ t in Ioo (0 : ℝ) T, ∫ x in euclideanCell d,
        (fcoup (t, x) + fbreg' (t, x))) =
        (∫ t in Ioo (0 : ℝ) T, ∫ x in euclideanCell d, fcoup (t, x)) +
          ∫ t in Ioo (0 : ℝ) T, ∫ x in euclideanCell d, fbreg' (t, x) := by
      have hinner : ∀ t : ℝ,
          (∫ x in euclideanCell d, (fcoup (t, x) + fbreg' (t, x))) =
            (∫ x in euclideanCell d, fcoup (t, x)) + ∫ x in euclideanCell d, fbreg' (t, x) :=
        fun t => integral_add
          (integrableOn_euclideanCell (hfcoup_cont.comp (continuous_const.prodMk continuous_id)))
          (integrableOn_euclideanCell (hfbreg_cont.comp (continuous_const.prodMk continuous_id)))
      simp_rw [hinner]
      exact integral_add (integrableOn_Ioo_integral_cell hfcoup_cont)
        (integrableOn_Ioo_integral_cell hfbreg_cont)
    change (∫ t in Ioo (0 : ℝ) T, ∫ x in euclideanCell d, (fcoup (t, x) + fbreg' (t, x))) = 0
      at hpair
    rw [hsplit] at hpair
    have hbreg_nonneg : 0 ≤ ∫ t in Ioo (0 : ℝ) T, ∫ x in euclideanCell d, fbreg' (t, x) := by
      refine setIntegral_nonneg measurableSet_Ioo fun t ht => ?_
      refine setIntegral_nonneg (measurableSet_euclideanCell d) fun x _ => ?_
      have ht_Icc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
      exact bregman_lasryLions_nonneg (H₀ t) (DpH₀ t) (hH₀_conv t ht)
        x (spatialGrad (u₁ t) x) (spatialGrad (u₂ t) x)
        (hm₁_nonneg t ht_Icc x) (hm₂_nonneg t ht_Icc x)
    linarith
  have hu_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), u₁ t x = u₂ t x := by
    refine periodic_secondOrder_hjb_unique hT hν H₀ (fun t x => F t x (m₁ t x))
      u₁ u₂ hu₁_per hu₂_per hu₁_reg hu₂_reg hHJB₁ ?_ huT_eq
    intro t ht x
    rw [hHJB₂ t ht x, hm_eq t ⟨ht.1, ht.2.le⟩ x]
  exact ⟨hu_eq, hm_eq⟩

end
end MFG.Uniqueness
