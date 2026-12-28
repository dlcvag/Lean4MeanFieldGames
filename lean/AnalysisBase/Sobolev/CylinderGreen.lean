/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.Cylinder

/-!
# Time Green formulas on the cylinder

The integral identities here retain both time boundary terms and integrate over normalized
spatial Haar measure. Absolute continuity is a hypothesis on temporal representatives on
almost every spatial line. This module does not assert that weak Sobolev data admit such
representatives: that additional identification is needed before applying these formulas
to arbitrary Sobolev classes. Explicit integrability hypotheses prevent totalized Bochner
integrals from hiding missing assumptions.

The coordinate-Fubini proof is adapted from this project's `Domains/TorusModel.lean`,
which records its origin in `StationaryMFG/Periodic/WeakDerivative.lean` (Apache 2.0,
Copyright (c) 2026 Diogo Gomes). Here its regularity assumption is reduced to C¹;
the original proof already uses only continuity of the first derivative.

Source: `StationaryMFG/Periodic/WeakDerivative.lean` (Diogo Gomes, Apache 2.0), through
`AnalysisBase/Domains/TorusModel.lean`. This file is modified from it (the coordinate-Fubini
argument, modified). Source commit: `StationaryMFG` commit `d416e0a` (2026-05-28). See `NOTICE.md`.
-/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace AnalysisBase.Sobolev.CylinderGreen

/-- Time integration by parts, integrated over the whole spatial torus.
The temporal representatives are absolutely continuous on almost every spatial line;
all four integrals are required to exist. -/
theorem green_deriv {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {u v : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hu : ∀ᵐ x ∂torusMeasure d, AbsolutelyContinuousOnInterval (fun t => u (t, x)) 0 T)
    (hv : ∀ᵐ x ∂torusMeasure d, AbsolutelyContinuousOnInterval (fun t => v (t, x)) 0 T)
    (huv : Integrable (fun z => u z * deriv (fun t => v (t, z.2)) z.1)
      (cylinderMeasure d T))
    (hvu : Integrable (fun z => deriv (fun t => u (t, z.2)) z.1 * v z)
      (cylinderMeasure d T))
    (hzero : Integrable (fun x => u (0, x) * v (0, x)) (torusMeasure d))
    (hterm : Integrable (fun x => u (T, x) * v (T, x)) (torusMeasure d)) :
    (∫ z, u z * deriv (fun t => v (t, z.2)) z.1 ∂cylinderMeasure d T) =
      (∫ x, u (T, x) * v (T, x) ∂torusMeasure d) -
      (∫ x, u (0, x) * v (0, x) ∂torusMeasure d) -
      ∫ z, deriv (fun t => u (t, z.2)) z.1 * v z ∂cylinderMeasure d T := by
  simp only [cylinderMeasure] at huv hvu ⊢
  rw [integral_prod_symm _ huv, integral_prod_symm _ hvu]
  dsimp only
  have heq : (fun x => ∫ t in Ioo 0 T, u (t, x) * deriv (fun s => v (s, x)) t)
      =ᵐ[torusMeasure d] (fun x => u (T, x) * v (T, x) - u (0, x) * v (0, x) -
        ∫ t in Ioo 0 T, deriv (fun s => u (s, x)) t * v (t, x)) := by
    filter_upwards [hu, hv] with x hux hvx
    simpa only [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
      using hux.integral_mul_deriv_eq_deriv_mul hvx
  have hdiff : Integrable (fun x => u (T, x) * v (T, x) - u (0, x) * v (0, x))
      (torusMeasure d) := hterm.sub hzero
  have hvu_right : Integrable
      (fun x => ∫ t in Ioo 0 T, deriv (fun s => u (s, x)) t * v (t, x))
      (torusMeasure d) := hvu.integral_prod_right
  rw [integral_congr_ae heq, integral_sub hdiff hvu_right,
    integral_sub hterm hzero]

/-- Green's formula using specified derivative fields.  The fields agree almost
 everywhere with actual derivatives of the absolutely continuous time representatives. -/
theorem green {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {u v du dv : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hu : ∀ᵐ x ∂torusMeasure d, AbsolutelyContinuousOnInterval (fun t => u (t, x)) 0 T)
    (hv : ∀ᵐ x ∂torusMeasure d, AbsolutelyContinuousOnInterval (fun t => v (t, x)) 0 T)
    (hdu : ∀ᵐ z ∂cylinderMeasure d T, HasDerivAt (fun t => u (t, z.2)) (du z) z.1)
    (hdv : ∀ᵐ z ∂cylinderMeasure d T, HasDerivAt (fun t => v (t, z.2)) (dv z) z.1)
    (huv : Integrable (fun z => u z * dv z) (cylinderMeasure d T))
    (hvu : Integrable (fun z => du z * v z) (cylinderMeasure d T))
    (hzero : Integrable (fun x => u (0, x) * v (0, x)) (torusMeasure d))
    (hterm : Integrable (fun x => u (T, x) * v (T, x)) (torusMeasure d)) :
    (∫ z, u z * dv z ∂cylinderMeasure d T) =
      (∫ x, u (T, x) * v (T, x) ∂torusMeasure d) -
      (∫ x, u (0, x) * v (0, x) ∂torusMeasure d) -
      ∫ z, du z * v z ∂cylinderMeasure d T := by
  have heqUV : (fun z => u z * deriv (fun t => v (t, z.2)) z.1)
      =ᵐ[cylinderMeasure d T] (fun z => u z * dv z) := by
    filter_upwards [hdv] with z hz
    rw [hz.deriv]
  have heqVU : (fun z => deriv (fun t => u (t, z.2)) z.1 * v z)
      =ᵐ[cylinderMeasure d T] (fun z => du z * v z) := by
    filter_upwards [hdu] with z hz
    rw [hz.deriv]
  have h := green_deriv hT hu hv (huv.congr heqUV.symm) (hvu.congr heqVU.symm) hzero hterm
  rwa [integral_congr_ae heqUV, integral_congr_ae heqVU] at h

/-- Conjugate-exponent data ensure every product in Green's formula is integrable.
This is a representative-level statement, not yet a trace theorem for the weak graph. -/
theorem green_holder {d : ℕ} {T : ℝ} {p q : ℝ≥0∞} [ENNReal.HolderTriple p q 1]
    (hT : 0 ≤ T) {u v du dv : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hu : ∀ᵐ x ∂torusMeasure d, AbsolutelyContinuousOnInterval (fun t => u (t, x)) 0 T)
    (hv : ∀ᵐ x ∂torusMeasure d, AbsolutelyContinuousOnInterval (fun t => v (t, x)) 0 T)
    (hdu : ∀ᵐ z ∂cylinderMeasure d T, HasDerivAt (fun t => u (t, z.2)) (du z) z.1)
    (hdv : ∀ᵐ z ∂cylinderMeasure d T, HasDerivAt (fun t => v (t, z.2)) (dv z) z.1)
    (huLp : MemLp u p (cylinderMeasure d T)) (hvLp : MemLp v q (cylinderMeasure d T))
    (hduLp : MemLp du p (cylinderMeasure d T)) (hdvLp : MemLp dv q (cylinderMeasure d T))
    (hu0 : MemLp (fun x => u (0, x)) p (torusMeasure d))
    (hv0 : MemLp (fun x => v (0, x)) q (torusMeasure d))
    (huT : MemLp (fun x => u (T, x)) p (torusMeasure d))
    (hvT : MemLp (fun x => v (T, x)) q (torusMeasure d)) :
    (∫ z, u z * dv z ∂cylinderMeasure d T) =
      (∫ x, u (T, x) * v (T, x) ∂torusMeasure d) -
      (∫ x, u (0, x) * v (0, x) ∂torusMeasure d) -
      ∫ z, du z * v z ∂cylinderMeasure d T :=
  green hT hu hv hdu hdv (huLp.integrable_mul hdvLp) (hduLp.integrable_mul hvLp)
    (hu0.integrable_mul hv0) (huT.integrable_mul hvT)

/-- Green's formula for two periodic C¹ Euclidean-extension tests.
All cylinder and boundary products are integrable by compactness, without extra hypotheses. -/
theorem green_c1 {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (u v : C1PeriodicTest d) :
    (∫ z, u.toCylinder z * v.timeDeriv z ∂cylinderMeasure d T) =
      (∫ x, u.toCylinder (T, x) * v.toCylinder (T, x) ∂torusMeasure d) -
      (∫ x, u.toCylinder (0, x) * v.toCylinder (0, x) ∂torusMeasure d) -
      ∫ z, u.timeDeriv z * v.toCylinder z ∂cylinderMeasure d T := by
  apply green hT
  · exact Eventually.of_forall fun x =>
      (u.contDiff_time x).contDiffOn.absolutelyContinuousOnInterval
  · exact Eventually.of_forall fun x =>
      (v.contDiff_time x).contDiffOn.absolutelyContinuousOnInterval
  · exact Eventually.of_forall fun z => u.hasDerivAt_time z.2 z.1
  · exact Eventually.of_forall fun z => v.hasDerivAt_time z.2 z.1
  · exact integrable_mul_test ((u.toCylinder_memLp_top T).integrable (by simp))
      (v.timeDeriv_memLp_top T)
  · exact integrable_mul_test ((u.timeDeriv_memLp_top T).integrable (by simp))
      (v.toCylinder_memLp_top T)
  · exact ((u.slice_memLp_top 0).integrable (by simp)).mul_of_top_left
      (v.slice_memLp_top 0)
  · exact ((u.slice_memLp_top T).integrable (by simp)).mul_of_top_left
      (v.slice_memLp_top T)

/-- A test vanishing at the terminal face leaves only the initial boundary pairing. -/
theorem green_c1_zero_terminal {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (u v : C1PeriodicTest d) (hv : v.VanishesAt T) :
    (∫ z, u.toCylinder z * v.timeDeriv z ∂cylinderMeasure d T) =
      -(∫ x, u.toCylinder (0, x) * v.toCylinder (0, x) ∂torusMeasure d) -
      ∫ z, u.timeDeriv z * v.toCylinder z ∂cylinderMeasure d T := by
  have hvT (x : UnitAddTorus (Fin d)) : v.toCylinder (T, x) = 0 := hv _
  simpa only [hvT, mul_zero, integral_zero, zero_sub] using green_c1 hT u v

/-- A test vanishing at the initial face leaves only the terminal boundary pairing. -/
theorem green_c1_zero_initial {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (u v : C1PeriodicTest d) (hv : v.VanishesAt 0) :
    (∫ z, u.toCylinder z * v.timeDeriv z ∂cylinderMeasure d T) =
      (∫ x, u.toCylinder (T, x) * v.toCylinder (T, x) ∂torusMeasure d) -
      ∫ z, u.timeDeriv z * v.toCylinder z ∂cylinderMeasure d T := by
  have hv0 (x : UnitAddTorus (Fin d)) : v.toCylinder (0, x) = 0 := hv _
  simpa only [hv0, mul_zero, integral_zero, sub_zero] using green_c1 hT u v

/-- The time component of the weak graph includes every classical periodic C¹ test. -/
theorem hasWeakTimeDeriv_c1 {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (u : C1PeriodicTest d) :
    HasWeakTimeDeriv (T := T) u.toCylinder u.timeDeriv := by
  refine ⟨(u.toCylinder_memLp_top T).integrable (by simp),
    (u.timeDeriv_memLp_top T).integrable (by simp), fun φ hφ => ?_⟩
  have hzero (x : UnitAddTorus (Fin d)) : φ.toCylinder (0, x) = 0 := hφ.1 _
  have hterm (x : UnitAddTorus (Fin d)) : φ.toCylinder (T, x) = 0 := hφ.2 _
  have h := green_c1 hT u φ
  simp only [hzero, hterm, mul_zero, integral_zero, sub_self, zero_sub] at h
  linarith

/-- Coordinate Fubini and periodic endpoint cancellation make the integral of a derivative zero. -/
private theorem integral_pi_partialDeriv_eq_zero_c1 {d : ℕ}
    (F : (Fin d → ℝ) → ℝ) (hF_smooth : ContDiff ℝ (1 : ℕ∞ω) F)
    (hF_per : ∀ (k : Fin d → ℤ) x, F (x + fun j => (k j : ℝ)) = F x) (i : Fin d) :
    (∫ x in piCell d, fderiv ℝ F x (Pi.single i 1)) = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (Fin.size_positive i).ne' with ⟨n, rfl⟩
  set e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i with he_def
  have hem : MeasurePreserving e (volume) ((volume).prod (volume)) := by
    have := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
    convert this using 1
  have he_symm_eq : ∀ p : ℝ × (Fin n → ℝ),
      e.symm p = i.insertNth p.1 p.2 := by
    intro p
    rfl
  have hpre :
      e.symm ⁻¹' piCell (n + 1) =
        Ioc (0 : ℝ) 1 ×ˢ pi (univ : Set (Fin n)) (fun _ => Ioc (0 : ℝ) 1) := by
    ext ⟨t, y⟩
    simp only [mem_preimage, piCell, mem_ofPred_eq, mem_prod, mem_Ioc, Set.mem_pi,
      mem_univ, true_imp_iff]
    rw [he_symm_eq]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have h1 := h i
        rw [Fin.insertNth_apply_same] at h1
        exact h1
      · intro j
        have hj := h (i.succAbove j)
        rw [Fin.insertNth_apply_succAbove] at hj
        exact hj
    · rintro ⟨ht, hy⟩
      intro j
      rcases Fin.eq_self_or_eq_succAbove i j with hj | ⟨k, rfl⟩
      · subst hj
        rw [Fin.insertNth_apply_same]
        exact ht
      · rw [Fin.insertNth_apply_succAbove]
        exact hy k
  have hCont_full : Continuous fun x : Fin (n + 1) → ℝ =>
      fderiv ℝ F x (Pi.single i 1) :=
    (hF_smooth.continuous_fderiv (by decide : (1 : ℕ∞ω) ≠ 0)).clm_apply
      continuous_const
  have he_symm_cont : Continuous (e.symm : ℝ × (Fin n → ℝ) → Fin (n + 1) → ℝ) := by
    change Continuous
      (fun p : ℝ × (Fin n → ℝ) => i.insertNth (α := fun _ => ℝ) p.1 p.2)
    exact Continuous.finInsertNth (A := fun _ => ℝ) i continuous_fst continuous_snd
  have hCont : Continuous fun p : ℝ × (Fin n → ℝ) =>
      fderiv ℝ F (e.symm p) (Pi.single i 1) :=
    hCont_full.comp he_symm_cont
  have hsymm_meas : MeasurePreserving e.symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) volume :=
    hem.symm
  have hcube_image : (piCell (n + 1) : Set (Fin (n + 1) → ℝ)) =
      e.symm '' (e.symm ⁻¹' piCell (n + 1)) :=
    (Set.image_preimage_eq _ e.symm.surjective).symm
  rw [hcube_image,
      hsymm_meas.setIntegral_image_emb e.symm.measurableEmbedding
        (fun x => fderiv ℝ F x (Pi.single i 1)) _,
      hpre]
  have hcompact :
      IsCompact (Icc (0 : ℝ) 1 ×ˢ pi (univ : Set (Fin n)) fun _ => Icc (0 : ℝ) 1) := by
    refine isCompact_Icc.prod ?_
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  have hsub :
      Ioc (0 : ℝ) 1 ×ˢ pi (univ : Set (Fin n)) (fun _ => Ioc (0 : ℝ) 1) ⊆
        Icc (0 : ℝ) 1 ×ˢ pi (univ : Set (Fin n)) fun _ => Icc (0 : ℝ) 1 := by
    intro p hp
    refine ⟨?_, ?_⟩
    · exact Ioc_subset_Icc_self hp.1
    · intro j _
      exact Ioc_subset_Icc_self (hp.2 j (mem_univ _))
  have hLocInt :
      LocallyIntegrable (fun p : ℝ × (Fin n → ℝ) =>
        fderiv ℝ F (e.symm p) (Pi.single i 1))
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
    exact hCont.locallyIntegrable
  have hIntegrableOnCompact :
      IntegrableOn (fun p : ℝ × (Fin n → ℝ) =>
        fderiv ℝ F (e.symm p) (Pi.single i 1))
        (Icc (0 : ℝ) 1 ×ˢ pi (univ : Set (Fin n)) fun _ => Icc (0 : ℝ) 1)
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
    hLocInt.integrableOn_isCompact hcompact
  have hIntegrableOn :
      IntegrableOn (fun p : ℝ × (Fin n → ℝ) =>
        fderiv ℝ F (e.symm p) (Pi.single i 1))
        (Ioc (0 : ℝ) 1 ×ˢ pi (univ : Set (Fin n)) (fun _ => Ioc (0 : ℝ) 1))
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
    hIntegrableOnCompact.mono_set hsub
  have hIntOnRestrict :
      Integrable (fun p : ℝ × (Fin n → ℝ) =>
          fderiv ℝ F (e.symm p) (Pi.single i 1))
        (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)).prod
          ((volume : Measure (Fin n → ℝ)).restrict
            (pi (univ : Set (Fin n)) fun _ => Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact hIntegrableOn
  have hFubini :
      ∫ p in Ioc (0 : ℝ) 1 ×ˢ pi (univ : Set (Fin n)) (fun _ => Ioc (0 : ℝ) 1),
          fderiv ℝ F (e.symm p) (Pi.single i 1)
          ∂((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) =
        ∫ y in pi (univ : Set (Fin n)) (fun _ => Ioc (0 : ℝ) 1),
          ∫ t in Ioc (0 : ℝ) 1,
            fderiv ℝ F (i.insertNth t y) (Pi.single i 1) := by
    rw [← Measure.prod_restrict]
    rw [integral_prod_symm _ hIntOnRestrict]
    rfl
  rw [hFubini]
  have hzero :
      ∀ y : Fin n → ℝ,
        ∫ t in Ioc (0 : ℝ) 1,
            fderiv ℝ F (i.insertNth t y) (Pi.single i 1) = 0 := by
    intro y
    set Fy : ℝ → ℝ := fun t => F (i.insertNth t y) with hFy_def
    have hins_smooth : ContDiff ℝ (1 : ℕ∞ω)
        (fun t : ℝ => i.insertNth (α := fun _ => ℝ) t y) := by
      rw [contDiff_pi]
      intro j
      rcases Fin.eq_self_or_eq_succAbove i j with hj | ⟨k, rfl⟩
      · subst hj
        simp_rw [Fin.insertNth_apply_same]
        exact contDiff_id
      · simp_rw [Fin.insertNth_apply_succAbove]
        exact contDiff_const
    have hFy_smooth : ContDiff ℝ (1 : ℕ∞ω) Fy := hF_smooth.comp hins_smooth
    have hFy_deriv : ∀ t : ℝ,
        HasDerivAt Fy
          (fderiv ℝ F (i.insertNth t y) (Pi.single i 1)) t := by
      intro t
      have hF_diff : HasFDerivAt F (fderiv ℝ F (i.insertNth t y))
          (i.insertNth t y) :=
        ((hF_smooth.differentiable (by decide : (1 : ℕ∞ω) ≠ 0))
          (i.insertNth t y)).hasFDerivAt
      have hins_deriv :
          HasDerivAt (fun t : ℝ => i.insertNth (α := fun _ => ℝ) t y)
            (Pi.single (M := fun _ => ℝ) i (1 : ℝ)) t := by
        rw [hasDerivAt_pi]
        intro j
        rcases Fin.eq_self_or_eq_succAbove i j with hj | ⟨k, rfl⟩
        · subst hj
          simp_rw [Fin.insertNth_apply_same, Pi.single_eq_same]
          exact hasDerivAt_id _
        · simp_rw [Fin.insertNth_apply_succAbove]
          have hne : i.succAbove k ≠ i := Fin.succAbove_ne i k
          rw [Pi.single_eq_of_ne hne]
          exact hasDerivAt_const _ _
      have hcomp := hF_diff.comp_hasDerivAt t hins_deriv
      exact hcomp
    have hFy'_cont : Continuous fun t =>
        fderiv ℝ F (i.insertNth t y) (Pi.single i 1) := by
      have hcont : Continuous (fun t : ℝ => i.insertNth (α := fun _ => ℝ) t y) :=
        Continuous.finInsertNth (A := fun _ => ℝ) i continuous_id continuous_const
      exact hCont_full.comp hcont
    have hFy'_int :
        IntervalIntegrable
          (fun t => fderiv ℝ F (i.insertNth t y) (Pi.single i 1))
          volume 0 1 := hFy'_cont.intervalIntegrable _ _
    have hFTC :
        ∫ t in (0 : ℝ)..1,
            fderiv ℝ F (i.insertNth t y) (Pi.single i 1) =
          Fy 1 - Fy 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hFy_deriv t) hFy'_int
    rw [show (∫ t in Ioc (0 : ℝ) 1,
              fderiv ℝ F (i.insertNth t y) (Pi.single i 1)) =
            ∫ t in (0 : ℝ)..1,
              fderiv ℝ F (i.insertNth t y) (Pi.single i 1) from ?_]
    · rw [hFTC]
      have hperFy : Fy 1 = Fy 0 := by
        have hper_apply :
            F (i.insertNth (0 : ℝ) y +
                fun j => (((Pi.single (M := fun _ => ℤ) i (1 : ℤ)) j : ℤ) : ℝ)) =
              F (i.insertNth (0 : ℝ) y) :=
          hF_per (Pi.single (M := fun _ => ℤ) i (1 : ℤ)) _
        change F (i.insertNth (1 : ℝ) y) = F (i.insertNth (0 : ℝ) y)
        convert hper_apply using 2
        ext j
        rcases Fin.eq_self_or_eq_succAbove i j with hj | ⟨k, rfl⟩
        · subst hj
          simp
        · simp [Fin.succAbove_ne]
      rw [hperFy]; ring
    · rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  simp_rw [hzero]
  simp

/-- A C¹ periodic Euclidean derivative has zero integral over the full cell. -/
theorem integral_partialDeriv_eq_zero_c1 {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (hfp : IsPeriodic f) (i : Fin d) :
    (∫ x in euclideanCell d, partialDeriv i f x) = 0 := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have hdiff (x : Fin d → ℝ) :
      fderiv ℝ (f ∘ e) x (Pi.single i 1) = partialDeriv i f (e x) := by
    exact congrArg (fun A : (Fin d → ℝ) →L[ℝ] ℝ => A (Pi.single i 1))
      (((hf.differentiable (by decide) (e x)).hasFDerivAt.comp x e.hasFDerivAt).fderiv)
  rw [← (toLp_cell_measurePreserving d).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding (partialDeriv i f)]
  change (∫ x in piCell d, partialDeriv i f (e x)) = 0
  simp_rw [← hdiff]
  apply integral_pi_partialDeriv_eq_zero_c1 _ (hf.comp e.contDiff)
  intro k x
  exact hfp k (e x)

/-- Full-cell integration by parts for C¹ periodic Euclidean functions.
The proof uses coordinate Fubini, the fundamental theorem of calculus and the product rule. -/
theorem periodic_cell_integration_by_parts_c1 {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hfp : IsPeriodic f) (hgp : IsPeriodic g) (i : Fin d) :
    (∫ x in euclideanCell d, partialDeriv i f x * g x) =
      -(∫ x in euclideanCell d, f x * partialDeriv i g x) := by
  have hprod : IsPeriodic (fun x => f x * g x) := by
    intro k x
    dsimp only
    rw [hfp k x, hgp k x]
  have hz := integral_partialDeriv_eq_zero_c1 (hf.mul hg) hprod i
  have hmul (x : EuclideanSpace ℝ (Fin d)) :
      partialDeriv i (fun y => f y * g y) x =
        partialDeriv i f x * g x + f x * partialDeriv i g x := by
    unfold partialDeriv
    rw [fderiv_fun_mul (hf.differentiable (by decide) x)
      (hg.differentiable (by decide) x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp_rw [hmul] at hz
  have hdf : Continuous (partialDeriv i f) :=
    (hf.continuous_fderiv (by decide)).clm_apply continuous_const
  have hdg : Continuous (partialDeriv i g) :=
    (hg.continuous_fderiv (by decide)).clm_apply continuous_const
  have hab : IntegrableOn (fun x => partialDeriv i f x * g x) (euclideanCell d) :=
    integrableOn_euclideanCell (hdf.mul hg.continuous)
  have hcd : IntegrableOn (fun x => f x * partialDeriv i g x) (euclideanCell d) :=
    integrableOn_euclideanCell (hf.continuous.mul hdg)
  rw [integral_add hab hcd] at hz
  linarith

/-- A spatial slice differentiates by inserting a zero time component. -/
theorem partialDeriv_c1_slice {d : ℕ} (φ : C1PeriodicTest d) (t : ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun y => φ (t, y)) x =
      fderiv ℝ φ (t, x) (0, EuclideanSpace.single i 1) := by
  exact congrArg (fun A : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ =>
    A (EuclideanSpace.single i 1))
    (((φ.contDiff.differentiable (by decide) (t, x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right t x)).fderiv)

/-- A descended C¹ spatial derivative recovers the derivative of the original periodic lift. -/
theorem spaceDeriv_c1_lift {d : ℕ} (φ : C1PeriodicTest d) (t : ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    φ.spaceDeriv i (t, torusQuotient d x) = partialDeriv i (fun y => φ (t, y)) x := by
  change fderiv ℝ φ (t, torusSection d (torusQuotient d x))
    (0, EuclideanSpace.single i 1) = _
  rw [← partialDeriv_c1_slice]
  exact ((φ.periodic t).partialDeriv i).periodize_restrict x

/-- Spatial Green's formula on the full cylinder for C¹ periodic tests; no spatial face remains. -/
theorem spatial_green_c1 {d : ℕ} (T : ℝ) (u v : C1PeriodicTest d) (i : Fin d) :
    (∫ z, u.spaceDeriv i z * v.toCylinder z ∂cylinderMeasure d T) =
      -(∫ z, u.toCylinder z * v.spaceDeriv i z ∂cylinderMeasure d T) := by
  have huv := integrable_mul_test ((u.spaceDeriv_memLp_top T i).integrable (by simp))
    (v.toCylinder_memLp_top T)
  have hvu := integrable_mul_test ((u.toCylinder_memLp_top T).integrable (by simp))
    (v.spaceDeriv_memLp_top T i)
  simp only [cylinderMeasure] at huv hvu ⊢
  rw [integral_prod _ huv, integral_prod _ hvu, ← integral_neg]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  dsimp only
  rw [integral_lift d, integral_lift d]
  simp_rw [spaceDeriv_c1_lift, C1PeriodicTest.toCylinder_lift]
  exact periodic_cell_integration_by_parts_c1
    (u.contDiff.comp (contDiff_const.prodMk contDiff_id))
    (v.contDiff.comp (contDiff_const.prodMk contDiff_id)) (u.periodic t) (v.periodic t) i

/-- Every classical periodic C¹ cylinder test has its expected weak spatial derivatives. -/
theorem hasWeakSpaceDeriv_c1 {d : ℕ} (T : ℝ) (u : C1PeriodicTest d) (i : Fin d) :
    HasWeakSpaceDeriv (T := T) i u.toCylinder (u.spaceDeriv i) := by
  refine ⟨(u.toCylinder_memLp_top T).integrable (by simp),
    (u.spaceDeriv_memLp_top T i).integrable (by simp), fun φ => ?_⟩
  exact spatial_green_c1 T u φ i

/-- The native Lp value and derivative data of a classical periodic C¹ test. -/
noncomputable def c1Jet {d : ℕ} (T : ℝ) (p : ℝ≥0∞) (u : C1PeriodicTest d) : Jet d T p :=
  fun j => match j with
    | none => ((u.toCylinder_memLp_top T).mono_exponent le_top).toLp u.toCylinder
    | some none => ((u.timeDeriv_memLp_top T).mono_exponent le_top).toLp u.timeDeriv
    | some (some i) => ((u.spaceDeriv_memLp_top T i).mono_exponent le_top).toLp (u.spaceDeriv i)

/-- The closed graph contains the value and classical derivatives of every C¹ periodic test. -/
theorem c1Jet_mem_weakGraph {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : C1PeriodicTest d) :
    c1Jet T p u ∈ weakGraph d T p := by
  rw [mem_weakGraph_iff]
  have hu : (c1Jet T p u none : ℝ × UnitAddTorus (Fin d) → ℝ)
      =ᵐ[cylinderMeasure d T] u.toCylinder :=
    MemLp.coeFn_toLp ((u.toCylinder_memLp_top T).mono_exponent le_top)
  have hdu : (c1Jet T p u (some none) : ℝ × UnitAddTorus (Fin d) → ℝ)
      =ᵐ[cylinderMeasure d T] u.timeDeriv :=
    MemLp.coeFn_toLp ((u.timeDeriv_memLp_top T).mono_exponent le_top)
  refine ⟨(hasWeakTimeDeriv_congr hu hdu).mpr (hasWeakTimeDeriv_c1 hT u), ?_⟩
  intro i
  have hdx : (c1Jet T p u (some (some i)) : ℝ × UnitAddTorus (Fin d) → ℝ)
      =ᵐ[cylinderMeasure d T] u.spaceDeriv i :=
    MemLp.coeFn_toLp ((u.spaceDeriv_memLp_top T i).mono_exponent le_top)
  exact (hasWeakSpaceDeriv_congr hu hdx).mpr (hasWeakSpaceDeriv_c1 T u i)

/-- A classical C¹ periodic test gives a genuine element of the candidate Sobolev graph. -/
noncomputable def c1SobolevGraph {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : C1PeriodicTest d) : SobolevGraph d T p :=
  ⟨c1Jet T p u, c1Jet_mem_weakGraph hT p u⟩

end AnalysisBase.Sobolev.CylinderGreen

