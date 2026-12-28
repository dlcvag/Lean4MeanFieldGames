/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel
import AnalysisBase.Sobolev.CylinderGreen
import AnalysisBase.Domains.BoxIntegrationByParts
import PDEBase.FokkerPlanck.ClassicalBasics
import MFG.TimeDependentExistence.CongestionBounds
import AnalysisBase.Domains.TorusCellCalculus
import PDEBase.FokkerPlanck.CellSlices

/-!
# Space-Time Integral Bounds for Time-Dependent Congestion MFG

This file formalizes Chapter 9, §9.2.1, Propositions 9.9 and 9.10 (equations (9.5)–(9.6),
printed pp. 86–87) of Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game
Systems* (2016), for classical spatially periodic solutions `(u, m)` on `𝕋ᵈ × [0, T]` of the
congestion MFG system (9.3)–(9.4):

- `MFG.TimeDependentExistence.congestion_spacetime_grad_inv_density_bound`: Proposition 9.9
  (pp. 86–87), `∫_0^T ∫ |Du|^γ / m^ᾱ dx dt ≤ C` for `1 ≤ γ < 2`, `0 < α < 1`, `ᾱ = (γ - 1) α`.
- `MFG.TimeDependentExistence.congestion_spacetime_grad_weighted_density_bound`: Proposition 9.10
  (p. 87), `∫_0^T ∫ |Du|^γ m^(1 - ᾱ) dx dt ≤ C` for `1 < γ < 2`, `0 < α < 1`, `ᾱ = (γ - 1) α`.
  (Note: `1 < γ` is required so that `1 / γ' = 1 - 1 / γ > 0`.)
-/

namespace MFG.TimeDependentExistence

open MeasureTheory Set Topology
open AnalysisBase.Sobolev.CylinderGreen (integral_partialDeriv_eq_zero_c1 periodic_cell_integration_by_parts_c1)
open AnalysisBase.Domains.CellCalculus
  (isCompact_closedCell integral_one_euclideanCell contDiff_one_partialDeriv)
open PDEBase.FokkerPlanck.CellSlices
  (hasDerivWithinAt_slice_t_eq continuousOn_derivWithin_slice_t)

private abbrev E' (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Private torus-calculus and FTC/Fubini helpers -/

private lemma integral_derivWithin_slice_eq_sub {d : ℕ} {T : ℝ} (hT : 0 < T)
    {g : E' d × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Set.univ ×ˢ Set.Icc 0 T)) :
    (∫ s in Ioc 0 T, ∫ x in AnalysisBase.Domains.euclideanCell d,
      derivWithin (fun τ => g (x, τ)) (Icc 0 T) s) =
    (∫ x in AnalysisBase.Domains.euclideanCell d, g (x, T)) -
      (∫ x in AnalysisBase.Domains.euclideanCell d, g (x, 0)) := by
  let gt_fn : E' d × ℝ → ℝ := fun z => derivWithin (fun τ => g (z.1, τ)) (Icc 0 T) z.2
  have hgt_cont : ContinuousOn gt_fn (Set.univ ×ˢ Icc 0 T) :=
    continuousOn_derivWithin_slice_t hT hg
  have hftc : ∀ x : E' d, g (x, T) - g (x, 0) = ∫ s in Ioc 0 T, gt_fn (x, s) := by
    intro x
    have hg_slice : ContinuousOn (fun τ => g (x, τ)) (Icc 0 T) :=
      hg.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs => ⟨trivial, hs⟩
    have hderiv : ∀ s ∈ Ioo 0 T, HasDerivAt (fun τ => g (x, τ)) (gt_fn (x, s)) s := by
      intro s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
      have hw := hasDerivWithinAt_slice_t_eq hg x hsT
      have heq := hw.derivWithin (uniqueDiffOn_Icc hT s hsT)
      exact (show HasDerivWithinAt (fun τ => g (x, τ)) (gt_fn (x, s)) (Icc 0 T) s by
        dsimp only [gt_fn]; rw [heq]; exact hw).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hgt_slice : ContinuousOn (fun s => gt_fn (x, s)) (Icc 0 T) :=
      hgt_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨trivial, hs⟩
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hg_slice hderiv
      (hgt_slice.intervalIntegrable_of_Icc hT.le)
    rw [intervalIntegral.integral_of_le hT.le] at hI
    exact hI.symm
  have hint_T : IntegrableOn (fun x => g (x, T)) (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell
      (hg.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        fun _ => ⟨trivial, hT.le, le_rfl⟩)
  have hint_0 : IntegrableOn (fun x => g (x, 0)) (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell
      (hg.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        fun _ => ⟨trivial, le_rfl, hT.le⟩)
  have hdiff_int :
      (∫ x in AnalysisBase.Domains.euclideanCell d, g (x, T)) -
        (∫ x in AnalysisBase.Domains.euclideanCell d, g (x, 0)) =
      ∫ x in AnalysisBase.Domains.euclideanCell d, ∫ s in Ioc 0 T, gt_fn (x, s) := by
    rw [← integral_sub hint_T hint_0]
    exact integral_congr_ae (Filter.Eventually.of_forall hftc)
  let K : Set (E' d × ℝ) := {x : E' d | ∀ i, x i ∈ Icc (0 : ℝ) 1} ×ˢ Icc 0 T
  have hK_comp : IsCompact K := (isCompact_closedCell d).prod isCompact_Icc
  have hK_sub : K ⊆ Set.univ ×ˢ Icc 0 T := fun _ hz => ⟨trivial, hz.2⟩
  have hprod_sub : AnalysisBase.Domains.euclideanCell d ×ˢ Ioc 0 T ⊆ K :=
    fun _ hz => ⟨fun i => Ioc_subset_Icc_self (hz.1 i), Ioc_subset_Icc_self hz.2⟩
  have hint_prod : Integrable gt_fn
      ((volume.restrict (AnalysisBase.Domains.euclideanCell d)).prod
        (volume.restrict (Ioc 0 T))) := by
    rw [Measure.prod_restrict]
    exact ((hgt_cont.mono hK_sub).integrableOn_compact hK_comp).mono_set hprod_sub
  have hfub :
      (∫ x in AnalysisBase.Domains.euclideanCell d, ∫ s in Ioc 0 T, gt_fn (x, s)) =
        ∫ s in Ioc 0 T, ∫ x in AnalysisBase.Domains.euclideanCell d, gt_fn (x, s) :=
    (integral_prod gt_fn hint_prod).symm.trans (integral_prod_symm gt_fn hint_prod)
  rw [hfub] at hdiff_int
  exact hdiff_int.symm

/-! ### Proposition 9.9 (printed pp. 86–87) -/

/-- **GPV §9.2.1, Proposition 9.9** (equations (9.5)–(9.6), printed pp. 86–87):
For `T > 0`, `0 < α < 1`, `1 ≤ γ < 2`, `ᾱ = (γ - 1) * α`, and `MuT ≥ 0`, there exists `C > 0`
(depending only on `MuT` and `γ`, quantified before the solution) such that any `C^{2,1}` spatially
periodic solution `(u, m)` of the HJ equation in (9.3) with `m > 0`, `u(·, T) = u_T`, and
`|u_T| ≤ MuT` satisfies `∫_0^T ∫ |Du|^γ / m^ᾱ dx dt ≤ C`. -/
theorem congestion_spacetime_grad_inv_density_bound {d : ℕ} {T α γ αbar MuT : ℝ}
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hγ1 : 1 ≤ γ) (hγ2 : γ < 2)
    (hαbar : αbar = (γ - 1) * α) (hMuT : 0 ≤ MuT) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
        {uT : EuclideanSpace ℝ (Fin d) → ℝ},
        ContDiffOn ℝ 1 u (Set.univ ×ˢ Set.Icc 0 T) →
        (∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => u (x, t))) →
        (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (x, t))) →
        ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T) →
        (∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t)) →
        (∀ x, ∀ t ∈ Set.Icc 0 T,
          -derivWithin (fun s => u (x, s)) (Set.Icc 0 T) t -
            (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
              (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t))) x) +
            (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) ^ 2) ^
              (γ / 2) / (γ * m (x, t) ^ αbar) = 0) →
        (∀ x, u (x, T) = uT x) →
        (∀ x, |uT x| ≤ MuT) →
        (∫ s in Set.Ioc 0 T,
          ∫ x in AnalysisBase.Domains.euclideanCell d,
            (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) ^
              (γ / 2) / m (x, s) ^ αbar) ≤ C := by
  have hγ0 : 0 < γ := by linarith
  let C : ℝ := 2 * γ * MuT + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun {u} {m} {uT} hu hux hu_per hm hm_pos hHJ huT_eq huT_bdd => ?_⟩
  have hu_bdd := congestion_value_linfty_bound hT hα0 hα1 hγ1 hγ2 hαbar hu hux hu_per hm_pos hHJ
    huT_eq huT_bdd
  -- At each s ∈ [0, T], ∫ |Du|^γ / m^ᾱ = γ * ∫ u_t
  have hslice : ∀ s ∈ Icc 0 T,
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) ^
          (γ / 2) / m (x, s) ^ αbar) =
      γ * (∫ x in AnalysisBase.Domains.euclideanCell d,
        derivWithin (fun τ => u (x, τ)) (Icc 0 T) s) := by
    intro s hs
    have hpt : ∀ x : E' d,
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) ^
          (γ / 2) / m (x, s) ^ αbar =
        γ * derivWithin (fun τ => u (x, τ)) (Icc 0 T) s +
          γ * (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s))) x) := fun x => by
      have h1 := congr_arg (γ * ·) (hHJ x s hs)
      have hm_ne : m (x, s) ^ αbar ≠ 0 := (Real.rpow_pos_of_pos (hm_pos x s hs) αbar).ne'
      have hdiv : γ * ((∑ i : Fin d,
            (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) ^
            (γ / 2) / (γ * m (x, s) ^ αbar)) =
          (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) ^
            (γ / 2) / m (x, s) ^ αbar := by
        field_simp [hγ0.ne', hm_ne]
      rw [mul_zero, mul_add, mul_sub, mul_neg, hdiv] at h1
      linarith
    have hut_cont : Continuous (fun x => derivWithin (fun τ => u (x, τ)) (Icc 0 T) s) :=
      (continuousOn_derivWithin_slice_t hT hu).comp_continuous
        (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hs⟩
    have hint_ut : IntegrableOn (fun x => derivWithin (fun τ => u (x, τ)) (Icc 0 T) s)
        (AnalysisBase.Domains.euclideanCell d) :=
      AnalysisBase.Domains.integrableOn_euclideanCell hut_cont
    have hint_lu_i : ∀ i : Fin d, IntegrableOn
        (fun x => AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s))) x)
        (AnalysisBase.Domains.euclideanCell d) := fun i =>
      AnalysisBase.Domains.integrableOn_euclideanCell
        (((contDiff_one_partialDeriv (hux s hs) i).continuous_fderiv one_ne_zero).clm_apply
          continuous_const)
    have hint_lu : IntegrableOn
        (fun x => ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s))) x)
        (AnalysisBase.Domains.euclideanCell d) :=
      integrable_finsetSum Finset.univ fun i _ => hint_lu_i i
    have hlap0 : (∫ x in AnalysisBase.Domains.euclideanCell d,
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s))) x) = 0 := by
      rw [integral_finsetSum Finset.univ fun i _ => hint_lu_i i]
      exact Finset.sum_eq_zero fun i _ =>
        integral_partialDeriv_eq_zero_c1
          (contDiff_one_partialDeriv (hux s hs) i)
          (AnalysisBase.Domains.IsPeriodic.partialDeriv (hu_per s hs) i) i
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_add (hint_ut.const_mul γ) (hint_lu.const_mul γ),
      integral_const_mul, integral_const_mul, hlap0, mul_zero, add_zero]
  -- Integrate in s over Ioc 0 T using Fubini + FTC
  have htot :
      (∫ s in Ioc 0 T,
        ∫ x in AnalysisBase.Domains.euclideanCell d,
          (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) ^
            (γ / 2) / m (x, s) ^ αbar) =
      γ * ((∫ x in AnalysisBase.Domains.euclideanCell d, u (x, T)) -
        (∫ x in AnalysisBase.Domains.euclideanCell d, u (x, 0))) := by
    have hcongr :
        (∫ s in Ioc 0 T,
          ∫ x in AnalysisBase.Domains.euclideanCell d,
            (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) ^
              (γ / 2) / m (x, s) ^ αbar) =
        ∫ s in Ioc 0 T,
          γ * (∫ x in AnalysisBase.Domains.euclideanCell d,
            derivWithin (fun τ => u (x, τ)) (Icc 0 T) s) :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs => hslice s (Ioc_subset_Icc_self hs)
    rw [hcongr, integral_const_mul, integral_derivWithin_slice_eq_sub hT hu]
  have hint_uT : IntegrableOn (fun x => u (x, T)) (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell (hux T ⟨hT.le, le_rfl⟩).continuous
  have hint_u0 : IntegrableOn (fun x => u (x, 0)) (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell (hux 0 ⟨le_rfl, hT.le⟩).continuous
  have hint_M : IntegrableOn (fun _ : E' d => MuT) (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell continuous_const
  have huT_int : (∫ x in AnalysisBase.Domains.euclideanCell d, u (x, T)) ≤ MuT := by
    calc (∫ x in AnalysisBase.Domains.euclideanCell d, u (x, T))
        ≤ ∫ _x in AnalysisBase.Domains.euclideanCell d, MuT :=
          integral_mono hint_uT hint_M fun x => (abs_le.mp (hu_bdd x T ⟨hT.le, le_rfl⟩)).2
      _ = MuT := by
          rw [show (fun _ : E' d => MuT) = fun _ => MuT * 1 by ext; ring,
            integral_const_mul, integral_one_euclideanCell, mul_one]
  have hu0_int : -MuT ≤ ∫ x in AnalysisBase.Domains.euclideanCell d, u (x, 0) := by
    calc -MuT
        = ∫ _x in AnalysisBase.Domains.euclideanCell d, (-MuT) := by
          rw [show (fun _ : E' d => -MuT) = fun _ => (-MuT) * 1 by ext; ring,
            integral_const_mul, integral_one_euclideanCell, mul_one]
      _ ≤ ∫ x in AnalysisBase.Domains.euclideanCell d, u (x, 0) :=
          integral_mono hint_M.neg hint_u0 fun x => (abs_le.mp (hu_bdd x 0 ⟨le_rfl, hT.le⟩)).1
  have _ := hm
  rw [htot]
  dsimp only [C]
  nlinarith

/-! ### Proposition 9.10 (printed p. 87) -/

/-- **GPV §9.2.1, Proposition 9.10** (printed p. 87):
For `T > 0`, `0 < α < 1`, `1 < γ < 2`, `ᾱ = (γ - 1) * α`, and `MuT ≥ 0`, there exists `C > 0`
(depending only on `MuT` and `γ`, quantified before the solution) such that any `C^{2,1}` spatially
periodic positive solution `(u, m)` of (9.3)–(9.4) with `∫ m₀ = 1`, `|u_T| ≤ MuT`, and congestion
drift `b_i = -m^(-ᾱ) |Du|^(γ - 2) ∂_i u` satisfies `∫_0^T ∫ |Du|^γ m^(1 - ᾱ) dx dt ≤ C`.
Note: `1 < γ` is required so that `1 / γ' = 1 - 1 / γ > 0`. -/
theorem congestion_spacetime_grad_weighted_density_bound {d : ℕ} {T α γ αbar MuT : ℝ}
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hγ1 : 1 < γ) (hγ2 : γ < 2)
    (hαbar : αbar = (γ - 1) * α) (hMuT : 0 ≤ MuT) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
        {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
        {uT m₀ : EuclideanSpace ℝ (Fin d) → ℝ},
        ContDiffOn ℝ 1 u (Set.univ ×ˢ Set.Icc 0 T) →
        (∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => u (x, t))) →
        (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (x, t))) →
        ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T) →
        (∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t))) →
        (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t))) →
        (∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t)) →
        ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T) →
        (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t))) →
        (∀ x, ∀ t ∈ Set.Icc 0 T, ∀ i : Fin d,
          b (x, t) i =
            -(m (x, t) ^ (-αbar) *
              (∑ j : Fin d, (AnalysisBase.Domains.partialDeriv j (fun y => u (y, t)) x) ^ 2) ^
                ((γ - 2) / 2) *
              AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x)) →
        (∀ x, ∀ t ∈ Set.Icc 0 T,
          -derivWithin (fun s => u (x, s)) (Set.Icc 0 T) t -
            (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
              (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t))) x) +
            (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) ^ 2) ^
              (γ / 2) / (γ * m (x, t) ^ αbar) = 0) →
        (∀ x, ∀ t ∈ Set.Icc 0 T,
          derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
            ∑ i : Fin d,
              AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
            ∑ i : Fin d,
              AnalysisBase.Domains.partialDeriv i
                (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t))) x) →
        (∀ x, u (x, T) = uT x) →
        (∀ x, |uT x| ≤ MuT) →
        (∀ x, m (x, 0) = m₀ x) →
        (∫ x in AnalysisBase.Domains.euclideanCell d, m₀ x) = 1 →
        (∫ s in Set.Ioc 0 T,
          ∫ x in AnalysisBase.Domains.euclideanCell d,
            (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) ^
              (γ / 2) * m (x, s) ^ (1 - αbar)) ≤ C := by
  have hγ0 : 0 < γ := by linarith
  have hγ_sub : 0 < γ - 1 := by linarith
  let C : ℝ := 2 * γ / (γ - 1) * MuT + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun {u} {m} {b} {uT} {m₀} hu hux hu_per hm hmx hm_per hm_pos hb hb_per hb_eq
    hHJ hFP huT_eq huT_bdd hm₀_eq hm₀_mass => ?_⟩
  have hu_bdd := congestion_value_linfty_bound hT hα0 hα1 hγ1.le hγ2 hαbar hu hux hu_per hm_pos hHJ
    huT_eq huT_bdd
  have hm_mass := fun t ht =>
    (PDEBase.FokkerPlanck.fokker_planck_mass_conservation hT hm hmx hm_per hb hb_per hFP hm₀_eq
      t ht).trans hm₀_mass
  let um : E' d × ℝ → ℝ := fun z => u z * m z
  have hum_cd : ContDiffOn ℝ 1 um (Set.univ ×ˢ Icc 0 T) := hu.mul hm
  -- At each s ∈ [0, T], ((γ - 1) / γ) * ∫ |Du|^γ m^(1 - ᾱ) = -∫ (u m)_t
  have hslice : ∀ s ∈ Icc 0 T,
      ((γ - 1) / γ) *
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) ^
            (γ / 2) * m (x, s) ^ (1 - αbar)) =
      -(∫ x in AnalysisBase.Domains.euclideanCell d,
        derivWithin (fun τ => um (x, τ)) (Icc 0 T) s) := by
    intro s hs
    have hb_cd : ContDiff ℝ 1 (fun y => b (y, s)) :=
      hb.comp_contDiff (contDiff_id.prodMk contDiff_const) fun _ => ⟨trivial, hs⟩
    -- Pointwise identity for (u m)_t
    have hpt : ∀ x : E' d,
        derivWithin (fun τ => um (x, τ)) (Icc 0 T) s =
        (∑ i : Fin d, u (x, s) *
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => m (y, s))) x) -
        (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s))) x * m (x, s)) -
        (∑ i : Fin d, u (x, s) *
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i * m (y, s)) x) +
        (1 / γ) *
          ((∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) ^
            (γ / 2) * m (x, s) ^ (1 - αbar)) := by
      intro x
      have hum_t : derivWithin (fun τ => um (x, τ)) (Icc 0 T) s =
          derivWithin (fun τ => u (x, τ)) (Icc 0 T) s * m (x, s) +
            u (x, s) * derivWithin (fun τ => m (x, τ)) (Icc 0 T) s := by
        have h1 : DifferentiableWithinAt ℝ (fun τ => u (x, τ)) (Icc 0 T) s :=
          (hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
            fun τ hτ => ⟨trivial, hτ⟩).differentiableOn one_ne_zero s hs
        have h2 : DifferentiableWithinAt ℝ (fun τ => m (x, τ)) (Icc 0 T) s :=
          (hm.comp (contDiff_const.prodMk contDiff_id).contDiffOn
            fun τ hτ => ⟨trivial, hτ⟩).differentiableOn one_ne_zero s hs
        exact (h1.hasDerivWithinAt.mul h2.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hT s hs)
      have h1 := congr_arg (· * m (x, s)) (hHJ x s hs)
      have h2 := congr_arg (u (x, s) * ·) (hFP x s hs)
      have hm_pow : m (x, s) / m (x, s) ^ αbar = m (x, s) ^ (1 - αbar) := by
        rw [Real.rpow_sub (hm_pos x s hs), Real.rpow_one]
      have hnl :
          ((∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) ^
            (γ / 2) / (γ * m (x, s) ^ αbar)) * m (x, s) =
          (1 / γ) *
            ((∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) ^
              (γ / 2) * m (x, s) ^ (1 - αbar)) := by
        rw [← hm_pow]
        field_simp [hγ0.ne', (Real.rpow_pos_of_pos (hm_pos x s hs) αbar).ne']
      rw [zero_mul, add_mul, sub_mul, neg_mul, Finset.sum_mul, hnl] at h1
      rw [mul_add, Finset.mul_sum, Finset.mul_sum] at h2
      linarith
    -- Integration by parts: Laplacian terms cancel and divergence gives -∫ |Du|^γ m^(1 - ᾱ)
    have hlap_cancel : ∀ i : Fin d,
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          u (x, s) * AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => m (y, s))) x) =
        ∫ x in AnalysisBase.Domains.euclideanCell d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s))) x * m (x, s) := fun i => by
      have h1 := periodic_cell_integration_by_parts_c1
        (contDiff_one_partialDeriv (hmx s hs) i) ((hux s hs).of_le (by norm_num))
        (AnalysisBase.Domains.IsPeriodic.partialDeriv (hm_per s hs) i) (hu_per s hs) i
      have h2 := periodic_cell_integration_by_parts_c1
        (contDiff_one_partialDeriv (hux s hs) i) ((hmx s hs).of_le (by norm_num))
        (AnalysisBase.Domains.IsPeriodic.partialDeriv (hu_per s hs) i) (hm_per s hs) i
      have hcomm1 : (∫ x in AnalysisBase.Domains.euclideanCell d,
          u (x, s) * AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => m (y, s))) x) =
          ∫ x in AnalysisBase.Domains.euclideanCell d,
            AnalysisBase.Domains.partialDeriv i
              (AnalysisBase.Domains.partialDeriv i (fun y => m (y, s))) x * u (x, s) :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
      have hcomm2 : (∫ x in AnalysisBase.Domains.euclideanCell d,
          AnalysisBase.Domains.partialDeriv i (fun y => m (y, s)) x *
            AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) =
          ∫ x in AnalysisBase.Domains.euclideanCell d,
            AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x *
              AnalysisBase.Domains.partialDeriv i (fun y => m (y, s)) x :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
      linarith
    have hdiv_ibp : ∀ i : Fin d,
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          u (x, s) * AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i * m (y, s)) x) =
        -(∫ x in AnalysisBase.Domains.euclideanCell d,
          b (x, s) i * m (x, s) * AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) := by
      intro i
      have hbm_cd : ContDiff ℝ 1 (fun y => b (y, s) i * m (y, s)) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hb_cd).mul ((hmx s hs).of_le (by norm_num))
      have hbm_per : AnalysisBase.Domains.IsPeriodic (fun y => b (y, s) i * m (y, s)) :=
        fun k y => by
          dsimp only
          have h1 := hb_per s hs k y
          have h2 := hm_per s hs k y
          dsimp only at h1 h2
          rw [h1, h2]
      have hcomm : (∫ x in AnalysisBase.Domains.euclideanCell d,
          u (x, s) * AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i * m (y, s)) x) =
          ∫ x in AnalysisBase.Domains.euclideanCell d,
            AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i * m (y, s)) x * u (x, s) :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
      rw [hcomm]
      exact periodic_cell_integration_by_parts_c1 hbm_cd ((hux s hs).of_le (by norm_num))
        hbm_per (hu_per s hs) i
    -- Pointwise identity: -∑ i, b_i * m * ∂_i u = |Du|^γ * m^(1 - ᾱ)
    have hdrift_pt : ∀ x : E' d,
        -(∑ i : Fin d,
          b (x, s) i * m (x, s) * AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) =
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) ^
          (γ / 2) * m (x, s) ^ (1 - αbar) := by
      intro x
      set S : ℝ := ∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsum :
          -(∑ i : Fin d,
            b (x, s) i * m (x, s) * AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) =
          m (x, s) ^ (-αbar) * m (x, s) * (S ^ ((γ - 2) / 2) * S) := by
        rw [← Finset.sum_neg_distrib]
        have hterm : ∀ i : Fin d,
            -(b (x, s) i * m (x, s) * AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) =
            m (x, s) ^ (-αbar) * m (x, s) * S ^ ((γ - 2) / 2) *
              (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2 := fun i => by
          rw [hb_eq x s hs i]; ring
        simp_rw [hterm, ← Finset.mul_sum]
        ring
      rw [hsum]
      have hm_comb : m (x, s) ^ (-αbar) * m (x, s) = m (x, s) ^ (1 - αbar) := by
        calc m (x, s) ^ (-αbar) * m (x, s)
            = m (x, s) ^ (-αbar) * m (x, s) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = m (x, s) ^ (-αbar + 1) := (Real.rpow_add (hm_pos x s hs) _ _).symm
          _ = m (x, s) ^ (1 - αbar) := by congr 1; ring
      have hS_comb : S ^ ((γ - 2) / 2) * S = S ^ (γ / 2) := by
        rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
        · rw [← hS0, mul_zero, Real.zero_rpow (by linarith : γ / 2 ≠ 0)]
        · calc S ^ ((γ - 2) / 2) * S
              = S ^ ((γ - 2) / 2) * S ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = S ^ ((γ - 2) / 2 + 1) := (Real.rpow_add hS_pos _ _).symm
            _ = S ^ (γ / 2) := by congr 1; ring
      rw [hm_comb, hS_comb, mul_comm]
    -- Integrability of each piece
    have hint_ulm_i : ∀ i : Fin d, IntegrableOn
        (fun x => u (x, s) * AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => m (y, s))) x)
        (AnalysisBase.Domains.euclideanCell d) := fun i =>
      AnalysisBase.Domains.integrableOn_euclideanCell
        ((hux s hs).continuous.mul
          (((contDiff_one_partialDeriv (hmx s hs) i).continuous_fderiv one_ne_zero).clm_apply
            continuous_const))
    have hint_lum_i : ∀ i : Fin d, IntegrableOn
        (fun x => AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s))) x * m (x, s))
        (AnalysisBase.Domains.euclideanCell d) := fun i =>
      AnalysisBase.Domains.integrableOn_euclideanCell
        ((((contDiff_one_partialDeriv (hux s hs) i).continuous_fderiv one_ne_zero).clm_apply
          continuous_const).mul (hmx s hs).continuous)
    have hint_udiv_i : ∀ i : Fin d, IntegrableOn
        (fun x => u (x, s) *
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i * m (y, s)) x)
        (AnalysisBase.Domains.euclideanCell d) := fun i =>
      AnalysisBase.Domains.integrableOn_euclideanCell
        ((hux s hs).continuous.mul
          (((((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hb_cd).mul
            ((hmx s hs).of_le (by norm_num))).continuous_fderiv one_ne_zero).clm_apply
            continuous_const))
    have hint_bmu_i : ∀ i : Fin d, IntegrableOn
        (fun x => b (x, s) i * m (x, s) *
          AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x)
        (AnalysisBase.Domains.euclideanCell d) := fun i =>
      AnalysisBase.Domains.integrableOn_euclideanCell
        ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hb_cd.continuous).mul
          (hmx s hs).continuous).mul (contDiff_one_partialDeriv (hux s hs) i).continuous)
    have hint_nl : IntegrableOn
        (fun x => (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) ^
          (γ / 2) * m (x, s) ^ (1 - αbar))
        (AnalysisBase.Domains.euclideanCell d) :=
      AnalysisBase.Domains.integrableOn_euclideanCell
        (((continuous_finsetSum Finset.univ fun i _ =>
          (contDiff_one_partialDeriv (hux s hs) i).continuous.pow 2).rpow_const
            fun _ => Or.inr (by linarith)).mul
          ((hmx s hs).continuous.rpow_const fun x => Or.inl (hm_pos x s hs).ne'))
    have hint_ulm : IntegrableOn
        (fun x => ∑ i : Fin d, u (x, s) * AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => m (y, s))) x)
        (AnalysisBase.Domains.euclideanCell d) :=
      integrable_finsetSum Finset.univ fun i _ => hint_ulm_i i
    have hint_lum : IntegrableOn
        (fun x => ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s))) x * m (x, s))
        (AnalysisBase.Domains.euclideanCell d) :=
      integrable_finsetSum Finset.univ fun i _ => hint_lum_i i
    have hint_udiv : IntegrableOn
        (fun x => ∑ i : Fin d, u (x, s) *
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i * m (y, s)) x)
        (AnalysisBase.Domains.euclideanCell d) :=
      integrable_finsetSum Finset.univ fun i _ => hint_udiv_i i
    have hint_t1 : IntegrableOn
        (fun x => (∑ i : Fin d, u (x, s) * AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => m (y, s))) x) -
          (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s))) x * m (x, s)))
        (AnalysisBase.Domains.euclideanCell d) := hint_ulm.sub hint_lum
    have hint_t2 : IntegrableOn
        (fun x => (∑ i : Fin d, u (x, s) * AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => m (y, s))) x) -
          (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s))) x * m (x, s)) -
          (∑ i : Fin d, u (x, s) *
            AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i * m (y, s)) x))
        (AnalysisBase.Domains.euclideanCell d) := hint_t1.sub hint_udiv
    have hdrift_int :
        -(∑ i : Fin d, ∫ x in AnalysisBase.Domains.euclideanCell d,
          b (x, s) i * m (x, s) * AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) =
        ∫ x in AnalysisBase.Domains.euclideanCell d,
          (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) ^
            (γ / 2) * m (x, s) ^ (1 - αbar) := by
      rw [← integral_finsetSum Finset.univ fun i _ => hint_bmu_i i, ← integral_neg]
      exact integral_congr_ae (Filter.Eventually.of_forall hdrift_pt)
    have hI :
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          derivWithin (fun τ => um (x, τ)) (Icc 0 T) s) =
        (1 / γ - 1) *
          (∫ x in AnalysisBase.Domains.euclideanCell d,
            (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) ^
              (γ / 2) * m (x, s) ^ (1 - αbar)) := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
        integral_add hint_t2 (hint_nl.const_mul (1 / γ)),
        integral_sub hint_t1 hint_udiv, integral_sub hint_ulm hint_lum,
        integral_finsetSum Finset.univ fun i _ => hint_ulm_i i,
        integral_finsetSum Finset.univ fun i _ => hint_lum_i i,
        integral_finsetSum Finset.univ fun i _ => hint_udiv_i i,
        integral_const_mul]
      simp_rw [hlap_cancel, hdiv_ibp, Finset.sum_neg_distrib]
      have hneg : -(∑ i : Fin d, ∫ x in AnalysisBase.Domains.euclideanCell d,
          b (x, s) i * m (x, s) * AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) =
          ∫ x in AnalysisBase.Domains.euclideanCell d,
            (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) ^
              (γ / 2) * m (x, s) ^ (1 - αbar) := hdrift_int
      linarith
    have hcoeff : (γ - 1) / γ = -(1 / γ - 1) := by field_simp [hγ0.ne']; ring
    rw [hI, hcoeff]
    ring
  -- Integrate over s ∈ Ioc 0 T using Fubini + FTC
  have htot :
      ((γ - 1) / γ) *
        (∫ s in Ioc 0 T,
          ∫ x in AnalysisBase.Domains.euclideanCell d,
            (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) ^
              (γ / 2) * m (x, s) ^ (1 - αbar)) =
      (∫ x in AnalysisBase.Domains.euclideanCell d, u (x, 0) * m (x, 0)) -
        (∫ x in AnalysisBase.Domains.euclideanCell d, u (x, T) * m (x, T)) := by
    rw [← integral_const_mul]
    have hcongr :
        (∫ s in Ioc 0 T,
          ((γ - 1) / γ) *
            (∫ x in AnalysisBase.Domains.euclideanCell d,
              (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) ^
                (γ / 2) * m (x, s) ^ (1 - αbar))) =
        ∫ s in Ioc 0 T,
          -(∫ x in AnalysisBase.Domains.euclideanCell d,
            derivWithin (fun τ => um (x, τ)) (Icc 0 T) s) :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs => hslice s (Ioc_subset_Icc_self hs)
    rw [hcongr, integral_neg, integral_derivWithin_slice_eq_sub hT hum_cd]
    dsimp only [um]
    ring
  -- Bound ∫ u(0) m(0) - ∫ u(T) m(T) ≤ 2 MuT
  have hint_um0 : IntegrableOn (fun x => u (x, 0) * m (x, 0))
      (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell
      ((hux 0 ⟨le_rfl, hT.le⟩).continuous.mul (hmx 0 ⟨le_rfl, hT.le⟩).continuous)
  have hint_umT : IntegrableOn (fun x => u (x, T) * m (x, T))
      (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell
      ((hux T ⟨hT.le, le_rfl⟩).continuous.mul (hmx T ⟨hT.le, le_rfl⟩).continuous)
  have hint_m0 : IntegrableOn (fun x => m (x, 0)) (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell (hmx 0 ⟨le_rfl, hT.le⟩).continuous
  have hint_mT : IntegrableOn (fun x => m (x, T)) (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell (hmx T ⟨hT.le, le_rfl⟩).continuous
  have h0_le : (∫ x in AnalysisBase.Domains.euclideanCell d, u (x, 0) * m (x, 0)) ≤ MuT := by
    calc (∫ x in AnalysisBase.Domains.euclideanCell d, u (x, 0) * m (x, 0))
        ≤ ∫ x in AnalysisBase.Domains.euclideanCell d, MuT * m (x, 0) :=
          integral_mono hint_um0 (hint_m0.const_mul MuT) fun x =>
            mul_le_mul_of_nonneg_right (abs_le.mp (hu_bdd x 0 ⟨le_rfl, hT.le⟩)).2
              (hm_pos x 0 ⟨le_rfl, hT.le⟩).le
      _ = MuT * ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, 0) := integral_const_mul _ _
      _ = MuT := by rw [hm_mass 0 ⟨le_rfl, hT.le⟩, mul_one]
  have hT_ge : -MuT ≤ ∫ x in AnalysisBase.Domains.euclideanCell d, u (x, T) * m (x, T) := by
    calc -MuT
        = (-MuT) * ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, T) := by
          rw [hm_mass T ⟨hT.le, le_rfl⟩, mul_one]
      _ = ∫ x in AnalysisBase.Domains.euclideanCell d, (-MuT) * m (x, T) :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ x in AnalysisBase.Domains.euclideanCell d, u (x, T) * m (x, T) :=
          integral_mono (hint_mT.const_mul (-MuT)) hint_umT fun x =>
            mul_le_mul_of_nonneg_right (abs_le.mp (hu_bdd x T ⟨hT.le, le_rfl⟩)).1
              (hm_pos x T ⟨hT.le, le_rfl⟩).le
  have hbound_mul :
      ((γ - 1) / γ) *
        (∫ s in Ioc 0 T,
          ∫ x in AnalysisBase.Domains.euclideanCell d,
            (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) ^
              (γ / 2) * m (x, s) ^ (1 - αbar)) ≤ 2 * MuT := by linarith
  have hdiv_pos : 0 < (γ - 1) / γ := div_pos hγ_sub hγ0
  have hle_final :
      (∫ s in Ioc 0 T,
        ∫ x in AnalysisBase.Domains.euclideanCell d,
          (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) ^
            (γ / 2) * m (x, s) ^ (1 - αbar)) ≤ 2 * γ / (γ - 1) * MuT := by
    have h1 := (le_div_iff₀' hdiv_pos).mpr hbound_mul
    have h2 : 2 * MuT / ((γ - 1) / γ) = 2 * γ / (γ - 1) * MuT := by
      field_simp [hγ0.ne', hγ_sub.ne']
    linarith
  dsimp only [C]
  linarith

end MFG.TimeDependentExistence
