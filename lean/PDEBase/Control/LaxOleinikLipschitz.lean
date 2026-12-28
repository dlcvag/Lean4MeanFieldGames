/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.LaxOleinikSemigroup
import PDEBase.Control.LaxOleinikViscosity
import PDEBase.HamiltonJacobi.CauchyLipschitz
import PDEBase.HamiltonJacobi.CauchyExistenceNoStructure
import PDEBase.HamiltonJacobi.ViscosityOpen

/-! # Lipschitz Bounds and Uniqueness for the Lax–Oleinik Semigroup

This file establishes global space–time Lipschitz continuity of `laxOleinikSemigroup L t u₀` for
Lipschitz `ℤⁿ`-periodic initial data `u₀` under `IsPeriodicTonelli L θ`, together with uniqueness
among viscosity solutions of `∂_t w + hamOfTonelli L x (Dw) = 0` that are Lipschitz in space
and time (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, `chapter-weakkam.tex`,
line 176, and `chapter-convextorus.tex`, line 670).

Because `hamOfTonelli L` grows quadratically in the momentum and lacks the global Lipschitz
structure condition `con:H-Lip`, the library's uniqueness result
`PDEBase.HamiltonJacobi.cauchy_unique_of_lipschitz` applies in the class of viscosity solutions
that are Lipschitz in space and time (and thus requires `u₀` itself to be Lipschitz).

## Main declarations

* `PDEBase.Control.laxOleinikSemigroup_lipschitz`: space–time Lipschitz estimate for
  `laxOleinikSemigroup L t u₀`.
* `PDEBase.Control.laxOleinikSemigroup_unique_of_lipschitz`: uniqueness of Lipschitz viscosity
  solutions with Lipschitz periodic initial data `u₀`. -/

open MeasureTheory Set Filter Topology Metric intervalIntegral

open scoped NNReal

noncomputable section

namespace PDEBase.Control

/-- **Space–time Lipschitz regularity of `laxOleinikSemigroup L t u₀`** (Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, `chapter-weakkam.tex`, line 176, and
`chapter-convextorus.tex`, line 670): under `IsPeriodicTonelli L θ`, if `u₀` is Lipschitz and
`ℤⁿ`-periodic, then `(t, x) ↦ laxOleinikSemigroup L t u₀ x` is globally Lipschitz in space and
time on `[0, ∞) × ℝⁿ`. -/
theorem laxOleinikSemigroup_lipschitz {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {K₀ : NNReal}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_lip : LipschitzWith K₀ u₀) (hu₀_per : AnalysisBase.Domains.IsPeriodic u₀) :
    ∃ Λ K : ℝ, 0 ≤ Λ ∧ 0 ≤ K ∧
      ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
      ∀ x y : EuclideanSpace ℝ (Fin n),
        |laxOleinikSemigroup L t u₀ x - laxOleinikSemigroup L s u₀ y| ≤
          Λ * ‖x - y‖ + K * |t - s| := by
  have hu₀_cont : Continuous u₀ := hu₀_lip.continuous
  obtain ⟨M₀, hM₀⟩ := exists_bound_of_periodic hu₀_cont hu₀_per
  have hu₀_bdd : ∀ z, |u₀ z| ≤ M₀ := fun z => by simpa [Real.norm_eq_abs] using hM₀ z
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := cauchyValue_lipschitz_close_to_init hL hu₀_lip hu₀_bdd
  have htime : ∀ t ≥ 0, ∀ s ≥ 0, ∀ x : EuclideanSpace ℝ (Fin n),
      |laxOleinikSemigroup L (t + s) u₀ x - laxOleinikSemigroup L t u₀ x| ≤ C₀ * s := by
    intro t ht s hs x
    rw [laxOleinikSemigroup_add hL hu₀_cont hu₀_per ht hs x]
    have hs_cont : Continuous (laxOleinikSemigroup L s u₀) :=
      laxOleinikSemigroup_continuous hL hu₀_cont hu₀_per hs
    have hs_per : AnalysisBase.Domains.IsPeriodic (laxOleinikSemigroup L s u₀) :=
      laxOleinikSemigroup_isPeriodic hL hu₀_per s
    have hts_cont : Continuous (laxOleinikSemigroup L t (laxOleinikSemigroup L s u₀)) :=
      laxOleinikSemigroup_continuous hL hs_cont hs_per ht
    have hts_per : AnalysisBase.Domains.IsPeriodic
        (laxOleinikSemigroup L t (laxOleinikSemigroup L s u₀)) :=
      laxOleinikSemigroup_isPeriodic hL hs_per t
    have ht_cont : Continuous (laxOleinikSemigroup L t u₀) :=
      laxOleinikSemigroup_continuous hL hu₀_cont hu₀_per ht
    have ht_per : AnalysisBase.Domains.IsPeriodic (laxOleinikSemigroup L t u₀) :=
      laxOleinikSemigroup_isPeriodic hL hu₀_per t
    obtain ⟨M₁, hM₁⟩ := exists_bound_of_periodic hts_cont hts_per
    obtain ⟨M₂, hM₂⟩ := exists_bound_of_periodic ht_cont ht_per
    have hbdd_t : BddAbove (Set.range fun y : EuclideanSpace ℝ (Fin n) =>
        |laxOleinikSemigroup L t (laxOleinikSemigroup L s u₀) y -
          laxOleinikSemigroup L t u₀ y|) := by
      refine ⟨M₁ + M₂, ?_⟩
      rintro _ ⟨y, rfl⟩
      have h1 : |laxOleinikSemigroup L t (laxOleinikSemigroup L s u₀) y| ≤ M₁ := by
        simpa [Real.norm_eq_abs] using hM₁ y
      have h2 : |laxOleinikSemigroup L t u₀ y| ≤ M₂ := by
        simpa [Real.norm_eq_abs] using hM₂ y
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hstep1 : |laxOleinikSemigroup L t (laxOleinikSemigroup L s u₀) x -
          laxOleinikSemigroup L t u₀ x| ≤
        ⨆ y : EuclideanSpace ℝ (Fin n),
          |laxOleinikSemigroup L t (laxOleinikSemigroup L s u₀) y -
            laxOleinikSemigroup L t u₀ y| :=
      le_ciSup hbdd_t x
    have hcon := laxOleinikSemigroup_iSup_abs_sub_le hL hs_cont hs_per hu₀_cont hu₀_per ht
    have hstep2 : (⨆ y : EuclideanSpace ℝ (Fin n),
        |laxOleinikSemigroup L s u₀ y - u₀ y|) ≤ C₀ * s := by
      refine ciSup_le fun y => ?_
      change |cauchyValue L u₀ y s - u₀ y| ≤ C₀ * s
      exact hC₀ s hs y
    exact hstep1.trans (hcon.trans hstep2)
  have hH := isPeriodicCoerciveHamiltonian_hamOfTonelli hL
  let e := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
  let H₀ : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun D x => hamOfTonelli L x (e.symm D)
  have hH₀_cont : Continuous (Function.uncurry H₀) := by
    have hun : Function.uncurry H₀ = (Function.uncurry (hamOfTonelli L)) ∘
        fun q : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin n) =>
          (q.2, e.symm q.1) := rfl
    rw [hun]
    exact hH.continuous.comp (continuous_snd.prodMk (e.symm.continuous.comp continuous_fst))
  have hH₀_coer : ∀ M : ℝ, ∃ R : ℝ, ∀ p x, R ≤ ‖p‖ → M ≤ H₀ p x := by
    intro M
    obtain ⟨R, hR⟩ := hH.coercive M
    refine ⟨R, fun p x hp => ?_⟩
    exact hR x (e.symm p) (by simpa [e.symm.norm_map p] using hp)
  have hvisc := laxOleinikSemigroup_isViscositySolution hL hu₀_cont hu₀_per
  have hu_cont : ∀ T > 0, ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) => laxOleinikSemigroup L q.1 u₀ q.2)
      (Set.Icc 0 T ×ˢ Set.univ) := fun T _ => hvisc.2.2.1 T
  have hu_sub : ∀ T > 0, PDEBase.HamiltonJacobi.IsViscositySubsolution (Set.Ioo 0 T)
      (fun _ x p => H₀ p x)
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) => laxOleinikSemigroup L q.1 u₀ q.2) := by
    intro T _
    exact (PDEBase.HamiltonJacobi.isViscositySolution_mono isOpen_Ioo (fun _ ht => ht.1)
      hvisc.1).1
  obtain ⟨Λ, hΛ⟩ := PDEBase.HamiltonJacobi.cauchy_space_lipschitz_of_time_lipschitz hC₀_nn
    hH₀_cont hH₀_coer hu_cont hu_sub htime
  refine ⟨(Λ : ℝ), C₀, Λ.coe_nonneg, hC₀_nn, fun t ht s hs x y => ?_⟩
  rcases le_total t s with hts | hst
  · have hdt : 0 ≤ s - t := sub_nonneg.mpr hts
    have ht_eq : t + (s - t) = s := by ring
    have hsp := hΛ t ht x y
    have htm : |laxOleinikSemigroup L t u₀ y - laxOleinikSemigroup L s u₀ y| ≤
        C₀ * (s - t) := by
      rw [abs_sub_comm]
      simpa [ht_eq] using htime t ht (s - t) hdt y
    have htri := abs_add_le (laxOleinikSemigroup L t u₀ x - laxOleinikSemigroup L t u₀ y)
      (laxOleinikSemigroup L t u₀ y - laxOleinikSemigroup L s u₀ y)
    have hid : laxOleinikSemigroup L t u₀ x - laxOleinikSemigroup L t u₀ y +
        (laxOleinikSemigroup L t u₀ y - laxOleinikSemigroup L s u₀ y) =
        laxOleinikSemigroup L t u₀ x - laxOleinikSemigroup L s u₀ y := by ring
    rw [hid] at htri
    have habs : |t - s| = s - t := by rw [abs_sub_comm, abs_of_nonneg hdt]
    rw [habs]
    linarith
  · have hds : 0 ≤ t - s := sub_nonneg.mpr hst
    have hs_eq : s + (t - s) = t := by ring
    have hsp := hΛ s hs x y
    have htm : |laxOleinikSemigroup L t u₀ x - laxOleinikSemigroup L s u₀ x| ≤
        C₀ * (t - s) := by
      simpa [hs_eq] using htime s hs (t - s) hds x
    have htri := abs_add_le (laxOleinikSemigroup L t u₀ x - laxOleinikSemigroup L s u₀ x)
      (laxOleinikSemigroup L s u₀ x - laxOleinikSemigroup L s u₀ y)
    have hid : laxOleinikSemigroup L t u₀ x - laxOleinikSemigroup L s u₀ x +
        (laxOleinikSemigroup L s u₀ x - laxOleinikSemigroup L s u₀ y) =
        laxOleinikSemigroup L t u₀ x - laxOleinikSemigroup L s u₀ y := by ring
    rw [hid] at htri
    have habs : |t - s| = t - s := abs_of_nonneg hds
    rw [habs]
    linarith

/-- **Uniqueness of the Cauchy solution given by `laxOleinikSemigroup`** (Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, `chapter-weakkam.tex`, line 176, and
`chapter-convextorus.tex`, line 670): under `IsPeriodicTonelli L θ`, for Lipschitz
`ℤⁿ`-periodic initial data `u₀`, any viscosity solution `w` of
`∂_t w + hamOfTonelli L x (Dw) = 0` that is Lipschitz in space and time on `[0, ∞) × ℝⁿ` and
equals `u₀` at `t = 0` coincides with `(t, x) ↦ laxOleinikSemigroup L t u₀ x` for all `t ≥ 0`. -/
theorem laxOleinikSemigroup_unique_of_lipschitz {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {K₀ : NNReal}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_lip : LipschitzWith K₀ u₀) (hu₀_per : AnalysisBase.Domains.IsPeriodic u₀)
    {w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_lip : ∃ Λ K : ℝ, 0 ≤ Λ ∧ 0 ≤ K ∧
      ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
      ∀ x y : EuclideanSpace ℝ (Fin n),
        |w (t, x) - w (s, y)| ≤ Λ * ‖x - y‖ + K * |t - s|)
    (hw_sol : ∀ T : ℝ, 0 < T →
      PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioo 0 T)
        (fun _ x D => hamOfTonelli L x
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D)) w)
    (hw_init : ∀ x, w (0, x) = u₀ x) :
    ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin n),
      w (t, x) = laxOleinikSemigroup L t u₀ x := by
  have hH := isPeriodicCoerciveHamiltonian_hamOfTonelli hL
  let e := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
  have hH_bdd : ∀ R : ℝ, ∃ M : ℝ, ∀ (x : EuclideanSpace ℝ (Fin n))
      (p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ), ‖p‖ ≤ R →
      |hamOfTonelli L x (e.symm p)| ≤ M := by
    intro R
    obtain ⟨B, hB⟩ := PDEBase.HamiltonJacobi.bounded_of_periodic_fst hH R
    refine ⟨B, fun x p hp => ?_⟩
    exact hB x (e.symm p) (by simpa [e.symm.norm_map p] using hp)
  have hH_buc : ∀ R : ℝ, 0 < R → UniformContinuousOn
      (Function.uncurry fun x (p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) =>
        hamOfTonelli L x (e.symm p))
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) R) := by
    intro R _
    let φ : EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
      fun q => (q.1, e.symm q.2)
    have hφ_uc : UniformContinuous φ :=
      uniformContinuous_id.prodMap e.symm.isometry.uniformContinuous
    have hmaps : Set.MapsTo φ
        (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) R)
        (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
      rintro ⟨x, p⟩ ⟨_, hp⟩
      refine ⟨Set.mem_univ _, ?_⟩
      simpa [φ, Metric.mem_ball, dist_zero_right, e.symm.norm_map p] using hp
    have hun : Function.uncurry
        (fun x (p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) => hamOfTonelli L x (e.symm p)) =
        (Function.uncurry (hamOfTonelli L)) ∘ φ := rfl
    rw [hun]
    exact (hH.uniformContinuousOn_ball R).comp hφ_uc.uniformContinuousOn hmaps
  obtain ⟨M₀, hM₀⟩ := exists_bound_of_periodic hu₀_lip.continuous hu₀_per
  have hu₀_bdd : ∃ M : ℝ, ∀ x, |u₀ x| ≤ M := ⟨M₀, fun x => by
    simpa [Real.norm_eq_abs] using hM₀ x⟩
  have hv_lip := laxOleinikSemigroup_lipschitz hL hu₀_lip hu₀_per
  have hvisc := laxOleinikSemigroup_isViscositySolution hL hu₀_lip.continuous hu₀_per
  have hv_sol : ∀ T : ℝ, 0 < T →
      PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioo 0 T)
        (fun _ x D => hamOfTonelli L x (e.symm D))
        (fun q : ℝ × EuclideanSpace ℝ (Fin n) => laxOleinikSemigroup L q.1 u₀ q.2) :=
    fun T _ => PDEBase.HamiltonJacobi.isViscositySolution_mono isOpen_Ioo (fun _ ht => ht.1)
      hvisc.1
  exact PDEBase.HamiltonJacobi.cauchy_unique_of_lipschitz
    (H := fun x D => hamOfTonelli L x (e.symm D))
    hH_bdd hH_buc hu₀_bdd hw_lip hv_lip hw_sol hv_sol hw_init hvisc.2.1

end PDEBase.Control

end
