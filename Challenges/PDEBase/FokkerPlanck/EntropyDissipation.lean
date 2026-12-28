/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus

/-!
# Challenge: Classical entropy dissipation and logarithmic gradient estimates for Fokker–Planck

Target statements for Propositions 4.4 and 4.5 and Corollary 4.6 from Gomes, Pimentel, and
Voskanyan, *Regularity Theory for Mean-Field Game Systems* (Springer, 2016, Chapter 4, §4.2,
printed pp. 36–37), for positive classical spatially periodic solutions of the Fokker–Planck
equation on the hybrid torus model.
-/

open MeasureTheory Set Filter Finset
open scoped ContDiff Topology

namespace PDEBase.FokkerPlanck

/-- **Entropy dissipation identities for the Fokker–Planck equation on the torus** (GPV, Chapter 4,
§4.2, Proposition 4.4, equations (4.5) and (4.6), printed p. 36): if `m > 0` is a `C^{2,1}`
spatially periodic solution on `ℝ^d × [0, T]` (`0 < T`) of `m_t + div_x (b m) = Δ_x m` with `C¹`
spatially periodic drift `b`, and `φ ∈ C²((0, ∞))`, then `t ↦ ∫_{euclideanCell d} φ(m(x, t)) dx`
is `C¹` on `[0, T]` and satisfies both entropy dissipation identities (4.5) and (4.6) at every
`t ∈ [0, T]`. -/
theorem fokker_planck_entropy_dissipation {d : ℕ} {T : ℝ} (hT : 0 < T)
    {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    {φ : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
    (hmx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t)))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioi 0))
    (hpde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t))) x) :
    ContDiffOn ℝ 1
        (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, φ (m (x, s)))
        (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T,
        derivWithin (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, φ (m (x, s)))
            (Set.Icc 0 T) t +
          (∫ x in AnalysisBase.Domains.euclideanCell d,
            (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i) x) *
              (m (x, t) * deriv φ (m (x, t)) - φ (m (x, t)))) =
          -(∫ x in AnalysisBase.Domains.euclideanCell d,
            deriv (deriv φ) (m (x, t)) * ‖gradient (fun y => m (y, t)) x‖ ^ 2) ∧
        derivWithin (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, φ (m (x, s)))
            (Set.Icc 0 T) t -
          (∫ x in AnalysisBase.Domains.euclideanCell d,
            m (x, t) * deriv (deriv φ) (m (x, t)) *
              inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t))) =
          -(∫ x in AnalysisBase.Domains.euclideanCell d,
            deriv (deriv φ) (m (x, t)) * ‖gradient (fun y => m (y, t)) x‖ ^ 2) := by
  sorry

/-- **Specializations of Fokker–Planck entropy dissipation** (GPV, Chapter 4, §4.2, Proposition 4.5,
inequalities (4.7), (4.8), and (4.9), printed pp. 36–37): there exist universal constants `C > 0`
and `c > 0` such that for every positive `C^{2,1}` spatially periodic solution `m > 0` on
`ℝ^d × [0, T]` (`0 < T`) of `m_t + div_x (b m) = Δ_x m` with `C¹` spatially periodic drift `b`,
the functionals `∫ (1 / m)`, `∫ log m`, and `∫ m log m` over `euclideanCell d` are `C¹` on `[0, T]`
and satisfy (4.7), (4.8), and (4.9) at every `t ∈ [0, T]`. -/
theorem fokker_planck_log_entropy_dissipation :
    ∃ C > 0, ∃ c > 0,
      ∀ {d : ℕ} {T : ℝ}, 0 < T →
        ∀ {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
          {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)},
          ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T) →
          (∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t))) →
          (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t))) →
          (∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t)) →
          ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T) →
          (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t))) →
          (∀ x, ∀ t ∈ Set.Icc 0 T,
            derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
              ∑ i : Fin d,
                AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
              ∑ i : Fin d,
                AnalysisBase.Domains.partialDeriv i
                  (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t))) x) →
          ContDiffOn ℝ 1
              (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, 1 / m (x, s))
              (Set.Icc 0 T) ∧
            ContDiffOn ℝ 1
              (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, Real.log (m (x, s)))
              (Set.Icc 0 T) ∧
            ContDiffOn ℝ 1
              (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d,
                m (x, s) * Real.log (m (x, s)))
              (Set.Icc 0 T) ∧
            ∀ t ∈ Set.Icc 0 T,
              derivWithin
                  (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, 1 / m (x, s))
                  (Set.Icc 0 T) t ≤
                C * (∫ x in AnalysisBase.Domains.euclideanCell d,
                    ‖b (x, t)‖ ^ 2 / m (x, t)) -
                  c * ∫ x in AnalysisBase.Domains.euclideanCell d,
                    ‖gradient (fun y => m (y, t)) x‖ ^ 2 / m (x, t) ^ 3 ∧
              -(C * ∫ x in AnalysisBase.Domains.euclideanCell d, ‖b (x, t)‖ ^ 2) +
                  c * ∫ x in AnalysisBase.Domains.euclideanCell d,
                    ‖gradient (fun y => Real.log (m (y, t))) x‖ ^ 2 ≤
                derivWithin
                  (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, Real.log (m (x, s)))
                  (Set.Icc 0 T) t ∧
              derivWithin
                  (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d,
                    m (x, s) * Real.log (m (x, s)))
                  (Set.Icc 0 T) t ≤
                (∫ x in AnalysisBase.Domains.euclideanCell d,
                    ‖b (x, t)‖ * ‖gradient (fun y => m (y, t)) x‖) -
                  ∫ x in AnalysisBase.Domains.euclideanCell d,
                    ‖gradient (fun y => m (y, t)) x‖ ^ 2 / m (x, t) := by
  sorry

/-- **Integrated logarithmic gradient `L²` estimate for Fokker–Planck** (GPV, Chapter 4, §4.2,
Corollary 4.6, inequality (4.10), printed p. 37): for every `γ > 0`, there exist constants `C > 0`
and `Cγ > 0` (depending only on `γ`) such that for every positive `C^{2,1}` spatially periodic
solution `m > 0` on `ℝ^d × [0, T]` (`0 < T`) of `m_t + div_x (b m) = Δ_x m` with `C¹` spatially
periodic drift `b` and initial datum `m(·, 0) = m₀` satisfying `∫_{euclideanCell d} m₀ = 1` and
`m₀ > γ`, inequality (4.10) holds. -/
theorem fokker_planck_grad_log_l2_bound {γ : ℝ} (hγ : 0 < γ) :
    ∃ C > 0, ∃ Cγ > 0,
      ∀ {d : ℕ} {T : ℝ}, 0 < T →
        ∀ {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
          {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
          {m₀ : EuclideanSpace ℝ (Fin d) → ℝ},
          ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T) →
          (∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t))) →
          (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t))) →
          (∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t)) →
          ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T) →
          (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t))) →
          (∀ x, ∀ t ∈ Set.Icc 0 T,
            derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
              ∑ i : Fin d,
                AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
              ∑ i : Fin d,
                AnalysisBase.Domains.partialDeriv i
                  (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t))) x) →
          (∀ x, m (x, 0) = m₀ x) →
          (∫ x in AnalysisBase.Domains.euclideanCell d, m₀ x) = 1 →
          (∀ x, γ < m₀ x) →
          (∫ t in (0 : ℝ)..T, ∫ x in AnalysisBase.Domains.euclideanCell d,
              ‖gradient (fun y => Real.log (m (y, t))) x‖ ^ 2) ≤
            C * (∫ t in (0 : ℝ)..T,
              ∫ x in AnalysisBase.Domains.euclideanCell d, ‖b (x, t)‖ ^ 2) + Cγ := by
  sorry

end PDEBase.FokkerPlanck
