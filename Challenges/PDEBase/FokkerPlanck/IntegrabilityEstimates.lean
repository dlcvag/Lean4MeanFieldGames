/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import AnalysisBase.Spec.Sobolev.Torus

/-!
# Challenge: integrability estimates for the Fokker–Planck equation on the torus

Targets from `PDEBase.FokkerPlanck.IntegrabilityEstimates`: Gomes, Pimentel and Voskanyan,
*Regularity Theory for Mean-Field Game Systems* (2016), Chapter 4, Corollary 4.7,
Proposition 4.8 (smooth positive unit-mass form) and Proposition 4.10 (printed pp. 37–39). The
unqualified `gradient` is Mathlib's. Each statement is the proved one, with `sorry` for its proof.
-/

open MeasureTheory Set Filter Function Finset Topology
open scoped ENNReal NNReal ContDiff

namespace PDEBase.FokkerPlanck

/-- **Integrated entropy–Fisher information estimate for Fokker–Planck** (GPV, Chapter 4, §4.2,
Corollary 4.7, inequality (4.11), printed p. 37): for every positive `C^{2,1}` spatially periodic
solution `m > 0` on `ℝ^d × [0, T]` (`0 < T`) of `m_t + div_x (b m) = Δ_x m` with `C¹` spatially
periodic drift `b`, the entropy at time `T` plus half the integrated Fisher information is bounded
by half the integrated kinetic energy plus the initial entropy. -/
theorem fokker_planck_entropy_fisher_bound {d : ℕ} {T : ℝ} (hT : 0 < T)
    {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
    (hmx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t)))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hpde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t))) x) :
    (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, T) * Real.log (m (x, T))) +
        (∫ t in (0 : ℝ)..T, ∫ x in AnalysisBase.Domains.euclideanCell d,
          ‖gradient (fun y => m (y, t)) x‖ ^ 2 / (2 * m (x, t))) ≤
      (1 / 2) * (∫ t in (0 : ℝ)..T, ∫ x in AnalysisBase.Domains.euclideanCell d,
          ‖b (x, t)‖ ^ 2 * m (x, t)) +
        (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, 0) * Real.log (m (x, 0))) := by
  sorry

/-- **Power-entropy gradient estimate for Fokker–Planck** (GPV, Chapter 4, §4.2, Proposition 4.8,
printed pp. 37–38, smooth positive unit-mass form as in Remark 4.9): for every `0 < α < 1`, there
exists `C > 0` depending only on `α` such that every positive `C^{2,1}` spatially periodic solution
`m > 0` of `m_t + div_x (b m) = Δ_x m` on `ℝ^d × [0, T]` (`0 < T`) with `C¹` spatially periodic
drift `b` and initial mass `∫_{euclideanCell d} m(·, 0) = 1` satisfies
`∫_0^T ∫_{euclideanCell d} ‖D (m^(α/2))‖² ≤ C + C ∫_0^T ∫_{euclideanCell d} ‖b‖² m^α`. -/
theorem fokker_planck_power_gradient_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧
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
          (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, 0)) = 1 →
          (∫ t in (0 : ℝ)..T, ∫ x in AnalysisBase.Domains.euclideanCell d,
              ‖gradient (fun y => (m (y, t)) ^ (α / 2)) x‖ ^ 2) ≤
            C + C * (∫ t in (0 : ℝ)..T, ∫ x in AnalysisBase.Domains.euclideanCell d,
              ‖b (x, t)‖ ^ 2 * (m (x, t)) ^ α) := by
  sorry

/-- **Sub-quadratic power Sobolev inequality on the torus** (GPV, Chapter 4, §4.2, Proposition 4.10,
printed pp. 38–39): for `d ≥ 3` (with critical exponent `2* = 2d / (d - 2)`) and any `0 < r < 2`,
there exists `C > 0` (depending on `d` and `r`) such that every `u ∈ W^{1,2}(𝕋^d)` satisfies
`‖u‖_{L^{2*}(𝕋^d)} ≤ C (‖Du‖_{L²(𝕋^d)} + ‖u‖_{L^r(𝕋^d)})`. -/
theorem torus_sobolev_subquadratic_power_bound {d : ℕ} (hd : 3 ≤ d) {r : ℝ}
    (hr0 : 0 < r) (hr2 : r < 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : AnalysisBase.Sobolev.Torus.W1p d 2,
        eLpNorm (AnalysisBase.Sobolev.Torus.value u)
            (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2)))
            (AnalysisBase.Domains.torusMeasure d) ≤
          ENNReal.ofReal C *
            (ENNReal.ofReal
                (Real.sqrt (∑ i : Fin d, ‖AnalysisBase.Sobolev.Torus.gradient i u‖ ^ 2)) +
              eLpNorm (AnalysisBase.Sobolev.Torus.value u) (ENNReal.ofReal r)
                (AnalysisBase.Domains.torusMeasure d)) := by
  sorry

end PDEBase.FokkerPlanck
