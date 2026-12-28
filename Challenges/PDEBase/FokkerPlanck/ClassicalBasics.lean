/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus

/-!
# Challenge: Mass conservation and positivity for transport and Fokker–Planck

Conservation of mass (Proposition 4.1) and positivity preservation (Proposition 4.3) from
Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016),
Chapter 4, §4.1, for classical spatially periodic solutions on the torus model
`AnalysisBase.Domains` over `[0, T]` (`0 < T`).
-/

open MeasureTheory Set Filter Finset
open scoped ContDiff Topology

namespace PDEBase.FokkerPlanck

/-- **Conservation of mass for the transport equation on the torus** (GPV, Chapter 4, §4.1,
Proposition 4.1 for (4.1), printed p. 35): if `m` is a `C¹` spatially periodic solution on
`ℝ^d × [0, T]` (`0 < T`) of the transport equation `m_t + div_x (b m) = 0` with `C¹` spatially
periodic drift `b` and initial value `m(x, 0) = m₀(x)`, then for every `t ∈ [0, T]` the integral
of `m(·, t)` over `euclideanCell d` equals the integral of `m₀` over `euclideanCell d` (and in
particular equals `1` when `m₀` has unit mass). -/
theorem transport_mass_conservation {d : ℕ} {T : ℝ} (hT : 0 < T)
    {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    {m₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hpde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x = 0)
    (hm₀ : ∀ x, m (x, 0) = m₀ x) :
    ∀ t ∈ Set.Icc 0 T,
      (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, t)) =
        ∫ x in AnalysisBase.Domains.euclideanCell d, m₀ x := by
  sorry

/-- **Conservation of mass for the Fokker–Planck equation on the torus** (GPV, Chapter 4, §4.1,
Proposition 4.1 for (4.2), printed p. 35): if `m` is a `C^{2,1}` spatially periodic solution on
`ℝ^d × [0, T]` (`0 < T`) of the Fokker–Planck equation `m_t + div_x (b m) = Δ_x m` with `C¹`
spatially periodic drift `b` and initial value `m(x, 0) = m₀(x)`, then for every `t ∈ [0, T]` the
integral of `m(·, t)` over `euclideanCell d` equals the integral of `m₀` over `euclideanCell d`
(and in particular equals `1` when `m₀` has unit mass). -/
theorem fokker_planck_mass_conservation {d : ℕ} {T : ℝ} (hT : 0 < T)
    {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    {m₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
    (hmx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t)))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hpde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t))) x)
    (hm₀ : ∀ x, m (x, 0) = m₀ x) :
    ∀ t ∈ Set.Icc 0 T,
      (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, t)) =
        ∫ x in AnalysisBase.Domains.euclideanCell d, m₀ x := by
  sorry

/-- **Positivity preservation for the transport equation on the torus** (GPV, Chapter 4, §4.1,
Proposition 4.3 for (4.1), printed p. 36): if `m` is a `C¹` spatially periodic solution on
`ℝ^d × [0, T]` (`0 < T`) of the transport equation `m_t + div_x (b m) = 0` with `C¹` spatially
periodic drift `b` and nonnegative initial value `m(x, 0) = m₀(x) ≥ 0`, then `m(x, t) ≥ 0` for
every `x` and `t ∈ [0, T]`. -/
theorem transport_nonneg {d : ℕ} {T : ℝ} (hT : 0 < T)
    {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    {m₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hpde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x = 0)
    (hm₀ : ∀ x, m (x, 0) = m₀ x)
    (hm₀_nonneg : ∀ x, 0 ≤ m₀ x) :
    ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ m (x, t) := by
  sorry

/-- **Positivity preservation for the Fokker–Planck equation on the torus** (GPV, Chapter 4, §4.1,
Proposition 4.3 for (4.2), printed p. 36): if `m` is a `C^{2,1}` spatially periodic solution on
`ℝ^d × [0, T]` (`0 < T`) of the Fokker–Planck equation `m_t + div_x (b m) = Δ_x m` with `C¹`
spatially periodic drift `b` and nonnegative initial value `m(x, 0) = m₀(x) ≥ 0`, then
`m(x, t) ≥ 0` for every `x` and `t ∈ [0, T]`. -/
theorem fokker_planck_nonneg {d : ℕ} {T : ℝ} (hT : 0 < T)
    {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    {m₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
    (hmx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t)))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hpde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t))) x)
    (hm₀ : ∀ x, m (x, 0) = m₀ x)
    (hm₀_nonneg : ∀ x, 0 ≤ m₀ x) :
    ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ m (x, t) := by
  sorry

end PDEBase.FokkerPlanck
