/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus

/-!
# Challenge: integrability of Fokker–Planck solutions from a bound on the divergence of the drift

Targets from `PDEBase.FokkerPlanck.DivergenceBound`: Gomes, Pimentel and Voskanyan, *Regularity
Theory for Mean-Field Game Systems* (2016), §4.4.1, Theorem 4.11, case `d > 2` (printed
pp. 39–40), with the identity (4.15), the Hölder step (4.14) and one step of the induction. The
`gradient` is Mathlib's. Each statement is the proved one, with `sorry` for its proof.
-/

open MeasureTheory Set Topology

noncomputable section

namespace PDEBase.FokkerPlanck

/-- **GPV §4.4.1, equation (4.15)** (printed p. 40; from Proposition 4.4 with `φ(z) = z ^ (β + 1)`):
For a `C^{2,1}` spatially periodic positive solution `m` of `m_t + div(b m) = Δ m` on `ℝ^d × [0, T]`
and `β > 0`, `t ↦ ∫ m(x, t)^(β + 1) dx` is `C¹` on `[0, T]` and satisfies
`d/dt ∫ m^(β + 1) + (4 β / (β + 1)) ∫ ‖∇(m^((β + 1)/2))‖² = -β ∫ (div b) m^(β + 1)`. -/
theorem fokker_planck_divergence_power_identity {d : ℕ} {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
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
    ContDiffOn ℝ 1
        (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ (β + 1))
        (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T,
        derivWithin (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ (β + 1))
            (Set.Icc 0 T) t +
          (4 * β / (β + 1)) *
            (∫ x in AnalysisBase.Domains.euclideanCell d,
              ‖gradient (fun y => m (y, t) ^ ((β + 1) / 2)) x‖ ^ 2) =
        -β * (∫ x in AnalysisBase.Domains.euclideanCell d,
          (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i) x) *
            m (x, t) ^ (β + 1)) := by
  sorry

/-- **GPV §4.4.1, equation (4.14)** (printed pp. 39–40):
For `d > 2`, `0 ≤ β_n`, `β_{n+1} = (2 / d) (β_n + 1)`, and continuous `m ≥ 0` on `ℝ^d`,
Hölder's inequality with conjugate exponents `d / 2` and `d / (d - 2)` yields
`∫ m^(2 β_{n+1} + 1) ≤ (∫ m^(β_n + 1))^(2 / d) * (∫ (m^((β_{n+1} + 1)/2))^(2*))^(2 / 2*)`. -/
theorem fokker_planck_divergence_holder_step {d : ℕ} {βn βnext : ℝ}
    (hd : 2 < (d : ℝ)) (hβn : 0 ≤ βn) (hβnext : βnext = (2 / (d : ℝ)) * (βn + 1))
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_cont : Continuous m) (hm_nonneg : ∀ x, 0 ≤ m x) :
    (∫ x in AnalysisBase.Domains.euclideanCell d, m x ^ (2 * βnext + 1)) ≤
      (∫ x in AnalysisBase.Domains.euclideanCell d, m x ^ (βn + 1)) ^ (2 / (d : ℝ)) *
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          (m x ^ ((βnext + 1) / 2)) ^ (2 * (d : ℝ) / ((d : ℝ) - 2))) ^
          (2 / (2 * (d : ℝ) / ((d : ℝ) - 2))) := by
  sorry

/-- **Single induction step of GPV Theorem 4.11** (printed pp. 39–40):
Given `d > 2`, `0 < T`, `0 ≤ β_n`, `β_{n+1} = (2 / d) (β_n + 1)`, and positive bounds `M_n`,
`C_div`, `M₀`, `C_S`, there exists `M_next > 0` (independent of `m` and `b`) such that any
`C^{2,1}` spatially periodic positive Fokker–Planck solution `m` with `∫ m(x, t)^{β_n + 1} ≤ M_n`,
`∫ m(x, 0)^{β_{n+1} + 1} ≤ M₀`, `∫_0^T ∫ |div b|² m ≤ C_div`, and the torus Sobolev inequality
(GPV Proposition 4.10) with constant `C_S` satisfies `∫ m(x, t)^{β_{n+1} + 1} ≤ M_next` for all
`t ∈ [0, T]`. -/
theorem fokker_planck_divergence_bound_step {d : ℕ} {T βn βnext M_n C_div M₀ C_S : ℝ}
    (hd : 2 < (d : ℝ)) (hT : 0 < T) (hβn : 0 ≤ βn)
    (hβnext : βnext = (2 / (d : ℝ)) * (βn + 1))
    (hMn : 0 < M_n) (hCdiv : 0 < C_div) (hM₀ : 0 < M₀) (hCS : 0 < C_S) :
    ∃ M_next : ℝ, 0 < M_next ∧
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
        (∀ t ∈ Set.Icc 0 T,
          (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, t) ^ (βn + 1)) ≤ M_n) →
        (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, 0) ^ (βnext + 1)) ≤ M₀ →
        (∫ s in Set.Ioc 0 T,
          ∫ x in AnalysisBase.Domains.euclideanCell d,
            (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i) x) ^ 2 *
              m (x, s)) ≤ C_div →
        (∀ t ∈ Set.Icc 0 T,
          (∫ x in AnalysisBase.Domains.euclideanCell d,
              (m (x, t) ^ ((βnext + 1) / 2)) ^ (2 * (d : ℝ) / ((d : ℝ) - 2))) ^
              (2 / (2 * (d : ℝ) / ((d : ℝ) - 2))) ≤
            C_S * ((∫ x in AnalysisBase.Domains.euclideanCell d,
              ‖gradient (fun y => m (y, t) ^ ((βnext + 1) / 2)) x‖ ^ 2) + 1)) →
        ∀ t ∈ Set.Icc 0 T,
          (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, t) ^ (βnext + 1)) ≤ M_next := by
  sorry

/-- **GPV §4.4.1, Theorem 4.11 (part 1, `d > 2`)** (printed pp. 39–40):
For `d > 2`, `0 < T`, `1 ≤ r < d / (d - 2)`, and positive bounds `C_div`, `M₀`, `C_S`, there exists
`C_r > 0` (independent of `m` and `b`) such that any `C^{2,1}` spatially periodic positive
Fokker–Planck solution `m` on `ℝ^d × [0, T]` with unit initial mass `∫ m(x, 0) dx = 1`, initial
upper bound `∀ x, m(x, 0) ≤ M₀`, divergence bound `∫_0^T ∫ |div b|² m ≤ C_div`, and the torus
Sobolev inequality (GPV Proposition 4.10) with constant `C_S` satisfies `∫ m(x, t)^r dx ≤ C_r` for
every `t ∈ [0, T]`. -/
theorem fokker_planck_divergence_bound {d : ℕ} {T r C_div M₀ C_S : ℝ}
    (hd : 2 < (d : ℝ)) (hT : 0 < T) (hr1 : 1 ≤ r) (hr2 : r < (d : ℝ) / ((d : ℝ) - 2))
    (hCdiv : 0 < C_div) (hM₀ : 0 < M₀) (hCS : 0 < C_S) :
    ∃ C_r : ℝ, 0 < C_r ∧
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
        (∀ x, m (x, 0) ≤ M₀) →
        (∫ s in Set.Ioc 0 T,
          ∫ x in AnalysisBase.Domains.euclideanCell d,
            (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i) x) ^ 2 *
              m (x, s)) ≤ C_div →
        (∀ β : ℝ, 0 < β → β < 2 / ((d : ℝ) - 2) → ∀ t ∈ Set.Icc 0 T,
          (∫ x in AnalysisBase.Domains.euclideanCell d,
              (m (x, t) ^ ((β + 1) / 2)) ^ (2 * (d : ℝ) / ((d : ℝ) - 2))) ^
              (2 / (2 * (d : ℝ) / ((d : ℝ) - 2))) ≤
            C_S * ((∫ x in AnalysisBase.Domains.euclideanCell d,
              ‖gradient (fun y => m (y, t) ^ ((β + 1) / 2)) x‖ ^ 2) + 1)) →
        ∀ t ∈ Set.Icc 0 T,
          (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, t) ^ r) ≤ C_r := by
  sorry

end PDEBase.FokkerPlanck

end
