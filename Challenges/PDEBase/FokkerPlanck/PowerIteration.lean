/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus

/-!
# Challenge: polynomial estimates for the Fokker–Planck equation

Targets from `PDEBase.FokkerPlanck.PowerIteration`: Gomes, Pimentel and Voskanyan, *Regularity
Theory for Mean-Field Game Systems* (2016), §4.4.2 (printed pp. 41–43): the exponent relations
(4.21)–(4.23), (4.26) and Remark 4.16, the power identity and Proposition 4.12 with its two
endpoint exponent pairs, the Hölder step
(4.24) and Lemma 4.14. The `gradient` is Mathlib's. Each statement is the proved one, with
`sorry` for its proof.
-/

open MeasureTheory Set Topology

namespace PDEBase.FokkerPlanck

/-- **GPV §4.4.2, equation (4.23)** (printed p. 42):
Equivalence between the interpolation identity
`1 / (q β_{n+1}) = κ / β_n + 2 (1 - κ) / (2* β_{n+1})`
(with `β_{n+1} = θ β_n` and `2* = 2 d / (d - 2)`) and the explicit formula
`κ = (d + 2 q - d q) / (q ((θ - 1) d + 2))`. -/
theorem powerIteration_kappa_eq {d : ℕ} {θ q βn βnext κ : ℝ}
    (hd : 2 < (d : ℝ)) (hθ : 1 < θ) (hq : 1 < q) (hβn : 0 < βn)
    (hβnext : βnext = θ * βn) :
    1 / (q * βnext) = κ / βn + 2 * (1 - κ) / ((2 * (d : ℝ) / ((d : ℝ) - 2)) * βnext) ↔
      κ = ((d : ℝ) + 2 * q - (d : ℝ) * q) / (q * ((θ - 1) * (d : ℝ) + 2)) := by
  sorry

/-- **GPV §4.4.2, equations (4.22)–(4.23)** (printed p. 42):
For `d > 2`, `θ > 1`, and `1 < q < d / (d - 2)`, the interpolation exponent `κ` of (4.23)
satisfies `0 < κ < 1`. -/
theorem powerIteration_kappa_bounds {d : ℕ} {θ q κ : ℝ}
    (hd : 2 < (d : ℝ)) (hθ : 1 < θ) (hq1 : 1 < q) (hq2 : q < (d : ℝ) / ((d : ℝ) - 2))
    (hκ : κ = ((d : ℝ) + 2 * q - (d : ℝ) * q) / (q * ((θ - 1) * (d : ℝ) + 2))) :
    0 < κ ∧ κ < 1 := by
  sorry

/-- **GPV §4.4.2, equations (4.22), (4.23), (4.26)** (printed p. 42):
Under (4.22), (4.23), and (4.26) (`1 / p + 1 / q = 1`, `r * κ = 1`), the conjugate exponents
satisfy `1 < p`, `d / 2 < p`, `1 < r`, `1 < 1 / (1 - κ)`, and `1 / r + (1 - κ) = 1`. -/
theorem powerIteration_exponents_valid {d : ℕ} {θ q κ p r : ℝ}
    (hd : 2 < (d : ℝ)) (hθ : 1 < θ) (hq1 : 1 < q) (hq2 : q < (d : ℝ) / ((d : ℝ) - 2))
    (hκ : κ = ((d : ℝ) + 2 * q - (d : ℝ) * q) / (q * ((θ - 1) * (d : ℝ) + 2)))
    (hpq : 1 / p + 1 / q = 1) (hrκ : r * κ = 1) :
    1 < p ∧ (d : ℝ) / 2 < p ∧ 1 < r ∧ 1 < 1 / (1 - κ) ∧ 1 / r + (1 - κ) = 1 := by
  sorry

/-- **GPV §4.4.2, Remark 4.16** (printed p. 43):
For `d > 2`, `p > d / 2`, and `r > 2 p / (2 p - d)`, there exist `θ > 1`, `q`, and `κ`
satisfying (4.22), (4.23), and (4.26) simultaneously. -/
theorem powerIteration_exponents_exist {d : ℕ} {p r : ℝ}
    (hd : 2 < (d : ℝ)) (hp : (d : ℝ) / 2 < p)
    (hr : 2 * p / (2 * p - (d : ℝ)) < r) :
    ∃ θ q κ : ℝ,
      1 < θ ∧ 1 < q ∧ q < (d : ℝ) / ((d : ℝ) - 2) ∧
      κ = ((d : ℝ) + 2 * q - (d : ℝ) * q) / (q * ((θ - 1) * (d : ℝ) + 2)) ∧
      1 / p + 1 / q = 1 ∧ r * κ = 1 := by
  sorry

/-- **Power entropy identity for the Fokker–Planck equation** (GPV §4.4.2, proof of Proposition
4.12, printed p. 41; specialization of Proposition 4.4 to `φ(z) = z ^ β`):
For a `C^{2,1}` spatially periodic positive solution `m` of `m_t + div(b m) = Δ m` on `ℝ^d × [0, T]`
and `β > 1`, `t ↦ ∫ m(x, t)^β dx` is `C¹` on `[0, T]` and satisfies
`d/dt ∫ m^β = β (β - 1) ∫ m^(β - 1) ⟨∇m, b⟩ - (4 (β - 1) / β) ∫ ‖∇(m^(β/2))‖²`. -/
theorem fokker_planck_power_identity {d : ℕ} {T β : ℝ} (hT : 0 < T) (hβ : 1 < β)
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
        (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ β)
        (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T,
        derivWithin (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ β)
            (Set.Icc 0 T) t =
          β * (β - 1) *
            (∫ x in AnalysisBase.Domains.euclideanCell d,
              m (x, t) ^ (β - 1) * inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t))) -
          (4 * (β - 1) / β) *
            (∫ x in AnalysisBase.Domains.euclideanCell d,
              ‖gradient (fun y => m (y, t) ^ (β / 2)) x‖ ^ 2) := by
  sorry

/-- **GPV §4.4.2, Proposition 4.12** (printed p. 41):
For a `C^{2,1}` spatially periodic positive solution `m` of `m_t + div(b m) = Δ m` on
`ℝ^d × [0, T]`, `β > 1`, and conjugate exponents `p, q > 1` with `1 / p + 1 / q = 1`, we have for
all `t ∈ [0, T]` `d/dt ∫ m^β ≤ (β (β - 1) / 2) ‖|b|²‖_{L^p} ‖m^β‖_{L^q} -
(2 (β - 1) / β) ∫ ‖∇(m^(β/2))‖²`. -/
theorem fokker_planck_power_diff_ineq {d : ℕ} {T β p q : ℝ} (hT : 0 < T) (hβ : 1 < β)
    (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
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
    ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ β)
          (Set.Icc 0 T) t ≤
        (β * (β - 1) / 2) *
          (∫ x in AnalysisBase.Domains.euclideanCell d, (‖b (x, t)‖ ^ 2) ^ p) ^ (1 / p) *
          (∫ x in AnalysisBase.Domains.euclideanCell d, (m (x, t) ^ β) ^ q) ^ (1 / q) -
        (2 * (β - 1) / β) *
          (∫ x in AnalysisBase.Domains.euclideanCell d,
            ‖gradient (fun y => m (y, t) ^ (β / 2)) x‖ ^ 2) := by
  sorry

/-- **GPV §4.4.2, Proposition 4.12, endpoint `p = 1`, `q = ∞`** (printed p. 41):
under the hypotheses of `fokker_planck_power_diff_ineq`, for all `t ∈ [0, T]`
`d/dt ∫ m^β ≤ (β (β - 1) / 2) ‖|b|²‖_{L^1} ‖m^β‖_{L^∞} - (2 (β - 1) / β) ∫ ‖∇(m^(β/2))‖²`,
with the `L^∞` norm the essential supremum over the cell `(0, 1]^d`. -/
theorem fokker_planck_power_diff_ineq_one_top {d : ℕ} {T β : ℝ} (hT : 0 < T) (hβ : 1 < β)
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
    ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ β)
          (Set.Icc 0 T) t ≤
        (β * (β - 1) / 2) *
          (∫ x in AnalysisBase.Domains.euclideanCell d, ‖b (x, t)‖ ^ 2) *
          (eLpNorm (fun x => m (x, t) ^ β) ⊤
            (volume.restrict (AnalysisBase.Domains.euclideanCell d))).toReal -
        (2 * (β - 1) / β) *
          (∫ x in AnalysisBase.Domains.euclideanCell d,
            ‖gradient (fun y => m (y, t) ^ (β / 2)) x‖ ^ 2) := by
  sorry

/-- **GPV §4.4.2, Proposition 4.12, endpoint `p = ∞`, `q = 1`** (printed p. 41):
under the hypotheses of `fokker_planck_power_diff_ineq`, for all `t ∈ [0, T]`
`d/dt ∫ m^β ≤ (β (β - 1) / 2) ‖|b|²‖_{L^∞} ‖m^β‖_{L^1} - (2 (β - 1) / β) ∫ ‖∇(m^(β/2))‖²`,
with the `L^∞` norm the essential supremum over the cell `(0, 1]^d`. -/
theorem fokker_planck_power_diff_ineq_top_one {d : ℕ} {T β : ℝ} (hT : 0 < T) (hβ : 1 < β)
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
    ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ β)
          (Set.Icc 0 T) t ≤
        (β * (β - 1) / 2) *
          (eLpNorm (fun x => ‖b (x, t)‖ ^ 2) ⊤
            (volume.restrict (AnalysisBase.Domains.euclideanCell d))).toReal *
          (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, t) ^ β) -
        (2 * (β - 1) / β) *
          (∫ x in AnalysisBase.Domains.euclideanCell d,
            ‖gradient (fun y => m (y, t) ^ (β / 2)) x‖ ^ 2) := by
  sorry

/-- **GPV §4.4.2, equation (4.24) in Lemma 4.14** (printed p. 42):
Hölder interpolation on `euclideanCell d` between `L^{β_n}` and `L^{2* β_{n+1} / 2}`:
`(∫ (m^βnext)^q)^(1/q) ≤ (∫ m^βn)^(θ κ) * (∫ (m^(βnext/2))^(2*))^(2 (1 - κ) / 2*)`. -/
theorem fokker_planck_power_interpolation {d : ℕ} {θ q βn βnext κ : ℝ}
    (hd : 2 < (d : ℝ)) (hθ : 1 < θ) (hq1 : 1 < q) (hq2 : q < (d : ℝ) / ((d : ℝ) - 2))
    (hβn : 0 < βn) (hβnext : βnext = θ * βn)
    (hκ : κ = ((d : ℝ) + 2 * q - (d : ℝ) * q) / (q * ((θ - 1) * (d : ℝ) + 2)))
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_cont : Continuous m) (hm_nonneg : ∀ x, 0 ≤ m x) :
    (∫ x in AnalysisBase.Domains.euclideanCell d, (m x ^ βnext) ^ q) ^ (1 / q) ≤
      (∫ x in AnalysisBase.Domains.euclideanCell d, m x ^ βn) ^ (θ * κ) *
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          (m x ^ (βnext / 2)) ^ (2 * (d : ℝ) / ((d : ℝ) - 2))) ^
          (2 * (1 - κ) / (2 * (d : ℝ) / ((d : ℝ) - 2))) := by
  sorry

/-- **GPV §4.4.2, Lemma 4.14** (printed p. 42):
Combining the Hölder interpolation (4.24) with the torus Sobolev inequality (GPV Proposition 4.10,
passed as `hsob` with constant `C_S > 0` since Proposition 4.10 is not yet in
`AnalysisBase.Sobolev`), we obtain, for continuous `m ≥ 0` such that `f = m^(βnext/2)` is
differentiable and `‖∇f‖²` is integrable on the cell, so that `∫ ‖∇f‖²` is a finite energy,
`(∫ (m^βnext)^q)^(1/q) ≤ C_S^(1 - κ) * (∫ m^βn)^(θ κ) * (1 + (∫ ‖∇(m^(βnext/2))‖²)^(1 - κ))`. -/
theorem fokker_planck_power_sobolev_interpolation {d : ℕ} {θ q βn βnext κ C_S : ℝ}
    (hd : 2 < (d : ℝ)) (hθ : 1 < θ) (hq1 : 1 < q) (hq2 : q < (d : ℝ) / ((d : ℝ) - 2))
    (hβn : 0 < βn) (hβnext : βnext = θ * βn)
    (hκ : κ = ((d : ℝ) + 2 * q - (d : ℝ) * q) / (q * ((θ - 1) * (d : ℝ) + 2)))
    (hCS : 0 < C_S)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_cont : Continuous m) (hm_nonneg : ∀ x, 0 ≤ m x)
    (hf_diff : Differentiable ℝ (fun y => m y ^ (βnext / 2)))
    (hf_grad : IntegrableOn (fun x => ‖gradient (fun y => m y ^ (βnext / 2)) x‖ ^ 2)
      (AnalysisBase.Domains.euclideanCell d))
    (hsob : (∫ x in AnalysisBase.Domains.euclideanCell d,
        (m x ^ (βnext / 2)) ^ (2 * (d : ℝ) / ((d : ℝ) - 2))) ^
        (2 / (2 * (d : ℝ) / ((d : ℝ) - 2))) ≤
      C_S * ((∫ x in AnalysisBase.Domains.euclideanCell d,
        ‖gradient (fun y => m y ^ (βnext / 2)) x‖ ^ 2) + 1)) :
    (∫ x in AnalysisBase.Domains.euclideanCell d, (m x ^ βnext) ^ q) ^ (1 / q) ≤
      C_S ^ (1 - κ) *
        (∫ x in AnalysisBase.Domains.euclideanCell d, m x ^ βn) ^ (θ * κ) *
        (1 + (∫ x in AnalysisBase.Domains.euclideanCell d,
          ‖gradient (fun y => m y ^ (βnext / 2)) x‖ ^ 2) ^ (1 - κ)) := by
  sorry

end PDEBase.FokkerPlanck
