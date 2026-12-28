/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus

/-!
# Challenge: relative entropy estimates for the Fokker–Planck equation

Targets from `PDEBase.FokkerPlanck.RelativeEntropyIntegral`: Gomes, Pimentel and Voskanyan,
*Regularity Theory for Mean-Field Game Systems* (2016), §4.5, Lemma 4.23, Lemma 4.24 and
Corollary 4.25 (printed p. 47). Each statement is the proved one, with `sorry` for its proof.
-/

open MeasureTheory Set Filter Finset
open scoped ContDiff Topology

namespace PDEBase.FokkerPlanck

/-- **GPV Lemma 4.23, equation (4.37)** (printed p. 47):
For spatially periodic `C²` solutions `m > 0`, `ρ = θ m` (`θ > 0`) of the Fokker–Planck equation
on `ℝ^d × [0, T]` and `p > 1`, the relative entropy `∫ θ^p m dx` satisfies
`∫ θ(x, t)^p m(x, t) dx - ∫ θ(x, 0)^p m(x, 0) dx =
-(4 (p - 1) / p) ∫_0^t ∫ |D(θ^(p/2))|² m dx ds`. -/
theorem relativeEntropy_rpow_integral_identity {d : ℕ} {T p : ℝ} (hT : 0 < T) (hp : 1 < p)
    {m ρ θ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffOn ℝ 2 m (Set.univ ×ˢ Set.Icc 0 T))
    (hθ : ContDiffOn ℝ 2 θ (Set.univ ×ˢ Set.Icc 0 T))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hθ_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => θ (x, t)))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
    (hθ_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < θ (x, t))
    (hρ_eq : ∀ x, ∀ t ∈ Set.Icc 0 T, ρ (x, t) = θ (x, t) * m (x, t))
    (hm_pde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (fun y => AnalysisBase.Domains.partialDeriv i (fun z => m (z, t)) y) x)
    (hρ_pde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => ρ (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * ρ (y, t)) x =
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (fun y => AnalysisBase.Domains.partialDeriv i (fun z => ρ (z, t)) y) x) :
    ∀ t ∈ Set.Icc 0 T,
      (∫ x in AnalysisBase.Domains.euclideanCell d, (θ (x, t)) ^ p * m (x, t)) -
        (∫ x in AnalysisBase.Domains.euclideanCell d, (θ (x, 0)) ^ p * m (x, 0)) =
      -(4 * (p - 1) / p) *
        ∫ s in Set.Ioc 0 t,
          ∫ x in AnalysisBase.Domains.euclideanCell d,
            (∑ i : Fin d,
              (AnalysisBase.Domains.partialDeriv i (fun y => (θ (y, s)) ^ (p / 2)) x) ^ 2) *
              m (x, s) := by
  sorry

/-- **GPV Lemma 4.23, monotonicity corollary** (printed p. 47):
Under the hypotheses of `relativeEntropy_rpow_integral_identity`, `∫ θ(x, t)^p m(x, t) dx` is
bounded above by its initial value `∫ θ(x, 0)^p m(x, 0) dx` for all `t ∈ [0, T]`. -/
theorem relativeEntropy_rpow_integral_le {d : ℕ} {T p : ℝ} (hT : 0 < T) (hp : 1 < p)
    {m ρ θ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffOn ℝ 2 m (Set.univ ×ˢ Set.Icc 0 T))
    (hθ : ContDiffOn ℝ 2 θ (Set.univ ×ˢ Set.Icc 0 T))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hθ_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => θ (x, t)))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
    (hθ_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < θ (x, t))
    (hρ_eq : ∀ x, ∀ t ∈ Set.Icc 0 T, ρ (x, t) = θ (x, t) * m (x, t))
    (hm_pde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (fun y => AnalysisBase.Domains.partialDeriv i (fun z => m (z, t)) y) x)
    (hρ_pde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => ρ (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * ρ (y, t)) x =
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (fun y => AnalysisBase.Domains.partialDeriv i (fun z => ρ (z, t)) y) x) :
    ∀ t ∈ Set.Icc 0 T,
      (∫ x in AnalysisBase.Domains.euclideanCell d, (θ (x, t)) ^ p * m (x, t)) ≤
        ∫ x in AnalysisBase.Domains.euclideanCell d, (θ (x, 0)) ^ p * m (x, 0) := by
  sorry

/-- **GPV Lemma 4.24** (equations (4.38)–(4.42), printed p. 47):
For `0 < a < 1`, `1 < q`, `p = q / a`, `r = (q - a) / (1 - a)`, and nonnegative continuous
`m, θ` with `ρ = θ m`, we have `∫ ρ^q ≤ ∫ θ^p m + ∫ m^r` over `euclideanCell d`. -/
theorem relativeEntropy_interpolation_le {d : ℕ} {a q p r : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hq : 1 < q)
    (hp_eq : p = q / a) (hr_eq : r = (q - a) / (1 - a))
    {m ρ θ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm_cont : Continuous m) (hθ_cont : Continuous θ)
    (hm_nonneg : ∀ x, 0 ≤ m x) (hθ_nonneg : ∀ x, 0 ≤ θ x)
    (hρ_eq : ∀ x, ρ x = θ x * m x) :
    (∫ x in AnalysisBase.Domains.euclideanCell d, (ρ x) ^ q) ≤
      (∫ x in AnalysisBase.Domains.euclideanCell d, (θ x) ^ p * m x) +
        (∫ x in AnalysisBase.Domains.euclideanCell d, (m x) ^ r) := by
  sorry

/-- **GPV Corollary 4.25** (printed p. 47):
Under the hypotheses of Lemma 4.23 and exponents satisfying (4.41)–(4.42) (`0 < a < 1`, `1 < q`,
`p = q / a`, `r = (q - a) / (1 - a)`), if `∫ θ(x, 0)^p m(x, 0) dx ≤ C₁` and
`∫ m(x, t)^r dx ≤ C₂` for all `t ∈ [0, T]`, then `∫ ρ(x, t)^q dx ≤ C₁ + C₂` for all `t ∈ [0, T]`. -/
theorem relativeEntropy_rho_lp_bound {d : ℕ} {T a q p r C₁ C₂ : ℝ} (hT : 0 < T)
    (ha0 : 0 < a) (ha1 : a < 1) (hq : 1 < q)
    (hp_eq : p = q / a) (hr_eq : r = (q - a) / (1 - a))
    {m ρ θ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffOn ℝ 2 m (Set.univ ×ˢ Set.Icc 0 T))
    (hθ : ContDiffOn ℝ 2 θ (Set.univ ×ˢ Set.Icc 0 T))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hθ_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => θ (x, t)))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
    (hθ_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < θ (x, t))
    (hρ_eq : ∀ x, ∀ t ∈ Set.Icc 0 T, ρ (x, t) = θ (x, t) * m (x, t))
    (hm_pde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (fun y => AnalysisBase.Domains.partialDeriv i (fun z => m (z, t)) y) x)
    (hρ_pde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => ρ (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * ρ (y, t)) x =
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (fun y => AnalysisBase.Domains.partialDeriv i (fun z => ρ (z, t)) y) x)
    (hinit : (∫ x in AnalysisBase.Domains.euclideanCell d, (θ (x, 0)) ^ p * m (x, 0)) ≤ C₁)
    (hm_Lr : ∀ t ∈ Set.Icc 0 T,
      (∫ x in AnalysisBase.Domains.euclideanCell d, (m (x, t)) ^ r) ≤ C₂) :
    ∀ t ∈ Set.Icc 0 T,
      (∫ x in AnalysisBase.Domains.euclideanCell d, (ρ (x, t)) ^ q) ≤ C₁ + C₂ := by
  sorry

end PDEBase.FokkerPlanck
