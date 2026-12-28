/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus

/-!
# Challenge: the equation of the ratio of two Fokker–Planck solutions

Targets from `PDEBase.FokkerPlanck.RelativeEntropy`: Gomes, Pimentel and Voskanyan, *Regularity
Theory for Mean-Field Game Systems* (2016), §4.5, Lemma 4.22, equations (4.34)–(4.36) (printed
p. 46). Each statement is the proved one, with `sorry` for its proof.
-/

open Set Finset
open scoped ContDiff Topology

namespace PDEBase.FokkerPlanck

/-- **GPV Lemma 4.22, equation (4.34)** (printed p. 46):
If `m > 0` and `ρ = θ m` are `C²` solutions of the same Fokker–Planck equation
`u_t + div(b u) = Δu` on `ℝ^d × [0, T]`, then `θ` satisfies
`θ_t + (b - 2 Dm / m) · Dθ = Δθ` pointwise on `ℝ^d × [0, T]`. -/
theorem relativeEntropy_theta_pde {d : ℕ} {T : ℝ} (hT : 0 < T)
    {m ρ θ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffOn ℝ 2 m (Set.univ ×ˢ Set.Icc 0 T))
    (hθ : ContDiffOn ℝ 2 θ (Set.univ ×ˢ Set.Icc 0 T))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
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
    ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => θ (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          (b (x, t) i -
            2 * AnalysisBase.Domains.partialDeriv i (fun y => m (y, t)) x / m (x, t)) *
          AnalysisBase.Domains.partialDeriv i (fun y => θ (y, t)) x =
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (fun y => AnalysisBase.Domains.partialDeriv i (fun z => θ (z, t)) y) x := by
  sorry

/-- **GPV Lemma 4.22, equation (4.35)** (printed p. 46):
Under the hypotheses of `relativeEntropy_theta_pde`, for any `φ : ℝ → ℝ` of class `C²` at
`θ (x, t)`, `φ(θ)` satisfies
`(φ(θ))_t + (b - 2 Dm / m) · D(φ(θ)) = Δ(φ(θ)) - φ''(θ) |Dθ|²`. -/
theorem relativeEntropy_phi_theta_pde {d : ℕ} {T : ℝ} (hT : 0 < T)
    {m ρ θ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    {φ : ℝ → ℝ}
    (hm : ContDiffOn ℝ 2 m (Set.univ ×ˢ Set.Icc 0 T))
    (hθ : ContDiffOn ℝ 2 θ (Set.univ ×ˢ Set.Icc 0 T))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hφ : ∀ x, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 φ (θ (x, t)))
    (hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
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
    ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => φ (θ (x, s))) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          (b (x, t) i -
            2 * AnalysisBase.Domains.partialDeriv i (fun y => m (y, t)) x / m (x, t)) *
          AnalysisBase.Domains.partialDeriv i (fun y => φ (θ (y, t))) x =
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (fun y => AnalysisBase.Domains.partialDeriv i (fun z => φ (θ (z, t))) y) x -
        deriv (deriv φ) (θ (x, t)) *
          ∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => θ (y, t)) x) ^ 2 := by
  sorry

/-- **GPV Lemma 4.22, equation (4.36)** (printed p. 46):
Specialization of `relativeEntropy_phi_theta_pde` to `φ(z) = z ^ p` for `θ > 0`:
`(θ^p)_t + (b - 2 Dm / m) · D(θ^p) = Δ(θ^p) - p (p - 1) θ^(p - 2) |Dθ|²`. -/
theorem relativeEntropy_theta_rpow_pde {d : ℕ} {T p : ℝ} (hT : 0 < T)
    {m ρ θ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffOn ℝ 2 m (Set.univ ×ˢ Set.Icc 0 T))
    (hθ : ContDiffOn ℝ 2 θ (Set.univ ×ˢ Set.Icc 0 T))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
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
    ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => (θ (x, s)) ^ p) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          (b (x, t) i -
            2 * AnalysisBase.Domains.partialDeriv i (fun y => m (y, t)) x / m (x, t)) *
          AnalysisBase.Domains.partialDeriv i (fun y => (θ (y, t)) ^ p) x =
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (fun y => AnalysisBase.Domains.partialDeriv i (fun z => (θ (z, t)) ^ p) y) x -
        p * (p - 1) * (θ (x, t)) ^ (p - 2) *
          ∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => θ (y, t)) x) ^ 2 := by
  sorry

end PDEBase.FokkerPlanck
