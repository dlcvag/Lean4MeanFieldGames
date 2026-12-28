/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus

/-!
# Challenge: the nonlinear adjoint method

Targets from `PDEBase.FokkerPlanck.AdjointEstimates` (its modules `Representation` and
`ConservedQuantities`): Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game
Systems* (2016), Chapter 5, Propositions 5.1, 5.2 and 5.4 (printed pp. 51–52), for smooth periodic
adjoint variables in place of the book's Dirac initial datum, and Proposition 5.5 (printed
pp. 52–53). Each statement is the proved one, with `sorry` for its proof.
-/

open MeasureTheory Set Filter Finset
open scoped ContDiff Topology

namespace PDEBase.FokkerPlanck

/-- **Adjoint representation formula for the viscous Hamilton–Jacobi equation** (GPV, Chapter 5,
§5.1, Proposition 5.1, printed p. 51).

For smooth spatially periodic solutions `u` of `-u_t + |Du|² / 2 + V = Δu` and `ρ` of the
adjoint Fokker–Planck equation `ρ_t - div(Du · ρ) = Δρ` on `ℝ^d × [0, T]` (`0 < T`),
$$\int_{\mathbb{T}^d} u(x, 0)\,\rho(x, 0)\,dx
  = \int_0^T \int_{\mathbb{T}^d} \Bigl(\frac{|Du|^2}{2} - V(x, t)\Bigr)\rho(x, t)\,dx\,dt
    + \int_{\mathbb{T}^d} u(x, T)\,\rho(x, T)\,dx.$$
In the book, `ρ(·, 0) = δ_{x_0}` evaluates the left-hand side to `u(x_0, 0)`. -/
theorem adjoint_representation {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u ρ V : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Set.univ ×ˢ Set.Icc 0 T))
    (hux : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (x, t)))
    (hρ : ContDiffOn ℝ 1 ρ (Set.univ ×ˢ Set.Icc 0 T))
    (hρx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => ρ (x, t)))
    (hρ_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => ρ (x, t)))
    (hVx : ∀ t ∈ Set.Icc 0 T, Continuous (fun x => V (x, t)))
    (h_hj : ∀ x, ∀ t ∈ Set.Icc 0 T,
      -derivWithin (fun s => u (x, s)) (Set.Icc 0 T) t +
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) ^ 2) / 2 +
        V (x, t) =
      ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t))) x)
    (h_adj : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => ρ (x, s)) (Set.Icc 0 T) t -
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (fun y => AnalysisBase.Domains.partialDeriv i (fun z => u (z, t)) y * ρ (y, t)) x =
      ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => ρ (y, t))) x) :
    (∫ x in AnalysisBase.Domains.euclideanCell d, u (x, 0) * ρ (x, 0)) =
      (∫ t in Set.Ioc 0 T, ∫ x in AnalysisBase.Domains.euclideanCell d,
        ((∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) ^ 2) / 2 -
          V (x, t)) * ρ (x, t)) +
      ∫ x in AnalysisBase.Domains.euclideanCell d, u (x, T) * ρ (x, T) := by
  sorry

/-- **Adjoint upper bound for the viscous Hamilton–Jacobi equation** (GPV, Chapter 5, §5.1,
Proposition 5.2, printed pp. 51–52).

For smooth spatially periodic solutions `u` of `-u_t + |Du|² / 2 + V = Δu` and nonnegative `ρ̃`
of the controlled adjoint equation `ρ̃_t - div(b · ρ̃) = Δρ̃` on `ℝ^d × [0, T]` (`0 < T`),
$$\int_{\mathbb{T}^d} u(x, 0)\,\tilde{\rho}(x, 0)\,dx
  \le \int_0^T \int_{\mathbb{T}^d} \Bigl(\frac{|b|^2}{2} - V(x, t)\Bigr)\tilde{\rho}(x, t)\,dx\,dt
    + \int_{\mathbb{T}^d} u(x, T)\,\tilde{\rho}(x, T)\,dx.$$
In the book, `ρ̃(·, 0) = δ_{x_0}` evaluates the left-hand side to `u(x_0, 0)`. -/
theorem adjoint_upper_bound {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u ρ V : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffOn ℝ 1 u (Set.univ ×ˢ Set.Icc 0 T))
    (hux : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (x, t)))
    (hρ : ContDiffOn ℝ 1 ρ (Set.univ ×ˢ Set.Icc 0 T))
    (hρx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => ρ (x, t)))
    (hρ_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => ρ (x, t)))
    (hρ_nonneg : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ ρ (x, t))
    (hb : ContinuousOn b (Set.univ ×ˢ Set.Icc 0 T))
    (hbx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 1 (fun x => b (x, t)))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hV : ContinuousOn V (Set.univ ×ˢ Set.Icc 0 T))
    (h_hj : ∀ x, ∀ t ∈ Set.Icc 0 T,
      -derivWithin (fun s => u (x, s)) (Set.Icc 0 T) t +
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) ^ 2) / 2 +
        V (x, t) =
      ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t))) x)
    (h_adj : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => ρ (x, s)) (Set.Icc 0 T) t -
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * ρ (y, t)) x =
      ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => ρ (y, t))) x) :
    (∫ x in AnalysisBase.Domains.euclideanCell d, u (x, 0) * ρ (x, 0)) ≤
      (∫ t in Set.Ioc 0 T, ∫ x in AnalysisBase.Domains.euclideanCell d,
        (‖b (x, t)‖ ^ 2 / 2 - V (x, t)) * ρ (x, t)) +
      ∫ x in AnalysisBase.Domains.euclideanCell d, u (x, T) * ρ (x, T) := by
  sorry

/-- **Adjoint representation formula for spatial derivatives** (GPV, Chapter 5, §5.1,
Proposition 5.4, printed p. 52).

For smooth spatially periodic solutions `u` of `-u_t + |Du|² / 2 + V = Δu` and `ρ` of the
adjoint Fokker–Planck equation `ρ_t - div(Du · ρ) = Δρ` on `ℝ^d × [0, T]` (`0 < T`), and
every coordinate direction `i : Fin d`,
$$\int_{\mathbb{T}^d} D_{x_i} u(x, 0)\,\rho(x, 0)\,dx
  = -\int_0^T \int_{\mathbb{T}^d} D_{x_i} V(x, t)\,\rho(x, t)\,dx\,dt
    + \int_{\mathbb{T}^d} D_{x_i} u(x, T)\,\rho(x, T)\,dx.$$
In the book, `ρ(·, 0) = δ_{x_0}` evaluates the left-hand side to `D_{x_i} u(x_0, 0)`. -/
theorem adjoint_gradient_representation {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u ρ V : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (i : Fin d)
    (hu : ContDiffOn ℝ 2 u (Set.univ ×ˢ Set.Icc 0 T))
    (hux : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 3 (fun x => u (x, t)))
    (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (x, t)))
    (hρ : ContDiffOn ℝ 1 ρ (Set.univ ×ˢ Set.Icc 0 T))
    (hρx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => ρ (x, t)))
    (hρ_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => ρ (x, t)))
    (hVx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 1 (fun x => V (x, t)))
    (h_hj : ∀ x, ∀ t ∈ Set.Icc 0 T,
      -derivWithin (fun s => u (x, s)) (Set.Icc 0 T) t +
        (∑ j : Fin d, (AnalysisBase.Domains.partialDeriv j (fun y => u (y, t)) x) ^ 2) / 2 +
        V (x, t) =
      ∑ j : Fin d,
        AnalysisBase.Domains.partialDeriv j
          (AnalysisBase.Domains.partialDeriv j (fun y => u (y, t))) x)
    (h_adj : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => ρ (x, s)) (Set.Icc 0 T) t -
        ∑ j : Fin d,
          AnalysisBase.Domains.partialDeriv j
            (fun y => AnalysisBase.Domains.partialDeriv j (fun z => u (z, t)) y * ρ (y, t)) x =
      ∑ j : Fin d,
        AnalysisBase.Domains.partialDeriv j
          (AnalysisBase.Domains.partialDeriv j (fun y => ρ (y, t))) x) :
    (∫ x in AnalysisBase.Domains.euclideanCell d,
        AnalysisBase.Domains.partialDeriv i (fun y => u (y, 0)) x * ρ (x, 0)) =
      -(∫ t in Set.Ioc 0 T, ∫ x in AnalysisBase.Domains.euclideanCell d,
          AnalysisBase.Domains.partialDeriv i (fun y => V (y, t)) x * ρ (x, t)) +
      ∫ x in AnalysisBase.Domains.euclideanCell d,
        AnalysisBase.Domains.partialDeriv i (fun y => u (y, T)) x * ρ (x, T) := by
  sorry

/-- **Conserved quantities along the inviscid adjoint flow** (GPV, Chapter 5, §5.2,
Proposition 5.5, printed pp. 52–53).

Let `u ∈ C²(ℝ^d × [0, T])` (`0 < T`) be spatially periodic and solve the first-order
Hamilton–Jacobi equation `-u_t + H(x, Du) = 0`, and let `ρ ∈ C¹(ℝ^d × [0, T])` be spatially
periodic and solve the inviscid adjoint equation `ρ_t - div(D_p H(x, Du) ρ) = 0`. If `H ∈ C²`
and `F ∈ C¹` are spatially periodic in `x` and satisfy `{H, F} = 0`, then
$$\frac{d}{dt} \int_{\mathbb{T}^d} F(x, Du(x, t))\,\rho(x, t)\,dx = 0$$
for every `t ∈ (0, T)` (and the integral is constant on `[0, T]`). -/
theorem adjoint_conserved_quantity {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u ρ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {H F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.univ ×ˢ Set.Icc 0 T))
    (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (x, t)))
    (hρ : ContDiffOn ℝ 1 ρ (Set.univ ×ˢ Set.Icc 0 T))
    (hρ_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => ρ (x, t)))
    (hH : ContDiff ℝ 2 H)
    (hH_per : ∀ p, AnalysisBase.Domains.IsPeriodic (fun x => H (x, p)))
    (hF : ContDiff ℝ 1 F)
    (hF_per : ∀ p, AnalysisBase.Domains.IsPeriodic (fun x => F (x, p)))
    (h_hj : ∀ x, ∀ t ∈ Set.Icc 0 T,
      -derivWithin (fun s => u (x, s)) (Set.Icc 0 T) t +
        H (x, WithLp.toLp 2 (fun i => AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x)) =
      0)
    (h_adj : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => ρ (x, s)) (Set.Icc 0 T) t -
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (fun y =>
              fderiv ℝ H
                (y, WithLp.toLp 2 (fun j =>
                  AnalysisBase.Domains.partialDeriv j (fun z => u (z, t)) y))
                (0, EuclideanSpace.single i 1) * ρ (y, t)) x = 0)
    (hpoisson : ∀ x p,
      (∑ i : Fin d,
        (fderiv ℝ H (x, p) (EuclideanSpace.single i 1, 0) *
            fderiv ℝ F (x, p) (0, EuclideanSpace.single i 1) -
          fderiv ℝ H (x, p) (0, EuclideanSpace.single i 1) *
            fderiv ℝ F (x, p) (EuclideanSpace.single i 1, 0))) = 0) :
    ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt
        (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d,
          F (x, WithLp.toLp 2 (fun i =>
            AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x)) * ρ (x, s))
        0 t := by
  sorry

/-- **Conservation of the Hamiltonian integral along the inviscid adjoint flow** (GPV, Chapter 5,
§5.2, Proposition 5.5, first statement, printed pp. 52–53): special case `F = H` of
`adjoint_conserved_quantity`, since `{H, H} = 0`. -/
theorem adjoint_hamiltonian_conserved {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u ρ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.univ ×ˢ Set.Icc 0 T))
    (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (x, t)))
    (hρ : ContDiffOn ℝ 1 ρ (Set.univ ×ˢ Set.Icc 0 T))
    (hρ_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => ρ (x, t)))
    (hH : ContDiff ℝ 2 H)
    (hH_per : ∀ p, AnalysisBase.Domains.IsPeriodic (fun x => H (x, p)))
    (h_hj : ∀ x, ∀ t ∈ Set.Icc 0 T,
      -derivWithin (fun s => u (x, s)) (Set.Icc 0 T) t +
        H (x, WithLp.toLp 2 (fun i => AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x)) =
      0)
    (h_adj : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => ρ (x, s)) (Set.Icc 0 T) t -
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (fun y =>
              fderiv ℝ H
                (y, WithLp.toLp 2 (fun j =>
                  AnalysisBase.Domains.partialDeriv j (fun z => u (z, t)) y))
                (0, EuclideanSpace.single i 1) * ρ (y, t)) x = 0) :
    ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt
        (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d,
          H (x, WithLp.toLp 2 (fun i =>
            AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x)) * ρ (x, s))
        0 t := by
  sorry

end PDEBase.FokkerPlanck
