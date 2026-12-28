/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import PDEBase.FokkerPlanck.AdjointEstimates.Representation
import PDEBase.FokkerPlanck.AdjointEstimates.ConservedQuantities

/-!
# Nonlinear Adjoint Method: Representation Formulas, Bounds, and Conserved Quantities

This module proves Propositions 5.1, 5.2, 5.4, and 5.5 from Gomes, Pimentel, and Voskanyan,
*Regularity Theory for Mean-Field Game Systems* (Springer, 2016, Chapter 5, §§5.1–5.2,
printed pp. 51–53), for smooth spatially periodic solutions on the torus model
`AnalysisBase.Domains` over `[0, T]` (`0 < T`):

* `adjoint_representation` (Proposition 5.1, p. 51): representation formula for solutions of the
  viscous Hamilton–Jacobi equation `-u_t + |Du|² / 2 + V = Δu` tested against a smooth solution
  `ρ` of the adjoint Fokker–Planck equation `ρ_t - div(Du · ρ) = Δρ`.
* `adjoint_upper_bound` (Proposition 5.2, pp. 51–52): upper bound for solutions of the same
  Hamilton–Jacobi equation tested against a nonnegative smooth solution `ρ̃` of the controlled
  adjoint equation `ρ̃_t - div(b · ρ̃) = Δρ̃`.
* `adjoint_gradient_representation` (Proposition 5.4, p. 52): representation formula for the
  spatial partial derivatives `D_{x_i} u` tested against `ρ`.
* `adjoint_conserved_quantity` and `adjoint_hamiltonian_conserved` (Proposition 5.5, pp. 52–53):
  conservation of `∫ F(x, Du) ρ dx` along the inviscid adjoint flow when the Poisson bracket
  `{H, F} = 0`, and in particular conservation of `∫ H(x, Du) ρ dx`.

No `structure` for classical solutions and no new public definitions are introduced; all PDEs
and regularity assumptions are stated explicitly in terms of `AnalysisBase.Domains.IsPeriodic`,
`AnalysisBase.Domains.partialDeriv`, `AnalysisBase.Domains.euclideanCell`, `derivWithin`, and
`fderiv`.

This module is an umbrella that imports its pieces, in `PDEBase/FokkerPlanck/AdjointEstimates/`:

* `Representation`: Calculus helpers, the adjoint representation and the controlled upper bound
* `ConservedQuantities`: Spatial derivatives and conserved quantities
-/
