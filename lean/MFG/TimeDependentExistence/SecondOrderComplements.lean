/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import MFG.TimeDependentExistence.SecondOrderComplements.DivFluxBound
import MFG.TimeDependentExistence.SecondOrderComplements.EvansAronsson

/-!
# Consequences of Second-Order Estimates and Evans–Aronsson Lipschitz Regularity

This module proves Proposition 6.12 and Proposition 6.13 from Gomes, Pimentel, and Voskanyan,
*Regularity Theory for Mean-Field Game Systems* (Springer, 2016, Chapter 6, §§6.5–6.6,
printed pp. 65–67), for smooth spatially periodic solutions on the torus model
`AnalysisBase.Domains`:

* `timeDependent_mfg_div_flux_l1_bound` (Proposition 6.12, p. 65): for parabolic MFGs
`(6.2)`–`(6.3)`
  with `ε = 1` and power coupling `F(m) = m^α` (`α > 0`), uniform space-time `L¹` bound on every
  spatial derivative `D_{x_i}(m D_{x_j} u)`.
* `stationary_evansAronsson_grad_u_linfty_bound` (Proposition 6.13, pp. 66–67): for classical
  smooth periodic solutions `(u, m, H)` of the stationary Evans–Aronsson mean-field game `(6.11)`,
  uniform `L^∞` bound on `Du` via the Evans identity `(6.12)`, the `L^p` gradient estimate `(6.13)`,
  torus Sobolev embedding, Moser iteration, and the stationary first-order energy bound on `H`.

No `structure` for classical solutions and no new public definitions are introduced.

This module is an umbrella that imports its pieces, in
`MFG/TimeDependentExistence/SecondOrderComplements/`:

* `DivFluxBound`: Torus helpers and the `L¹` bound on `D(m Du)`
* `EvansAronsson`: The Evans–Aronsson Lipschitz bound
-/
