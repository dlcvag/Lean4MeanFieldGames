/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Lp.DualityPower
import AnalysisBase.Sobolev.Torus

/-!
# Proved results behind the isotropic torus regularizer

Re-exports the Nemytskii integrability, the power map lemmas and the torus Sobolev space with the
`Lp` integrability of its gradient field, which `AnalysisBase.Spec.Sobolev.TorusRegularizerIso`
needs to form the coordinate fluxes. None of these production modules imports that
specification, so this interface introduces no import cycle.
-/
