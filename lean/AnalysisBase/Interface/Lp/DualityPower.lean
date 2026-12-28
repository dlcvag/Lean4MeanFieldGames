/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.Nemytskii
import AnalysisBase.Monotone.PowerMap

/-!
# Proved results behind the real `Lp` duality map

Re-exports the Nemytskii integrability of `AnalysisBase.Lp.Nemytskii` and the scalar power map
lemmas of `AnalysisBase.Monotone.PowerMap`, which `AnalysisBase.Spec.Lp.DualityMap` needs to
form the duality map. Neither production module imports that specification, so this interface
introduces no import cycle.
-/
