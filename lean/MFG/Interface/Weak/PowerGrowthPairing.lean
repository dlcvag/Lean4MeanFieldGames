/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Weak.PowerGrowthPairing

/-!
# Proved pairing formula for the power-growth operator

Re-exports `MFG.Weak.PowerGrowthPairing`, whose `exists_operator_functional` shows that the
operator's cube integral is a continuous functional of the test pair.
`MFG.Spec.Weak.PowerGrowthOperator` defines the operator from it. That production module doesn't
import the specification, so this interface introduces no import cycle.
-/
