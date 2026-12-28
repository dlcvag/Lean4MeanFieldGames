/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Systems.PowerGrowth

/-!
# Proved exponent facts for power growth

Re-exports `MFG.Systems.PowerGrowth`, whose exponent inequalities give the instances
`1 ≤ β̄` and `1 ≤ γ̄` that `MFG.Spec.Weak.PowerGrowthSpace` needs for its normed spaces. That
production module imports only `MFG.Spec.Systems.PowerGrowth`, so this interface introduces no
import cycle.
-/
