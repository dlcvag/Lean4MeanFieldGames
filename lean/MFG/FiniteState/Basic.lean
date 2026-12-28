/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Spec.FiniteState.Basic

/-!
# Basic Definitions for Finite-State Mean-Field Games

The core definitions for discrete-time, continuous-time, and stationary mean-field games on a
finite state space (`ProbSimplex`, `stateDiff`, `IsMarkovRateMatrix`, `IsMarkovKernel`,
`IsKolmogorovSolution`, `IsFiniteStateMFGSolution`, `IsStationaryErgodicMFGSolution`,
`IsStationaryDiscountedMFGSolution`, `IsDiscreteTimeMFGSolution`, `IsLasryLionsMonotoneOn` and
`IsStrictlyLasryLionsMonotoneOn`) are stated in `MFG.Spec.FiniteState.Basic`, which this module
re-exports, so that they can be reviewed in the specification layer.
-/
