/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.Torus
import AnalysisBase.Sobolev.Cylinder

/-!
# Proved Sobolev graph interfaces

Re-export the torus and cylinder graph characterizations, derivative uniqueness and Banach
space instances. The specifications elaborate before these production modules, so this
interface introduces no import cycle. Density, traces, time representatives and terminal
subspaces are not prerequisites for either graph specification. The cylinder production
module retains its existing terminal-subspace construction; this import does not promote
that deferred definition to `Spec/` or give it a reviewed public note.
-/
