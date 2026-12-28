/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.SimplePower.Main
import Papers.FerreiraGomesUcer2025.Congestion.Main
import Papers.FerreiraGomesUcer2025.WeakGrowth.Limit

/-!
# The main theorems of Ferreira, Gomes and Ucer (2025)

The solution module of the challenge `Challenges.Papers.FerreiraGomesUcer2025.MainTheorems`. It
gathers the proofs of the paper's main theorems, each with the exact name and signature of its
challenge target:

- `StationaryMFGChallenge.Theorems.SimplePower.thm_main_simplePowerGrowth_paper`, strong
  existence under simple power growth, proved in `Papers.FerreiraGomesUcer2025.SimplePower.Main`;
- `StationaryMFGChallenge.Theorems.Congestion.thm_main_congestion_growth_paper`, strong existence
  under congestion growth, proved in `Papers.FerreiraGomesUcer2025.Congestion.Main`;
- `StationaryMFGChallenge.Theorems.InfimalConvolution.thm_main_weak_power_growth_paper`, weak
  existence under weak power growth, proved in `Papers.FerreiraGomesUcer2025.WeakGrowth.Limit`.
-/
