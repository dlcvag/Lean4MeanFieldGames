/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions
import Papers.AlmadehBakaryanGomesUcer2026.UniquenessAssociated
import Papers.AlmadehBakaryanGomesUcer2026.UniquenessMFP
import Papers.AlmadehBakaryanGomesUcer2026.LinkingForward
import Papers.AlmadehBakaryanGomesUcer2026.LinkingConverse
import Papers.AlmadehBakaryanGomesUcer2026.Example
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Main

/-!
# The solution module of the paper's challenge

Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*. This module is the
solution-side counterpart of `Challenges.Papers.AlmadehBakaryanGomesUcer2026.MainTheorems`. It
imports the module of each of the six targets, each of which proves its target under the target's
full name and with the challenge's signature, so that the two files declare the same constants:

* `RankingMFPChallenge.Theorems.uniqueness_associated` (Theorem 1.2), in `UniquenessAssociated`;
* `RankingMFPChallenge.Theorems.uniqueness_mfp` (Corollary 1.3), in `UniquenessMFP`;
* `RankingMFPChallenge.Theorems.linking_potential_to_mfp` (Lemma 2.4 (i)), in `LinkingForward`;
* `RankingMFPChallenge.Theorems.linking_mfp_to_potential` (Lemma 2.4 (ii)), in `LinkingConverse`;
* `RankingMFPChallenge.Theorems.example_stationary` (Example 2.5), in `Example`;
* `RankingMFPChallenge.Theorems.existence_weak` (Theorem 1.6), in `Existence.Main`.

Nothing is restated here, since a second declaration of any of these names would clash with the
first.
-/
