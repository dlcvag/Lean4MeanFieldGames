/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import TauCeti.Analysis.SpecificLimits.DecayIteration

/-!
# Interface to TauCeti's Campanato iteration lemma

Thin interface layer restating TauCeti's decay iteration lemma
(`TauCeti.exists_le_mul_div_rpow_mul_add_mul_rpow_of_le_mul_add`, from
`TauCeti/Analysis/SpecificLimits/DecayIteration.lean`) in `AnalysisBase.Holder`. Nothing is
proved here: this module exposes Giaquinta–Martinazzi's Lemma 5.13 (`giaquinta2013introduction`)
and its `γ < α` extension so library modules can use them without importing TauCeti directly.

The choice of results in this file was suggested by na0b/phigherorder-lean (commit 9ae7a4c,
Apache 2.0). This is an independent implementation, written without consulting that project's
code.
-/

open Set

namespace AnalysisBase.Holder

/-- **Campanato iteration lemma (general exponent `γ < α`).** Restatement of
`TauCeti.exists_le_mul_div_rpow_mul_add_mul_rpow_of_le_mul_add`: if `A ≥ 0`, `β < α`, and
`γ < α`, then there exist `ε₀ > 0` and `C > 0` such that every nonnegative nondecreasing function
`φ` on `(0, R]` satisfying `φ ρ ≤ A ((ρ / r)^α + ε) φ r + B r^β` (`0 < ρ ≤ r ≤ R`, `B ≥ 0`,
`ε ≤ ε₀`) obeys `φ ρ ≤ C ((ρ / r)^γ φ r + B ρ^β)`. -/
theorem campanato_iteration_general {A α β γ : ℝ} (hA : 0 ≤ A) (hβ : β < α) (hγ : γ < α) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ {φ : ℝ → ℝ} {R B ε : ℝ}, 0 ≤ B → ε ≤ ε₀ →
      MonotoneOn φ (Ioc 0 R) → (∀ r ∈ Ioc 0 R, 0 ≤ φ r) →
      (∀ ρ r, 0 < ρ → ρ ≤ r → r ≤ R → φ ρ ≤ A * ((ρ / r) ^ α + ε) * φ r + B * r ^ β) →
      ∀ ρ r, 0 < ρ → ρ ≤ r → r ≤ R → φ ρ ≤ C * ((ρ / r) ^ γ * φ r + B * ρ ^ β) :=
  TauCeti.exists_le_mul_div_rpow_mul_add_mul_rpow_of_le_mul_add hA hβ hγ

/-- **Campanato iteration lemma** (`giaquinta2013introduction`, Lemma 5.13). Specialization of
`campanato_iteration_general` to `γ = β`: for `A ≥ 0` and `β < α`, there exist `ε₀ > 0` and
`C > 0` such that `φ ρ ≤ A ((ρ / r)^α + ε) φ r + B r^β` (`0 < ρ ≤ r ≤ R`, `ε ≤ ε₀`) gives
`φ ρ ≤ C ((ρ / r)^β φ r + B ρ^β)`. -/
theorem campanato_iteration {A α β : ℝ} (hA : 0 ≤ A) (hβ : β < α) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ {φ : ℝ → ℝ} {R B ε : ℝ}, 0 ≤ B → ε ≤ ε₀ →
      MonotoneOn φ (Ioc 0 R) → (∀ r ∈ Ioc 0 R, 0 ≤ φ r) →
      (∀ ρ r, 0 < ρ → ρ ≤ r → r ≤ R → φ ρ ≤ A * ((ρ / r) ^ α + ε) * φ r + B * r ^ β) →
      ∀ ρ r, 0 < ρ → ρ ≤ r → r ≤ R → φ ρ ≤ C * ((ρ / r) ^ β * φ r + B * ρ ^ β) :=
  TauCeti.exists_le_mul_div_rpow_mul_add_mul_rpow_of_le_mul_add hA hβ hβ

end AnalysisBase.Holder
