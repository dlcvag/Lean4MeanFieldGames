/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.DifferentialGame

/-!
# Challenge: dynamic programming and bounds for the values of a differential game

Targets from `PDEBase.Control.DifferentialGameDPP`, for Theorem 3.8 and Proposition 3.9
(`chapter3-HJ.tex`, lines 252–260 and 357–374) of Hung V. Tran, *Hamilton–Jacobi
Equations: Theory and Applications*. Each statement is the
proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology

noncomputable section

namespace PDEBase.Control

/-- **Theorem 3.8, dynamic programming principle for the lower value `V`** (Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, `chapter3-HJ.tex`, statement lines 252–260,
proof lines 263–351; the book gives no label):
for `0 ≤ t < t + σ ≤ T`,
`V(t, x) = inf_{β ∈ Γ_t} sup_{a ∈ A_t}
  { ∫_t^{t+σ} h(y(s), a(s), β[a](s)) ds + V(t + σ, y(t + σ)) }`,
where `y = gameTrajectory f t T x a (β a)`. The trajectory is taken on `[t, T]`: by uniqueness it
agrees on `[t, t + σ]` with the trajectory on `[t, t + σ]` that the book writes `y_x`. -/
theorem lowerGameValue_dpp {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C T : ℝ}
    (hdata : IsGameData f h g C)
    {t σ : ℝ} (ht0 : 0 ≤ t) (hσ : 0 < σ) (htσ : t + σ ≤ T) (x : EuclideanSpace ℝ (Fin n)) :
    lowerGameValue f h g T t x =
      sInf {r : ℝ | ∃ β : (ℝ → A) → (ℝ → B), IsNonAnticipating t T β ∧
        r = sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧
          c = (∫ s in t..t + σ, h (gameTrajectory f t T x a (β a) s) (a s) (β a s)) +
            lowerGameValue f h g T (t + σ) (gameTrajectory f t T x a (β a) (t + σ))}} := by
  sorry

/-- **Theorem 3.8, dynamic programming principle for the upper value `U`** (Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, `chapter3-HJ.tex`, statement lines 252–260;
the book says the proof is similar to the one for `V`):
for `0 ≤ t < t + σ ≤ T`,
`U(t, x) = sup_{α ∈ Σ_t} inf_{b ∈ B_t}
  { ∫_t^{t+σ} h(y(s), α[b](s), b(s)) ds + U(t + σ, y(t + σ)) }`,
where `y = gameTrajectory f t T x (α b) b`. -/
theorem upperGameValue_dpp {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C T : ℝ}
    (hdata : IsGameData f h g C)
    {t σ : ℝ} (ht0 : 0 ≤ t) (hσ : 0 < σ) (htσ : t + σ ≤ T) (x : EuclideanSpace ℝ (Fin n)) :
    upperGameValue f h g T t x =
      sSup {r : ℝ | ∃ α : (ℝ → B) → (ℝ → A), IsNonAnticipating t T α ∧
        r = sInf {c : ℝ | ∃ b : ℝ → B, Measurable b ∧
          c = (∫ s in t..t + σ, h (gameTrajectory f t T x (α b) b s) (α b s) (b s)) +
            upperGameValue f h g T (t + σ) (gameTrajectory f t T x (α b) b (t + σ))}} := by
  sorry

/-- **Proposition 3.9, joint Lipschitz bound for `V`** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, label `prop:bound upper lower values`, `chapter3-HJ.tex`, lines 357–428):
for `t₁, t₂ ∈ [0, T]` and `x₁, x₂ ∈ ℝⁿ`, with `L = C (T + 1) exp(C T)`,
`|V(t₁, x₁) - V(t₂, x₂)| ≤ C (1 + L) |t₁ - t₂| + L ‖x₁ - x₂‖`. Together with
`abs_lowerGameValue_le`, `V` is bounded and Lipschitz on `[0, T] × ℝⁿ`. -/
theorem lowerGameValue_lipschitz {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C T : ℝ}
    (hdata : IsGameData f h g C)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (ht₂ : 0 ≤ t₂) (ht₂T : t₂ ≤ T)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    |lowerGameValue f h g T t₁ x₁ - lowerGameValue f h g T t₂ x₂| ≤
      C * (1 + C * (T + 1) * Real.exp (C * T)) * |t₁ - t₂| +
        C * (T + 1) * Real.exp (C * T) * ‖x₁ - x₂‖ := by
  sorry

/-- **Proposition 3.9, joint Lipschitz bound for `U`**
(`chapter3-HJ.tex`, lines 357–428): same bound as for `V`. -/
theorem upperGameValue_lipschitz {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C T : ℝ}
    (hdata : IsGameData f h g C)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (ht₂ : 0 ≤ t₂) (ht₂T : t₂ ≤ T)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    |upperGameValue f h g T t₁ x₁ - upperGameValue f h g T t₂ x₂| ≤
      C * (1 + C * (T + 1) * Real.exp (C * T)) * |t₁ - t₂| +
        C * (T + 1) * Real.exp (C * T) * ‖x₁ - x₂‖ := by
  sorry

/-- **Proposition 3.9, uniform bound for `V`** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `prop:bound upper lower values`, `chapter3-HJ.tex`, lines 357–383):
for `t ∈ [0, T]`, `|V(t, x)| ≤ C (T + 1)`. -/
theorem abs_lowerGameValue_le {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C T : ℝ}
    (hdata : IsGameData f h g C)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin n)) :
    |lowerGameValue f h g T t x| ≤ C * (T + 1) := by
  sorry

/-- **Proposition 3.9, uniform bound for `U`** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `prop:bound upper lower values`, `chapter3-HJ.tex`, lines 357–383):
for `t ∈ [0, T]`, `|U(t, x)| ≤ C (T + 1)`. -/
theorem abs_upperGameValue_le {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C T : ℝ}
    (hdata : IsGameData f h g C)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin n)) :
    |upperGameValue f h g T t x| ≤ C * (T + 1) := by
  sorry

end PDEBase.Control

end
