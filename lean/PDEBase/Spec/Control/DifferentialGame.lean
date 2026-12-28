/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: two-player zero-sum differential games

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Section 3.1 (`chapter3-HJ.tex`, lines 28–102).
The definitions were
moved here unchanged from `PDEBase.Control.DifferentialGame` on 10 December 2026
(`docs/SPEC_CHANGES.md`).

## Main definitions

* `PDEBase.Control.IsGameData`: the standing assumptions on `f`, `h`, `g` (lines 49–76).
* `PDEBase.Control.IsGameTrajectory`, `PDEBase.Control.gameTrajectory`: the trajectory of
  `y' = f(y, a, b)` on `[t, T]` from `x` (lines 41–46).
* `PDEBase.Control.gamePayoff`: the payoff `C_{x,t}(a, b)` (line 61).
* `PDEBase.Control.IsNonAnticipating`: non-anticipating strategies (lines 85–96).
* `PDEBase.Control.lowerGameValue`, `PDEBase.Control.upperGameValue`: the lower and upper
  values `V` and `U` (lines 97–102).
-/

set_option autoImplicit false


noncomputable section

namespace PDEBase.Control

/-- **Section 3.1 game data assumptions** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter3-HJ.tex`, lines 49–76):
`f` and `h` are continuous on `ℝⁿ × (A × B)`, uniformly bounded by `C ≥ 0`, and uniformly
`C`-Lipschitz in `x`; `g` is bounded by `C` and `C`-Lipschitz. -/
structure IsGameData {n : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → A → B → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (C : ℝ) : Prop where
  C_nonneg : 0 ≤ C
  f_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × (A × B) => f p.1 p.2.1 p.2.2)
  f_bound : ∀ x a b, ‖f x a b‖ ≤ C
  f_lip : ∀ x₁ x₂ a b, ‖f x₁ a b - f x₂ a b‖ ≤ C * ‖x₁ - x₂‖
  h_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × (A × B) => h p.1 p.2.1 p.2.2)
  h_bound : ∀ x a b, |h x a b| ≤ C
  h_lip : ∀ x₁ x₂ a b, |h x₁ a b - h x₂ a b| ≤ C * ‖x₁ - x₂‖
  g_bound : ∀ x, |g x| ≤ C
  g_lip : ∀ x₁ x₂, |g x₁ - g x₂| ≤ C * ‖x₁ - x₂‖

/-- Integral form of the differential game ODE `y'(s) = f(y(s), a(s), b(s))` on `[t, T]` with
initial condition `y(t) = x` (Tran, `chapter3-HJ.tex`, `\eqref{ODE-game}`, lines 41–46). -/
def IsGameTrajectory {n : ℕ} {A B : Type*}
    (f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n))
    (t T : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (a : ℝ → A) (b : ℝ → B) (y : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn y (Set.Icc t T) ∧
    (∀ s ∈ Set.Icc t T,
      IntervalIntegrable (fun τ => f (y τ) (a τ) (b τ)) MeasureTheory.volume t s) ∧
    (∀ s ∈ Set.Icc t T, y s = x + ∫ τ in t..s, f (y τ) (a τ) (b τ))

/-- The canonical trajectory `y` of `y'(s) = f(y(s), a(s), b(s))` on `[t, T]` with `y(t) = x`. -/
def gameTrajectory {n : ℕ} {A B : Type*}
    (f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n))
    (t T : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (a : ℝ → A) (b : ℝ → B) : ℝ → EuclideanSpace ℝ (Fin n) :=
  open scoped Classical in
  if hex : ∃ y, IsGameTrajectory f t T x a b y then Classical.choose hex else fun _ => x

/-- **Payoff functional `C_{x,t}(a, b)`** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter3-HJ.tex`, line 61):
`C_{x,t}(a, b) = ∫_t^T h(y(s), a(s), b(s)) ds + g(y(T))`. -/
def gamePayoff {n : ℕ} {A B : Type*}
    (f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → A → B → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (t T : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a : ℝ → A) (b : ℝ → B) : ℝ :=
  let y := gameTrajectory f t T x a b
  (∫ s in t..T, h (y s) (a s) (b s)) + g (y T)

/-- **Non-anticipating strategy on `[t, T]`** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter3-HJ.tex`, lines 85–96):
`α` sends measurable controls to measurable controls, and for every `s ∈ [t, T]`, two controls
agreeing almost everywhere on `[t, s)` are sent to controls agreeing almost everywhere on `[t, s)`.
Taking `s = T` ensures `α` respects almost-everywhere equality on `[t, T]` (up to `{T}`). -/
def IsNonAnticipating {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (t T : ℝ) (α : (ℝ → B) → (ℝ → A)) : Prop :=
  (∀ b, Measurable b → Measurable (α b)) ∧
  ∀ (b₁ b₂ : ℝ → B), Measurable b₁ → Measurable b₂ →
    ∀ s ∈ Set.Icc t T,
      b₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ico t s)] b₂ →
      α b₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ico t s)] α b₂

/-- **Lower value `V(t, x)`** of the differential game (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, `chapter3-HJ.tex`, line 99):
`V(t, x) = inf_{β ∈ Γ_t} sup_{a ∈ A_t} C_{x,t}(a, β[a])`.
Following the library's convention, time `t` is written before space `x`. Following Tran, `V` is
the *lower* value and uses strategies `β` of player II. -/
def lowerGameValue {n : ℕ} {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → A → B → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (T t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf {r : ℝ | ∃ β : (ℝ → A) → (ℝ → B), IsNonAnticipating t T β ∧
    r = sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = gamePayoff f h g t T x a (β a)}}

/-- **Upper value `U(t, x)`** of the differential game (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, `chapter3-HJ.tex`, line 100):
`U(t, x) = sup_{α ∈ Σ_t} inf_{b ∈ B_t} C_{x,t}(α[b], b)`.
Following the library's convention, time `t` is written before space `x`. Following Tran, `U` is
the *upper* value and uses strategies `α` of player I. -/
def upperGameValue {n : ℕ} {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → A → B → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (T t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup {r : ℝ | ∃ α : (ℝ → B) → (ℝ → A), IsNonAnticipating t T α ∧
    r = sInf {c : ℝ | ∃ b : ℝ → B, Measurable b ∧ c = gamePayoff f h g t T x (α b) b}}

end PDEBase.Control

end
