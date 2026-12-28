/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.CylinderTraceTheorem

/-!
# The regularized problem of Gomes and Üçer: standing data and the variational inequality

The definitions of `docs/GU_STAGE4_PLAN.md`, section 5.2, for the regularized operator `A_ε`
(`defA`, `defAepsi`, `main.tex` lines 1461–1466 and 1500–1506), spelled out on the cylinder
`(0,T) × 𝕋^d` of the library. Nothing about existence, estimates or convergence is assumed in
`Data`. `Regularized D ε m u` is the physical affine variational inequality
`⟨A_ε[m,u], (μ - m, v - u)⟩ ≥ 0` for all `(μ, v) ∈ 𝒦` of Proposition `prop:regularized-solutions`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem

namespace Papers.GomesUcer2026

noncomputable section

/-- The cylinder variable `z = (t, x)`. -/
abbrev Q (d : ℕ) := ℝ × UnitAddTorus (Fin d)

/-- Momentum space. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The conjugate exponent `β′ = β / (β - 1)`. -/
def bp (β : ℝ) : ℝ := β / (β - 1)

/-- The exponent `γ = α β′`. -/
def gamma (α β : ℝ) : ℝ := α * bp β

/-- Value coordinate of a Sobolev-graph element. -/
def val {d : ℕ} {T : ℝ} {g : ℝ≥0∞} [Fact (1 ≤ g)]
    (u : SobolevGraph d T g) : Q d → ℝ := u.1 none

/-- Time-derivative coordinate. -/
def dt {d : ℕ} {T : ℝ} {g : ℝ≥0∞} [Fact (1 ≤ g)]
    (u : SobolevGraph d T g) : Q d → ℝ := u.1 (some none)

/-- Spatial gradient. -/
def dx {d : ℕ} {T : ℝ} {g : ℝ≥0∞} [Fact (1 ≤ g)]
    (u : SobolevGraph d T g) (z : Q d) : E d :=
  WithLp.toLp 2 (fun i => u.1 (some (some i)) z)

/-- Explicit standing data, with no operator or existence result as a field. -/
structure Data (d : ℕ) (T α β : ℝ) (b g : ℝ≥0∞) where
  hT : 0 < T
  hα : 1 < α
  hβ : 1 < β
  hb : b = ENNReal.ofReal β
  hg : g = ENNReal.ofReal (gamma α β)
  C : ℝ
  hC : 0 < C
  H : Q d → E d → ℝ≥0 → ℝ
  G : Q d → E d → ℝ≥0 → E d
  measurable_H : AEStronglyMeasurable
    (fun z : Q d × (E d × ℝ≥0) => H z.1 z.2.1 z.2.2)
    ((cylinderMeasure d T).prod ((volume : Measure (E d)).prod
      (Measure.comap (fun m : ℝ≥0 => (m : ℝ)) volume)))
  continuous_HG : ∀ᵐ z ∂cylinderMeasure d T,
    Continuous (fun pm : E d × ℝ≥0 => H z pm.1 pm.2) ∧
    Continuous (fun pm : E d × ℝ≥0 => G z pm.1 pm.2)
  gradient_H : ∀ᵐ z ∂cylinderMeasure d T, ∀ p m,
    HasGradientAt (fun q => H z q m) (G z p m) p
  monotone_HG : ∀ᵐ z ∂cylinderMeasure d T, ∀ p₁ p₂ (m₁ m₂ : ℝ≥0),
    0 ≤ (-H z p₁ m₁ + H z p₂ m₂) * ((m₁ : ℝ) - m₂) +
      inner ℝ ((m₁ : ℝ) • G z p₁ m₁ - (m₂ : ℝ) • G z p₂ m₂) (p₁ - p₂)
  V : Q d → ℝ
  potential : MemLp V (ENNReal.ofReal (bp β)) (cylinderMeasure d T)
  potential_one : ∀ᵐ z ∂cylinderMeasure d T, 1 ≤ V z
  potential_bound : (∫ z, V z ^ bp β ∂cylinderMeasure d T) ≤ C
  growth : ∀ᵐ z ∂cylinderMeasure d T, ∀ p (m : ℝ≥0),
    H z 0 m ≤ -((m : ℝ) ^ (β - 1)) / C + C * V z ∧
    ‖G z p m‖ ≤ C * (‖p‖ ^ (α - 1) +
      (m : ℝ) ^ (((α - 1) / α) * (β - 1)) + V z ^ ((α - 1) / α)) ∧
    ‖p‖ ^ α / C - C * ((m : ℝ) ^ (β - 1) + V z) ≤ H z p m
  m₀ : UnitAddTorus (Fin d) → ℝ
  m₀_continuous : Continuous m₀
  m₀_nonnegative : ∀ x, 0 ≤ m₀ x
  uT : C1PeriodicTest d
  uT_timeIndependent : ∀ t x, uT (t, x) = uT (0, x)

/-- The terminal datum `uT`, as a function on the torus. -/
def terminalValue {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞}
    (D : Data d T α β b g) (x : UnitAddTorus (Fin d)) : ℝ := D.uT.toCylinder (T, x)

/-- The Hamilton–Jacobi residual `u_t - H(z, Du, m)`. -/
def hj {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ g)]
    (D : Data d T α β b g) (m : CylinderLp d T b) (u : SobolevGraph d T g)
    (z : Q d) : ℝ := dt u z - D.H z (dx u z) (Real.toNNReal (m z))

/-- The transport integrand `m (-φ_t + D_pH(z, Du, m) · Dφ)`. -/
def transport {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ g)]
    (D : Data d T α β b g) (m : CylinderLp d T b) (u φ : SobolevGraph d T g)
    (z : Q d) : ℝ :=
  m z * (-dt φ z + inner ℝ (D.G z (dx u z) (Real.toNNReal (m z))) (dx φ z))

/-- The `γ`-Laplacian integrand of `defAepsi`. -/
def regularizer {d : ℕ} {T : ℝ} {g : ℝ≥0∞} [Fact (1 ≤ g)]
    (γ : ℝ) (u φ : SobolevGraph d T g) (z : Q d) : ℝ :=
  inner ℝ (‖dx u z‖ ^ (γ - 2) • dx u z) (dx φ z) +
    |dt u z| ^ (γ - 2) * dt u z * dt φ z

/-- The initial boundary term `∫ m₀ φ(0, ·)`. -/
def boundary {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ g)]
    (D : Data d T α β b g) (φ : SobolevGraph d T g) : ℝ :=
  ∫ x, D.m₀ x * initialTrace D.hT g φ x ∂torusMeasure d

/-- `⟨A_ε[m,u], (η, φ)⟩` of `defA`, `defAepsi`. -/
def form {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ g)]
    (D : Data d T α β b g) (ε : ℝ) (m : CylinderLp d T b)
    (u : SobolevGraph d T g) (η : CylinderLp d T b) (φ : SobolevGraph d T g) : ℝ :=
  (∫ z, hj D m u z * η z ∂cylinderMeasure d T) +
    (∫ z, transport D m u φ z ∂cylinderMeasure d T) - boundary D φ +
    ε * ∫ z, regularizer (gamma α β) u φ z ∂cylinderMeasure d T

/-- Physical affine VI, with integrability independent of totalized integrals. -/
def Regularized {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞}
    [Fact (1 ≤ b)] [Fact (1 ≤ g)] (D : Data d T α β b g)
    (ε : ℝ) (m : CylinderLp d T b) (u : SobolevGraph d T g) : Prop :=
  0 ≤ m ∧
  (∀ᵐ x ∂torusMeasure d, terminalTrace D.hT g u x = terminalValue D x) ∧
  (∀ (η : CylinderLp d T b) (φ : SobolevGraph d T g),
    Integrable (fun z => hj D m u z * η z) (cylinderMeasure d T) ∧
    Integrable (transport D m u φ) (cylinderMeasure d T) ∧
    Integrable (regularizer (gamma α β) u φ) (cylinderMeasure d T) ∧
    Integrable (fun x => D.m₀ x * initialTrace D.hT g φ x) (torusMeasure d)) ∧
  ∀ (μ : CylinderLp d T b) (v : SobolevGraph d T g), 0 ≤ μ →
    (∀ᵐ x ∂torusMeasure d, terminalTrace D.hT g v x = terminalValue D x) →
    0 ≤ form D ε m u (μ - m) (v - u)

end

end Papers.GomesUcer2026
