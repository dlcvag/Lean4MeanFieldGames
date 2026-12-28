/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The main theorems of Ferreira, Gomes and Ucer (2025), in the paper's form

The challenge `Challenges.Papers.FerreiraGomesUcer2025.MainTheorems` is, verbatim, the one
submitted to the Palomar registry. It reads "measurable" in (H1) as Borel measurable, uses the sup
norm on momenta, and assumes that `V` is periodic. This file states the same three theorems as the
paper does, and imports Mathlib only:

* `H` is Lebesgue measurable, which an author confirmed is the paper's meaning;
* the norms in the growth assumptions are Euclidean;
* a function on the torus is a function on the cube `[0,1)^d`, up to null sets, with no hypothesis
  on its values elsewhere. Periodicity enters only through the smooth test functions;
* the flux at zero density is the limit of `m D_pH(x,p,m)`, and isn't a separate datum;
* a test density has a positive essential infimum;
* the solution concepts include `m ∈ L^1` and `u ∈ W^{1,1}`, as in the paper's definitions.

The dimension `d` is any natural number, `0` included.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace StationaryMFGExact

/-- Coordinate space `ℝ^d`. Its Mathlib norm is the sup norm, which no statement below uses:
the growth bounds are written with `euclNorm`. -/
abbrev Point (d : ℕ) := Fin d → ℝ
/-- A real function on the coordinate space. -/
abbrev Field (d : ℕ) := Point d → ℝ
/-- A vector field on the coordinate space. -/
abbrev Gradient (d : ℕ) := Point d → Point d
variable {d : ℕ}

/-- The Euclidean norm `|q|` on `ℝ^d`. -/
def euclNorm (q : Point d) : ℝ := Real.sqrt (∑ i, q i ^ 2)

/-! ## 1. The torus and its function spaces -/

/-- Periodic with period one in each coordinate. -/
def IsPeriodic (f : Field d) : Prop :=
  ∀ k : Fin d → ℤ, ∀ x, f (x + fun i => (k i : ℝ)) = f x

/-- The half-open cube `[0,1)^d`, one representative for each point of the torus. -/
def UnitCube (d : ℕ) : Set (Point d) :=
  Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1

/-- Lebesgue measure on the torus, as Lebesgue measure on the cube. A function on the torus,
defined up to null sets, is a function on the cube for this measure; its values outside the cube
enter no statement. -/
abbrev cubeMeasure (d : ℕ) : Measure (Point d) := volume.restrict (UnitCube d)

/-- A test function in `C^∞(𝕋^d)`: a smooth periodic function on `ℝ^d`. -/
structure SmoothPeriodic (d : ℕ) where
  /-- The function. -/
  toFun : Field d
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) toFun
  periodic : IsPeriodic toFun

/-- The classical gradient of a test function. -/
def SmoothPeriodic.gradient (φ : SmoothPeriodic d) : Gradient d :=
  fun x i => fderiv ℝ φ.toFun x (Pi.single i 1)

/-- `u ∈ W^{1,p}(𝕋^d)` with weak gradient `Du`: `u` and `Du` are in `L^p`, and the integration
by parts formula holds against every periodic test function. For `p ≥ 1` every integral here is
of an integrable function. -/
structure HasSobolevGradient (p : ℝ≥0∞) (u : Field d) (Du : Gradient d) : Prop where
  function_memLp : MemLp u p (cubeMeasure d)
  gradient_memLp : ∀ i, MemLp (fun x => Du x i) p (cubeMeasure d)
  integration_by_parts : ∀ (φ : SmoothPeriodic d) (i : Fin d),
    (∫ x, Du x i * φ.toFun x ∂cubeMeasure d) = -(∫ x, u x * φ.gradient x i ∂cubeMeasure d)

/-! ## 2. The assumptions on the Hamiltonian -/

/-- (H1), `a:regularityH`: `H` is Lebesgue measurable on `𝕋^d × ℝ^d × (0,∞)`, that is, almost
everywhere measurable for the product of the Lebesgue measures; and for almost every `x`, `H` and
its momentum gradient `DpH` are continuous in `(p,m)` on `ℝ^d × (0,∞)`. -/
structure RegularityH (H : Point d → Point d → ℝ → ℝ)
    (DpH : Point d → Point d → ℝ → Point d) : Prop where
  aemeasurable_H : AEMeasurable (fun xpm : Point d × (Point d × ℝ) => H xpm.1 xpm.2.1 xpm.2.2)
    ((cubeMeasure d).prod
      ((volume : Measure (Point d × ℝ)).restrict {pm : Point d × ℝ | 0 < pm.2}))
  continuous_H : ∀ᵐ x ∂cubeMeasure d,
    ContinuousOn (fun pm : Point d × ℝ => H x pm.1 pm.2) {pm | 0 < pm.2}
  gradient_H : ∀ᵐ x ∂cubeMeasure d, ∀ (p : Point d) (m : ℝ), 0 < m →
    HasFDerivAt (fun q : Point d => H x q m)
      (∑ i, DpH x p m i • (ContinuousLinearMap.proj i : Point d →L[ℝ] ℝ)) p
  continuous_DpH : ∀ᵐ x ∂cubeMeasure d,
    ContinuousOn (fun pm : Point d × ℝ => DpH x pm.1 pm.2) {pm | 0 < pm.2}

/-- `onH.monotone`: (H1) and the Lasry–Lions monotonicity inequality. -/
structure HypothesisMonotone (H : Point d → Point d → ℝ → ℝ)
    (DpH : Point d → Point d → ℝ → Point d) : Prop extends RegularityH H DpH where
  monotone : ∀ᵐ x ∂cubeMeasure d, ∀ p₁ m₁ p₂ m₂, 0 < m₁ → 0 < m₂ →
    0 ≤ (-H x p₁ m₁ + H x p₂ m₂) * (m₁ - m₂)
      + (m₁ • DpH x p₁ m₁ - m₂ • DpH x p₂ m₂) ⬝ᵥ (p₁ - p₂)

/-- `H(x,p,m)` for `m > 0`, and its limit as `m → 0⁺` in `ℝ ∪ {∞}` otherwise, as in (H2),
`a:Hat0`. The limit exists for almost every `x` and every `p` when `H` is monotone, which is the
target `tendsto_extendedH`. -/
def extendedH (H : Point d → Point d → ℝ → ℝ) (x p : Point d) (m : ℝ) : WithTop ℝ :=
  if 0 < m then ((H x p m : ℝ) : WithTop ℝ)
  else Classical.epsilon fun L : WithTop ℝ =>
    Tendsto (fun s : ℝ => ((H x p s : ℝ) : WithTop ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 L)

/-- The map `J` of (H3), `a:mDpHat0`: `m D_pH(x,p,m)` for `m > 0`, and its limit as `m → 0⁺`
otherwise. -/
def flux (DpH : Point d → Point d → ℝ → Point d) (x p : Point d) (m : ℝ) : Point d :=
  if 0 < m then m • DpH x p m else limUnder (𝓝[>] (0 : ℝ)) fun s => s • DpH x p s

/-- (H3), `a:mDpHat0`: for almost every `x`, the limit of `m D_pH(x,p,m)` as `m → 0⁺` exists in
`ℝ^d` for every `p`, and `J(x,·,·)` is continuous on `ℝ^d × [0,∞)`. -/
structure FluxLimit (DpH : Point d → Point d → ℝ → Point d) : Prop where
  exists_limit : ∀ᵐ x ∂cubeMeasure d, ∀ p : Point d, ∃ L : Point d,
    Tendsto (fun m : ℝ => m • DpH x p m) (𝓝[>] (0 : ℝ)) (𝓝 L)
  continuous_flux : ∀ᵐ x ∂cubeMeasure d,
    ContinuousOn (fun pm : Point d × ℝ => flux DpH x pm.1 pm.2) {pm | 0 ≤ pm.2}

/-- The bounds of `onH.powergrowth`, with constants `C`, `α`, `β`. -/
structure PowerGrowth (C α β : ℝ) (H : Point d → Point d → ℝ → ℝ)
    (DpH : Point d → Point d → ℝ → Point d) : Prop where
  C_pos : 0 < C
  one_lt_α : 1 < α
  β_pos : 0 < β
  upper : ∀ᵐ x ∂cubeMeasure d, ∀ m, 0 < m → H x 0 m ≤ -(1 / C) * m ^ β + C
  gradient_upper : ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
    euclNorm (DpH x p m) ≤ C * (euclNorm p ^ (α - 1) + m ^ (β - β / α) + 1)
  lower : ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
    1 / C * euclNorm p ^ α - C * (m ^ β + 1) ≤ H x p m

/-- (H3) and the bounds of `onH.congestiongrowth`, with constants `C`, `α`, `β`, `τ`. -/
structure CongestionGrowth (C α β τ : ℝ) (H : Point d → Point d → ℝ → ℝ)
    (DpH : Point d → Point d → ℝ → Point d) : Prop extends FluxLimit DpH where
  C_pos : 0 < C
  one_lt_α : 1 < α
  β_pos : 0 < β
  τ_mem : τ ∈ Set.Icc (0 : ℝ) 1
  upper : ∀ᵐ x ∂cubeMeasure d, ∀ m, 0 < m → H x 0 m ≤ -(1 / C) * m ^ β + C
  gradient_upper : ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
    euclNorm (DpH x p m) ≤ C * (1 / m + 1 / m ^ τ) * euclNorm p ^ (α * (1 + τ / β) - 1)
      + C * (m ^ (β - β / α) + 1 / m)
  lower : ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
    1 / C * (1 / (m ^ τ + 1)) * euclNorm p ^ (α * (1 + τ / β)) - C * (m ^ β + 1) ≤ H x p m

/-- The bounds of `onH.weakgrowth`, with constants `C`, `α`, `β`. The continuous bound `f` on the
momentum gradient is one function for almost every `x`, the reading an author confirmed. -/
structure WeakGrowth (C α β : ℝ) (H : Point d → Point d → ℝ → ℝ)
    (DpH : Point d → Point d → ℝ → Point d) : Prop where
  C_pos : 0 < C
  one_lt_α : 1 < α
  β_pos : 0 < β
  upper : ∀ᵐ x ∂cubeMeasure d, ∀ m, 0 < m → H x 0 m ≤ -(1 / C) * m ^ β + C
  gradient_upper : ∃ f : Point d → ℝ → ℝ,
    ContinuousOn (fun pm : Point d × ℝ => f pm.1 pm.2) {pm | 0 < pm.2} ∧
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m → euclNorm (DpH x p m) ≤ f p m
  lower : ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
    1 / C * euclNorm p ^ α - C * (m ^ β + 1) ≤ H x p m

/-! ## 3. The two solution concepts -/

/-- `def:strong`: `(m,u) ∈ L^1 × W^{1,1}` is a strong solution, with `Du` the weak gradient
of `u`. -/
structure IsStrongSolution (V : Field d) (H : Point d → Point d → ℝ → ℝ)
    (DpH : Point d → Point d → ℝ → Point d) (m u : Field d) (Du : Gradient d) : Prop where
  density_integrable : Integrable m (cubeMeasure d)
  value_sobolev : HasSobolevGradient 1 u Du
  density_nonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x
  flux_integrable : Integrable (fun x => flux DpH x (Du x) (m x)) (cubeMeasure d)
  hamilton_jacobi_le : ∀ᵐ x ∂cubeMeasure d,
    extendedH H x (Du x) (m x) ≤ ((V x - u x : ℝ) : WithTop ℝ)
  hamilton_jacobi_eq : ∀ᵐ x ∂cubeMeasure d, 0 < m x →
    extendedH H x (Du x) (m x) = ((V x - u x : ℝ) : WithTop ℝ)
  transport : ∀ φ : SmoothPeriodic d,
    (∫ x, (m x - 1) * φ.toFun x + flux DpH x (Du x) (m x) ⬝ᵥ φ.gradient x ∂cubeMeasure d) = 0

/-- `def:weak`: `(m,u) ∈ L^1 × W^{1,1}` is a weak solution, with `Du` the weak gradient of `u`.
The tests are all `(μ,υ) ∈ L^∞ × W^{1,∞}` with `ess inf μ > 0`. The integrand is required to be
integrable, so the inequality can't hold by the convention that the integral of a function that
isn't integrable is `0`. -/
structure IsWeakSolution (V : Field d) (H : Point d → Point d → ℝ → ℝ)
    (DpH : Point d → Point d → ℝ → Point d) (m u : Field d) (Du : Gradient d) : Prop where
  density_integrable : Integrable m (cubeMeasure d)
  value_sobolev : HasSobolevGradient 1 u Du
  density_nonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x
  variational : ∀ (μ υ : Field d) (Dυ : Gradient d),
    MemLp μ ⊤ (cubeMeasure d) → (∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂cubeMeasure d, c ≤ μ x) →
    HasSobolevGradient ⊤ υ Dυ →
    Integrable (fun x => (-υ x - H x (Dυ x) (μ x) + V x) * (μ x - m x)
      + μ x * (DpH x (Dυ x) (μ x) ⬝ᵥ (Dυ x - Du x)) + (μ x - 1) * (υ x - u x))
        (cubeMeasure d) ∧
    0 ≤ ∫ x, (-υ x - H x (Dυ x) (μ x) + V x) * (μ x - m x)
      + μ x * (DpH x (Dυ x) (μ x) ⬝ᵥ (Dυ x - Du x)) + (μ x - 1) * (υ x - u x) ∂cubeMeasure d

/-! ## 4. The theorems

The exponents are those of `eq:gamma`: `β̄ = β + 1`, `γ̄ = α(β+1)/β` and `β̄' = (β+1)/β`. -/

/-- Remark `rmk:cxty`: a monotone Hamiltonian satisfies (H2). For almost every `x` and every `p`,
the limit of `H(x,p,m)` as `m → 0⁺` exists in `ℝ ∪ {∞}`, and it is `extendedH H x p 0`. -/
theorem tendsto_extendedH (H : Point d → Point d → ℝ → ℝ)
    (DpH : Point d → Point d → ℝ → Point d) (hmon : HypothesisMonotone H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p : Point d,
      Tendsto (fun m : ℝ => ((H x p m : ℝ) : WithTop ℝ)) (𝓝[>] (0 : ℝ))
        (𝓝 (extendedH H x p 0)) := by
  sorry

/-- Theorem `thm:main-simple.power.growth`: strong solutions under simple power growth. -/
theorem exists_strongSolution_of_powerGrowth {C α β : ℝ}
    (V : Field d) (H : Point d → Point d → ℝ → ℝ) (DpH : Point d → Point d → ℝ → Point d)
    (hmon : HypothesisMonotone H DpH) (hgrowth : PowerGrowth C α β H DpH)
    (hV : MemLp V (ENNReal.ofReal ((β + 1) / β)) (cubeMeasure d)) :
    ∃ (m u : Field d) (Du : Gradient d),
      IsStrongSolution V H DpH m u Du ∧
      MemLp m (ENNReal.ofReal (β + 1)) (cubeMeasure d) ∧
      HasSobolevGradient (ENNReal.ofReal (α * (β + 1) / β)) u Du := by
  sorry

/-- Theorem `thm:main-congestion.growth`: strong solutions under congestion growth. -/
theorem exists_strongSolution_of_congestionGrowth {C α β τ : ℝ}
    (V : Field d) (H : Point d → Point d → ℝ → ℝ) (DpH : Point d → Point d → ℝ → Point d)
    (hmon : HypothesisMonotone H DpH) (hgrowth : CongestionGrowth C α β τ H DpH)
    (hV : MemLp V (ENNReal.ofReal ((β + 1) / β)) (cubeMeasure d)) :
    ∃ (m u : Field d) (Du : Gradient d),
      IsStrongSolution V H DpH m u Du ∧
      MemLp m (ENNReal.ofReal (β + 1)) (cubeMeasure d) ∧
      HasSobolevGradient (ENNReal.ofReal (α * (β + 1) / β)) u Du := by
  sorry

/-- Theorem `thm:main-weak.power.growth`: weak solutions under weak growth. -/
theorem exists_weakSolution_of_weakGrowth {C α β : ℝ}
    (V : Field d) (H : Point d → Point d → ℝ → ℝ) (DpH : Point d → Point d → ℝ → Point d)
    (hmon : HypothesisMonotone H DpH) (hgrowth : WeakGrowth C α β H DpH)
    (hV : MemLp V (ENNReal.ofReal ((β + 1) / β)) (cubeMeasure d)) :
    ∃ (m u : Field d) (Du : Gradient d),
      IsWeakSolution V H DpH m u Du ∧
      MemLp m (ENNReal.ofReal (β + 1)) (cubeMeasure d) ∧
      HasSobolevGradient (ENNReal.ofReal (α * (β + 1) / β)) u Du := by
  sorry

end StationaryMFGExact
end
