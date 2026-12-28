/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-! # Supplementary challenge: how the statements for Gomes–Üçer match the paper

The main theorems are the challenge `Challenges.Papers.GomesUcer2026.MainTheorems`. Three of its
definitions are worded differently from the paper: the Hamilton–Jacobi inequality of Definition 1.1
is the pair `u_t^s ≥ 0` and `-u_t^ac + H ≤ 0`, the class `𝒰(m)` of Definition 1.7 uses
MFG-solutions only, and Assumptions 2–6 use the maximum norm on momenta. The theorems here, with
the same definitions, say that nothing is lost:

* `Supplementary.hjDistributional_iff`, `Supplementary.hjDistributional_of_isMFGSolution`:
  the pair is the distributional inequality;
* `Supplementary.isMFGSolution_iff_isVISolution`, `Supplementary.mem_valueClassU_iff`: the two
  conditions of Definition 1.7 are equivalent;
* `Supplementary.exists_powerGrowth_of_euclidean`: the assumptions with the paper's Euclidean norm
  imply those of the main theorems.

Sections 1 to 5 are identical to those of the main challenge. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace TimeDependentMFGChallenge

/-- Coordinate space with the supremum norm. The paper's `|p|` is Euclidean; the two norms are
equivalent, and every hypothesis and conclusion below is insensitive to the change. -/
abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Field (d : ℕ) := Point d → ℝ
abbrev Gradient (d : ℕ) := Point d → Point d
/-- Time first, space second: `z = (t, x)`. -/
abbrev SpaceTime (d : ℕ) := ℝ × Point d
abbrev STField (d : ℕ) := SpaceTime d → ℝ
abbrev STGradient (d : ℕ) := SpaceTime d → Point d
variable {d : ℕ}

/-! ## 1. The torus, the cylinder, test functions, and bounded variation -/

namespace Periodic

def IsPeriodic {X : Type*} (f : Point d → X) : Prop :=
  ∀ k : Fin d → ℤ, ∀ x, f (x + fun i => (k i : ℝ)) = f x

def UnitCube (d : ℕ) : Set (Point d) :=
  Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1

abbrev cubeMeasure (d : ℕ) : Measure (Point d) := volume.restrict (UnitCube d)

/-- Classical gradient of a differentiable function on the torus, in the standard basis.
It is `0` where the function is not differentiable; it is applied only to `C¹` data. -/
def classicalGradient (f : Field d) : Gradient d :=
  fun x i => fderiv ℝ f x (Pi.basisFun ℝ (Fin d) i)

end Periodic
open Periodic

namespace Cylinder

/-- Periodic in the space variable only; nothing is imposed in time. -/
def IsPeriodicInSpace {X : Type*} (f : SpaceTime d → X) : Prop :=
  ∀ k : Fin d → ℤ, ∀ (t : ℝ) (x : Point d), f (t, x + fun i => (k i : ℝ)) = f (t, x)

/-- The open cylinder `Q = (0,T) × 𝕋^d`. The time interval is open, as in the paper; the
choice matters only for the time-derivative measure, which may not charge `t = 0` or `t = T`. -/
def cylinder (T : ℝ) (d : ℕ) : Set (SpaceTime d) :=
  Set.Ioo (0 : ℝ) T ×ˢ UnitCube d

abbrev cylMeasure (T : ℝ) (d : ℕ) : Measure (SpaceTime d) := volume.restrict (cylinder T d)

/-- A test function in `C¹(Q̄)`: of class `C¹` on all of `ℝ × ℝ^d` and periodic in space.
Only its restriction to `[0,T] × ℝ^d` is used. It need not vanish at `t = 0` or `t = T`. -/
structure TestFunction (d : ℕ) where
  toFun : STField d
  contDiff : ContDiff ℝ 1 toFun
  periodic : IsPeriodicInSpace toFun

instance : CoeFun (TestFunction d) (fun _ => STField d) := ⟨TestFunction.toFun⟩

/-- Classical time derivative `φ_t` of a test function. -/
def TestFunction.timeDeriv (φ : TestFunction d) : STField d :=
  fun z => fderiv ℝ φ.toFun z ((1 : ℝ), (0 : Point d))

/-- Classical spatial gradient `Dφ` of a test function, in the standard basis. -/
def TestFunction.spaceGradient (φ : TestFunction d) : STGradient d :=
  fun z i => fderiv ℝ φ.toFun z ((0 : ℝ), (Pi.basisFun ℝ (Fin d) i : Point d))

/-- `∫ f dν` for a signed measure, through its Jordan decomposition. Each of the two integrals
is `0` if `f` is not integrable for that part; below `f` is continuous and `ν` is finite and
carried by the bounded cylinder, so both are honest integrals. -/
def integralSigned (ν : SignedMeasure (SpaceTime d)) (f : STField d) : ℝ :=
  (∫ z, f z ∂(ν.toJordanDecomposition.posPart)) - ∫ z, f z ∂(ν.toJordanDecomposition.negPart)

/-- `u ∈ BV(Q)` with `Du ∈ L¹(Q; ℝ^d)`, with all of its derivative data as witnesses:
`Du` is the weak spatial gradient, `ν` is the distributional time derivative `u_t` as a finite
signed measure on the open cylinder, and `u0`, `uEnd` are the interior traces `u(0,·)` and
`u(T,·)`. The identity `green` is tested against functions that do not vanish at `t = 0` or
`t = T`, so it determines the traces as well as `ν`; given `u`, the four witnesses are unique
up to null sets. A `SignedMeasure` is finite by construction. -/
structure IsBVCylinder (T : ℝ) (u : STField d) (Du : STGradient d)
    (ν : SignedMeasure (SpaceTime d)) (u0 uEnd : Field d) : Prop where
  function_integrable : Integrable u (cylMeasure T d)
  gradient_integrable : ∀ i, Integrable (fun z => Du z i) (cylMeasure T d)
  weak_gradient : ∀ (φ : TestFunction d) (i : Fin d),
    (∫ z, Du z i * φ z ∂(cylMeasure T d)) =
      -(∫ z, u z * φ.spaceGradient z i ∂(cylMeasure T d))
  timeDeriv_carried : ∀ A : Set (SpaceTime d), MeasurableSet A →
    Disjoint A (cylinder T d) → ν A = 0
  initialTrace_integrable : Integrable u0 (cubeMeasure d)
  terminalTrace_integrable : Integrable uEnd (cubeMeasure d)
  green : ∀ φ : TestFunction d,
    (∫ z, u z * φ.timeDeriv z ∂(cylMeasure T d)) =
      -(integralSigned ν φ.toFun) + (∫ x, uEnd x * φ (T, x) ∂(cubeMeasure d))
        - ∫ x, u0 x * φ (0, x) ∂(cubeMeasure d)

/-- `u0` is the interior trace of `u` at `t = 0`. Unique up to null sets when it exists. -/
def IsInitialTrace (T : ℝ) (u : STField d) (u0 : Field d) : Prop :=
  ∃ (Du : STGradient d) (ν : SignedMeasure (SpaceTime d)) (uEnd : Field d),
    IsBVCylinder T u Du ν u0 uEnd

/-- `u_t^ac`: the density of the absolutely continuous part of `u_t`, by Mathlib's Lebesgue
decomposition with respect to Lebesgue measure. Defined up to null sets. -/
def timeDerivAC (ν : SignedMeasure (SpaceTime d)) : STField d :=
  ν.rnDeriv (volume : Measure (SpaceTime d))

/-- `u_t^s ≥ 0`: the singular part of `u_t` is a nonnegative measure. -/
def SingularPartNonneg (ν : SignedMeasure (SpaceTime d)) : Prop :=
  ∀ A : Set (SpaceTime d), MeasurableSet A →
    0 ≤ (ν.singularPart (volume : Measure (SpaceTime d))) A

end Cylinder
open Cylinder

/-! ## 2. The setting of Problem 1 and the assumptions on the Hamiltonian -/

namespace Hamiltonian

scoped infixl:72 " ⬝ " => dotProduct

/-- The linear functional w ↦ q ⬝ w, used to specify the momentum derivative. -/
def dotFunctional (q : Point d) : Point d →L[ℝ] ℝ :=
  ∑ i, q i • ContinuousLinearMap.proj i

/-- Conjugate exponent `β' = β / (β - 1)`. -/
def betaConj (β : ℝ) : ℝ := β / (β - 1)

/-- The setting of Problem 1 (`prob.mfg`). The density argument ranges over `m ≥ 0`, including
`m = 0` (the stationary paper has `m > 0`). `DpH` is the actual momentum derivative, at every
`p` and every `m ≥ 0`, for almost every `(t,x)`. `H` is a Carathéodory function: each section
`(t,x) ↦ H(t,x,p,m)` is Lebesgue measurable on the cylinder (almost-everywhere measurable for
its Lebesgue measure), and `H` is continuous in `(p,m)` for almost every `(t,x)`. A jointly
Lebesgue measurable `H` that is continuous in `(p,m)` has such sections. -/
structure ProblemSetting (T : ℝ)
    (H : SpaceTime d → Point d → ℝ → ℝ)
    (DpH : SpaceTime d → Point d → ℝ → Point d)
    (m₀ uT : Field d) : Prop where
  horizon_pos : 0 < T
  periodic_H : ∀ (p : Point d) (m : ℝ), 0 ≤ m →
    IsPeriodicInSpace (fun z : SpaceTime d => H z p m)
  aemeasurable_H : ∀ (p : Point d) (m : ℝ), 0 ≤ m →
    AEMeasurable (fun z : SpaceTime d => H z p m) (cylMeasure T d)
  continuous_H_pm : ∀ᵐ z ∂cylMeasure T d,
    ContinuousOn (fun pm : Point d × ℝ => H z pm.1 pm.2) {pm | 0 ≤ pm.2}
  hasFDerivAt_H_p : ∀ᵐ z ∂cylMeasure T d, ∀ (p : Point d) (m : ℝ), 0 ≤ m →
    HasFDerivAt (fun q : Point d => H z q m) (dotFunctional (DpH z p m)) p
  continuous_DpH_pm : ∀ᵐ z ∂cylMeasure T d,
    ContinuousOn (fun pm : Point d × ℝ => DpH z pm.1 pm.2) {pm | 0 ≤ pm.2}
  initial_continuous : Continuous m₀
  initial_periodic : IsPeriodic m₀
  initial_nonneg : ∀ x, 0 ≤ m₀ x
  terminal_contDiff : ContDiff ℝ 1 uT
  terminal_periodic : IsPeriodic uT

/-- Assumption 1 (`onH.monotone`): Lasry–Lions monotonicity, for all `m₁, m₂ ≥ 0`. -/
structure HypothesisMonotone (T : ℝ)
    (H : SpaceTime d → Point d → ℝ → ℝ)
    (DpH : SpaceTime d → Point d → ℝ → Point d) : Prop where
  monotone : ∀ᵐ z ∂cylMeasure T d, ∀ (p₁ : Point d) (m₁ : ℝ) (p₂ : Point d) (m₂ : ℝ),
    0 ≤ m₁ → 0 ≤ m₂ →
    0 ≤ (-H z p₁ m₁ + H z p₂ m₂) * (m₁ - m₂)
      + (m₁ • DpH z p₁ m₁ - m₂ • DpH z p₂ m₂) ⬝ (p₁ - p₂)

/-- Assumption 1⁺ (`onH.strict-monotone`): Assumption 1, with strict inequality whenever the two
densities differ (the momenta may coincide). -/
structure HypothesisSemiStrictMonotone (T : ℝ)
    (H : SpaceTime d → Point d → ℝ → ℝ)
    (DpH : SpaceTime d → Point d → ℝ → Point d) : Prop
    extends HypothesisMonotone T H DpH where
  strict : ∀ᵐ z ∂cylMeasure T d, ∀ (p₁ : Point d) (m₁ : ℝ) (p₂ : Point d) (m₂ : ℝ),
    0 ≤ m₁ → 0 ≤ m₂ → m₁ ≠ m₂ →
    0 < (-H z p₁ m₁ + H z p₂ m₂) * (m₁ - m₂)
      + (m₁ • DpH z p₁ m₁ - m₂ • DpH z p₂ m₂) ⬝ (p₁ - p₂)

/-- Assumption 2 (`onH.powergrowth`), with the exponents of `eq:alpha.beta` and the paper's
normalization `V ≥ 1`, `∫ V^β' ≤ C` (`eq:assH.potential`). The density power is `m^(β-1)`, not
`m^β` as in the stationary paper, and `β > 1`. The constant `C` and the potential `V` are data:
Assumptions 3–6 refer to these same `C` and `V`. -/
structure HypothesisPowerGrowth (T : ℝ)
    (H : SpaceTime d → Point d → ℝ → ℝ)
    (DpH : SpaceTime d → Point d → ℝ → Point d) where
  C : ℝ
  α : ℝ
  β : ℝ
  V : STField d
  hC : 0 < C
  hα : 1 < α
  hβ : 1 < β
  V_memLp : MemLp V (ENNReal.ofReal (betaConj β)) (cylMeasure T d)
  V_ge_one : ∀ᵐ z ∂cylMeasure T d, 1 ≤ V z
  V_integral_le : (∫ z, V z ^ (betaConj β) ∂(cylMeasure T d)) ≤ C
  H_zero_momentum_upper : ∀ᵐ z ∂cylMeasure T d, ∀ m : ℝ, 0 ≤ m →
    H z (0 : Point d) m ≤ -(m ^ (β - 1)) / C + C * V z
  DpH_upper : ∀ᵐ z ∂cylMeasure T d, ∀ (p : Point d) (m : ℝ), 0 ≤ m →
    ‖DpH z p m‖
      ≤ C * (‖p‖ ^ (α - 1) + m ^ ((α - 1) / α * (β - 1)) + V z ^ ((α - 1) / α))
  H_lower : ∀ᵐ z ∂cylMeasure T d, ∀ (p : Point d) (m : ℝ), 0 ≤ m →
    H z p m ≥ (‖p‖ ^ α) / C - C * (m ^ (β - 1) + V z)

/-- Assumption 3 (`onH.high-order-p.has-no-m`), with the `C`, `V`, `α`, `β` of Assumption 2. -/
structure HypothesisNoDensityHighOrder (T : ℝ)
    (H : SpaceTime d → Point d → ℝ → ℝ)
    {DpH : SpaceTime d → Point d → ℝ → Point d}
    (hpow : HypothesisPowerGrowth T H DpH) : Prop where
  bound : ∀ᵐ z ∂cylMeasure T d, ∀ (p : Point d) (m : ℝ), 0 ≤ m →
    |H z p m - H z p 0|
      ≤ hpow.C * (‖p‖ ^ (hpow.α * (hpow.β - 1) / hpow.β) + m ^ (hpow.β - 1) + hpow.V z)

/-- Assumption 4 (`onH.remedy-bound`). The two space-time points are quantified almost
everywhere one after the other, as the paper writes them. -/
structure HypothesisNoTimeSpaceHighOrder (T : ℝ)
    (H : SpaceTime d → Point d → ℝ → ℝ)
    {DpH : SpaceTime d → Point d → ℝ → Point d}
    (hpow : HypothesisPowerGrowth T H DpH) : Prop where
  bound : ∀ᵐ z ∂cylMeasure T d, ∀ᵐ z' ∂cylMeasure T d, ∀ p : Point d,
    |H z p 0 - H z' p 0|
      ≤ hpow.C * (‖p‖ ^ (hpow.α * (hpow.β - 1) / hpow.β) + hpow.V z + hpow.V z')

/-- Assumption 5 (`onH.highest-order-p.has-no-txm`), with the paper's normalization `R ≥ 1`.
The exponent `1 - 1/C` uses the same constant `C` as Assumption 2. -/
structure HypothesisHighestOrderFree (T : ℝ)
    (H : SpaceTime d → Point d → ℝ → ℝ)
    {DpH : SpaceTime d → Point d → ℝ → Point d}
    (hpow : HypothesisPowerGrowth T H DpH) where
  R : ℝ → ℝ
  R_monotone : MonotoneOn R (Set.Ici 0)
  R_ge_one : ∀ m : ℝ, 0 ≤ m → 1 ≤ R m
  bound : ∀ᵐ z ∂cylMeasure T d, ∀ᵐ z' ∂cylMeasure T d, ∀ (p : Point d) (m : ℝ), 0 ≤ m →
    |H z p m - H z' p 0|
      ≤ hpow.C * R m * (‖p‖ ^ hpow.α + hpow.V z + hpow.V z') ^ (1 - 1 / hpow.C)

/-- Assumption 6 (`onH.high-order-pm.has-no-tx`): the triple-difference bound. -/
structure HypothesisJointHighOrderFree (T : ℝ)
    (H : SpaceTime d → Point d → ℝ → ℝ)
    {DpH : SpaceTime d → Point d → ℝ → Point d}
    (hpow : HypothesisPowerGrowth T H DpH) : Prop where
  bound : ∀ᵐ z ∂cylMeasure T d, ∀ᵐ zb ∂cylMeasure T d, ∀ᵐ zt ∂cylMeasure T d,
    ∀ (p : Point d) (m : ℝ), 0 ≤ m →
    |H z p m - H zb p 0 - H zt (0 : Point d) m|
      ≤ hpow.C * (‖p‖ ^ (hpow.α * (hpow.β - 1) / hpow.β) + m ^ (hpow.β - 1)
          + hpow.V z + hpow.V zb + hpow.V zt) ^ (1 - 1 / hpow.C)

/-- Assumption 7A (`onH.Lagrangianlowerbound`): `ess sup H(t,x,0,0) < ∞` over the cylinder. -/
structure HypothesisLagrangianLowerBound (T : ℝ)
    (H : SpaceTime d → Point d → ℝ → ℝ) : Prop where
  bound : ∃ M : ℝ, ∀ᵐ z ∂cylMeasure T d, H z (0 : Point d) 0 ≤ M

/-- Assumption 7B (`onm0.lowerbound`): `m₀ > 0` at every point. -/
structure HypothesisPositiveInitialDensity (m₀ : Field d) : Prop where
  pos : ∀ x, 0 < m₀ x

end Hamiltonian
open Hamiltonian
open scoped Hamiltonian

/-! ## 3. The integrability bounds of Theorem 1.5 -/

/-- `m ∈ L^β(Q; [0,∞))`. -/
structure IsDensity (T β : ℝ) (m : STField d) : Prop where
  memLp : MemLp m (ENNReal.ofReal β) (cylMeasure T d)
  nonneg : ∀ᵐ z ∂cylMeasure T d, 0 ≤ m z

/-- The integrand of `integrability.further.mdu`: `m(t - s, x - y) |Du(t,x)|^α`. The spatial
shift is taken modulo the unit cube, so `m` need not be periodic outside the cube. -/
def shiftedEnergy (α : ℝ) (m : STField d) (Du : STGradient d) (s : ℝ) (y : Point d) :
    STField d :=
  fun z => m (z.1 - s, fun i => Int.fract (z.2 i - y i)) * ‖Du z‖ ^ α

/-- The bounds `integrability.further.m`, `.du`, `.ut` and `.mdu` of Theorem 1.5.
* `(u_t)⁻ ∈ L^β'` is a statement about the negative part of the measure `u_t`: its singular
  part vanishes, that is `u_t^s ≥ 0`, and the negative part of the density `u_t^ac` is in `L^β'`.
* The supremum in `.mdu` is over every `(s,y)`, not an essential supremum, and each integral
  is required to converge. -/
structure SolutionRegularity (T α β : ℝ) (m : STField d) (Du : STGradient d)
    (ν : SignedMeasure (SpaceTime d)) : Prop where
  density_memLp : MemLp m (ENNReal.ofReal β) (cylMeasure T d)
  gradient_memLp : ∀ i, MemLp (fun z => Du z i) (ENNReal.ofReal α) (cylMeasure T d)
  timeDeriv_singular_nonneg : SingularPartNonneg ν
  timeDeriv_negPart_memLp :
    MemLp (fun z => max (-(timeDerivAC ν z)) 0) (ENNReal.ofReal (betaConj β)) (cylMeasure T d)
  shifted_energy_bounded : ∃ K : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ y : Point d,
    Integrable (shiftedEnergy α m Du s y)
        ((volume : Measure (SpaceTime d)).restrict (Set.Ioo s T ×ˢ UnitCube d)) ∧
      (∫ z, shiftedEnergy α m Du s y z
        ∂((volume : Measure (SpaceTime d)).restrict (Set.Ioo s T ×ˢ UnitCube d))) ≤ K

/-- The bound `integrability.further.H`: `(-u_t + H(t,x,Du,0))⁺ ∈ L^β'`, for the positive part
of a measure: the singular part of `u_t` is nonnegative and the positive part of the density
`-u_t^ac + H(t,x,Du,0)` is in `L^β'`. -/
structure HJUpperIntegrability (T β : ℝ) (H : SpaceTime d → Point d → ℝ → ℝ)
    (Du : STGradient d) (ν : SignedMeasure (SpaceTime d)) : Prop where
  timeDeriv_singular_nonneg : SingularPartNonneg ν
  posPart_memLp :
    MemLp (fun z => max (-(timeDerivAC ν z) + H z (Du z) 0) 0)
      (ENNReal.ofReal (betaConj β)) (cylMeasure T d)

/-! ## 4. The two solution concepts -/

/-- Definition 1.1 (`def.strong.sol`): `(m,u)` is an MFG-solution, with the derivative data
`Du`, `ν`, `u0`, `uEnd` of `u` as in `IsBVCylinder`.
* The distributional inequality `-u_t + H ≤ 0` is stated as the pair the paper gives for it:
  `u_t^s ≥ 0` and `-u_t^ac + H ≤ 0` almost everywhere.
* The transport tests vanish at `t = T` but not at `t = 0`; this carries `m(0) = m₀`.
* `terminal_le` is `u(T,·) ≤ u_T` for the trace `uEnd`, not for a pointwise value of `u`.
* All integrals converge by `value_bv`, `flux_integrable` and `energy_integrable`. -/
structure IsMFGSolution (T : ℝ)
    (H : SpaceTime d → Point d → ℝ → ℝ) (DpH : SpaceTime d → Point d → ℝ → Point d)
    (m₀ uT : Field d) (m u : STField d) (Du : STGradient d)
    (ν : SignedMeasure (SpaceTime d)) (u0 uEnd : Field d) : Prop where
  density_integrable : Integrable m (cylMeasure T d)
  density_nonneg : ∀ᵐ z ∂cylMeasure T d, 0 ≤ m z
  value_bv : IsBVCylinder T u Du ν u0 uEnd
  flux_integrable : ∀ i, Integrable (fun z => m z * DpH z (Du z) (m z) i) (cylMeasure T d)
  energy_integrable :
    Integrable (fun z => m z * (timeDerivAC ν z - DpH z (Du z) (m z) ⬝ Du z)) (cylMeasure T d)
  hj_singular_nonneg : SingularPartNonneg ν
  hj_le : ∀ᵐ z ∂cylMeasure T d, -(timeDerivAC ν z) + H z (Du z) (m z) ≤ 0
  hj_eq : ∀ᵐ z ∂cylMeasure T d, 0 < m z → -(timeDerivAC ν z) + H z (Du z) (m z) = 0
  transport : ∀ φ : TestFunction d, (∀ x, φ (T, x) = 0) →
    (∫ z, m z * (-(φ.timeDeriv z) + DpH z (Du z) (m z) ⬝ φ.spaceGradient z)
        ∂(cylMeasure T d)) =
      ∫ x, m₀ x * φ (0, x) ∂(cubeMeasure d)
  terminal_le : ∀ᵐ x ∂cubeMeasure d, uEnd x ≤ uT x
  energy_ineq :
    (∫ x, m₀ x * (uT x - u0 x) ∂(cubeMeasure d)) ≤
      ∫ z, m z * (timeDerivAC ν z + DpH z (Du z) (m z) ⬝ (classicalGradient uT z.2 - Du z))
        ∂(cylMeasure T d)

/-- An admissible pair `(μ, υ) ∈ C(Q̄; [0,∞)) × C¹(Q̄)` of Definition 1.3, with `μ(0,·) = m₀`
and `υ(T,·) = u_T`. `μ` is continuous on all of `ℝ × ℝ^d` but nonnegative only for
`0 ≤ t ≤ T`; it is not bounded away from zero and need not be differentiable. -/
structure IsVITestPair (T : ℝ) (m₀ uT : Field d) (μ : STField d) (υ : TestFunction d) :
    Prop where
  density_continuous : Continuous μ
  density_periodic : IsPeriodicInSpace μ
  density_nonneg : ∀ (t : ℝ) (x : Point d), 0 ≤ t → t ≤ T → 0 ≤ μ (t, x)
  density_initial : ∀ x, μ (0, x) = m₀ x
  value_terminal : ∀ x, υ (T, x) = uT x

/-- The integrand of the first space-time integral in `weak-sol`. -/
def viIntegrand (H : SpaceTime d → Point d → ℝ → ℝ) (DpH : SpaceTime d → Point d → ℝ → Point d)
    (m : STField d) (Du : STGradient d) (μ : STField d) (υ : TestFunction d) : STField d :=
  fun z =>
    (μ z - m z) * (υ.timeDeriv z - H z (υ.spaceGradient z) (μ z))
      + μ z * (DpH z (υ.spaceGradient z) (μ z) ⬝ (υ.spaceGradient z - Du z))

/-- Definition 1.3 (`def.weak.sol`) with the convention of Remark 1.4: `(m,u)` is a
VI-solution, with the derivative data of `u` as in `IsBVCylinder`.
For every admissible pair the first integral is an extended integral with values in
`(-∞, +∞]`: the integrand is measurable and its negative part is integrable. If the integrand
is integrable the inequality `weak-sol` is required; otherwise the integral is `+∞` and the
inequality holds. The remaining four terms are finite by `value_bv`.
`∫ μ du_t` is over the open cylinder and includes the singular part of `u_t`. -/
structure IsVISolution (T : ℝ)
    (H : SpaceTime d → Point d → ℝ → ℝ) (DpH : SpaceTime d → Point d → ℝ → Point d)
    (m₀ uT : Field d) (m u : STField d) (Du : STGradient d)
    (ν : SignedMeasure (SpaceTime d)) (u0 uEnd : Field d) : Prop where
  density_integrable : Integrable m (cylMeasure T d)
  density_nonneg : ∀ᵐ z ∂cylMeasure T d, 0 ≤ m z
  value_bv : IsBVCylinder T u Du ν u0 uEnd
  variational : ∀ (μ : STField d) (υ : TestFunction d), IsVITestPair T m₀ uT μ υ →
    AEStronglyMeasurable (viIntegrand H DpH m Du μ υ) (cylMeasure T d) ∧
    Integrable (fun z => max (-(viIntegrand H DpH m Du μ υ z)) 0) (cylMeasure T d) ∧
    (Integrable (viIntegrand H DpH m Du μ υ) (cylMeasure T d) →
      0 ≤ (∫ z, viIntegrand H DpH m Du μ υ z ∂(cylMeasure T d))
        + integralSigned ν μ
        - (∫ z, μ z * υ.timeDeriv z ∂(cylMeasure T d))
        - (∫ x, m₀ x * (υ (0, x) - u0 x) ∂(cubeMeasure d))
        + ∫ x, μ (T, x) * (uT x - uEnd x) ∂(cubeMeasure d))

/-! ## 5. The classes of Definition 1.7 -/

/-- `(m,u)` is an MFG-solution satisfying all five integrability bounds of Theorem 1.5, for
some derivative data of `u`. -/
def IsRegularMFGPair (T : ℝ)
    (H : SpaceTime d → Point d → ℝ → ℝ) (DpH : SpaceTime d → Point d → ℝ → Point d)
    (m₀ uT : Field d) (α β : ℝ) (m u : STField d) : Prop :=
  ∃ (Du : STGradient d) (ν : SignedMeasure (SpaceTime d)) (u0 uEnd : Field d),
    IsMFGSolution T H DpH m₀ uT m u Du ν u0 uEnd ∧
    SolutionRegularity T α β m Du ν ∧
    HJUpperIntegrability T β H Du ν

/-- The class `𝒰(m)` of Definition 1.7 (`def:Um`), defined through MFG-solutions. The paper
also describes it through VI-solutions; the two agree under the hypotheses of Theorem 1.6.
Elements are functions, not classes: two elements equal almost everywhere are distinct.
The class is empty unless `m ∈ L^β(Q; [0,∞))`. -/
def ValueClassU (T : ℝ)
    (H : SpaceTime d → Point d → ℝ → ℝ) (DpH : SpaceTime d → Point d → ℝ → Point d)
    (m₀ uT : Field d) (α β : ℝ) (m : STField d) : Set (STField d) :=
  {u | IsRegularMFGPair T H DpH m₀ uT α β m u}

/-- The class `𝒮(m)` of Definition 1.7 (`def:Um-tilde`): admissible subsolutions. Only the
inequality part of the Hamilton–Jacobi condition and the terminal inequality for the trace are
required; no transport equation and no initial condition. -/
def SubsolutionClassS (T : ℝ)
    (H : SpaceTime d → Point d → ℝ → ℝ) (uT : Field d) (α β : ℝ) (m : STField d) :
    Set (STField d) :=
  {u | ∃ (Du : STGradient d) (ν : SignedMeasure (SpaceTime d)) (u0 uEnd : Field d),
    IsBVCylinder T u Du ν u0 uEnd ∧
    SolutionRegularity T α β m Du ν ∧
    HJUpperIntegrability T β H Du ν ∧
    SingularPartNonneg ν ∧
    (∀ᵐ z ∂cylMeasure T d, -(timeDerivAC ν z) + H z (Du z) (m z) ≤ 0) ∧
    ∀ᵐ x ∂cubeMeasure d, uEnd x ≤ uT x}

/-- `u(0,·) = w(0,·)` almost everywhere on `{m₀ > 0}`, for the interior traces at `t = 0`.
Stated for every pair of traces; traces are unique up to null sets. -/
def InitialTracesAgree (T : ℝ) (m₀ : Field d) (u w : STField d) : Prop :=
  ∀ u0 w0 : Field d, IsInitialTrace T u u0 → IsInitialTrace T w w0 →
    ∀ᵐ x ∂cubeMeasure d, 0 < m₀ x → u0 x = w0 x

/-! ## 6. The distributional inequality, and the assumptions with the Euclidean norm -/

/-- The first line of `def:hjb-strong` as the paper writes it: `-u_t + H(t,x,Du,m) ≤ 0` in the
sense of distributions on the open cylinder `Q`, where `ν` is the measure `u_t`. The function
`H(·,Du,m)` is integrable on `Q`, so that it is a distribution, and
`∫ H(t,x,Du,m) φ dxdt ≤ ∫ φ du_t` for every nonnegative `C¹` function `φ` on `Q̄` whose support
is compact in `(0,T) × 𝕋^d`. -/
structure HJDistributional (T : ℝ) (H : SpaceTime d → Point d → ℝ → ℝ) (m : STField d)
    (Du : STGradient d) (ν : SignedMeasure (SpaceTime d)) : Prop where
  integrable : Integrable (fun z => H z (Du z) (m z)) (cylMeasure T d)
  le : ∀ φ : TestFunction d, (∀ z, 0 ≤ φ z) →
    (∃ a b : ℝ, 0 < a ∧ b < T ∧ ∀ (t : ℝ) (x : Point d), φ (t, x) ≠ 0 → a ≤ t ∧ t ≤ b) →
    (∫ z, H z (Du z) (m z) * φ z ∂(cylMeasure T d)) ≤ integralSigned ν φ.toFun

namespace Hamiltonian

/-- The Euclidean norm `|p|` of the paper. The norm `‖p‖` of `Point d` is the maximum norm. -/
def euclNorm (p : Point d) : ℝ := Real.sqrt (∑ i, p i ^ 2)

/-- Assumption 2 (`onH.powergrowth`) as the paper prints it, with the Euclidean norm and with
`V ≥ 0` in `L^β'`, before the normalization `eq:assH.potential`. -/
structure EuclideanPowerGrowth (T : ℝ) (H : SpaceTime d → Point d → ℝ → ℝ)
    (DpH : SpaceTime d → Point d → ℝ → Point d) (C α β : ℝ) (V : STField d) : Prop where
  C_pos : 0 < C
  one_lt_α : 1 < α
  one_lt_β : 1 < β
  V_memLp : MemLp V (ENNReal.ofReal (betaConj β)) (cylMeasure T d)
  V_nonneg : ∀ᵐ z ∂cylMeasure T d, 0 ≤ V z
  upper : ∀ᵐ z ∂cylMeasure T d, ∀ m : ℝ, 0 ≤ m →
    H z (0 : Point d) m ≤ -(1 / C * m ^ (β - 1)) + C * V z
  gradient_upper : ∀ᵐ z ∂cylMeasure T d, ∀ (p : Point d) (m : ℝ), 0 ≤ m →
    euclNorm (DpH z p m)
      ≤ C * (euclNorm p ^ (α - 1) + m ^ ((α - 1) / α * (β - 1)) + V z ^ ((α - 1) / α))
  lower : ∀ᵐ z ∂cylMeasure T d, ∀ (p : Point d) (m : ℝ), 0 ≤ m →
    1 / C * euclNorm p ^ α - C * (m ^ (β - 1) + V z) ≤ H z p m

/-- The bound of Assumption 3 (`onH.high-order-p.has-no-m`) with the Euclidean norm. -/
structure EuclideanNoDensityHighOrder (T : ℝ) (H : SpaceTime d → Point d → ℝ → ℝ) (C α β : ℝ)
    (V : STField d) : Prop where
  bound : ∀ᵐ z ∂cylMeasure T d, ∀ (p : Point d) (m : ℝ), 0 ≤ m →
      |H z p m - H z p 0| ≤ C * (euclNorm p ^ (α * (β - 1) / β) + m ^ (β - 1) + V z)

/-- The bound of Assumption 4 (`onH.remedy-bound`) with the Euclidean norm. -/
structure EuclideanNoTimeSpaceHighOrder (T : ℝ) (H : SpaceTime d → Point d → ℝ → ℝ) (C α β : ℝ)
    (V : STField d) : Prop where
  bound : ∀ᵐ z ∂cylMeasure T d, ∀ᵐ z' ∂cylMeasure T d, ∀ p : Point d,
      |H z p 0 - H z' p 0| ≤ C * (euclNorm p ^ (α * (β - 1) / β) + V z + V z')

/-- The bound of Assumption 5 (`onH.highest-order-p.has-no-txm`) with the Euclidean norm, for a
nondecreasing `R ≥ 0`, before the normalization `R ≥ 1`. -/
structure EuclideanHighestOrderFree (T : ℝ) (H : SpaceTime d → Point d → ℝ → ℝ) (C α : ℝ)
    (V : STField d) : Prop where
  exists_bound : ∃ R : ℝ → ℝ, MonotoneOn R (Set.Ici 0) ∧ (∀ m : ℝ, 0 ≤ m → 0 ≤ R m) ∧
      ∀ᵐ z ∂cylMeasure T d, ∀ᵐ z' ∂cylMeasure T d, ∀ (p : Point d) (m : ℝ), 0 ≤ m →
        |H z p m - H z' p 0| ≤ C * R m * (euclNorm p ^ α + V z + V z') ^ (1 - 1 / C)

/-- The bound of Assumption 6 (`onH.high-order-pm.has-no-tx`) with the Euclidean norm. -/
structure EuclideanJointHighOrderFree (T : ℝ) (H : SpaceTime d → Point d → ℝ → ℝ) (C α β : ℝ)
    (V : STField d) : Prop where
  bound : ∀ᵐ z ∂cylMeasure T d, ∀ᵐ zb ∂cylMeasure T d, ∀ᵐ zt ∂cylMeasure T d,
      ∀ (p : Point d) (m : ℝ), 0 ≤ m →
        |H z p m - H zb p 0 - H zt (0 : Point d) m|
          ≤ C * (euclNorm p ^ (α * (β - 1) / β) + m ^ (β - 1) + V z + V zb + V zt) ^ (1 - 1 / C)

end Hamiltonian

/-! ## 7. The theorems -/

/-- The equivalence stated in Definition 1.1 (`def.strong.sol`): when `H(·,Du,m)` is integrable,
the distributional inequality `-u_t + H ≤ 0` holds if and only if `u_t^s ≥ 0` and
`-u_t^ac + H ≤ 0` almost everywhere. -/
theorem Supplementary.hjDistributional_iff {T : ℝ} (hT : 0 < T)
    (H : SpaceTime d → Point d → ℝ → ℝ) (m u : STField d) (Du : STGradient d)
    (ν : SignedMeasure (SpaceTime d)) (u0 uEnd : Field d) (hu : IsBVCylinder T u Du ν u0 uEnd)
    (hH : Integrable (fun z => H z (Du z) (m z)) (cylMeasure T d)) :
    HJDistributional T H m Du ν ↔
      SingularPartNonneg ν ∧ ∀ᵐ z ∂cylMeasure T d, -(timeDerivAC ν z) + H z (Du z) (m z) ≤ 0 := by
  sorry

/-- For every MFG-solution, under Assumption 2, `H(·,Du,m)` is integrable and the
Hamilton–Jacobi inequality holds in the sense of distributions, as Definition 1.1 asks. -/
theorem Supplementary.hjDistributional_of_isMFGSolution (T : ℝ)
    (H : SpaceTime d → Point d → ℝ → ℝ) (DpH : SpaceTime d → Point d → ℝ → Point d)
    (m₀ uT : Field d) (hset : ProblemSetting T H DpH m₀ uT)
    (hpow : HypothesisPowerGrowth T H DpH)
    (m u : STField d) (Du : STGradient d) (ν : SignedMeasure (SpaceTime d)) (u0 uEnd : Field d)
    (hsol : IsMFGSolution T H DpH m₀ uT m u Du ν u0 uEnd) :
    HJDistributional T H m Du ν := by
  sorry

/-- The two conditions of Definition 1.7 are equivalent: under Assumptions 1, 2 and 5, and with
the five integrability bounds, `(m,u)` is an MFG-solution if and only if it is a VI-solution
(Theorem 1.6 and Lemma `strong.is.weak`), with the same derivative data. -/
theorem Supplementary.isMFGSolution_iff_isVISolution [Fact (0 < d)] (T : ℝ)
    (H : SpaceTime d → Point d → ℝ → ℝ) (DpH : SpaceTime d → Point d → ℝ → Point d)
    (m₀ uT : Field d) (hset : ProblemSetting T H DpH m₀ uT) (hmon : HypothesisMonotone T H DpH)
    (hpow : HypothesisPowerGrowth T H DpH) (hhigh : HypothesisHighestOrderFree T H hpow)
    (m u : STField d) (Du : STGradient d) (ν : SignedMeasure (SpaceTime d)) (u0 uEnd : Field d)
    (hreg : SolutionRegularity T hpow.α hpow.β m Du ν)
    (hH : HJUpperIntegrability T hpow.β H Du ν) :
    IsMFGSolution T H DpH m₀ uT m u Du ν u0 uEnd ↔
      IsVISolution T H DpH m₀ uT m u Du ν u0 uEnd := by
  sorry

/-- Definition 1.7 (`def:Um`) through VI-solutions: under Assumptions 1, 2 and 5, the class
`𝒰(m)` is also the set of `u` with the five integrability bounds for which `(m,u)` is a
VI-solution. -/
theorem Supplementary.mem_valueClassU_iff [Fact (0 < d)] (T : ℝ)
    (H : SpaceTime d → Point d → ℝ → ℝ) (DpH : SpaceTime d → Point d → ℝ → Point d)
    (m₀ uT : Field d) (hset : ProblemSetting T H DpH m₀ uT) (hmon : HypothesisMonotone T H DpH)
    (hpow : HypothesisPowerGrowth T H DpH) (hhigh : HypothesisHighestOrderFree T H hpow)
    (m u : STField d) :
    u ∈ ValueClassU T H DpH m₀ uT hpow.α hpow.β m ↔
      ∃ (Du : STGradient d) (ν : SignedMeasure (SpaceTime d)) (u0 uEnd : Field d),
        IsVISolution T H DpH m₀ uT m u Du ν u0 uEnd ∧
        SolutionRegularity T hpow.α hpow.β m Du ν ∧ HJUpperIntegrability T hpow.β H Du ν := by
  sorry

/-- Assumptions 2–6 with the paper's Euclidean norm imply the forms used in the main theorems,
with the maximum norm and the paper's normalizations of `V` and `R`, for the same exponents, the
potential `V + 1` and one larger constant. -/
theorem Supplementary.exists_powerGrowth_of_euclidean (T : ℝ)
    (H : SpaceTime d → Point d → ℝ → ℝ) (DpH : SpaceTime d → Point d → ℝ → Point d)
    (C α β : ℝ) (V : STField d) (h : EuclideanPowerGrowth T H DpH C α β V) :
    ∃ hpow : HypothesisPowerGrowth T H DpH,
      C ≤ hpow.C ∧ hpow.α = α ∧ hpow.β = β ∧ (hpow.V = fun z => V z + 1) ∧
      (EuclideanNoDensityHighOrder T H C α β V → HypothesisNoDensityHighOrder T H hpow) ∧
      (EuclideanNoTimeSpaceHighOrder T H C α β V → HypothesisNoTimeSpaceHighOrder T H hpow) ∧
      (EuclideanHighestOrderFree T H C α V →
        Nonempty (HypothesisHighestOrderFree T H hpow)) ∧
      (EuclideanJointHighOrderFree T H C α β V → HypothesisJointHighOrderFree T H hpow) := by
  sorry

end TimeDependentMFGChallenge
end
