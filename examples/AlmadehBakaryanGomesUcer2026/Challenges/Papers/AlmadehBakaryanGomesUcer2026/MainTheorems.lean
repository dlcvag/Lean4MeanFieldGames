/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-! Standalone challenge for Almadeh–Bakaryan–Gomes–Üçer, *Ranking Mean-Field Planning Games*.

Definitions come first and the six target theorems last: Theorem 1.2 (`uniq. assoc. prob.`),
Corollary 1.3 (`uniq. main prob.`), Lemma 2.4 (`Linking Lemma`, in two parts), the stationary
instance of Example 2.5 as a check that the classical definitions can be met, and Theorem 1.6
(`Existence theorem`). Everything is stated with bare functions and Mathlib objects only.
Preserve these definitions and statements when filling the six proof holes.

Conventions. Space-time points are `z = (t, x) : ℝ × ℝ`, time first. The domain is the
rectangle `Ω = (0,T) × (0,1)`; functions on `Ω̄` are bare functions on `ℝ × ℝ`, of which only
the values on the closed rectangle matter. "`C^k(Ω̄)`" is `ContDiffOn ℝ k · (closedRect T)`, and
partial derivatives on `Ω̄` are taken within the closed rectangle, so they are the one-sided
derivatives on its sides. The Hamiltonian is a bare function `H x p`, of which only the values
with `x ∈ [0,1]` matter. A function of bounded variation is given with witnesses: its two
derivative measures and its four traces, tied to it by the Gauss–Green formula. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set

namespace RankingMFPChallenge

/-- Time first, space second: `z = (t, x)`. -/
abbrev SpaceTime := ℝ × ℝ

/-! ## 1. The rectangle and partial derivatives -/

/-- `Ω̄ = [0,T] × [0,1]`. -/
def closedRect (T : ℝ) : Set SpaceTime := Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1

/-- `Ω = (0,T) × (0,1)`. -/
def openRect (T : ℝ) : Set SpaceTime := Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1

/-- `∂Ω`, as the closed rectangle without the open one. -/
def boundaryRect (T : ℝ) : Set SpaceTime := closedRect T \ openRect T

/-- `f_t` on `Ω̄`: the derivative within the closed rectangle in the direction `(1,0)`. For `f`
of class `C¹` on `Ω̄` this is the usual partial derivative inside and the one-sided one on the
sides. It is `0` where `f` is not differentiable within the rectangle, and it is meaningless
outside the rectangle; it is applied only to `C¹(Ω̄)` functions, at points of `Ω̄`. -/
def partialT (T : ℝ) (f : SpaceTime → ℝ) (z : SpaceTime) : ℝ :=
  fderivWithin ℝ f (closedRect T) z ((1 : ℝ), (0 : ℝ))

/-- `f_x` on `Ω̄`; see `partialT`. -/
def partialX (T : ℝ) (f : SpaceTime → ℝ) (z : SpaceTime) : ℝ :=
  fderivWithin ℝ f (closedRect T) z ((0 : ℝ), (1 : ℝ))

/-! ## 2. Hamiltonian, Lagrangian and perspective function -/

/-- Assumption 1 (`assump:H`). `DpH` is the actual derivative of `H` in `p`. `H` and `DpH` are
`C¹` on `[0,1] × ℝ` (jointly), `H(x,·)` is superlinear for each `x` (pointwise in `x`, as in the
paper), and `D_pp H > 0`. The last is stated with `deriv`: a positive `deriv` forces
differentiability, so nothing is vacuous. -/
structure HypothesisH (H DpH : ℝ → ℝ → ℝ) : Prop where
  contDiffOn_H : ContDiffOn ℝ 1 (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ univ)
  hasDerivAt_p : ∀ x ∈ Icc (0 : ℝ) 1, ∀ p : ℝ, HasDerivAt (fun q => H x q) (DpH x p) p
  contDiffOn_DpH : ContDiffOn ℝ 1 (Function.uncurry DpH) (Icc (0 : ℝ) 1 ×ˢ univ)
  superlinear : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun p => H x p / |p|) (cocompact ℝ) atTop
  DppH_pos : ∀ x ∈ Icc (0 : ℝ) 1, ∀ p : ℝ, 0 < deriv (fun q => DpH x q) p

/-- The Lagrangian (`Legendre trans`): `L(x,v) = sup_p (-v p - H(x,p))`, with the paper's sign.
A real supremum is `0` when the set is unbounded above; under Assumption 1 it is bounded, by
superlinearity, and the supremum is attained. -/
def lagrangian (H : ℝ → ℝ → ℝ) (x v : ℝ) : ℝ :=
  ⨆ p : ℝ, (-(v * p) - H x p)

/-- `D_v L`. It is `0` where `L(x,·)` is not differentiable; under Assumption 1, `L(x,·)` is
differentiable everywhere (Remark 2.1, a required item of the inventory). -/
def DvL (H : ℝ → ℝ → ℝ) (x v : ℝ) : ℝ :=
  deriv (fun w => lagrangian H x w) v

/-- The perspective function (`gen_pers_func`): `F(x,j,m) = sup_p (-j p - m H(x,p))`. For
`m > 0` it equals `m L(x, j/m)`. No target below uses it; it is here to identify `Fj`, `Fm`. -/
def perspective (H : ℝ → ℝ → ℝ) (x j m : ℝ) : ℝ :=
  ⨆ p : ℝ, (-(j * p) - m * H x p)

/-- `F_j(x,j,m) = D_vL(x, j/m)`, by the formula `eq:pers-derivatives`, not as a derivative of
`perspective`. Meaningful for `m > 0` only: Lean's `j / 0` is `0`. -/
def Fj (H : ℝ → ℝ → ℝ) (x j m : ℝ) : ℝ :=
  DvL H x (j / m)

/-- `F_m(x,j,m) = -D_vL(x, j/m) (j/m) + L(x, j/m)` (`eq:pers-derivatives`). Meaningful for
`m > 0` only. -/
def Fm (H : ℝ → ℝ → ℝ) (x j m : ℝ) : ℝ :=
  -(DvL H x (j / m)) * (j / m) + lagrangian H x (j / m)

/-- `F_j(x, -f_t, f_x)` along a function `f` on `Ω̄`. -/
def FjAlong (T : ℝ) (H : ℝ → ℝ → ℝ) (f : SpaceTime → ℝ) (z : SpaceTime) : ℝ :=
  Fj H z.2 (-(partialT T f z)) (partialX T f z)

/-- `F_m(x, -f_t, f_x)` along a function `f` on `Ω̄`. -/
def FmAlong (T : ℝ) (H : ℝ → ℝ → ℝ) (f : SpaceTime → ℝ) (z : SpaceTime) : ℝ :=
  Fm H z.2 (-(partialT T f z)) (partialX T f z)

/-! ## 3. Boundary data and the reference potential -/

/-- Assumption 2 (`assump:positivity`): `m₀, m_T ∈ C¹([0,1])`, positive on `[0,1]`, with
integral `1`. -/
structure HypothesisData (m₀ mT : ℝ → ℝ) : Prop where
  contDiffOn_initial : ContDiffOn ℝ 1 m₀ (Icc (0 : ℝ) 1)
  contDiffOn_terminal : ContDiffOn ℝ 1 mT (Icc (0 : ℝ) 1)
  initial_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < m₀ x
  terminal_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < mT x
  initial_mass : ∫ x in (0 : ℝ)..1, m₀ x = 1
  terminal_mass : ∫ x in (0 : ℝ)..1, mT x = 1

/-- The reference potential (`defining phi^0`). It divides by `T`: every theorem assumes
`0 < T`. -/
def phi0 (T : ℝ) (m₀ mT : ℝ → ℝ) (z : SpaceTime) : ℝ :=
  (T - z.1) / T * (∫ y in (0 : ℝ)..z.2, m₀ y) + z.1 / T * ∫ y in (0 : ℝ)..z.2, mT y

/-! ## 4. Classical solutions -/

/-- A classical solution of Problem 1 (`main problem`): `(u,m) ∈ C²(Ω̄) × C¹(Ω̄)`, `m ≥ 0`, the
two equations at every point of `Ω`, the planning conditions at `t = 0` and `t = T`, and zero
flux on the lateral sides. The transport equation asks for the `x`-derivative of the flux
`m D_pH(x,u_x)` to exist, with a witness, so that no derivative is `0` by default. -/
structure IsClassicalMFP (T : ℝ) (H DpH : ℝ → ℝ → ℝ) (m₀ mT : ℝ → ℝ)
    (u m : SpaceTime → ℝ) : Prop where
  contDiffOn_u : ContDiffOn ℝ 2 u (closedRect T)
  contDiffOn_m : ContDiffOn ℝ 1 m (closedRect T)
  nonneg : ∀ z ∈ closedRect T, 0 ≤ m z
  hamilton_jacobi : ∀ z ∈ openRect T,
    -(partialT T u z) + H z.2 (partialX T u z) = ∫ y in (0 : ℝ)..z.2, m (z.1, y)
  transport : ∀ z ∈ openRect T, ∃ b : ℝ,
    HasDerivAt (fun y : ℝ => m (z.1, y) * DpH y (partialX T u (z.1, y))) b z.2 ∧
      partialT T m z - b = 0
  initial : ∀ x ∈ Icc (0 : ℝ) 1, m (0, x) = m₀ x
  terminal : ∀ x ∈ Icc (0 : ℝ) 1, m (T, x) = mT x
  zero_flux : ∀ t ∈ Ioo (0 : ℝ) T,
    m (t, 0) * DpH 0 (partialX T u (t, 0)) = 0 ∧ m (t, 1) * DpH 1 (partialX T u (t, 1)) = 0

/-- A classical solution of Problem 2 (`associated problem`) with `φ_x > 0`: `φ ∈ C²(Ω̄)`,
`φ_x > 0` on the closed rectangle, the equation
`(F_j(x,-φ_t,φ_x))_t - (F_m(x,-φ_t,φ_x))_x - φ_x = 0` at every point of `Ω`, and `φ = φ⁰` on
`∂Ω`. The two derivatives in the equation are asked to exist, with witnesses `a` and `b`. The
positivity is part of the definition because `F_j`, `F_m` are meaningless at `φ_x = 0`. -/
structure IsClassicalPotential (T : ℝ) (H : ℝ → ℝ → ℝ) (m₀ mT : ℝ → ℝ)
    (φ : SpaceTime → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 2 φ (closedRect T)
  partialX_pos : ∀ z ∈ closedRect T, 0 < partialX T φ z
  equation : ∀ z ∈ openRect T, ∃ a b : ℝ,
    HasDerivAt (fun s : ℝ => FjAlong T H φ (s, z.2)) a z.1 ∧
      HasDerivAt (fun y : ℝ => FmAlong T H φ (z.1, y)) b z.2 ∧
      a - b - partialX T φ z = 0
  boundary : ∀ z ∈ boundaryRect T, φ z = phi0 T m₀ mT z

/-- The value function reconstructed from a potential (`solutions`):
`u(t,x) = -∫₀ˣ F_j(y,-φ_t(t,y),φ_x(t,y)) dy - ∫₀ᵗ F_m(0,-φ_t(s,0),φ_x(s,0)) ds`. -/
def reconstructU (T : ℝ) (H : ℝ → ℝ → ℝ) (φ : SpaceTime → ℝ) (z : SpaceTime) : ℝ :=
  -(∫ y in (0 : ℝ)..z.2, FjAlong T H φ (z.1, y)) - ∫ s in (0 : ℝ)..z.1, FmAlong T H φ (s, 0)

/-! ## 5. Bounded variation on the rectangle and weak solutions -/

/-- `∫ f dν` for a signed measure, through its Jordan decomposition. Below `f` is bounded and
continuous on the rectangle that carries the finite measure `ν`, so both integrals are honest. -/
def integralSigned (ν : SignedMeasure SpaceTime) (f : SpaceTime → ℝ) : ℝ :=
  (∫ z, f z ∂(ν.toJordanDecomposition.posPart)) - ∫ z, f z ∂(ν.toJordanDecomposition.negPart)

/-- `φ ∈ BV(Ω)` (`BV_functions`), with its derivative data as witnesses: `μt = D_tφ` and
`μx = D_xφ` are finite signed measures carried by the open rectangle, and `φ0`, `φT`, `φL`,
`φR` are the traces of `φ` on the sides `t = 0`, `t = T`, `x = 0`, `x = 1`. The two identities
are the Gauss–Green formula of Theorem 3.5 (`thm:Gauss--Green-bv`) for the rectangle, tested
against `C¹(ℝ²)` functions as there; they determine the measures, and the traces up to null
sets. A `SignedMeasure` is finite by construction. -/
structure IsBVRect (T : ℝ) (φ : SpaceTime → ℝ) (μt μx : SignedMeasure SpaceTime)
    (φ0 φT φL φR : ℝ → ℝ) : Prop where
  integrable : IntegrableOn φ (openRect T)
  carried_t : ∀ A : Set SpaceTime, MeasurableSet A → Disjoint A (openRect T) → μt A = 0
  carried_x : ∀ A : Set SpaceTime, MeasurableSet A → Disjoint A (openRect T) → μx A = 0
  integrable_initial : IntegrableOn φ0 (Ioo (0 : ℝ) 1)
  integrable_terminal : IntegrableOn φT (Ioo (0 : ℝ) 1)
  integrable_left : IntegrableOn φL (Ioo (0 : ℝ) T)
  integrable_right : IntegrableOn φR (Ioo (0 : ℝ) T)
  green_t : ∀ ζ : SpaceTime → ℝ, ContDiff ℝ 1 ζ →
    (∫ z in openRect T, φ z * fderiv ℝ ζ z ((1 : ℝ), (0 : ℝ))) =
      -(integralSigned μt ζ) + (∫ x in (0 : ℝ)..1, φT x * ζ (T, x))
        - ∫ x in (0 : ℝ)..1, φ0 x * ζ (0, x)
  green_x : ∀ ζ : SpaceTime → ℝ, ContDiff ℝ 1 ζ →
    (∫ z in openRect T, φ z * fderiv ℝ ζ z ((0 : ℝ), (1 : ℝ))) =
      -(integralSigned μx ζ) + (∫ t in (0 : ℝ)..T, φR t * ζ (t, 1))
        - ∫ t in (0 : ℝ)..T, φL t * ζ (t, 0)

/-- An admissible test function of Definition 1.4: `η ∈ C¹(Ω̄)`, `η_x > 0` on the closed
rectangle, `η = φ⁰` on `∂Ω`. The class is not empty: under Assumption 2, `φ⁰` belongs to it. -/
structure IsTestPotential (T : ℝ) (m₀ mT : ℝ → ℝ) (η : SpaceTime → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 η (closedRect T)
  partialX_pos : ∀ z ∈ closedRect T, 0 < partialX T η z
  boundary : ∀ z ∈ boundaryRect T, η z = phi0 T m₀ mT z

/-- A weak solution of Problem 2 (Definition 1.4, `def:weak_solution`). `φ ∈ BV(Ω)`; `D_xφ ≥ 0`;
the traces at `t = 0` and `t = T` are those of `φ⁰` (they are passed as the trace witnesses);
the trace at `x = 0` is `≥ 0` and the trace at `x = 1` is `≤ 1`; and Minty's variational
inequality holds for every admissible test function. Under Assumption 1 every integrand is
continuous on the closed rectangle, so no integral is `0` by default. -/
def IsWeakSolution (T : ℝ) (H : ℝ → ℝ → ℝ) (m₀ mT : ℝ → ℝ) (φ : SpaceTime → ℝ) : Prop :=
  ∃ (μt μx : SignedMeasure SpaceTime) (φL φR : ℝ → ℝ),
    IsBVRect T φ μt μx (fun x => phi0 T m₀ mT (0, x)) (fun x => phi0 T m₀ mT (T, x)) φL φR ∧
    (∀ A : Set SpaceTime, MeasurableSet A → 0 ≤ μx A) ∧
    (∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), 0 ≤ φL t) ∧
    (∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), φR t ≤ 1) ∧
    ∀ η : SpaceTime → ℝ, IsTestPotential T m₀ mT η →
      0 ≤ (∫ z in openRect T,
            (-(FjAlong T H η z) * partialT T η z + FmAlong T H η z * partialX T η z
              + η z * partialX T η z))
          - (integralSigned μt (fun z => -(FjAlong T H η z))
              + integralSigned μx (fun z => FmAlong T H η z)
              + integralSigned μx η
              + lagrangian H 0 0 * (∫ t in (0 : ℝ)..T, φL t)
              + (lagrangian H 1 0 + 1) * ∫ t in (0 : ℝ)..T, (1 - φR t))

/-! ## 6. Growth assumptions -/

/-- Assumption 3 (`assump:L-growth`): `|D_vL(x,v)| ≤ c |v|^(l-1) + c`, with `c > 0`, `l > 1`. -/
structure HypothesisLGrowth (H : ℝ → ℝ → ℝ) where
  c : ℝ
  l : ℝ
  c_pos : 0 < c
  one_lt_l : 1 < l
  bound : ∀ x ∈ Icc (0 : ℝ) 1, ∀ v : ℝ, |DvL H x v| ≤ c * |v| ^ (l - 1) + c

/-- Assumption 4 (`assump:low_bnd_L`): `L(x,v) ≥ |v|^κ / c - c`, with `c > 0`, `κ > 1`. Its
constant `c` is its own, not that of Assumption 3. -/
structure HypothesisLLowerBound (H : ℝ → ℝ → ℝ) where
  c : ℝ
  κ : ℝ
  c_pos : 0 < c
  one_lt_κ : 1 < κ
  bound : ∀ x ∈ Icc (0 : ℝ) 1, ∀ v : ℝ, |v| ^ κ / c - c ≤ lagrangian H x v

/-! ## 7. The data of the stationary example -/

/-- The Hamiltonian of the stationary instance of Example 2.5. -/
def exampleH (x p : ℝ) : ℝ := p ^ 2 / 2 + (8 - 3 * x) * x / 5

/-- The density of the stationary instance of Example 2.5. -/
def exampleDensity (x : ℝ) : ℝ := 8 / 5 - 6 / 5 * x

/-! ## 8. The target theorems -/

/-- Paper Theorem 1.2 (`uniq. assoc. prob.`): under Assumptions 1 and 2, two classical
solutions of the associated problem with `φ_x > 0` agree on the closed rectangle. -/
theorem Theorems.uniqueness_associated (T : ℝ) (hT : 0 < T) (H DpH : ℝ → ℝ → ℝ)
    (m₀ mT : ℝ → ℝ) (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (φ₁ φ₂ : SpaceTime → ℝ)
    (h₁ : IsClassicalPotential T H m₀ mT φ₁) (h₂ : IsClassicalPotential T H m₀ mT φ₂) :
    EqOn φ₁ φ₂ (closedRect T) := by
  sorry

/-- Paper Corollary 1.3 (`uniq. main prob.`): under Assumptions 1 and 2, two classical
solutions of the ranking problem with positive densities have the same density, and their
value functions differ by a constant. -/
theorem Theorems.uniqueness_mfp (T : ℝ) (hT : 0 < T) (H DpH : ℝ → ℝ → ℝ)
    (m₀ mT : ℝ → ℝ) (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (u₁ m₁ u₂ m₂ : SpaceTime → ℝ)
    (h₁ : IsClassicalMFP T H DpH m₀ mT u₁ m₁) (h₂ : IsClassicalMFP T H DpH m₀ mT u₂ m₂)
    (hpos₁ : ∀ z ∈ closedRect T, 0 < m₁ z) (hpos₂ : ∀ z ∈ closedRect T, 0 < m₂ z) :
    EqOn m₁ m₂ (closedRect T) ∧ ∃ c : ℝ, ∀ z ∈ closedRect T, u₁ z = u₂ z + c := by
  sorry

/-- Paper Lemma 2.4 (i) (`Linking Lemma`): under Assumptions 1 and 2, a classical solution `φ`
of the associated problem with `φ_x > 0` gives the classical solution `(u, m)` of the ranking
problem with `m = φ_x` and `u` reconstructed from `φ`. -/
theorem Theorems.linking_potential_to_mfp (T : ℝ) (hT : 0 < T) (H DpH : ℝ → ℝ → ℝ)
    (m₀ mT : ℝ → ℝ) (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (φ : SpaceTime → ℝ) (hφ : IsClassicalPotential T H m₀ mT φ) :
    IsClassicalMFP T H DpH m₀ mT (reconstructU T H φ) (partialX T φ) := by
  sorry

/-- Paper Lemma 2.4 (ii) (`Linking Lemma`): under Assumptions 1 and 2, a classical solution
`(u, m)` of the ranking problem with `m > 0` and `u(0,0) = 0` comes from a classical solution
`φ` of the associated problem, with `m = φ_x` and `u` reconstructed from `φ`. -/
theorem Theorems.linking_mfp_to_potential (T : ℝ) (hT : 0 < T) (H DpH : ℝ → ℝ → ℝ)
    (m₀ mT : ℝ → ℝ) (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (u m : SpaceTime → ℝ) (h : IsClassicalMFP T H DpH m₀ mT u m)
    (hpos : ∀ z ∈ closedRect T, 0 < m z) (hnorm : u (0, 0) = 0) :
    ∃ φ : SpaceTime → ℝ, IsClassicalPotential T H m₀ mT φ ∧
      (∀ z ∈ closedRect T, m z = partialX T φ z) ∧
      ∀ z ∈ closedRect T, u z = reconstructU T H φ z := by
  sorry

/-- Paper Example 2.5 (`ex:smooth_construction`), its stationary instance, with `T = 1`: for
`H(x,p) = p²/2 + (8-3x)x/5` and `m₀ = m_T = 8/5 - 6x/5`, Assumptions 1 and 2 hold and
`φ(t,x) = (8-3x)x/5` is a classical solution of the associated problem. It shows that the
hypotheses of Theorem 1.2 and of Lemma 2.4 (i) can be met. -/
theorem Theorems.example_stationary :
    HypothesisH exampleH (fun _ p => p) ∧ HypothesisData exampleDensity exampleDensity ∧
      IsClassicalPotential 1 exampleH exampleDensity exampleDensity
        (fun z => (8 - 3 * z.2) * z.2 / 5) := by
  sorry

/-- Paper Theorem 1.6 (`Existence theorem`): under Assumptions 1 to 4 the associated problem
has a weak solution in the sense of Definition 1.4. -/
theorem Theorems.existence_weak (T : ℝ) (hT : 0 < T) (H DpH : ℝ → ℝ → ℝ)
    (m₀ mT : ℝ → ℝ) (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hgrowth : HypothesisLGrowth H) (hlower : HypothesisLLowerBound H) :
    ∃ φ : SpaceTime → ℝ, IsWeakSolution T H m₀ mT φ := by
  sorry

end RankingMFPChallenge
end
