/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-! # Challenge: first-order time-dependent mean-field games with Neumann conditions on a box

Standalone target statements for Gomes–Ricciardi,
*Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions*, the rectangular
theorem `thm:mainalt` (`final_version.tex` 2410–2417): existence of a weak solution `(u,m)` of
Problem `problem_mfg` on a box, and uniqueness of `m` (and of `u` on `{m > 0}`).

The statements were drafted on 15 November 2026 from the paper's source, with the design recorded
in `docs/drafts/GomesRicciardi2026/DESIGN.md`. The owner accepted every design choice on
24 November 2026 (`docs/GR_GU_QUESTIONS.md`, questions 1–8 and 20); the vault notes in
`vault/Papers/GomesRicciardi2026/` record each difference from the paper. Preserve these
definitions and statements when filling the two proof holes.

The domain is the box `Ω = ∏ (a i, b i)`, the cylinder is `Q_T = (0,T) × Ω`, the value function is
a function of bounded variation in the anisotropic form (finite time-derivative measure, integrable
spatial gradient) with its traces at `t = 0`, `t = T` and on the lateral boundary given as witnesses
tied to `u` by Green identities. Line numbers refer to `final_version.tex`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff

namespace GomesRicciardiChallenge

/-- Coordinate space `ℝ^N`. Its Mathlib norm is the supremum norm, which is never used for a
quantity of the paper: the paper's `|p|` is `vnorm` below. -/
abbrev Point (N : ℕ) := Fin N → ℝ

/-- Space-time `ℝ × ℝ^N`, time first. Functions of `(t,x)` are uncurried, so `volume` on the
product is the measure and `fderiv` gives the time and space derivatives. -/
abbrev SpaceTime (N : ℕ) := ℝ × Point N

variable {N : ℕ}

scoped infixl:72 " ⬝ " => dotProduct

/-- The Euclidean norm `|p|` of the paper (e.g. 614, 706). Not `‖p‖`, the supremum norm. -/
def vnorm (p : Point N) : ℝ := Real.sqrt (p ⬝ p)

/-- The linear functional `w ↦ q ⬝ w`, used to say "`q` is the gradient in `p`". -/
def dotFunctional (q : Point N) : Point N →L[ℝ] ℝ :=
  ∑ i, q i • ContinuousLinearMap.proj i

/-! ## 1. The box, the cylinder and the lateral boundary (376–379, 535–538, 2342) -/

section Geometry

variable (a b : Point N) (T : ℝ)

/-- The open box `Ω = ∏ (a i, b i)` (`item10`, 2342). -/
def boxOpen : Set (Point N) := Set.pi univ fun i => Ioo (a i) (b i)

/-- The closed box `Ω̄`. -/
def boxClosed : Set (Point N) := Set.pi univ fun i => Icc (a i) (b i)

/-- Lebesgue measure on `Ω` (the measure of `∫_Ω … dx`). -/
abbrev boxMeasure : Measure (Point N) := volume.restrict (boxOpen a b)

/-- The open cylinder `(0,T) × Ω`; the integrals `∫∫ … dx dt` of the paper are over it
(the paper writes `Q_T = [0,T] × Ω`, which differs by a null set). -/
def cylinder : Set (SpaceTime N) := Ioo 0 T ×ˢ boxOpen a b

/-- The closed cylinder `[0,T] × Ω̄`. -/
def closedCylinder : Set (SpaceTime N) := Icc 0 T ×ˢ boxClosed a b

abbrev cylMeasure : Measure (SpaceTime N) := volume.restrict (cylinder a b T)

/-- The lateral boundary `[0,T] × ∂Ω`, as a set (where `j` lives, 379, 609). -/
def lateralSet : Set (SpaceTime N) := Icc 0 T ×ˢ (boxClosed a b \ boxOpen a b)

/-- The measure of one face `{x_i = c}` of the box: Lebesgue measure on the open `(N-1)`-box
spanned by the other coordinates, a Dirac mass in coordinate `i`. -/
def faceMeasure (i : Fin N) (c : ℝ) : Measure (Point N) :=
  Measure.pi fun j => if j = i then Measure.dirac c else volume.restrict (Ioo (a j) (b j))

/-- The surface measure of `∂Ω`: the sum over the `2N` faces. Two faces meet in a set of
surface measure zero, so this is `𝓗^{N-1}` restricted to `∂Ω` (the identification is a theorem,
not part of the statement). -/
def surfaceMeasure : Measure (Point N) :=
  ∑ i, (faceMeasure a b i (a i) + faceMeasure a b i (b i))

/-- `dt ⊗ dσ` on `(0,T) × ∂Ω`: the measure of `∫_0^T ∫_{∂Ω} … dx dt` (471, 491, 497, 814). -/
def lateralMeasure : Measure (SpaceTime N) :=
  (volume.restrict (Ioo 0 T)).prod (surfaceMeasure a b)

/-- `dt ⊗ dσ` on the single face `{x_i = b i}` (`true`) or `{x_i = a i}` (`false`). The outward
normal is `+e_i` on the first and `-e_i` on the second; this is how `ν` enters. -/
def lateralFaceMeasure (i : Fin N) (upper : Bool) : Measure (SpaceTime N) :=
  (volume.restrict (Ioo 0 T)).prod (faceMeasure a b i (if upper then b i else a i))

end Geometry

/-! ## 2. Test functions and the anisotropic BV class (780, 789–795, 1301–1313) -/

section Tests

/-- A `C¹` test function on space-time (the paper's `C¹(Q̄_T)`, as restrictions of `C¹`
functions of `ℝ × ℝ^N`). -/
structure TestC1 (N : ℕ) where
  toFun : SpaceTime N → ℝ
  smooth : ContDiff ℝ 1 toFun

/-- `∂_t φ`. -/
def TestC1.timeDeriv (φ : TestC1 N) (z : SpaceTime N) : ℝ := fderiv ℝ φ.toFun z (1, 0)

/-- `∂_{x_i} φ`. -/
def TestC1.spaceDeriv (φ : TestC1 N) (i : Fin N) (z : SpaceTime N) : ℝ :=
  fderiv ℝ φ.toFun z (0, Pi.single i 1)

/-- The test class `C_c^{1,0}((0,T] × Ω̄)` of 789–791: continuous, `C¹` in time with continuous
time derivative `dt`, vanishing for small times (the support is compact in `(0,T] × Ω̄` because
`Ω̄` is compact). Nonnegativity is imposed where the class is used. -/
structure TestTimeC1 (N : ℕ) where
  toFun : SpaceTime N → ℝ
  dt : SpaceTime N → ℝ
  continuous : Continuous toFun
  continuous_dt : Continuous dt
  hasDerivAt : ∀ (t : ℝ) (x : Point N), HasDerivAt (fun s => toFun (s, x)) (dt (t, x)) t
  vanishes_near_zero : ∃ δ > 0, ∀ t ≤ δ, ∀ x, toFun (t, x) = 0

/-- The test class `W^{1,∞}(Q_T)` with `ξ(T,·) = 0` of 489–492: Lipschitz on the closed cylinder
and zero on its top. Its derivatives are `fderiv`, which is the a.e. gradient by Rademacher's
theorem; the two places where `fderiv` of a nondifferentiable function would be `0` form a null
set of the cylinder, so no integral below changes. -/
structure TestLip (N : ℕ) (a b : Point N) (T : ℝ) where
  toFun : SpaceTime N → ℝ
  lipschitz : ∃ K : ℝ≥0, LipschitzOnWith K toFun (closedCylinder a b T)
  zero_top : ∀ x ∈ boxClosed a b, toFun (T, x) = 0

/-- `∂_t ξ`. -/
def TestLip.timeDeriv {a b : Point N} {T : ℝ} (ξ : TestLip N a b T) (z : SpaceTime N) : ℝ :=
  fderiv ℝ ξ.toFun z (1, 0)

/-- `∇_x ξ`. -/
def TestLip.spaceGrad {a b : Point N} {T : ℝ} (ξ : TestLip N a b T) (z : SpaceTime N) :
    Point N := fun i => fderiv ℝ ξ.toFun z (0, Pi.single i 1)

/-- `∫ f dτ` for a finite signed measure: `∫ f dτ⁺ - ∫ f dτ⁻` (Jordan decomposition). -/
def integralSigned (τ : SignedMeasure (SpaceTime N)) (f : SpaceTime N → ℝ) : ℝ :=
  (∫ z, f z ∂(τ.toJordanDecomposition.posPart)) - ∫ z, f z ∂(τ.toJordanDecomposition.negPart)

/-- `u ∈ BV(Q_T)` with absolutely continuous spatial derivative, in the form the paper uses
(`u ∈ L¹(0,T; W^{1,1}(Ω))` in `cor:strong_grad`, 2012; `u_t` a measure, 800).

Witnesses, all tied to `u` by integration by parts against every `C¹` test, none of which has to
vanish at any face:
* `g` is the spatial gradient `∇u` and `τ` the time derivative `u_t` (a finite signed measure,
  carried by the open cylinder);
* `u0`, `uEnd` are the traces at `t = 0` and `t = T` (the paper's `u(0)`, `u(T)`);
* `uLat` is the lateral trace of `u` on `(0,T) × ∂Ω` (the `u` in `∫∫ j u`, 814).
The traces are unique up to null sets of the respective measures (`DESIGN.md`, section 3). -/
structure IsAnisoBV (a b : Point N) (T : ℝ) (u : SpaceTime N → ℝ) (g : SpaceTime N → Point N)
    (τ : SignedMeasure (SpaceTime N)) (u0 uEnd : Point N → ℝ) (uLat : SpaceTime N → ℝ) :
    Prop where
  integrable_u : Integrable u (cylMeasure a b T)
  integrable_g : ∀ i, Integrable (fun z => g z i) (cylMeasure a b T)
  carried : ∀ A : Set (SpaceTime N), MeasurableSet A → Disjoint A (cylinder a b T) → τ A = 0
  integrable_u0 : Integrable u0 (boxMeasure a b)
  integrable_uEnd : Integrable uEnd (boxMeasure a b)
  integrable_uLat : Integrable uLat (lateralMeasure a b T)
  green_time : ∀ φ : TestC1 N,
    (∫ z, u z * φ.timeDeriv z ∂(cylMeasure a b T)) =
      -(integralSigned τ φ.toFun) + (∫ x, uEnd x * φ.toFun (T, x) ∂(boxMeasure a b))
        - ∫ x, u0 x * φ.toFun (0, x) ∂(boxMeasure a b)
  green_space : ∀ (φ : TestC1 N) (i : Fin N),
    (∫ z, (u z * φ.spaceDeriv i z + g z i * φ.toFun z) ∂(cylMeasure a b T)) =
      (∫ z, uLat z * φ.toFun z ∂(lateralFaceMeasure a b T i true))
        - ∫ z, uLat z * φ.toFun z ∂(lateralFaceMeasure a b T i false)

/-- `u_t^{ac}`: the density of the absolutely continuous part of `u_t` (800), by Mathlib's
Lebesgue decomposition with respect to Lebesgue measure. Defined up to null sets. -/
def timeDerivAC (τ : SignedMeasure (SpaceTime N)) : SpaceTime N → ℝ :=
  τ.rnDeriv (volume : Measure (SpaceTime N))

end Tests

/-! ## 3. The data and the hypotheses (376–379, 604–621, 695–710, 742–762, 2339–2348) -/

section Hypotheses

/-- The Legendre transform `H*(x,p*) = sup_p {p ⬝ p* - H(x,p)}` in the second variable (458).
It is real-valued under the growth assumption `item2`, which makes the supremum bounded; where
it were unbounded `⨆` would give `0`, so the hypotheses below are what keep it meaningful. -/
def Hstar (H : Point N → Point N → ℝ) (x p : Point N) : ℝ := ⨆ q : Point N, (q ⬝ p - H x q)

/-- The gradient of `u_T` (a function on `Ω̄`), at the points of the open box where it is used. -/
def gradField (uT : Point N → ℝ) (x : Point N) : Point N :=
  fun i => fderiv ℝ uT x (Pi.single i 1)

/-- The standing assumptions: bounded nondegenerate box, `T > 0`, `N ≥ 1`, and the regularity of
the data (`item1`, 607–609, with the closure conventions of `DESIGN.md`, question 4),
`item2` (610–615) and `item3` (616–619) of Assumption `hp`, with exponents `q, r > 1` and the
constant `C`.

`Hp` is the gradient of `H` in `p` (a witness tied to `H` by `HasFDerivAt`, at every point of
the open box). `f` is a function of three arguments; only `m > 0` is covered by the assumptions,
and its value at `m = 0` is pinned down by right-continuity (`DESIGN.md`, question 5). -/
structure Hypothesis (a b : Point N) (T : ℝ) (H : Point N → Point N → ℝ)
    (Hp : Point N → Point N → Point N) (f : ℝ → Point N → ℝ → ℝ) (m0 : Point N → ℝ)
    (j : SpaceTime N → ℝ) (uT : Point N → ℝ) (q r C : ℝ) : Prop where
  dim_pos : 0 < N
  time_pos : 0 < T
  box_nondeg : ∀ i, a i < b i
  q_gt : 1 < q
  r_gt : 1 < r
  C_pos : 0 < C
  -- item1: nonnegative initial density, `C¹` terminal cost, continuous nonnegative inflow
  m0_continuous : ContinuousOn m0 (boxOpen a b)
  m0_nonneg : ∀ x ∈ boxOpen a b, 0 ≤ m0 x
  uT_c1 : ContDiffOn ℝ 1 uT (boxClosed a b)
  j_continuous : ContinuousOn j (lateralSet a b T)
  j_nonneg : ∀ z ∈ lateralSet a b T, 0 ≤ j z
  -- item2: continuous, strictly convex, differentiable in `p`, `r`-growth
  H_continuous : ContinuousOn (fun xp : Point N × Point N => H xp.1 xp.2)
    (boxOpen a b ×ˢ univ)
  H_strictConvex : ∀ x ∈ boxOpen a b, StrictConvexOn ℝ univ (H x)
  H_deriv : ∀ x ∈ boxOpen a b, ∀ p, HasFDerivAt (H x) (dotFunctional (Hp x p)) p
  H_growth : ∀ x ∈ boxOpen a b, ∀ p,
    C⁻¹ * vnorm p ^ r - C ≤ H x p ∧ H x p ≤ C * (vnorm p ^ r + 1)
  -- item3: continuous, strictly increasing, `(q-1)`-growth, on `m > 0`
  f_continuous : ContinuousOn (fun s : ℝ × Point N × ℝ => f s.1 s.2.1 s.2.2)
    (Icc 0 T ×ˢ boxOpen a b ×ˢ Ioi 0)
  f_strictMono : ∀ t ∈ Icc 0 T, ∀ x ∈ boxOpen a b, StrictMonoOn (f t x) (Ioi 0)
  f_growth : ∀ t ∈ Icc 0 T, ∀ x ∈ boxOpen a b, ∀ m > 0,
    C⁻¹ * m ^ (q - 1) - C ≤ f t x m ∧ f t x m ≤ C * (m ^ (q - 1) + 1)
  -- the value of `f` at the vacuum
  f_vacuum : ∀ t ∈ Icc 0 T, ∀ x ∈ boxOpen a b, Tendsto (f t x) (𝓝[>] 0) (𝓝 (f t x 0))

/-- Assumption `hp3` (742–748): bounded strictly positive initial density and inflow. -/
structure HypothesisPositive (a b : Point N) (T : ℝ) (m0 : Point N → ℝ) (j : SpaceTime N → ℝ)
    (Cd : ℝ) : Prop where
  C_pos : 0 < Cd
  m0_bounds : ∀ x ∈ boxOpen a b, Cd⁻¹ ≤ m0 x ∧ m0 x ≤ Cd
  j_bounds : ∀ z ∈ lateralSet a b T, Cd⁻¹ ≤ j z ∧ j z ≤ Cd

/-- Assumption `hprect` (2339–2348): `H` is even in each momentum coordinate (`item11`). The box
(`item10`) is the setting itself. -/
def HypothesisEven (a b : Point N) (H : Point N → Point N → ℝ) : Prop :=
  ∀ x ∈ boxOpen a b, ∀ (i : Fin N) (p : Point N), H x (Function.update p i (-p i)) = H x p

/-- Items `item6.5` and `item7` of Assumption `hp2` (703–709), kept in the rectangular theorem
(2412): spatial Hölder variation of `H` with subcritical growth in the momentum, and
`r > N (q-1)`. The Euclidean distance is `vnorm (x - y)`. -/
def HypothesisHolder (a b : Point N) (H : Point N → Point N → ℝ) (q r : ℝ) : Prop :=
  (∃ θ ς CH : ℝ, 0 < θ ∧ 0 < ς ∧ ς ≤ 1 ∧ θ * ((N : ℝ) + 1) < r * ς ∧
    ∀ x ∈ boxOpen a b, ∀ y ∈ boxOpen a b, ∀ ξ : Point N,
      |H x ξ - H y ξ| ≤ CH * (1 + vnorm ξ) ^ θ * vnorm (x - y) ^ ς) ∧
  (N : ℝ) * (q - 1) < r

/-- Assumption `hp4` (757–762): `r > Nq / (Nq + q - N)`. -/
def HypothesisUniqueness (N : ℕ) (q r : ℝ) : Prop :=
  (N : ℝ) * q / ((N : ℝ) * q + q - N) < r

end Hypotheses

/-! ## 4. Weak solutions, Definition `defmfg` (779–818) -/

section Solutions

/-- The pairing `⟨m(T), u_T⟩` of the terminal density with the terminal cost, appearing on the
right of `dual_eq` as `∫ m(T,x) u_T dx` (815). The paper defines the distribution `m(T)` through
a normal-trace theorem (974–996); evaluating its formula `defmt` (994) at `ϕ = u_T` and using the
weak equation gives exactly the right side below, which is what `remark35` (1080) records:
`∫∫ w ⬝ ∇u_T + ∫ u_T m₀ + ∫∫ j u_T` (`DESIGN.md`, question 6). -/
def terminalPairing (a b : Point N) (T : ℝ) (m0 : Point N → ℝ) (j : SpaceTime N → ℝ)
    (uT : Point N → ℝ) (w : SpaceTime N → Point N) : ℝ :=
  (∫ z, (w z ⬝ gradField uT z.2) ∂(cylMeasure a b T))
    + (∫ x, uT x * m0 x ∂(boxMeasure a b))
    + ∫ z, j z * uT z.2 ∂(lateralMeasure a b T)

/-- `(u,m)` is a weak solution of Problem `problem_mfg`, Definition `defmfg` (779–818), with the
witnesses `g, τ, u0, uEnd, uLat` of `IsAnisoBV`. `w = -m H_p(x, ∇u)` (809).

Integrability is stated wherever the integral appears, so that no equation holds because Lean's
integral of a nonintegrable function is `0`. Each integrability field is a consequence of the
others and of the growth assumptions (the paper's remark at 819–826); keeping them in the
definition costs the proof an extra step and keeps the statement honest. -/
structure IsWeakSolution (a b : Point N) (T : ℝ) (H : Point N → Point N → ℝ)
    (Hp : Point N → Point N → Point N) (f : ℝ → Point N → ℝ → ℝ) (m0 : Point N → ℝ)
    (j : SpaceTime N → ℝ) (uT : Point N → ℝ)
    (q r : ℝ) (u m : SpaceTime N → ℝ) (g : SpaceTime N → Point N)
    (τ : SignedMeasure (SpaceTime N)) (u0 uEnd : Point N → ℝ) (uLat : SpaceTime N → ℝ) :
    Prop where
  /-- `(u,m) ∈ BV(Q_T) × L^q(Q_T)` (780), with `m ≥ 0` (388). -/
  value_bv : IsAnisoBV a b T u g τ u0 uEnd uLat
  density_lq : MemLp m (ENNReal.ofReal q) (cylMeasure a b T)
  density_nonneg : ∀ᵐ z ∂(cylMeasure a b T), 0 ≤ m z
  /-- Item 4 (810): `(1+m)|∇u|^r ∈ L¹`. -/
  weighted_gradient : Integrable (fun z => (1 + m z) * vnorm (g z) ^ r) (cylMeasure a b T)
  /-- Item 1 (782–795): `-u_t + H(x,∇u) ≤ f(t,x,m)` in the sense of distributions, tested
  against nonnegative `C^{1,0}_c((0,T] × Ω̄)`, and `u(T) = u_T` in the trace sense. -/
  hj_sub : ∀ φ : TestTimeC1 N, (∀ z, 0 ≤ φ.toFun z) →
    Integrable (fun z => H z.2 (g z) * φ.toFun z) (cylMeasure a b T) ∧
    Integrable (fun z => f z.1 z.2 (m z) * φ.toFun z) (cylMeasure a b T) ∧
    (∫ z, (u z * φ.dt z + H z.2 (g z) * φ.toFun z) ∂(cylMeasure a b T)) ≤
      (∫ z, f z.1 z.2 (m z) * φ.toFun z ∂(cylMeasure a b T))
        + ∫ x, uT x * φ.toFun (T, x) ∂(boxMeasure a b)
  terminal_trace : ∀ᵐ x ∂(boxMeasure a b), uEnd x = uT x
  /-- Item 2 (796–800): equality of the a.c. parts a.e. on `{m > 0}`. -/
  hj_eq : ∀ᵐ z ∂(cylMeasure a b T), 0 < m z →
    -(timeDerivAC τ z) + H z.2 (g z) = f z.1 z.2 (m z)
  /-- Item 3 (801–809): the weak transport equation (489–492) with `w = -m H_p(x,∇u)`. -/
  transport : ∀ ξ : TestLip N a b T,
    Integrable (fun z => m z * ξ.timeDeriv z) (cylMeasure a b T) ∧
    Integrable (fun z => (-(m z) • Hp z.2 (g z)) ⬝ ξ.spaceGrad z) (cylMeasure a b T) ∧
    ((∫ z, (m z * ξ.timeDeriv z + (-(m z) • Hp z.2 (g z)) ⬝ ξ.spaceGrad z)
        ∂(cylMeasure a b T))
      + (∫ x, ξ.toFun (0, x) * m0 x ∂(boxMeasure a b))
      + ∫ z, j z * ξ.toFun z ∂(lateralMeasure a b T) = 0)
  /-- Item 5 (811–816), the energy equality `dual_eq`, with `α = f(t,x,m)` and
  `m L(x,w/m) = m H*(x, H_p(x,∇u))` (822–824; at `m = 0` both are `0`). -/
  energy_integrable : Integrable
    (fun z => m z * (Hstar H z.2 (Hp z.2 (g z)) + f z.1 z.2 (m z))) (cylMeasure a b T)
  energy_eq :
    (∫ x, u0 x * m0 x ∂(boxMeasure a b)) + ∫ z, j z * uLat z ∂(lateralMeasure a b T) =
      terminalPairing a b T m0 j uT (fun z => -(m z) • Hp z.2 (g z))
        + ∫ z, m z * (Hstar H z.2 (Hp z.2 (g z)) + f z.1 z.2 (m z)) ∂(cylMeasure a b T)

end Solutions

/-! ## 5. The rectangular theorem `thm:mainalt` (2410–2417) -/

section Theorems

variable (a b : Point N) (T : ℝ) (H : Point N → Point N → ℝ)
  (Hp : Point N → Point N → Point N) (f : ℝ → Point N → ℝ → ℝ)
  (m0 : Point N → ℝ) (j : SpaceTime N → ℝ) (uT : Point N → ℝ) (q r C Cd : ℝ)

/-- Existence of a weak solution `(u,m) ∈ BV × L^q` of Problem `problem_mfg` on a box, under
`hp`, `hp3`, `hp4`, `hprect`, `item6.5`, `item7`. -/
theorem thm_mainalt_existence
    (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd)
    (heven : HypothesisEven a b H)
    (hholder : HypothesisHolder a b H q r)
    (huniq : HypothesisUniqueness N q r) :
    ∃ (u m : SpaceTime N → ℝ) (g : SpaceTime N → Point N) (τ : SignedMeasure (SpaceTime N))
      (u0 uEnd : Point N → ℝ) (uLat : SpaceTime N → ℝ),
      IsWeakSolution a b T H Hp f m0 j uT q r u m g τ u0 uEnd uLat := by
  sorry

/-- Uniqueness: the density is unique a.e., and the value function is unique a.e. on `{m₁ > 0}`
(2414–2416). The witnesses are arbitrary; they are determined by `u` up to null sets. -/
theorem thm_mainalt_uniqueness
    (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd)
    (heven : HypothesisEven a b H)
    (hholder : HypothesisHolder a b H q r)
    (huniq : HypothesisUniqueness N q r)
    {u₁ m₁ u₂ m₂ : SpaceTime N → ℝ} {g₁ g₂ : SpaceTime N → Point N}
    {τ₁ τ₂ : SignedMeasure (SpaceTime N)} {u0₁ uEnd₁ u0₂ uEnd₂ : Point N → ℝ}
    {uLat₁ uLat₂ : SpaceTime N → ℝ}
    (h₁ : IsWeakSolution a b T H Hp f m0 j uT q r u₁ m₁ g₁ τ₁ u0₁ uEnd₁ uLat₁)
    (h₂ : IsWeakSolution a b T H Hp f m0 j uT q r u₂ m₂ g₂ τ₂ u0₂ uEnd₂ uLat₂) :
    m₁ =ᵐ[cylMeasure a b T] m₂ ∧
      ∀ᵐ z ∂(cylMeasure a b T), 0 < m₁ z → u₁ z = u₂ z := by
  sorry

end Theorems

end GomesRicciardiChallenge

end
