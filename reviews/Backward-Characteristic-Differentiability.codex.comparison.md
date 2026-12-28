# Fidelity comparison (codex)

## Source premises and quantifiers

Source checked directly in `literature/books/Tran2021/` (the shared literature copy), with bibliography key `tranHamiltonJacobiEquationsTheory2021`. This reconstruction precedes reading the Lean and challenge.

`chapter-weakkam.tex:17–29`: throughout the chapter H is C^2 on T^n x R^n, and some theta>0 bounds its momentum Hessian below by theta I and above by theta^{-1} I, uniformly in position and momentum. L is its Legendre transform, C^2 with analogous bounds. We work at P=0, c=Hbar(0), with periodic Lipschitz functions, represented on R^n when convenient.

Theorem 7.6 (`chapter-weakkam.tex:215–280`): for every Lipschitz periodic solution v of H(x,Dv)=c, every starting point x, and every C^1 backward characteristic xi with xi(0)=x calibrated on all t2<t1<=0, v is differentiable at xi(t) for every strictly negative t, with Dv(xi(t))=D_v L(xi(t),xi'(t)). Time 0 is deliberately excluded. There is no new existential constant. Both the differentiability assertion and the gradient identity are conclusions.


## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Meaning / source correspondence |
|---|---|---|
| `n : ℕ` | standing | Finite Euclidean dimension; periodic lifts use the same dimension. The zero-dimensional case is checked below. |
| `θ : ℝ` | standing | The uniform convexity parameter in Chapter 7. |
| `L : Euc n → Euc n → ℝ` | standing | The corresponding periodic Lagrangian, with position first and velocity second. |
| `hL : IsPeriodicTonelli L θ` | standing | The Lagrangian form of the chapter assumptions; all five fields are expanded below. |
| `hL.theta_pos : 0 < θ` | standing | Strict positivity, so the reciprocal is genuine. |
| `hL.periodic : ∀ v, IsPeriodic (L · v)` | standing | Every velocity v; position periodicity, not velocity periodicity. |
| `hL.contDiff` | standing | Joint C² regularity of L in position and velocity. |
| `hL.hess_lower : ∀ y v w, θ * ‖w‖² ≤ D²ᵥᵥL(y,v)[w,w]` | standing | Every position, velocity and direction; genuine Hessian by C². |
| `hL.hess_upper : ∀ y v w, D²ᵥᵥL(y,v)[w,w] ≤ θ⁻¹ * ‖w‖²` | standing | The matching uniform upper bound. |
| `IsPeriodic` lattice vector `k : Fin n → ℤ` | standing | Every integer translation. |
| `IsPeriodic` point `x : Euc n` | standing | Every point of the periodic lift. |
| `hamOfTonelli` internal position `y` | standing | Every spatial point. |
| `hamOfTonelli` internal momentum `p` | standing | Every momentum. |
| `velOfMom` internal witness `v` | standing | The unique solution of DᵥL(y,v)=p under hL; no extra premise. |
| `DvL` internal position `x` | typing | Fixes the first argument of L. |
| `DvL` internal velocity `v` | typing | Evaluation point of the Euclidean gradient of L(x,·). |
| `c : ℝ` | source | The level of the supplied cell solution, necessarily Hbar(0). |
| `u : Euc n → ℝ` | source | The periodic cell solution. |
| `hu_cont : Continuous u` | source | Continuity, implied by the source Lipschitz condition and made explicit here. |
| `hu_per : IsPeriodic u` | standing | Torus function represented by a periodic lift. |
| `hu : IsCellSolution H 0 c u` | source | Both inequalities for the cell problem at P=0. |
| Cell momentum parameter `p=0` | source | The theorem expressly fixes P=0. |
| `ξ : ℝ → Euc n` | source | Any lift of a backward characteristic; ξ(0) is its starting point. |
| `hξ : ContDiffOn ℝ 1 ξ (Iic 0)` | source | C¹ on the whole backward half-line, including one-sided regularity at zero. |
| `hcal : IsCalibratedOn L c u ξ (Iic 0)` | source | The identity char for every backward subinterval, with finite action. |
| `t : ℝ` | source | Every negative time, not an existential selected time. |
| `ht : t < 0` | source | Strictly negative, as printed. |
| Viscosity test point `x` | source | Every spatial test point. |
| Viscosity domain hypothesis `x ∈ Ω` | source | Tests occur only on the PDE domain. |
| Viscosity upper test slope `p` | source | Every Euclidean slope. |
| Upper test hypothesis `p ∈ frechetSuperdiffWithin Ω u x` | source | The source upper Fréchet differential; H(x,p)-c ≤ 0 is required. |
| Superdifferential tolerance `ε : ℝ` | typing | Every real error tolerance. |
| Superdifferential hypothesis `0 < ε` | typing | Positive tolerance in the equivalent epsilon definition of limsup. |
| Superdifferential nearby point `z`, eventually in `𝓝[Ω] x` | typing | u(z) ≤ u(x)+p·(z-x)+ε‖z-x‖; on open Ω this is precisely the ambient test. |
| Viscosity lower test slope `p` | source | Every Euclidean slope. |
| Lower test hypothesis `p ∈ frechetSubdiffWithin Ω u x` | source | The source lower Fréchet differential; H(x,p)-c ≥ 0 is required. |
| Subdifferential tolerance `ε : ℝ` | typing | Every real error tolerance. |
| Subdifferential hypothesis `0 < ε` | typing | Positive tolerance in the equivalent epsilon definition of liminf. |
| Subdifferential nearby point `z`, eventually in `𝓝[Ω] x` | typing | u(x)+p·(z-x)-ε‖z-x‖ ≤ u(z). |
| Calibration time `s₁ : ℝ` | source | Every first time. |
| Calibration membership `s₁ ∈ I` | source | First time lies in the calibration interval. |
| Calibration time `s₂ : ℝ` | source | Every second time. |
| Calibration membership `s₂ ∈ I` | source | Second time lies in the calibration interval. |
| Calibration ordering `s₁ ≤ s₂` | source | The source uses strict ordering; equality gives the tautological zero-length identity. |
| Calibration interval inclusion `[s₁,s₂] ⊆ I` | ruled (docs/SPEC_CHANGES.md, 13 December 2026, IsCalibratedOn) | Makes the source interval convention explicit and excludes sets with gaps. |
| Calibration `AbsolutelyContinuousOnInterval γ s₁ s₂` | ruled (docs/SPEC_CHANGES.md, 13 December 2026, IsCalibratedOn) | The source action class; automatic for the C¹ paths used in the theorems. |
| Calibration `IntervalIntegrable (L(γ, derivWithin γ I))` | standing | Finite action on each compact interval; no nonintegrable integral assigned zero. |
| Calibration increment/action equality | source | u(γ(s₂))-u(γ(s₁)) equals the integral of L+c, with this sign and orientation. |
| Action integration variable `s : ℝ` | typing | Lebesgue integration in time; endpoints have measure zero. |

## Comparison and truth check

`Challenges/PDEBase/Control/AubryLagrangian.lean:61–70` reproduces the Statement and Theorem 7.6's two conclusions. The omitted name for the starting point is simply x=ξ(0), not a restriction to a preferred vertex. The global definition of ξ imposes no condition on positive times. At t<0, within-half-line and ordinary derivatives agree.

Replacing source Lipschitz regularity by continuity plus periodicity and the viscosity equation is harmless here: Tonelli duality gives a uniformly coercive H; coercive upper-test bounds give a uniform local Lipschitz constant for u, and hence global Lipschitz regularity of its periodic lift. Uniqueness of the periodic cell constant forces c=Hbar(0). This is also the representation of the critical level explicitly recorded in owner decision 2 of `docs/proposals/TRAN-CH7-STATEMENTS.md:879–884`. The separate continuity hypothesis matters because `IsCellSolution` itself contains only the two test inequalities.

For a direct proof take the finite interval [2t,0]. Since t<0, the target time lies in its interior. The source calibration and C¹ regularity restrict to that interval. Domination for u and endpoint variations on the two sides give touching upper/lower C¹ functions with common gradient DᵥL(ξ(t),ξ′(t)); the squeeze proves differentiability. This proves the exact source result, not a weaker Euler–Lagrange assertion. It also explains why time zero has not been included. No constant or curve is existentially selected in the conclusion; the result holds for the already supplied arbitrary characteristic.

The definition closure was checked in `lean/PDEBase/Spec/Control/PeriodicTonelli.lean:46,107,114`, `lean/PDEBase/Spec/Control/Action.lean:41`, `lean/AnalysisBase/Spec/Domains/Torus.lean:27`, and `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:49–115`. `velOfMom` does use `Classical.choose` and otherwise returns zero. Here neither ambiguity nor fallback survives: for each y,p the strongly convex coercive function v↦L(y,v)-p·v has a unique minimizer; its derivative vanishes, giving DᵥL=p. This is also the content of `existsUnique_DvL_eq` and its inverse identities in `lean/PDEBase/Control/MinimizerRegularity.lean:150–231`. The Hessian is invertible, so the inverse map is C¹, H is C², and its momentum Hessian is the inverse of L's velocity Hessian, with the same reciprocal bounds. This proves that choosing the Lagrangian assumptions instead of the Hamiltonian assumptions loses no source case. The sign p·v-L is correct.

Periodicity makes changing a lifted curve by a fixed integer vector harmless: velocity and action are unchanged, as are u and its gradient. Every interval curve on the torus has such a lift. The zero-dimensional case is harmless: all paths and functions on the spatial singleton are constant, gradients vanish, and a nondegenerate calibrated interval forces L(0,0)+c=0. No infinite-dimensional or scalar-field generalization is being made.
## Vacuity and default values

The kinetic model L(v)=|v|²/2, θ=1, c=0, u constant and ξ constant satisfies every premise and gives both gradients zero. This supplies valid nonvacuity independently of the note's extra potential example. That extra sentence should not be used as an existence argument without checking the critical value: for L=|v|²/2-V with a nonzero nonnegative periodic V, the cell constant is max V, not zero. The audited Statement is conditional on an actual cell solution and does not make that mistake.

The Hessian and inverse-map guards have been checked above. Action integrability is explicit and also follows on compact backward intervals from C¹ regularity. At the evaluated t, velocity exists ordinarily. Differentiability of u is a separate conjunct, so zero-valued `gradient` at a nondifferentiability point cannot satisfy the full conclusion. Half-line endpoint values in integrals are irrelevant. No hidden bundle assumes the gradient formula.

Verdict: PASS
The current theorem faithfully states differentiability and the Legendre gradient identity for every strictly negative time along every backward characteristic of a periodic cell solution.

## Mechanical warnings and scope

Ran `mfg.py coherence` without `--write`. It printed no argument-free-Prop warning for this statement (indeed no `warning:` line), but reported the existing out-of-date `docs/ledger.csv` and 367 upstream declarations without notes project-wide. Those are not passing build results. The actual Spec bodies and challenge text above were inspected as well: their predicates have data parameters and no fixed, unproved proposition is smuggled into a hypothesis. No records or generated files were changed. This is a fidelity audit of statements, not a claim that the open targets have proofs; no build or kernel replay was performed.

The four listed traps about compact support on restricted measures, the dual of L-infinity, vector-valued compactness and weak compactness of bounded L-one families are not used here. The vector space is explicitly finite-dimensional real Euclidean space.

Form validation: `mfg.py audit-form` is run on this report with the other five comparisons. No other system's comparison was read.
