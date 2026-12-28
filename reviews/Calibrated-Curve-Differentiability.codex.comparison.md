# Fidelity comparison (codex)

## Source premises and quantifiers

Source checked directly in `literature/books/Tran2021/` (the shared literature copy), with bibliography key `tranHamiltonJacobiEquationsTheory2021`. This reconstruction precedes reading the Lean and challenge.

`chapter-weakkam.tex:17–29`: throughout the chapter H is C^2 on T^n x R^n, and some theta>0 bounds its momentum Hessian below by theta I and above by theta^{-1} I, uniformly in position and momentum. L is its Legendre transform, C^2 with analogous bounds. We work at P=0, c=Hbar(0), with periodic Lipschitz functions, represented on R^n when convenient.

Theorem 7.6 (`chapter-weakkam.tex:226–280`) assumes a Lipschitz solution v of the critical cell problem and any backward characteristic from any x, and concludes differentiability at every xi(t), t<0, with Dv=D_v L there. The proof constructs smooth upper and lower touching functions from path variations on both sides of t. Remark 7.47 (`chapter-weakkam.tex:2069–2097`) also applies this argument to critical subsolutions calibrated on a two-sided line. An arbitrary open interval and critical subsolution version is a consequence requiring its own argument: domination supplies both touching inequalities, calibration supplies equality, and minimizing-curve regularity/first variation identifies the shared gradient. No gradient or differentiability should be assumed in the hypotheses.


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
| `c : ℝ` | ruled (plan.md, section 7, project lemmas; docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 6) | Any level, not only the critical one; independent proof below. |
| `u : Euc n → ℝ` | source | The subsolution to be differentiated. |
| `hu : u ∈ periodicLipschitzSubsolutions H c` | ruled (plan.md, section 7, project lemmas; docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 6) | Subsolution replaces source Theorem 7.6 solution; the proof uses only domination. |
| `γ : ℝ → Euc n` | source | The path along which equality in domination holds. |
| `a : ℝ` | ruled (plan.md, section 7, project lemmas) | Left endpoint of an arbitrary finite interval. |
| `b : ℝ` | ruled (plan.md, section 7, project lemmas) | Right endpoint of that interval. |
| `t : ℝ` | source | Time at which differentiability is asserted. |
| `hγ : ContDiffOn ℝ 1 γ (Icc a b)` | source | Source curves are C¹; no global C¹ extension is required. |
| `hcal : IsCalibratedOn L c u γ (Icc a b)` | ruled (plan.md, section 7, project lemmas; docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 6) | Finite-interval calibration in place of a whole backward characteristic. |
| `ht : t ∈ Ioo a b` | source | Both sides of the time are available for the two touching functions. |
| Subsolution Lipschitz witness `K : NNReal` | source | Some global Lipschitz bound for the periodic function; no prescribed value. |
| Subsolution `LipschitzWith K u` | source | Lipschitz regularity, which implies continuity. |
| Subsolution `IsPeriodic u` | standing | A function on the torus represented by its periodic lift. |
| Subsolution `IsStaticViscositySubsolution univ (H-c) u` | source | The critical/subcritical domination inequality, not a solution hypothesis. |
| Viscosity test point `x` | source | Every spatial test point. |
| Viscosity domain hypothesis `x ∈ Ω` | source | Tests occur only on the PDE domain. |
| Viscosity upper test slope `p` | source | Every Euclidean slope. |
| Upper test hypothesis `p ∈ frechetSuperdiffWithin Ω u x` | source | The source upper Fréchet differential; H(x,p)-c ≤ 0 is required. |
| Superdifferential tolerance `ε : ℝ` | typing | Every real error tolerance. |
| Superdifferential hypothesis `0 < ε` | typing | Positive tolerance in the equivalent epsilon definition of limsup. |
| Superdifferential nearby point `z`, eventually in `𝓝[Ω] x` | typing | u(z) ≤ u(x)+p·(z-x)+ε‖z-x‖; on open Ω this is precisely the ambient test. |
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

## Source against note; note against Lean

`Challenges/PDEBase/Control/AubryLagrangian.lean:45–54` agrees with the complete Statement: Lipschitz periodic subsolution, arbitrary c, C¹ curve on the closed interval, calibration, strictly interior t, and both differentiability and the exact gradient identity. It does not add differentiability to a hypothesis and does not only return a default gradient equality. It is expressly tagged `project-lemma`, and the Fidelity section says there is no printed theorem with this statement. This satisfies the project-lemma ruling, rather than falsely attributing the generalized statement to Theorem 7.6.

The source proof uses [2t,t] and [t,0]. Replacing these by [a,t] and [t,b] preserves both endpoint-variation arguments. The bound a<t<b ensures nonzero interval lengths for any divisions in that proof. Keeping periodicity restricts the auxiliary lemma to the documented torus use, without losing a source case. A finite calibrated arc can occur above the critical level; there is no hidden false premise asserting c is critical.

An independent proof sketch of the project lemma is as follows. A periodic Lipschitz viscosity subsolution of this convex H satisfies domination along paths: smooth it periodically, use convexity to retain H(x,Du_epsilon)≤c+o(1), apply the Fenchel inequality and the classical chain rule, and pass to the uniform limit. Thus the increment of u on any competing arc is at most its action. Calibration makes γ a minimizer between each pair of its points. First variation gives the Euler–Lagrange equation; strong convexity upgrades its continuous momentum to a C¹ velocity locally. On [a,t], perturb the endpoint γ(t) to z by a linear interpolation and define the resulting action plus u(γ(a)). This C¹ function bounds u from above and touches at y=γ(t); integration by parts gives gradient DᵥL(y,γ′(t)). On [t,b], perturb the initial endpoint to z and subtract that action from u(γ(b)). This gives a touching lower bound with the same gradient. Subtracting their common affine approximation squeezes u's error to o(‖z-y‖). This proves differentiability and the asserted gradient equality. The constant c cancels from the first variations, so the argument works at any level and does not assume a cell solution.

The definition closure was checked in `lean/PDEBase/Spec/Control/PeriodicTonelli.lean:46,107,114`, `lean/PDEBase/Spec/Control/Action.lean:41`, `lean/AnalysisBase/Spec/Domains/Torus.lean:27`, and `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:49–115`. `velOfMom` does use `Classical.choose` and otherwise returns zero. Here neither ambiguity nor fallback survives: for each y,p the strongly convex coercive function v↦L(y,v)-p·v has a unique minimizer; its derivative vanishes, giving DᵥL=p. This is also the content of `existsUnique_DvL_eq` and its inverse identities in `lean/PDEBase/Control/MinimizerRegularity.lean:150–231`. The Hessian is invertible, so the inverse map is C¹, H is C², and its momentum Hessian is the inverse of L's velocity Hessian, with the same reciprocal bounds. This proves that choosing the Lagrangian assumptions instead of the Hamiltonian assumptions loses no source case. The sign p·v-L is correct.

Periodicity makes changing a lifted curve by a fixed integer vector harmless: velocity and action are unchanged, as are u and its gradient. Every interval curve on the torus has such a lift. The zero-dimensional case is harmless: all paths and functions on the spatial singleton are constant, gradients vanish, and a nondegenerate calibrated interval forces L(0,0)+c=0. No infinite-dimensional or scalar-field generalization is being made.
## Constants, endpoints, and vacuity

There are no existential constants or chosen gradients in the conclusion: it holds for each supplied L,c,u,γ,a,b,t. The auxiliary touching functions may depend on all those data; no source uniformity requirement is lost. Both gradient terms are meaningful: L is C², γ is C¹ at the interior point, and differentiability of u is explicitly part of the conclusion. The within derivative in calibration equals the ordinary derivative almost everywhere on the interval, so the conclusion's ordinary `deriv γ t` is correct.

For L(v)=|v|²/2, θ=1, u=0, c=0 and any constant γ, all premises hold. The stronger nonconstant test is u(x)=dist(x,Z), L(v)=v²/2, c=1/2 and γ(s)=1/8+s on [0,1/8]. The subsolution condition |u′|≤1 holds in viscosity sense, and calibration reads b-a=(b-a)(1/2+1/2). At interior times u′=DᵥL=1. This shows the arbitrary-level finite-interval extension is substantive and consistent. The interval endpoints must remain excluded: calibrated arcs can end at a corner of u. No assumption forces the class empty.

The calibration integrability/absolute-continuity guards exclude fake zero actions. `θ⁻¹` is not division by zero; the Hessian tests are not default derivatives. The standard real Euclidean dual-gradient identification is appropriate, with no target-space issue. The conclusion remains the full local differentiability result, not merely stationarity of the curve.

Verdict: PASS
This is a correctly labelled, true project lemma with a source-based independent proof sketch, and the current challenge matches its Statement without circular or excessive hypotheses.

## Mechanical warnings and scope

Ran `mfg.py coherence` without `--write`. It printed no argument-free-Prop warning for this statement (indeed no `warning:` line), but reported the existing out-of-date `docs/ledger.csv` and 367 upstream declarations without notes project-wide. Those are not passing build results. The actual Spec bodies and challenge text above were inspected as well: their predicates have data parameters and no fixed, unproved proposition is smuggled into a hypothesis. No records or generated files were changed. This is a fidelity audit of statements, not a claim that the open targets have proofs; no build or kernel replay was performed.

The four listed traps about compact support on restricted measures, the dual of L-infinity, vector-valued compactness and weak compactness of bounded L-one families are not used here. The vector space is explicitly finite-dimensional real Euclidean space.

Form validation: `mfg.py audit-form` is run on this report with the other five comparisons. No other system's comparison was read.
