# Fidelity comparison (codex)

## Source premises and quantifiers

Source checked directly in `literature/books/Tran2021/` (the shared literature copy), with bibliography key `tranHamiltonJacobiEquationsTheory2021`. This reconstruction precedes reading the Lean and challenge.

`chapter-weakkam.tex:17–29`: throughout the chapter H is C^2 on T^n x R^n, and some theta>0 bounds its momentum Hessian below by theta I and above by theta^{-1} I, uniformly in position and momentum. L is its Legendre transform, C^2 with analogous bounds. We work at P=0, c=Hbar(0), with periodic Lipschitz functions, represented on R^n when convenient.

`chapter-weakkam.tex:1470–1520,2009–2097`, especially Remark 7.47: S(x,y) is the supremum of v(x)-v(y) over all critical periodic Lipschitz subsolutions. A is the set of vertices y for which S(.,y) is a global solution. For each y in A there exists a two-sided minimizing curve gamma through y, and the same curve is calibrated by every critical Lipschitz subsolution u, on all real times. The witness depends on H and y but must not be chosen separately for each u or time. The source proof also gives the antisymmetric S identity and differentiability of all such u at y, with common gradient D_v L(y,gamma'(0)). These further assertions must be distinguished from the existential calibrated-line assertion being extracted.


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
| `c : ℝ` | source | Critical cell level. |
| `hc : IsCellConstant H 0 c` | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2, 13 December 2026) | Uses a solution witness to specify c=Hbar(0), with no arbitrary effective-constant choice. |
| Cell-constant witness `v : Euc n → ℝ` | source | Existence of a periodic cell solution at the critical level. |
| Cell-constant field `Continuous v` | source | Continuity; coercivity then gives Lipschitz regularity. |
| Cell-constant field `IsPeriodic v` | standing | The witness lives on the torus. |
| Cell-constant field `IsCellSolution H 0 c v` | source | Both viscosity tests at momentum zero. |
| `y : Euc n` | source | Every chosen lift of a vertex in the projected Aubry set. |
| `hy : y ∈ projectedAubrySet H c` | source | S(·,y) solves the equation globally, including at its vertex. |
| Aubry membership body `IsCellSolution H 0 c (S · y)` | source | PDE definition of the Aubry set, not a calibration-existence assumption. |
| Metric-envelope candidate `v : Euc n → ℝ` | source | All periodic Lipschitz subsolutions in the supremum defining S. |
| Metric-envelope point `x` | source | First argument of S(x,y)=sup(v(x)-v(y)). |
| Metric-envelope vertex `y` | source | Second argument, the fixed vertex. |
| Conclusion witness `γ : ℝ → Euc n` | source | One curve chosen before every t and every u. |
| Conclusion `ContDiff ℝ 1 γ` | source | A genuinely C¹ two-sided minimizer. |
| Conclusion `γ 0 = y` | source | Exact chosen lift of the initial point. |
| Conclusion `t : ℝ` | source | Every real time, including negative t and zero. |
| Conclusion two metric/action identities | source | S(γ(t),y)=action and S(y,γ(t))=-action, with the source orientation. |
| Conclusion `u : Euc n → ℝ` | source | Every critical periodic Lipschitz subsolution, after choosing γ. |
| Conclusion membership `u ∈ periodicLipschitzSubsolutions H c` | source | The full subsolution class, not just solutions. |
| Conclusion calibration on `univ` | source | All real time pairs; its component quantifiers are expanded below. |
| Conclusion `DifferentiableAt ℝ u y` | source | Actual differentiability of each u at y. |
| Conclusion `gradient u y = DvL L y (deriv γ 0)` | source | Shared momentum determined by the one curve. |
| Conclusion `gradient u y = gradient (S · y) y` | source | Equality with the gradient of the critical metric at its vertex. |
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

## Source against note; note against Lean

`Challenges/PDEBase/Control/AubryLagrangian.lean:114–128` contains all the content advertised in the Statement, including the two S identities, calibration of every subsolution, differentiability and both gradient equalities. The source check includes the proof of Proposition 7.46, display `eq: diff in Aubry 3`, and the whole Remark 7.47. The existential curve comes before both the universal time and the universal subsolution. Thus it depends on L and y (and the specified critical level), not on a subsequently selected u or t. There is no weakened per-subsolution curve claim.

The second identity in Lean is S(y,γ(t))=-action, which is equivalent to the source chain S(γ(t),y)=-S(y,γ(t))=action. Negative t uses the oriented interval integral, not an unoriented positive integral. Subtracting the identities based at zero proves calibration on every ordered pair of times, including pairs on opposite sides of zero. The curve need not close in the Euclidean lift; allowing its lift to drift correctly retains winding torus curves.

The source takes c=Hbar(0); `hc` asserts existence of a continuous periodic cell solution, which uniquely determines that level. The definition of the Aubry set at `lean/PDEBase/Spec/HamiltonJacobi/AubrySet.lean:65` requires the PDE solution property of S, not existence of a calibrated curve, so the result is not tautological. `periodicMetricSubsolution` at line 55 is the true supremum of all periodic Lipschitz-subsolution differences. `hc` supplies such a subsolution after coercive regularity. Uniform slope bounds bound all differences at fixed x,y. Thus the supremum is nonempty and finite and no real-supremum default is being exploited. It is periodic, Lipschitz and continuous; `hy` together with these facts is precisely source Aubry membership.

An independent proof route is the source's long-loop construction: the critical Aubry condition gives loops through y with durations tending to infinity and actions tending to zero. Replace them by minimizing loops, use the uniform velocity bounds and Euler–Lagrange regularity, and extract the two-sided limit through y. The loop action estimates and triangle inequality force the antisymmetric metric/action identities. For any critical subsolution u, its increments are bounded by S in each direction. The antisymmetric identities squeeze its increment to the same action. The finite-interval differentiability argument applied around zero gives Du(y)=DᵥL(y,γ′(0)). Apply it also to u=S(·,y), which is itself a periodic Lipschitz subsolution at this genuine critical level, to obtain its differentiability and the final gradient equality. This supplies the differentiability needed for the S gradient even though the conclusion does not list it as a separate conjunct.

The definition closure was checked in `lean/PDEBase/Spec/Control/PeriodicTonelli.lean:46,107,114`, `lean/PDEBase/Spec/Control/Action.lean:41`, `lean/AnalysisBase/Spec/Domains/Torus.lean:27`, and `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:49–115`. `velOfMom` does use `Classical.choose` and otherwise returns zero. Here neither ambiguity nor fallback survives: for each y,p the strongly convex coercive function v↦L(y,v)-p·v has a unique minimizer; its derivative vanishes, giving DᵥL=p. This is also the content of `existsUnique_DvL_eq` and its inverse identities in `lean/PDEBase/Control/MinimizerRegularity.lean:150–231`. The Hessian is invertible, so the inverse map is C¹, H is C², and its momentum Hessian is the inverse of L's velocity Hessian, with the same reciprocal bounds. This proves that choosing the Lagrangian assumptions instead of the Hamiltonian assumptions loses no source case. The sign p·v-L is correct.

Periodicity makes changing a lifted curve by a fixed integer vector harmless: velocity and action are unchanged, as are u and its gradient. Every interval curve on the torus has such a lift. The zero-dimensional case is harmless: all paths and functions on the spatial singleton are constant, gradients vanish, and a nondegenerate calibrated interval forces L(0,0)+c=0. No infinite-dimensional or scalar-field generalization is being made.
## Vacuity, integrability, and strength

For L(v)=|v|²/2, θ=1 and c=0, every periodic Lipschitz subsolution is constant: its gradient is zero almost everywhere. Consequently S=0, the projected Aubry set is the whole torus, and γ≡y satisfies every conclusion for every u at once. This checks satisfiability of `hc` and `hy`, and the universal quantifier over subsolutions is not empty. The construction also permits nonconstant orbits, so the theorem is not restricted to this example.

Joint C² regularity of L and global C¹ regularity of γ make every compact-interval action a continuous, hence integrable, function. The asserted calibration additionally carries explicit integrability and absolute continuity. At zero the ordinary velocity exists. The conclusion explicitly gives differentiability of u; the argument for S just given rules out use of its default gradient as well. Division by θ is safe, and the inverse-velocity choice is unique. There is no hidden assertion that all periodic continuous functions are differentiable or that every critical subsolution is a solution. The statement returns the full geometric and differential content of Remark 7.47, not only an existence slogan.

Verdict: PASS
The target preserves the source's one-curve-for-all-subsolutions quantifier order, both action identities and the complete differentiability/gradient conclusions, with no junk integral, supremum or derivative loophole.

## Mechanical warnings and scope

Ran `mfg.py coherence` without `--write`. It printed no argument-free-Prop warning for this statement (indeed no `warning:` line), but reported the existing out-of-date `docs/ledger.csv` and 367 upstream declarations without notes project-wide. Those are not passing build results. The actual Spec bodies and challenge text above were inspected as well: their predicates have data parameters and no fixed, unproved proposition is smuggled into a hypothesis. No records or generated files were changed. This is a fidelity audit of statements, not a claim that the open targets have proofs; no build or kernel replay was performed.

The four listed traps about compact support on restricted measures, the dual of L-infinity, vector-valued compactness and weak compactness of bounded L-one families are not used here. The vector space is explicitly finite-dimensional real Euclidean space.

Form validation: `mfg.py audit-form` is run on this report with the other five comparisons. No other system's comparison was read.
