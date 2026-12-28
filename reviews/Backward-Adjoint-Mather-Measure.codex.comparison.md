# Independent fidelity comparison (codex)

## Source premises recorded before inspecting Lean

I read `literature/books/Tran2021/chapter-weakkam.tex` before opening the target
notes in full, their Lean, or their challenges. The bibliography key
`tranHamiltonJacobiEquationsTheory2021` identifies Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, GSM 213 (2021). Chapter 7, lines 17–29,
assumes a positive finite dimension, the unit flat torus, a periodic C²
Hamiltonian, and one positive constant θ bounding its momentum Hessian
between θI and θ⁻¹I at every position and momentum. Its Legendre dual L has
the corresponding C² and two-sided velocity Hessian bounds. All spatial
functions below are functions on this torus (equivalently periodic lifts).
The critical constant is H̄(0), and cell solutions are viscosity solutions
unless sufficient classical regularity is asserted.

Source: Theorem 7.29, lines 1365–1418, with setup 1157–1201 and 1336–1350.
Normalize H̄(0)=0 and fix a Lipschitz cell solution u, a standard mollifier
and a terminal point x₀. Solve the ε-regularized Cauchy problem from
u^(ε⁴) and the backward adjoint with terminal Dirac mass at x₀. The
probability με averages (x,Dwε(x,t)) against σε(x,t)dxdt over 0<t<1.
Choose a positive sequence εj→0 with μεj→μ narrowly, and transport μ
back by the Legendre transform to ν. Then ν is Mather. The printed graph
formula says Duε although only wε is defined here and the proof uses
Dwε; the intended time-dependent graph is clear. The bounded momentum
support and finite action are substantive, not consequences of arbitrary
narrow convergence.

Source-stage observation: Chapter 1, `chapter1-HJ.tex:1289–1296`,
explicitly assumes uniform coercivity of ½H²+DxH·p. Chapter 7 does not.
The recorded correction in `docs/SPEC_CHANGES.md`, 15 December 2026,
adds this premise to these eight statements. Its classification must be
`ruled`, not an unprinted Chapter 7 standing assumption.

## Binder and hypothesis table

Rows for a predicate expand every mathematical clause and every project
structure field; they apply at each occurrence of that predicate in this
statement. Bound variables in definitions and conclusion witnesses are
listed too, without treating conclusions as assumptions.

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ, including n = 0 | ruled (plan.md section 14, explicit finite-dimensional setting; zero-dimensional proof below) |
| θ : ℝ | standing |
| L : ℝⁿ → ℝⁿ → ℝ | standing |
| hL : IsPeriodicTonelli L θ | standing |
| hL.theta_pos : 0 < θ | standing |
| hL.periodic : for every velocity v, L(·,v) is integer-periodic | standing |
| hL.contDiff : jointly C² L | standing |
| hL.hess_lower : for all y,v,w, θ‖w‖² ≤ D²vvL(y,v)[w,w] | standing |
| hL.hess_upper : for all y,v,w, D²vvL(y,v)[w,w] ≤ θ⁻¹‖w‖² | standing |
| hΦ : IsCoercivePhi (hamOfTonelli L) | ruled (docs/SPEC_CHANGES.md, 15 December 2026, TRAN-BERNSTEIN-PHI-COERCIVE) |
| hΦ.N : every real lower threshold | ruled (docs/SPEC_CHANGES.md, 15 December 2026, TRAN-BERNSTEIN-PHI-COERCIVE) |
| hΦ.R : an existential radius, with 0 ≤ R | ruled (docs/SPEC_CHANGES.md, 15 December 2026, TRAN-BERNSTEIN-PHI-COERCIVE) |
| hΦ.x : every position, independently of R | ruled (docs/SPEC_CHANGES.md, 15 December 2026, TRAN-BERNSTEIN-PHI-COERCIVE) |
| hΦ.p : every momentum with R ≤ ‖p‖, requiring N ≤ Φ(x,p) | ruled (docs/SPEC_CHANGES.md, 15 December 2026, TRAN-BERNSTEIN-PHI-COERCIVE) |
| u : ℝⁿ → ℝ | source |
| hu_cont : Continuous u | source |
| hu_per : IsPeriodic u | standing |
| hu : IsCellSolution H 0 0 u | source |
| x₀ : ℝⁿ, arbitrary fixed terminal point | source |
| ε : ℕ → ℝ | source |
| hε : every j has ε(j)>0 | source |
| hε0 : Tendsto ε atTop (nhds 0) | source |
| wε : ℕ → ℝⁿ×ℝ → ℝ | source |
| σε : ℕ → ℝⁿ×ℝ → ℝ | source |
| hw : every j, the Cauchy problem with datum mollify ρ ((ε j)⁴) u | source |
| hσ : every j, IsBackwardAdjointKernel H (ε j) (wε j) x₀ (σε j) | source |
| με : ℕ → ProbabilityMeasure (TorusPhase n) | source |
| hμε: every sequence index k (or j) | source |
| hμε: every bounded continuous ψ on TorusPhase n | source |
| hμε: graph image integral identity at each index | source |
| μ : ProbabilityMeasure (TorusPhase n) | source |
| hlim : Tendsto με atTop (nhds μ) | source |
| ν : ProbabilityMeasure (TorusPhase n) | source |
| hν: every bounded continuous ψ on TorusPhase n | source |
| hν: μ equals the Legendre pushforward of ν, expressed by integrals | source |
| IsCellSolution.subsolution: every x and every p in the Fréchet superdifferential, H(x,p) ≤ c | source |
| IsCellSolution.supersolution: every x and every p in the Fréchet subdifferential, c ≤ H(x,p) | source |
| Each Fréchet differential: every η > 0, the defining affine error inequality eventually as y → x | standing |
| ρ : ℝⁿ → ℝ | source |
| hρ : IsStandardMollifier ρ | source |
| hρ: ContDiff ℝ ∞ ρ | standing |
| hρ: every x, 0 ≤ ρ(x) | standing |
| hρ: tsupport ρ contained in the OPEN unit ball | standing |
| hρ: integral of ρ equals 1 | standing |
| IsRegularizedCauchySolution: IsViscousHJSolutionL(ε³,0,ε⁻¹H,1,w) | source |
| IsViscousHJSolutionL.x_smooth: each t∈(0,1], C² spatial slice | source |
| IsViscousHJSolutionL.t_smooth: each x, C¹ within (0,1] in time | source |
| IsViscousHJSolutionL.cont: continuity on ℝⁿ×[0,1] | source |
| IsViscousHJSolutionL.bdd: some C bounds w on the slab | standing |
| IsViscousHJSolutionL.grad_bdd: some G bounds Dw on ℝⁿ×(0,1] | source |
| IsViscousHJSolutionL.eq: every (x,t) with t∈(0,1], wt−ε³Δw+ε⁻¹H(x,Dw)=0 | source |
| IsRegularizedCauchySolution: every t∈[0,1], integer-periodic spatial slice | standing |
| IsRegularizedCauchySolution: every x, w(x,0)=g(x) | source |
| IsBackwardAdjointKernel: continuity on ℝⁿ×[0,1) | source |
| IsBackwardAdjointKernel: every t∈[0,1), integer-periodic spatial slice | standing |
| IsBackwardAdjointKernel: every x and t∈[0,1), σ(x,t) ≥ 0 | source |
| IsBackwardAdjointKernel: IntegrableOn σ on unit cell×(0,1) | source |
| IsBackwardAdjointKernel: every test φ : ℝⁿ×ℝ → ℝ | source |
| Backward test: ContDiff ℝ 2 φ | source |
| Backward test: for every real time, periodic spatial slice | standing |
| Backward weak identity: integral of σ(εφt+DpH·Dφ−ε⁴Δφ) equals εφ(x₀,1)−ε integral of σ(x,0)φ(x,0) | source |
| IsMatherMeasure: IsFlowInvariant L ν | source |
| IsMatherMeasure: Integrable (torusLagrangian L) ν | source |
| IsMatherMeasure: every competitor η : ProbabilityMeasure (TorusPhase n) | source |
| Competitor hypothesis: IsFlowInvariant L η | source |
| Competitor hypothesis: Integrable (torusLagrangian L) η | source |
| Minimization: integral of L against ν ≤ integral of L against η | source |
| IsFlowInvariant: every real time t | source |
| MeasurePreserving field: the time-t flow map is measurable | typing |
| MeasurePreserving field: its image measure equals the original measure | source |
| Flow choice: curve γ : ℝ → ℝⁿ | source |
| IsEulerLagrangeCurve: ContDiff ℝ 1 γ | source |
| IsEulerLagrangeCurve: every t, d/dt DvL(γ,γ′) = DxL(γ,γ′) | source |
| Flow initial conditions: γ(0)=x and γ′(0)=v | source |
| TorusPhase position component on the unit torus | standing |
| TorusPhase velocity component in ℝⁿ | standing |
| ProbabilityMeasure carrier measure | source |
| ProbabilityMeasure normalization to total mass one | source |
| IsPeriodic: every lattice vector k : Fin n → ℤ | standing |
| IsPeriodic: every x, f(x+k)=f(x) | standing |

## Definitions, assumptions and warning checks

The actual declarations are open challenge targets, with `sorry` proofs, not
implemented theorems in `lean/`. This is a statement audit, not a kernel
verification or a proof-status approval. I read no other system's comparison.

`IsPeriodicTonelli` in `lean/PDEBase/Spec/Control/PeriodicTonelli.lean:46`
has exactly the five fields listed above. There is no unnamed extra growth
condition or bundled existence theorem. Its lower Hessian bound makes
v ↦ L(x,v)−p·v strongly convex and coercive, so it has a unique minimizer
with DvL=p. Consequently `velOfMom`'s zero fallback is unreachable and its
`Classical.choose` is unique. The inverse function theorem gives a C¹ inverse
velocity map; differentiating p·v−L gives Hp=v and Hx=−Lx, hence H is C².
The inverse velocity Hessian has the same two-sided θ bounds. This proves
that starting with L rather than H preserves the book's class, and that the
Fréchet derivative in `hjPhi` is genuine. See also the explicit derivative
proof in `lean/PDEBase/Control/MinimizerRegularity.lean:371`.

`hjPhi` and `IsCoercivePhi` in
`lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:62` evaluate the joint derivative
in direction (p,0), exactly DxH·p. The radius is chosen before x,p. This is
uniform coercivity, not pointwise coercivity or an infimum with a junk value.
The new premise is an expressly authorized correction, not a claim that
Chapter 7 prints it.

For these definitions, the body and carrier agree with their mathematical
meaning under the stated hypotheses; the derivative and Legendre choices
are well defined. Integer periodicity makes the lifted functions independent
of the representative of the torus point. The unit cell is (0,1]ⁿ, has volume
one, and represents the unit flat torus; its half-open boundary convention
does not impose a PDE boundary condition.

I ran `mfg.py coherence` without `--write`. It reported an out-of-date
`docs/ledger.csv` and a global informational count of 368 upstream
declarations without notes. It printed no argument-free-Prop warning for
any of these eight declarations. The export is stale: each note's generated
Lean listing omits hΦ, whereas its handwritten Statement and the current
challenge include it. My verdict is on that current challenge and handwritten
mathematical statement; the generated listing is not an accurate rendering
of this version and must be regenerated by the record workflow. I did not
change it. I also inspected the relevant definitions as text: the predicates
have mathematical arguments, not hidden fixed claims disguised as hypotheses.

The setting is explicit finite-dimensional real Euclidean calculus and the
unit periodic cell, as `plan.md` section 14 requests. All the hypotheses can
be stated in ordinary mathematical language. No Banach target assumptions
are silently missing; no identification of (L∞)* with L¹ is used. No L¹
weak sequential compactness is presumed.

`IsCellSolution` is the conjunction of viscosity sub- and supersolution
tests, not an equality using `fderiv u` where u may be nonsmooth. The domain
is all of ℝⁿ, so relative and ordinary Fréchet differentials agree. Continuity
and periodicity are supplied separately wherever used. Quadratic coercivity
of H bounds admissible upper-test slopes, giving the usual Lipschitz bound
for continuous periodic subsolutions. Thus replacing the book's Lipschitz
cell solutions by continuous periodic cell solutions loses no condition.
These definitions' bodies, carriers, representative independence and
characterization all pass; they contain no arbitrary choice.

`IsRegularizedCauchySolution` is expanded in the table, including every
field of `IsViscousHJSolutionL` in
`lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:132`. The bounds in that class
are qualitative and may depend on ε and the solution; they do not assume
the desired uniform-in-ε estimate. For positive ε, multiplying the equation
by ε gives exactly εwt+H=ε⁴Δw. The derivative at t=1 is the left derivative
within (0,1]; this interval has unique derivatives there. Spatial C² and
time C¹ regularity exclude derivative fallbacks. No values at times outside
[0,1] are asserted or used. The class does not require the `IsHeatRegular`
bundle or joint continuity of all derivatives: those are not hidden premises.
Its stated classical derivatives and bounded gradient suffice for comparison;
interior parabolic regularization supplies stronger regularity when needed.
The body, carrier, restricted-time characterization and absence of choices
are appropriate for the stated classical problem.

The mollifier body has the actual support inclusion `tsupport ρ ⊆ ball 0 1`,
not merely `HasCompactSupport` relative to a restricted measure. In finite
dimension this closed support is compact. Continuity and support make its
integral genuine. With δ=ε⁴>0, the inverse powers in `mollify` are nonzero
and the change of variables y=δz gives the normalized convolution of the
source. A continuous periodic u is bounded, so the product defining the
convolution is integrable. The body, scalar carrier, normalization and
characterization pass, with no representative or choice dependence.

`IsMatherMeasure` in `lean/PDEBase/Spec/Control/MatherMeasures.lean:71`
requires true flow invariance, integrability of L, and minimality among
all invariant probabilities of finite action. This is Definition 7.11, not
just holonomy or an asserted zero value of a possibly divergent integral.
Under hL, L is bounded below, so discarded infinite-action competitors
cannot improve the infimum. Its body, probability carrier, characterization
and representative independence pass.

I inspected the choice in `eulerLagrangeFlow`,
`lean/PDEBase/Spec/Control/LagrangianFlow.lean:61`. It cannot default to the
identity here: the Legendre conjugate Hamiltonian vector field is C¹, so
local solutions are unique. Conservation of energy and quadratic coercivity
keep momentum bounded on the compact position torus, allowing continuation
for every real time. Transforming back gives the unique curve chosen by
the definition. Integer translates of a lifted curve solve the translated
initial-value problem; uniqueness proves that lift-flow-project is
representative-independent. `DvL` and `torusLagrangian` are also periodic
in position. Although `torusSection` itself is only measurable, these
periodic composites descend continuously. Thus the flow and action
definitions' bodies, carriers, characterization, representative independence
and choice dependence all pass under hL.

## Source → note → current Lean

Current target: `Challenges/PDEBase/HamiltonJacobi/ViscousAdjointMather.lean:97`.
The data include the normalized cell solution u, fixed standard mollifier,
fixed terminal point x₀, positive sequence εj→0, the two PDE families,
the time-averaged graph probabilities and their narrow limit. The graph
uses Dw_j(x,t), not the unrelated Duε printed in the source. This is
the already documented correction in row 72 of
`paper_registry/misprints/Tran2021.md`, corroborated by the source's
proof. The Legendre pushforward direction is correct. Bounded continuous
tests characterize these probabilities and the inverse Legendre image
uniquely; no arbitrary measure with the same few moments is substituted.

The sequence need not be below 1 initially: it is eventually in (0,1),
which suffices for the estimates and narrow limit. x₀ is arbitrary but
fixed across the sequence, as in the source. The conclusion is a Mather
probability, without claiming independence of the limit from x₀ or the
subsequence. There are no numerical witnesses in the conclusion.

## Backward-kernel definition and the limit

`IsBackwardAdjointKernel` at
`lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean:114` is expanded
in the table, including its space-time integrability clause. Integrating
−εσt−div(bσ)−ε⁴Δσ=0 by parts gives exactly the displayed weak form
with εφ(x₀,1)−ε∫σ(x,0)φ(x,0). Thus the terminal Dirac mass is
imposed weakly with the correct sign, rather than as a pointwise density.
No classical value of σ at t=1 is required. Testing φ(x,t)=a(t) first
gives constant mass on (0,1), the terminal term fixes that mass to one,
and continuity at time zero fixes the initial mass as well. The initial
trace is not free data masquerading as a backward solution.

For each j, bounded Dw_j and compact position imply bounded drift.
The derivatives of each C² periodic test are bounded on the compact
closed time slab. The weak integrand is therefore bounded by a constant
times |σ_j| and genuinely integrable by its explicit IntegrableOn
clause. Gradients of the slices of a continuous w are Borel as pointwise
limits of difference quotients. The nested integral and product-space
version agree by integrability. Likewise, bounded graph tests against
σ_j have true integrals. The endpoints omitted from (0,1) have zero
Lebesgue time measure; arbitrary values at t=1 do not change these integrals.
The kernel's body, density carrier, weak characterization and lack of
arbitrary choices pass for the actual bounded-drift PDE.

For large j the gradient bound supplies common compact momentum support.
Test the adjoint with φ(x) to obtain holonomy in the limit: the endpoint
terms have a factor εj, and the Laplacian term a factor εj⁴. Pairing
with w_j, by admissible approximation in the weak identity, gives action
εj w_j(x₀,1)−εj∫w_j(x,0)σ_j(x,0)dx. Closeness to the fixed bounded u
forces it to zero. Momentum cutoffs on the common support justify narrow
limits of DpH and the action integrand. After inverse Legendre transport
the measure is closed with action zero=−H̄(0), hence is Mather by
Theorem 7.19. This is not an unjustified L¹ weak-compactness or unbounded
moment argument. Uniform constants depend on fixed data L,θ,n,u,ρ,hΦ,
not on j; the individual kernel's smoothness estimates may depend on εj.

## Nonvacuity and dimension

For L=‖v‖²/2, θ=1, u=0, w_j=0 and εj=1/(j+1), take the periodic
backward heat kernel from x₀ with diffusion εj³. It has mass one, is
continuous for t<1, and is integrable over the slab. The graph measures
are its time-averaged position distributions times δ₀; as εj→0 they
converge to δ_([x₀],0). The Legendre map is the identity in momentum,
and this limit is invariant and minimizes the nonnegative kinetic
action. A smooth normalized bump supported in radius 1/2 supplies ρ.
This provides a direct simultaneous model for all hypotheses.

For n=0, the normalized cell equation forces H=0 and L=0, w_j=u,
σ_j=1 and the unique phase-space probability is Mather. The time weak
identity reduces to the fundamental theorem of calculus. Thus the
zero-dimensional extension holds.

Verdict: PASS
The current statement faithfully expresses the corrected time-averaged
construction and full Mather conclusion with the recorded hΦ premise.
The kernel and moment definitions exclude the relevant junk-value traps.
