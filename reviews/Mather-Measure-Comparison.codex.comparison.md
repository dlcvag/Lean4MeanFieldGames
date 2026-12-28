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

Source: Theorem 7.30, lines 1422–1459. Normalize H̄(0)=0 and take any
two Lipschitz viscosity cell solutions u and ū. If ∫ū dν≤∫u dν for every
Mather probability ν on torus×velocity space, then ū(x)≤u(x) for every
x. The quantifier is over all Mather measures, not one chosen measure.
The functions in the integrals depend only on position. There is no
extra constant in the conclusion and no normalization of u or ū.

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
| ū : ℝⁿ → ℝ | source |
| hu_cont : Continuous u | source |
| hu_per : IsPeriodic u | standing |
| hu : IsCellSolution H 0 0 u | source |
| hū_cont : Continuous ū | source |
| hū_per : IsPeriodic ū | standing |
| hū : IsCellSolution H 0 0 ū | source |
| hle: every ν : ProbabilityMeasure (TorusPhase n) | source |
| hle premise: IsMatherMeasure L ν | source |
| hle conclusion: integral of ū(position) ≤ integral of u(position) | source |
| Conclusion: every x∈ℝⁿ | source |
| IsCellSolution.subsolution: every x and every p in the Fréchet superdifferential, H(x,p) ≤ c | source |
| IsCellSolution.supersolution: every x and every p in the Fréchet subdifferential, c ≤ H(x,p) | source |
| Each Fréchet differential: every η > 0, the defining affine error inequality eventually as y → x | standing |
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

Current target: `Challenges/PDEBase/HamiltonJacobi/ViscousAdjointMather.lean:130`.
The note and Lean both quantify over every Mather probability and compare
the integrals of ū and u evaluated at position. The conclusion is ū(x)≤u(x)
for every x, in the same orientation as the premise. It is neither
almost-everywhere comparison nor comparison only on the projected Mather
set. Both functions solve the level-zero cell problem; continuity and
periodicity are explicit, and Lipschitz regularity follows from coercivity.
No normalization of their additive constants is silently assumed.

The source's hypotheses on H become the equivalent Tonelli hypotheses
on L. hΦ is the express 15 December correction and the note discloses
its role in the adjoint proof. The target takes no constructed regularized
solutions, kernels, gradient bounds or Mather limits as hypotheses: those
are proof obligations, not hidden weakenings of Theorem 7.30.

## Independent mathematical check

Fix arbitrary x₀. Construct the regularized solutions wε, ūwε and the
backward adjoint for wε ending at x₀. Convexity of H implies the
difference ūwε−wε is a subsolution of the linearized operator. Pairing
with the adjoint shows its spatial integral against σ is nonincreasing
in time. Its terminal value is therefore at most its average over the
unit time interval. Extract the graph-measure subsequence using the
uniform compact momentum support. The backward-adjoint theorem gives
a Mather limit ν; uniform O(ε) closeness to ū,u passes the inequality
to ū(x₀)−u(x₀)≤∫(ū−u)dν≤0. x₀ was arbitrary, proving the full
pointwise conclusion. This retains the actual comparison theorem.

No numerical constant or additional witness occurs in the conclusion.
Auxiliary approximation constants may depend on L,θ,n,u,ū,hΦ and the
fixed mollifier, but the final inequality has no residual error or
constant. Using some subsequential measure in this proof is legitimate
precisely because hle quantifies over ALL Mather measures.

## Vacuity, integrals and edge cases

The test integrands u(torusSection(q)) and ū(torusSection(q)) are
continuous functions on the compact torus, pulled back to phase space.
They are bounded and Borel, and hence integrable against every probability,
even if the velocity marginal has infinite moments. Their integrals
are not Lean's nonintegrable zero, and linearity in the proof is valid.
Representative changes disappear by periodicity. The definition of Mather
measure expressly excludes infinite action from minimization, as checked
above; it cannot admit bogus minimizers through a default zero action.

The hypothesis is satisfiable, for example L=‖v‖²/2, θ=1, u=ū=0.
It is not an empty universal condition: normalized Haar×δ₀ is Mather
in this model, and more generally compactness and action minimization
give Mather probabilities for periodic Tonelli L. A useful negative
check is u=0, ū=1 in the free model: both are cell solutions, but every
Mather probability integrates their difference to 1, so hle fails.
Thus the theorem does not spuriously order all solutions because there
are no Mather measures.

For n=0, level-zero solutions require L=H=0. There is one phase-space
probability; its integral of a spatial function is that function's only
value. hle is then exactly the desired scalar inequality. This proves
the zero-dimensional extension. No compact-support density claim,
vector-space omission, scalar-duality identification or L¹ compactness
shortcut occurs.

Verdict: PASS
The full pointwise comparison follows from the correctly quantified
measure comparison, with precisely the disclosed coercivity ruling.
The current handwritten note and challenge agree.
