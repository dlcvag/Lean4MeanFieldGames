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

Source: Theorem 7.23, lines 1037–1110. For each ε>0 use a classical cell
solution uε and its nonnegative stationary adjoint density σε of mass one.
The probability με is the image of σεdx under x↦(x,Duε). Choose any
subsequence εk→0 whose μεk converges narrowly to a probability μ. Define
ν by μ=(x,v↦(x,DvL(x,v)))#ν. Then ν is a Mather measure. No normalization
H̄(0)=0 is imposed here. The proof obtains holonomy and action −H̄(0),
then invokes the earlier equivalence with invariant action-minimizing
probabilities (lines 760–766). Compact momentum support comes from a
uniform gradient estimate; narrow convergence alone does not control
unbounded integrands.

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
| ε : ℕ → ℝ | source |
| hε : every k has ε(k)>0 | source |
| hε0 : Tendsto ε atTop (nhds 0) | source |
| cε : ℕ → ℝ | source |
| uε : ℕ → ℝⁿ → ℝ | source |
| σε : ℕ → ℝⁿ → ℝ | source |
| hu : every k, IsViscousCellSolution H (ε k) (cε k) (uε k) | source |
| hσ : every k, IsStationaryAdjointDensity H (ε k) (uε k) (σε k) | source |
| με : ℕ → ProbabilityMeasure (TorusPhase n) | source |
| hμε: every sequence index k (or j) | source |
| hμε: every bounded continuous ψ on TorusPhase n | source |
| hμε: graph image integral identity at each index | source |
| μ : ProbabilityMeasure (TorusPhase n) | source |
| hlim : Tendsto με atTop (nhds μ) | source |
| ν : ProbabilityMeasure (TorusPhase n) | source |
| hν: every bounded continuous ψ on TorusPhase n | source |
| hν: μ equals the Legendre pushforward of ν, expressed by integrals | source |
| IsViscousCellSolution: ContDiff ℝ 2 u | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decisions of 13 December 2026, decision 7) |
| IsViscousCellSolution: IsPeriodic u | standing |
| IsViscousCellSolution: every x, H(x,Du)=εΔu+c | source |
| IsStationaryAdjointDensity: Continuous σ | source |
| IsStationaryAdjointDensity: IsPeriodic σ | standing |
| IsStationaryAdjointDensity: every x, 0 ≤ σ(x) | source |
| IsStationaryAdjointDensity: integral of σ on the unit cell equals 1 | source |
| IsStationaryAdjointDensity: every test φ : ℝⁿ → ℝ | source |
| Adjoint test: ContDiff ℝ 2 φ | source |
| Adjoint test: IsPeriodic φ | standing |
| Adjoint weak identity: integral of (DpH·Dφ−εΔφ)σ equals 0 | source |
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

Current target: `Challenges/PDEBase/HamiltonJacobi/ViscousAdjointMather.lean:65`.
Every step in the source's “procedure above” appears as data with its
characterizing property: positive εk→0, classical cell solutions and
normalized adjoints, graph-image probabilities, a narrow limit μ, and
the Legendre relation between μ and ν. This is the theorem for every
convergent subsequence. It does not assert convergence of the entire
viscous family or assume that the conclusion is already Mather.

No H̄(0)=0 normalization is added: the action identity is −H̄(0),
not zero. Nor is a convergence assumption on cε silently imposed;
Theorem 7.22 identifies its limit from the cell equations. The note
discloses the classical solution class, the use of L rather than H,
and the authorized hΦ correction. The moment test identity has the
correct direction μ=(position,DvL)#ν. The map is a bijection under
hL, so ν is uniquely characterized by it. Bounded continuous tests
determine finite Borel measures on this finite-dimensional torus phase
space; the identities are not too weak to specify the construction.

## Limit argument, constants and junk checks

For all large k, the uniform gradient estimate puts graph momenta in
a fixed compact ball. The finite initial segment can be covered by
enlarging the ball if desired. Testing the weak adjoint against a C²
periodic φ gives integral DpH·Dφ = εk integral Δφ. The right side
tends to zero because the density has mass one. On the common compact
support the left integrands are bounded continuous, or extend to such
functions using a momentum cutoff. Narrow convergence thus gives
holonomy for the inverse Legendre measure; approximate C¹ tests by C²
tests. Testing the adjoint against uk and using the cell equation gives
action −cε(k), which tends to −H̄(0). Compact support justifies this
second passage to the limit as well and gives finite action. The source's
Theorem 7.19 then supplies actual flow invariance and minimality.

This argument does not infer convergence of unbounded moments from
narrow convergence alone, and does not infer a weakly convergent L¹
subsequence from a mere L¹ bound. The only auxiliary constants depend
on L,θ,n and hΦ, not on k. The theorem's conclusion has no numerical
constant and the limiting measure may depend on the subsequence.

The stationary density's continuity and periodicity make its spatial
integrals finite; the derivative tests use C² functions and smooth H.
Every graph test is bounded times an integrable density. Every Legendre
test is still bounded after composition and is measurable because the
Legendre map descends continuously. Hence neither graph identity can
be satisfied by a divergent integral assigned zero. The Mather action
in the conclusion is expressly required to be integrable.

## Nonvacuity and dimension

Take L=‖v‖²/2, θ=1, εk=1/(k+1), uk=0, cε(k)=0 and σε(k)=1.
Let με(k)=μ=ν be normalized Haar position measure times δ₀ in momentum
or velocity. Every displayed identity holds, the sequence is constant
in measure, and Φ=‖p‖⁴/8 is coercive. This is a direct model rather
than an appeal to unproved target existence. In dimension zero there
is just one phase-space point, the density is one, the flow is the
identity and the sole probability minimizes the constant action L=ℓ.
This proves the zero-dimensional extension.

Readability and weak-target checks pass: the objects have their ordinary
PDE and measure-theoretic meanings, and the conclusion is the full
Mather property, not merely a stationarity identity.

Verdict: PASS
The current note and Lean match the source's conditional construction
and full Mather conclusion, with the recorded coercivity and classical
solution conventions and no unguarded moment passage.
