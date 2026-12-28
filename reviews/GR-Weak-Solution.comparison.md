# GR-Weak-Solution — independent Codex fidelity comparison

## Source premises reconstructed before reading the note or Lean

Source: the main checkout's `literature/papers/GomesRicciardi2026/final_version.tex`,
Problem 1 (376–391), notation (550ff.), Assumption hp (604ff.), Definition
`defmfg` (775–819), equation `either` (487ff.), and rectangular setting
`hprect` (2339ff.). The literature directory is absent in this worktree; the
source was read at `literature/`.

Fix positive terminal time T, a bounded Lipschitz domain Ω in R^N and data
H(x,p), f(t,x,m), nonnegative initial density m₀, terminal value u_T and
inflow j. The rectangular specialization is Ω = product (aᵢ,bᵢ), aᵢ < bᵢ.
The source uses Lebesgue volume and surface boundary measure, and n′=n/(n−1).
Assumption hp supplies q,r>1, continuous nonnegative m₀,j, C¹ terminal data,
continuous H strictly convex and differentiable in p with two-sided r-growth,
and continuous strictly increasing f with (q−1)-growth. The normalization
makes H and f nonnegative. Stronger geometric, positivity and exponent
assumptions support existence/uniqueness; they are not extra clauses of the
weak-solution definition itself.

For any pair (u,m) in BV(Q_T) × L^q(Q_T), with m nonnegative as required by
Problem 1, weak solution means all five clauses: (1) distributional HJ
subsolution with terminal trace exactly u_T; for every nonnegative C_c^{1,0}
test on (0,T] × closure Ω, integral(u φ_t + H(x,∇u) φ) ≤ integral(f(t,x,m) φ)
+ integral(u_T φ(T)); (2) −u_t^ac + H(x,∇u)=f(t,x,m) a.e. where m>0;
(3) distributional transport with w=−m H_p(x,∇u), initial m₀ and inward
flux j: for every W^{1,∞} test ξ with terminal trace zero,
integral(m ξ_t+w·∇ξ)+integral(ξ(0)m₀)+integral_boundary(j ξ)=0;
(4) (1+m)|∇u|^r is integrable; (5) energy equality
integral(u(0)m₀)+integral_boundary(ju)=integral(m(T)u_T)
+integral(m L(x,w/m)+m f(t,x,m)). Here L(x,v)=H*(x,−v), and its
perspective is zero at (m,w)=(0,0) and +∞ when m=0,w≠0. Endpoint and
boundary values are traces, not arbitrary values of an a.e. representative.
No existential solution assertion or uniform estimate is made by this definition.

## Binder and hypothesis inventory

The rows describe both the structure and its generated constructor `.mk`:
the constructor takes precisely the parameters and one proof of every field
below and returns this structure. No additional assertion is hidden in `.mk`.
The standing assumptions are contextual restrictions of the note's fidelity
claim, not fields secretly present in the Lean predicate. The unrelated
`Hypothesis` structures in the same module are not used by this predicate.

| Binder or hypothesis | Classification | Meaning / justification |
|---|---|---|
| `N : ℕ` | standing | Spatial dimension; the source interpretation uses N≥1. |
| `a : Point N` | source | Lower endpoints in `hprect`. |
| `b : Point N` | source | Upper endpoints in `hprect`; source interpretation uses aᵢ<bᵢ. |
| `T : ℝ` | standing | Positive horizon in Problem 1. |
| `H` | source | Hamiltonian. |
| `Hp` | typing | Explicit gradient witness; source interpretation ties it to D_p H. |
| `f` | source | Coupling. |
| `m0` | source | Initial density. |
| `j` | source | Inflow. |
| `uT` | source | Terminal cost. |
| `q` | standing | Density exponent q>1 of hp. |
| `r` | standing | Gradient exponent r>1 of hp. |
| `u` | source | Candidate value function. |
| `m` | source | Candidate density. |
| `g` | ruled (docs/GR_GU_QUESTIONS.md, question 2) | Explicit spatial weak-gradient witness. |
| `τ` | ruled (docs/GR_GU_QUESTIONS.md, question 2) | Finite signed time-derivative witness. |
| `u0` | ruled (docs/GR_GU_QUESTIONS.md, question 2) | Initial trace witness. |
| `uEnd` | ruled (docs/GR_GU_QUESTIONS.md, question 2) | Terminal trace witness. |
| `uLat` | ruled (docs/GR_GU_QUESTIONS.md, question 2) | Lateral trace witness. |
| `value_bv` | ruled (docs/GR_GU_QUESTIONS.md, questions 2 and 5) | Anisotropic BV formulation of the source space. |
| `density_lq` | source | m∈L^q. |
| `density_nonneg` | source | Nonnegative density a.e. |
| `weighted_gradient` | source | Item 4, including the unweighted gradient term. |
| `hj_sub` | source | Item 1, with defined finite integrals. |
| `hj_sub.φ` | source | Every time-C¹ test. |
| `hj_sub` nonnegativity premise | source | φ≥0. |
| `hj_sub` Hφ integrability | standing | Follows from hp, item 4, bounded tests. |
| `hj_sub` f(m)φ integrability | standing | Follows from hp, m∈L^q and finite volume. |
| `hj_sub` inequality | source | Correct terminal contribution and signs. |
| `terminal_trace` | source | Equality to u_T, not merely an inequality. |
| `hj_eq` | source | Item 2. |
| `hj_eq` a.e. point z | source | Cylinder-a.e. quantifier. |
| `hj_eq` premise 0<m z | source | Equality required only on occupied region. |
| `transport` | source | Item 3, with finite integrals. |
| `transport.ξ` | source | Every W¹,∞ test vanishing at T. |
| `transport` mξ_t integrability | standing | L^q density and bounded derivative. |
| `transport` w·∇ξ integrability | standing | Growth and weighted-gradient estimate. |
| `transport` identity | source | Equation `either`, w=−m Hp. |
| `energy_integrable` | standing | Source remark immediately following defmfg. |
| `energy_eq` | ruled (docs/GR_GU_QUESTIONS.md, question 4) | Item 5 with the recorded terminal pairing. |
| `IsAnisoBV.integrable_u` | source | BV includes L¹. |
| `IsAnisoBV.integrable_g` | ruled (docs/GR_GU_QUESTIONS.md, question 2) | Spatial Sobolev gradient. |
| `integrable_g.i : Fin N` | typing | Each coordinate of the finite-dimensional gradient. |
| `IsAnisoBV.carried` | typing | Extends the time derivative by zero outside the cylinder. |
| `carried.A` | typing | Every ambient measurable set. |
| `carried` measurable-set premise | typing | Measure formulation. |
| `carried` disjointness premise | typing | Expresses support in the domain. |
| `IsAnisoBV.integrable_u0` | standing | BV boundary trace in L¹. |
| `IsAnisoBV.integrable_uEnd` | standing | BV boundary trace in L¹. |
| `IsAnisoBV.integrable_uLat` | standing | BV boundary trace in L¹. |
| `IsAnisoBV.green_time` | ruled (docs/GR_GU_QUESTIONS.md, question 2) | Identifies derivative and time traces. |
| `green_time.φ` | standing | Every C¹ integration-by-parts test. |
| `IsAnisoBV.green_space` | ruled (docs/GR_GU_QUESTIONS.md, question 2) | Identifies spatial gradient and lateral trace. |
| `green_space.φ` | standing | Every C¹ integration-by-parts test. |
| `green_space.i` | typing | Each coordinate identity. |
| `TestC1.N` | typing | Same dimension as the domain. |
| `TestC1.toFun` | standing | C¹ test representative. |
| `TestC1.smooth` | standing | Ambient C¹ extension of a test on the closed box. |
| `TestTimeC1.N` | typing | Same dimension. |
| `TestTimeC1.toFun` | source | Test in item 1. |
| `TestTimeC1.dt` | typing | Explicit time-derivative witness. |
| `TestTimeC1.continuous` | source | C^{1,0} regularity. |
| `TestTimeC1.continuous_dt` | source | Continuous time derivative. |
| `TestTimeC1.hasDerivAt` | typing | Ties dt to the actual derivative. |
| `hasDerivAt.t` | typing | Every time in the ambient extension. |
| `hasDerivAt.x` | typing | Every spatial point in the ambient extension. |
| `TestTimeC1.vanishes_near_zero` | source | Compact support away from initial time. |
| `vanishes_near_zero.δ` | source | Some positive support gap, allowed to depend on φ. |
| `vanishes_near_zero` positivity of δ | source | Gap from time zero. |
| `vanishes_near_zero.t` | source | Every time below the gap. |
| `vanishes_near_zero` t≤δ premise | source | Region where the test is zero. |
| `vanishes_near_zero.x` | typing | All spatial points of the extension. |
| `TestLip.N` | typing | Same dimension. |
| `TestLip.a` | typing | Same lower endpoints. |
| `TestLip.b` | typing | Same upper endpoints. |
| `TestLip.T` | typing | Same terminal time. |
| `TestLip.toFun` | source | Lipschitz representative of the transport test. |
| `TestLip.lipschitz` | source | W¹,∞ on the rectangular cylinder. |
| `lipschitz.K : ℝ≥0` | typing | Some finite Lipschitz bound depending on ξ. |
| `TestLip.zero_top` | source | Terminal trace zero. |
| `zero_top.x` | source | Every spatial point of the closed box. |
| `zero_top` membership premise | typing | Restricts the terminal condition to the domain. |

All a.e. x/z variables in the positivity, trace, and integrability clauses
range over their displayed source measures. The auxiliary definitions
`vnorm`, `Hstar`, `gradField`, `timeDerivAC`, and `terminalPairing` introduce
no proof hypotheses or further bundles: their arguments are the already
listed data, a point, momentum, or flux. `Hstar` takes the supremum over
every momentum in R^N. SignedMeasure's finiteness is the source BV
requirement, not an additional smoothness requirement.

## Source against note, and note against Lean

The bibliography key `gomesTimeDependentFirstOrder2024` resolves to Gomes
and Ricciardi, the title of the local TeX, year 2026, ESAIM COCV 32, article
20, DOI 10.1051/cocv/2025094. The year-like suffix of the key is not used as
a source date. The cited Definition and equations are present in that source.

The note now says explicitly that the predicate is total on arbitrary data
but claims the source interpretation only under hp and hp3, on the box.
This qualification matters: a definition need not take the standing
hypotheses as constructor fields, but without them its totalized operations
do not define the paper's solution notion. I assess the qualified claim
actually written, not an unconditional identification. The box restriction
and witness/trace convention are recorded in questions 1–6 and 20 of
`docs/GR_GU_QUESTIONS.md`, whose opening decision accepts the recommendations.

Each displayed equation in the note matches Definitions.lean: transport has
the negative flux −m Hp and positive inflow contribution; HJ has the terminal
term on the right; the occupied-set equation uses the absolutely continuous
time derivative; the terminal condition is equality. The power in item 4 is
r, the density exponent is q (not q′), and vnorm is Euclidean despite the
sup-norm ambient Lean type. Using the open time cylinder changes no volume
integral; endpoint values are supplied by the traces. There is no independent
challenge requested for this definition. I did not treat a challenge theorem
as evidence of fidelity.

The `.mk` declaration is only introduction of these clauses. It does not
prove existence, uniqueness, or recover a missing PDE. Its conclusion depends
on all the supplied data, witnesses and field proofs; there is no hidden
uniform constant or witness-dependence claim.

## Definition checks (separate assessments)

**Body: PASS in the note's stated source scope.** All five source conditions
are present. The Lagrangian expression is correctly reduced to m H*(x,Hp)
where m>0; where m=0 the flux is zero and the perspective is zero. The terminal
pairing is the accepted substitution for the density's normal trace. The
extra integrability conjuncts are consequences under the stated assumptions,
not extra analytic restrictions.

Here is the integrability argument independently of the note's assertion.
On a finite box, m∈L^q with q>1 implies m∈L¹ and m^{q−1}∈L¹. Growth bounds
control H(g) by C(1+|g|^r) and f(m) by C(1+m^{q−1}); right-continuity covers
the vacuum value. Convexity and r-growth, by comparing H(p) with H(p±|p|e)
(and a fixed increment when |p|≤1), bound |Hp(p)| by C'(1+|p|^{r−1}). Thus
|w|≤C'm(1+|g|^r) is integrable. Fenchel equality at Hp(p) gives
H*(Hp(p))=p·Hp(p)−H(p), bounded in absolute value by C'(1+|p|^r).
Consequently mH*(Hp(g)) and mf(m) are integrable. The compact-cylinder C¹
or time-C¹ test functions and derivatives are bounded; Lipschitz derivatives
are bounded a.e. Initial and lateral traces are L¹, and hp3 bounds m₀,j.
The C¹ terminal datum and gradient are bounded on the closed box. These facts
justify every remaining product in HJ, transport, energy and terminalPairing.
No positivity lower bound is needed for these bounds; the note explicitly
uses the stronger hp3 scope of the main theorem.

**Carrier/type: PASS under the recorded rulings.** Point is finite-dimensional
R^N, m is a measurable L^q representative, and u is the anisotropic BV
representative with its weak spatial gradient and traces. Arbitrary ambient
extensions are harmless because only interior volume and boundary trace
measures occur. N=0, nonpositive T, degenerate boxes and nonpositive exponents
remain meaningful Lean inputs but are outside the source interpretation
expressly limited by the note. No claim about those inputs is needed here.

**Independence of representatives: PASS in scope.** Changing u,m,g a.e. or
boundary/endpoint traces in their respective null sets leaves all clauses
unchanged. The Green identities determine g and τ distributionally, and
then determine the trace witnesses by testing boundary values. The finite
signed measure is carried inside the cylinder, so unconstrained external
mass cannot change its density. The Radon–Nikodym version is used only a.e.
For Lipschitz tests, interior differentiability holds a.e. by Rademacher;
outside extensions do not affect a derivative at an interior point. The
finite box allows extension of the intrinsic test functions: spatial
coordinate clamping preserves time-C¹ tests, with a time extension near T;
for smooth Green tests use the usual C¹ extension on a box. Requiring global
nonnegativity in HJ loses no intrinsic nonnegative test, by a nonnegative
extension. These are representations of the source tests, not compact
support assertions with respect to a restricted measure.

**Characterization: PASS for precisely the qualified scope.** The Green
identities identify the derivative/trace witnesses; every source solution
in the accepted anisotropic space supplies them. Conversely these witnesses
and the five clauses give the source solution conditions. The added
integrability statements follow by the preceding estimates. This is a
characterization under the recorded interpretation, not just a sufficient
set of conditions consistent with a source solution. It is not a claim of
equivalence to the source on arbitrary data.

**Arbitrary choices / junk values: PASS in scope; fails outside it as the
note explicitly says.** Coercivity with r>1 makes the conjugate finite:
|p||p*|−c|p|^r+C is bounded above and tends to −∞. The real supremum therefore
agrees with the extended-real source supremum. The gradient witness Hp is
fixed by HasFDerivAt in hp. The derivative of u_T is genuine in the open box;
fderiv's nondifferentiability fallback for Lipschitz tests is confined to a
volume null set. No `Classical.choose` supplies an unconstrained solution
or trace. The signed integral is legitimate: the carried measure is finite
on the bounded cylinder and tests are bounded there.

The Lean docstring's sentence “Integrability is stated wherever the integral
appears” is too broad literally: several integrals have no explicit local
guard. The note correctly discloses this, and the preceding estimates justify
them within its scope. This sentence should not be used as an unconditional
integrability theorem.

## Vacuity and the documented out-of-scope counterexample

The predicate is satisfiable on a nondegenerate cylinder: take N=1, Ω=(0,1),
T=1, q=r=2, H(p)=p²/2, Hp(p)=p, f(m)=m, m=m₀=1, j=0, u=1−t, u_T=0,
g=0, τ=−volume restricted to the cylinder, u0=1, uEnd=0 and the actual
lateral trace of u. The HJ equality is −u_t=1, transport is stationary,
and energy is 1=1. This demonstrates nonvacuity of the definition and hp
setting, not hp3 (which excludes zero inflow). The hp and hp3 data themselves
are simultaneously satisfiable, e.g. the same H,f,q,r with positive constant
m₀,j and smooth terminal data; no impossibility is built into their bounds.
An existence proof for those data is not asserted by this definition.

I also checked the note's negative-H counterexample rather than accepting it
on authority. Set H(p)=−p², Hp(p)=−2p, f(m)=m−1, m=m₀=1, j=0, u=u_T=0,
g=τ=u0=uEnd=uLat=0 and q=r=2 on the same cylinder. The real supremum
sup_p(p p*+p²) is Lean's zero fallback, for every p*. All HJ and energy terms
vanish, and transport reduces to integral ξ_t+integral ξ(0)=0 since ξ(T)=0.
The predicate holds, while the source conjugate and action are +∞. This
confirms the stated limit of the definition. It is not a counterexample to
the present note's qualified fidelity claim: H violates hp and j violates
hp3. The note neither hides this behavior nor presents that pair as a source
solution. Its mathematical Statement explicitly describes totalization,
as required by plan.md section 7.

## Readability, weak targets, known traps, and mechanical checks

The hypotheses are the usual density, gradient, BV-trace, test-function and
energy conditions. Witness packaging is verbose but mathematically readable.
A definition has no stronger existence target to prove; its constructor
cannot be mistaken for an existence theorem. No scalar-dual identification,
L¹ weak compactness claim, or infinite-dimensional vector-valued generalization
occurs. Compact support away from t=0 is enforced by an actual positive time
gap; no restricted-measure HasCompactSupport shortcut occurs.

`python3 tools/mfg.py coherence` was attempted without `--write`. It stopped
before producing statement warnings because the sandbox denies access to
`~/WorkLocal/lean4mfg/memory.lock` (PermissionError). Therefore
there is no successful mechanical warning report to claim. Manual inspection
of the complete local definition closure found no argument-free Prop-valued
definition: IsWeakSolution and IsAnisoBV have the explicit data/witness
parameters above, the test structures contain actual functions and regularity,
and the remaining local definitions are measures, sets or numerical
functions. No rebuild or kernel check was performed in this fidelity audit.
This limitation does not establish that the mechanical coherence gate passes.

Verdict: PASS

The current note accurately describes the Lean predicate, explicitly limits
its identification with the source to hp and hp3 on the rectangular domain,
and exposes the behavior of totalized operations outside that scope. Within
that scope, the source's five conditions, quantifiers, gradient and trace
meaning, and finite energy terms are preserved under the recorded rulings.
This verdict does not assert unconditional fidelity on arbitrary data or a
successful run of the unavailable mechanical coherence check.
