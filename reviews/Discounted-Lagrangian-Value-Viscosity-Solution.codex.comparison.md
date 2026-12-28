# Fidelity audit: Discounted-Lagrangian-Value-Viscosity-Solution

Auditor: codex. Date: 2026-12-15.

## Source premises reconstructed before reading Lean

Source checked: Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`literature/books/Tran2021/chapter2-HJ.tex`, Chapter 2 opening and lines
647–685 (Theorem 2.18 and Remark 2.19). The source files are available in
the shared literature checkout; this worktree has no literature directory.
For arbitrary finite Euclidean dimension n, fix a real discount λ > 0.
The Hamiltonian H : Rⁿ × Rⁿ → R is C² jointly; for EVERY R > 0 it is
bounded and uniformly continuous on Rⁿ × B(0,R); for EVERY x its momentum
section is convex; and H(x,p)/|p| tends to +∞ as |p| tends to infinity,
UNIFORMLY in x. L(x,v) = sup_p (p·v − H(x,p)) is the Legendre transform
(Section 2.3, lines 474–540). For EVERY x the proposed value is the infimum
of ∫₀∞ exp(−λs)L(γ(s),−γ′(s)) ds over paths starting at x whose velocity is
integrable on EVERY finite positive interval. The ODE convention at lines
67–74 and Remark 2.19 identify these as locally absolutely continuous paths,
γ(s)=x+∫₀ˢω, with unrestricted velocities in Rⁿ. Mere existence of an a.e.
derivative is insufficient (the Cantor function); the recorded correction is
`paper_registry/misprints/Tran2021.md`, row 87, finding TRAN-DEF-2-22-AC.
The source's integral admits +∞ costs, which cannot lower the infimum when
finite competitors exist; no minimizer is required. The conclusion of
Theorem 2.18 is that this u is a viscosity solution of λu+H(x,Du)=0 on ALL
of Rⁿ, with both test inequalities. It does not assert uniqueness in this
theorem or introduce a chosen optimal path.

For viscosity tests, EVERY C¹ test touching u from above at EVERY x₀
must give λu(x₀)+H(x₀,Dφ(x₀))≤0, and touching from below gives ≥0.
The value is bounded and uniformly continuous in the usual solution class.
Theorem 2.18 retains C², convexity, strip BUC, and uniform superlinearity;
it neither assumes the solution inequality nor assumes DPP or Lipschitz
regularity as an independent input. The sign in L(γ,−γ′) must produce H(x,Du),
not H(x,−Du). Constants or tests cannot depend on a selected minimizing path.


## Binder and hypothesis inventory

Repeated binders with the same role are listed once, with their scope stated.
There is no project-defined structure hiding additional assumptions; the
admissibility predicate has the two conjuncts expanded below.

| Binder or hypothesis | Classification | Meaning and scope |
|---|---|---|
| n : ℕ | standing | Finite Euclidean dimension, shared by all declarations; the harmless zero-dimensional case is checked below. |
| H : Rⁿ → Rⁿ → ℝ | source | Arbitrary Hamiltonian satisfying the listed premises. |
| lam : ℝ | source | Discount, universally quantified before output witnesses. |
| hlam : 0 < lam | source | Strict positive discount. |
| hH_bdd | source | For every positive momentum radius, a bound uniform in position. |
| R : ℝ in hH_bdd | source | Every radius. |
| 0 < R in hH_bdd | source | Positive ball radius. |
| M : ℝ in hH_bdd | source | Existential bound may depend on H and R, not x or p. |
| x : Rⁿ in hH_bdd | source | Every spatial point, after the bound M is chosen. |
| p : Rⁿ in hH_bdd | source | Every momentum in the specified ball. |
| ‖p‖ < R in hH_bdd | source | Open momentum ball, as printed. |
| hH_uc | source | Uniform continuity of uncurry H on each position/momentum strip, in all three theorems. |
| R : ℝ in hH_uc | source | Every strip radius. |
| 0 < R in hH_uc | source | Positive radius, no uniform modulus over all radii asserted. |
| hH_conv | source | ConvexOn ℝ univ (H x) for every x. |
| x : Rⁿ in hH_conv | source | Arbitrary position for momentum convexity. |
| hH_sup | source | Uniform superlinearity, expanded without a possibly junk spatial infimum. |
| K : ℝ in hH_sup | source | Every requested linear growth coefficient. |
| R : ℝ in hH_sup | source | Existential threshold depending on H,K, but not x,p. |
| x : Rⁿ in hH_sup | source | Every position, after the threshold is selected. |
| p : Rⁿ in hH_sup | source | Every momentum. |
| R ≤ ‖p‖ in hH_sup | source | Outside the threshold; R may always be enlarged to be positive. |
| L argument of admissibility/action/value | typing | Fixed expression lagrangianOfHamiltonian H, not another assumed cost. |
| x : EuclideanSpace ℝ (Fin n) | source | Arbitrary starting point, not a chosen point; universal wherever it occurs. |
| EuclideanSpace, Fin n and real norm/inner-product/volume instances | typing | Concrete finite-dimensional Euclidean geometry and Lebesgue integration; no variable Banach target. |
| path.x | source | Initial position; same x as the action. |
| path.t | standing | Initial time, instantiated to 0 throughout. |
| path.ω | source | Velocity generating the absolutely continuous path. |
| path.s | source | Time at which the primitive is evaluated. |
| path integration variable σ | typing | Bound dummy variable of the velocity integral. |
| DiscountedLagrangianAdmissible.T : ℝ | source | Every finite time horizon, universally quantified. |
| DiscountedLagrangianAdmissible: 0 ≤ T | standing | Nonnegative time; T=0 adds an automatic zero-length integral. |
| DiscountedLagrangianAdmissible first conjunct: IntervalIntegrable ω volume 0 T | standing | Locally absolutely continuous trajectory convention, source ODE integral formula and Remark 2.19; recorded reading in misprints row 87. |
| DiscountedLagrangianAdmissible second conjunct: IntegrableOn discounted cost (Ioi 0) | ruled (plan.md section 14, setting and generality) | Finite-cost encoding of the extended infimum; equivalence under the source assumptions is justified below. |
| Cost integration variable s : ℝ | typing | Lebesgue integral over positive times; not a time-dependent discount. |
| Value set-comprehension variable r : ℝ | typing | A real action value, used only with r = J(x,ω). |
| Value existential velocity ω : ℝ → Rⁿ | source | All admissible velocities, not a selected optimal trajectory. |
| Value membership: admissibility and r = J(x,ω) | source | Exactly the finite admissible action set, with the finite-cost convention above. |
| lagrangianOfHamiltonian.H | source | Same H; no hidden smoothness premise. |
| lagrangianOfHamiltonian.x | source | Arbitrary position. |
| lagrangianOfHamiltonian.v | source | Arbitrary velocity at which the conjugate is evaluated. |
| conjugate.E and its normed real vector space instances | typing | Instantiated to Rⁿ; no extra geometric hypothesis. |
| conjugate.f | typing | The fixed extended-real embedding p ↦ H(x,p). |
| conjugate.p (continuous linear functional) | typing | The fixed functional innerSL ℝ v, representing dot product with v. |
| conjugate supremum variable p′ : Rⁿ | source | All momenta, yielding sup(p′·v−H(x,p′)). |
| IsStaticViscositySolution.n / subsolution.n / supersolution.n | typing | The same finite dimension n. |
| IsStaticViscositySolution.Ω and the two half-predicates.Ω | source | Instantiated to all of Rⁿ, an open set. |
| IsStaticViscositySolution.F and the two half-predicates.F | source | Exactly (x,r,p) ↦ lam*r + H x p. |
| F binder x | source | Spatial point of the PDE. |
| F binder r | source | Scalar solution value, evaluated at u(x). |
| F binder p | source | Test gradient; H is evaluated at p, not −p. |
| IsStaticViscositySolution.u and the two half-predicates.u | typing | The fixed discounted value, not a separately assumed solution. |
| Solution first conjunct: IsStaticViscositySubsolution | source | Full upper-test inequality. |
| Solution second conjunct: IsStaticViscositySupersolution | source | Full lower-test inequality. |
| x in the two viscosity predicates | source | Every spatial point. |
| x ∈ Ω | source | All points here since Ω=univ. |
| p in the two viscosity predicates | source | Every Fréchet supergradient or subgradient, respectively. |
| p ∈ frechetSuperdiffWithin Ω u x | source | Upper-test condition in Definition 1.9. |
| p ∈ frechetSubdiffWithin Ω u x | source | Lower-test condition in Definition 1.9. |
| frechetSuperdiffWithin / frechetSubdiffWithin.E | typing | Here Rⁿ, not an arbitrary PDE domain. |
| Their NormedAddCommGroup and InnerProductSpace instances | typing | Canonical Euclidean instances. |
| Their Ω argument | ruled (pending_decisions.md, R13) | Differentials relative to Ω; Ω=univ here, so the relative filter is the ambient filter. |
| Their u argument | typing | The fixed value function. |
| Their x argument | source | The point of the differential. |
| Their set-comprehension variable p | source | Candidate gradient vector. |
| Their ε : ℝ | source | Every error tolerance in the little-o differential condition. |
| Their 0 < ε | source | Positive tolerance. |
| Their eventual variable y near x within Ω | source | All sufficiently close spatial points in the differential definition. |
| Continuity kept outside the viscosity predicates | ruled (pending_decisions.md, R13) | Explicitly disclosed in the note and supplied here by the companion Lipschitz result, not assumed as a hidden field. |

## Source against note; note against Lean

All three theorem signatures at
`lean/PDEBase/HamiltonJacobi/DiscountedLagrangianViscosity.lean:439`, `:562`,
and `:837` exactly match the three signatures in
`Challenges/PDEBase/HamiltonJacobi/DiscountedLagrangianViscosity.lean:33`,
`:50`, and `:70`, ignoring whitespace. The note reproduces their four premises
and explicitly states the omission of the source's C² hypothesis. Its explanation
that continuity is proved separately is accurate: the solution predicate is
just the conjunction of both inequalities. R13 in `pending_decisions.md`
records this convention. The companion Lipschitz theorem under identical
hypotheses supplies continuity, so together the results yield the entire
continuous source solution, not merely a possibly discontinuous test predicate.
Neither DPP nor Lipschitz regularity is a hypothesis of these target statements.

The source's quotient growth condition is exactly the uniform quantifier order
in hH_sup: first K, then a common R, then all x,p. Enlarging R handles the
nonzero momentum needed in the quotient. Strip boundedness prevents a junk
infimum over x in that source notation. Open balls agree with the source;
using larger balls also supplies all closed-ball estimates needed below.

The locally absolutely continuous reading is justified by the source's ODE
convention and Remark 2.19, and is recorded in misprints row 87. It is not a
silent restriction to smooth curves. The target uses all finite-cost L¹
velocities, with no minimizer, derivative of u, or selected feedback control.

## Independent proof sketch, including the stronger nonsmooth setting

The generality without C² is valid in the concrete Euclidean setting allowed
by plan.md section 14: finite convex continuous momentum sections and uniform
superlinearity give a finite continuous L, Fenchel inequality and H=L*. The
bounds/DPP/straight-segment argument gives bounded Lipschitz u. These steps
need only strip BUC, convexity and growth, not a derivative of H.

For a C¹ upper test φ normalized by φ(x)=u(x), run velocity −v for a small
time h. Its path is x−sv and its Lagrangian argument is v. DPP gives
0≤∫₀ʰ exp(−λs)[L(x−sv,v)−λφ(x−sv)−Dφ(x−sv)·v]ds.
Divide by h and let h decrease to zero. Thus λu(x)+Dφ(x)·v≤L(x,v) for every
v. Taking the conjugate supremum yields λu(x)+H(x,Dφ(x))≤0. This verifies
the sign and involves differentiating a C¹ test, never the value function.

For a lower test ψ, suppose λu(x)+H(x,Dψ(x))<0. After normalization it remains
at most −a<0 on a small ball, by continuity. Choose a sufficiently short h,
and ε-optimal full admissible paths with ε arbitrarily small. Their total
cost is uniformly bounded above by u(x)+1 and bounded below using L≥m.
Hence the nonnegative weighted cost L+|m| on [0,h] is uniformly bounded.
Uniform superlinearity of L gives, for any A>0, an inequality
|v|≤M_A+(L(x,v)+|m|)/A. Choose A large, then h small: integrating this shows
all such near-optimal paths stay inside the test ball. This does NOT infer
compactness from mere L¹ boundedness, or bound each velocity pointwise.

The chain rule for the C¹ function exp(−λs)ψ(γ(s)) along a locally absolutely
continuous path is applicable: its derivative coefficients are bounded on the
compact path image and multiply an L¹ velocity. Fenchel gives
L(γ,−ω)+Dψ(γ)·ω−λψ(γ)≥−H(γ,Dψ(γ))−λψ(γ)≥a.
Consequently the segment cost plus exp(−λh)u(γ(h)) exceeds u(x) by at least
a∫₀ʰ exp(−λs)ds. Near optimality gives the reverse bound with error ε.
Let ε decrease to zero at this fixed positive h for a contradiction. This
proves the supersolution assertion and justifies the omitted smoothness
hypothesis independently. Dimension zero reduces to u=−H(0,0)/λ.

The test characterization is the source's Theorem 1.8 and Definition 1.9,
`literature/books/Tran2021/chapter1-HJ.tex:403` and `:475`. Unfolding
`lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean` gives precisely the
positive-epsilon little-o inequalities for Fréchet differentials. At Ω=univ
relative and ambient neighborhoods are equal. At y=x the inequalities are
identities, so retaining that point introduces no hidden restriction.

## Constants, definitions, vacuity and traps

There is no existential constant or optimal control in the conclusion. Bounds
and Lipschitz constants in the proof depend on H, λ and n and are uniform over
space. Test neighborhoods and near-optimal controls may additionally depend
on the test, touching point, tolerance, and chosen short time. Nothing asserts
a common optimizer or a spatially measurable selection of optimizers.

All local definitions pass body/carrier/representative/characterization/choice
checks in this theorem's regime: the conjugate is a genuine finite supremum,
its EReal.toReal cannot return a spurious zero, and the action infimum is
nonempty and bounded below with all counted costs integrable. The two viscosity
predicates express all upper/lower tests with the correct signs; their
conjunction has no extra fields. No arbitrary choice enters the stated u.
The proof uses fderiv only with C¹ tests, and integrates genuine L¹ terms.

H(x,p)=|p|²/2 with λ>0 yields L=|v|²/2 and u=0, a nonvacuous solution. More
sharply, H(x,p)=|p|²/2+a yields u=−a/λ, checking the zeroth-order term. For a
sign-sensitive test in dimension one, H(x,p)=(p−cos x)²/2−sin x satisfies all
premises and has L(x,v)=v²/2+v cos x+sin x. The cost is at least sin x and
zero velocity attains sin x when λ=1: integration of
exp(−s)[sin γ−cos γ·ω] gives sin x, with the nonnegative kinetic remainder.
Thus u=sin x. The correct PDE is u+H(x,u′)=0, whereas replacing u′ by −u′
fails at x=0. Both the Lean and the note have the correct sign; the note's
warning about the opposite sign is justified.

Readability is standard Euclidean viscosity theory. The full subsolution and
supersolution conclusions are both present, and continuity is independently
available under the same assumptions with its omission explicitly recorded.
This is not a weak surrogate or a circular solution predicate hidden as an
assumption. There is no unsupported claim of uniqueness in these targets.

Known traps: no compact-support density assertion, scalar L∞ duality,
weak compactness of an L¹-bounded sequence, or unspecified vector target occurs.
The path target is explicitly finite-dimensional Euclidean space. No arbitrary
`Classical.choose` or optimizer is part of the value definition. All functions
are pointwise representatives: changing a velocity on a Lebesgue-null set of
nonnegative times leaves every primitive unchanged, the cost unchanged a.e.,
and thus admissibility and action unchanged. Negative-time values are unused.

## Mechanical checks and scope of this audit

`mfg.py coherence` was run without a write option. It reported one problem:
`book/PDEBase/Control/Discounted-Lagrangian-Value.tex` does not match its note.
It also reported the project-wide backlog of 371 upstream declarations without
notes. It printed no argument-free-Prop warning for these statements. Inspection
of the local definitions likewise found no fixed proposition substituted for a
hypothesis or conclusion. The book synchronization problem is recorded here;
no generated file was changed, and this is not a claim that coherence passes.

The source hashes for `chapter1-HJ.tex` and `chapter2-HJ.tex` match
`paper_registry/inventory/Tran2021-sources.sha256`. No other auditor's comparison
was read. This is a source/statement audit, not a new build or kernel replay.
Only the five requested comparison files were edited. The final read-only
`mfg.py audit-form` check passed for this comparison.

Verdict: PASS
The three statements, interpreted with the recorded continuity convention,
match the note and recover Theorem 2.18. The nonsmooth strengthening, quantifier
order, velocity sign and complete viscosity conclusions are justified above.
