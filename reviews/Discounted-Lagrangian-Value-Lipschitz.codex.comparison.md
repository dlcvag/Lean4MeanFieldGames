# Fidelity audit: Discounted-Lagrangian-Value-Lipschitz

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

Theorem 2.9 (lines 322–342) assumes the preceding compact-control setup.
It asserts ||u||∞≤C/λ. With λ₀=||D_x b||∞, it asserts Lipschitz regularity
only for λ>λ₀, every Hölder exponent α<1 for equality, and exponent λ/λ₀
for 0<λ<λ₀. It does NOT itself state Lipschitz regularity of the unbounded
Lagrangian control problem. An analogous project result must therefore be
proved independently. Its constants may depend on H, λ, and dimension but
must be uniform over x (and over x,y for the Lipschitz estimate).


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
| hH_uc | source | Uniform continuity of uncurry H on each whole position/momentum strip; absent from the absolute-bound theorem. |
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
| C : ℝ in absolute-bound conclusion | ruled (plan.md section 7, project lemmas) | Existential before every x, uniform absolute bound. |
| x : Rⁿ in absolute-bound conclusion | source | Every spatial point. |
| K : NNReal in Lipschitz conclusion | ruled (plan.md section 7, project lemmas) | Existential finite nonnegative Lipschitz constant, chosen before any pair x,y. |
| x,y in LipschitzWith | source | All pairs of points; global Lipschitz estimate. |

## Comparison and scope

The note correctly separates the absolute-bound hypotheses from the additional
uniform-continuity hypothesis used for the Lipschitz conclusion. Its Statement
and both signatures at `lean/PDEBase/Control/DiscountedLagrangianValue.lean:580`
and `:601` agree. Their challenge signatures at
`Challenges/PDEBase/Control/DiscountedLagrangianValue.lean:130` and `:143`
are identical ignoring whitespace. No C² or hidden differentiability premise
is present. The note explicitly says this is a project lemma, not Theorem 2.9
applied outside its compact-control assumptions (plan.md section 7).

The stated comparison with Theorem 2.9 is accurate, including its three discount
regimes. For its illustrative one-control example, y(s)=asinh(eˢ sinh x), so
the time to reach 1 is log(sinh(1)/sinh(x)); the subsequent running cost is 1.
The displayed lower bound follows from that tail, and shows why Lipschitz
regularity is not automatic in the book's small-discount compact-control case.

## Independent proof and dependence of constants

Choose B₀ bounding |H(x,0)| uniformly. Fenchel's formula at p=0 gives L(x,v)≥−B₀.
Uniform superlinearity with coefficient zero, together with strip boundedness
inside a larger ball, gives H(x,p)≥−B₁ uniformly in x,p. Consequently L(x,0)≤B₁.
The bounds lemma yields −B₀/λ≤u(x)≤B₁/λ and therefore an absolute constant
C=max(B₀,B₁)/λ after making B₀,B₁ nonnegative. Convexity of each finite real
section H(x,·) gives continuity of that section on all of Rⁿ, even without
hH_uc; superlinearity makes the momentum supremum finite and attained.
There is no need for spatial measurability in the absolute-value assertion:
only finite admissible actions and the zero competitor are used there.

For the Lipschitz assertion, superlinearity confines the supremum for |v|≤1
to a common bounded momentum ball: outside a large ball,
p·v−H(x,p) tends uniformly to −∞. Strip bounds then give a uniform M≥0
with |L(x,v)|≤M for |v|≤1. Strip uniform continuity of H transfers through
this bounded supremum to continuity of L, so its cost on every straight
finite segment is integrable. For x≠y set d=|x−y| and ω=(y−x)/d until time d.
The segment inequality gives
u(x)−u(y)≤Md+(exp(−λd)−1)u(y)≤(M+λC)d.
Exchange x,y. Thus K=M+λC is a valid finite nonnegative Lipschitz constant.
No derivative of H, compact control set, or regularity of an optimizer is used.
This directly verifies the nonsmooth generality; dimension zero just has one
point, so its Lipschitz condition is automatic.

C and K may depend on H, λ and dimension through its bounds and growth moduli,
but not on x,y or any path. Both existential quantifiers occur outside their
spatial quantifiers. The theorem does not promise a constant uniform in λ;
the source comparison likewise makes no such unsupported promise. NNReal is
only the correct carrier for a nonnegative Lipschitz constant.

## Definition and failure probes

Body/type/characterization checks pass for the conjugate: the extended supremum
is exactly sup_p(p·v−H(x,p)); the real inner product is symmetric. It is bounded
below by −H(x,0), bounded above by superlinear growth plus compact-ball bounds,
and therefore finite; EReal.toReal never collapses an infinity here. There is
no selected representative or maximizer in its value. The action/value checks
pass by finite-cost admissibility, a global lower bound, and the zero competitor.
Spatially discontinuous H in the absolute-bound theorem does not cause a false
claim of equality with every extended path cost: the note defines u over the
admissible costs only. For Lipschitz and source use, continuity restores that
identification. There are no fderiv evaluations or zero-denominator inputs.

H(x,p)=|p|²/2 satisfies every premise in positive dimension, gives L=|v|²/2
and u=0. Constants may be C=K=0. With H=|p|²/2+a, u=−a/λ, checking signs
and nonzero absolute bounds. At dimension zero the conjugate equals −H(0,0)
and u=−H(0,0)/λ. The restriction λ>0 is necessary for this argument; for example
constant positive L at λ=0 has no finite admissible action. The conclusions
are the full global bound and Lipschitz assertion advertised, not merely
continuity at a fixed point or estimates along a selected control.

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
Both project regularity statements match the note and challenge. The independent
segment argument proves the asserted generality and the correct uniformity of witnesses.
