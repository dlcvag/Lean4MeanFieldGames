# Fidelity comparison: Evaluation-Cones

## Source premises, reconstructed before reading note or Lean

Source: `literature/books/Tran2021/chapter-convextorus.tex:103–123,315–323`. Fix dimension n and h>0. The control space is the closed Euclidean ball of radius h; positions are in the unit flat torus. For every continuous real cost phi on torus × control ball, H_phi(y,p)=max_{|v|≤h}(p·v-phi(y,v)). For lambda>0, F_lambda consists of every pair (phi,u) of continuous functions on these respective compact domains such that u is a viscosity subsolution of lambda u+H_phi(y,Du)≤0 everywhere. For arbitrary torus point z, G_{z,lambda} consists exactly of phi-lambda u(z) for pairs in F_lambda. The separately defined F_0 uses H_phi(y,Du)≤0, and G_0 consists of costs admitting such a u. The original H is continuous, convex and coercive, but is replaced here by each H_phi; there is no extra condition selecting phi or u from a fixed solution. These are definitions, not assertions of convexity or measure representation.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ`, Euclidean and torus dimension | standing |
| `h : ℝ`, control radius in all four definitions | source |
| `lam : ℝ`, discount parameter in `evalSet` and `evalCone` | source |
| Specialization `lam = 0` for `evalSetZero` and `evalConeZero` | source |
| `z : ℝⁿ`, lift of evaluation point | source |
| Pair `p = (φ,u)` tested for `evalSet` membership | source |
| `φ : ℝⁿ × ℝⁿ → ℝ`, cost lift | source |
| `u : ℝⁿ → ℝ`, candidate subsolution lift | source |
| `IsPeriodicContinuousOnBall h φ` | source |
| Its `ContinuousOn φ (univ ×ˢ closedBall 0 h)` conjunct | source |
| Its universal velocity `v` and hypothesis `v ∈ closedBall 0 h` | source |
| Its `IsPeriodic (fun y => φ (y,v))` conjunct | source |
| Lattice vector `k : Fin n → ℤ` in each `IsPeriodic` | standing |
| Position `x` and equality under integer translation in each `IsPeriodic` | standing |
| `Continuous u` | source |
| `IsPeriodic u` | source |
| `IsStaticViscositySubsolution univ F u` | source |
| `F`'s position `y`, scalar `r`, momentum `q`, with body `lam*r + H_φ(y,q)` | typing |
| Every test point `x` and `x ∈ univ` in the subsolution predicate | source |
| Every `p ∈ frechetSuperdiffWithin univ u x` and inequality `F x (u x) p ≤ 0` | source |
| Superdifferential's `ε : ℝ`, `0 < ε` | source |
| Nearby `y` along `𝓝[univ] x`, and `u y ≤ u x + p·(y-x) + ε‖y-x‖` | source |
| Generic `E`, normed additive group and real inner product instances of `frechetSuperdiffWithin`, instantiated to ℝⁿ | typing |
| `f`, candidate output of `evalCone` | source |
| Existential `φ` in `evalCone` | source |
| Existential `u` in `evalCone` and `evalConeZero` | source |
| Pair membership in `evalSet` or `evalSetZero` | source |
| Output equality `f = fun q => φ q - lam * u z` | source |
| `q`, cost evaluation point in that equality | typing |
| Cost `φ` tested for `evalConeZero` membership | source |
| Hamiltonian evaluation `y,p` and velocity `v ∈ closedBall 0 h` | source |

The project dependencies used here are predicates, not bundles with concealed fields. `PeriodicContinuousBall` is not used in the bodies of these four definitions: `IsPeriodicContinuousOnBall` is used directly. `SmoothPeriodic` and `IsCoerciveStaticHamiltonian` are not assumptions. In particular, no differentiability of u is secretly required. The table expands the actual predicates. The underlying source test definition was checked in `literature/books/Tran2021/chapter1-HJ.tex:392–407,475–480`.

## Source against note; note against Lean

`lean/PDEBase/Spec/HamiltonJacobi/EvaluationCones.lean:70` includes all four required conditions: cost continuity/periodicity, continuity of u, periodicity of u, and the viscosity inequality on the entire Euclidean space. Lines 81, 87 and 95 implement exactly the image by subtracting the constant `lam * u z`, the zero-discount specialization, and existential projection onto costs. In particular the subtraction is not `lam * u(y)` and the zero cone does not require u=0.

The source discount domain is lam>0, with zero treated separately, and its control radius is h>0. The note explicitly defines the same formulas also for other real parameters and discloses the negative-radius junk case. This is a total extension of definitions, not an assertion of the source's analytic theorems at those parameters. The comparison with the source is on h>0 and lam>0 or lam=0; no coercivity or maximum interpretation is endorsed at h≤0. No added hypothesis restricts the source inputs. In particular, a positive-radius guard is not silently assumed to be present in the Lean signature.

The lifts have free values outside the control ball. Precisely, the restriction map sends the formal F_lambda onto the source F_lambda and its inverse image is the formal F_lambda; the same holds for G. For the latter reverse implication, if the restricted cost equals φ-lam*u(z), extend φ outside the ball to equal the given lifted output plus lam*u(z). This is allowed because only the restriction is constrained. This proves full correspondence despite the larger carrier, not merely consistency of some examples. The note explicitly discloses this noninjective representation.

For viscosity, `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:49,73` uses the correct superdifferential and inequality direction. On `univ`, the relative neighbourhood filter is the ambient one; the ε estimate is equivalent to Tran's limsup condition. At y=x it adds only equality, so including that point is harmless. Local torus charts lift to translations on ℝⁿ, preserving these tests, and integer periodicity makes the PDE independent of the lift. The generic relative-set convention is recorded in `pending_decisions.md`, R13; no boundary extension is needed here because univ is open.

## Definition-specific verdicts

- Bodies: PASS for all four definitions, with exactly the source's image/projection quantifiers on its parameter range.
- Carriers/types: PASS as the explicitly disclosed space of lifts; not literally the source's space of functions on the torus-ball product. Restriction gives the correspondence proved above.
- Independence of representatives: PASS. Changing a cost off the strip changes the ambient function but does not change membership or its Hamiltonian on the strip. Changing z by an integer vector leaves u(z) unchanged. There is no quotient equality being incorrectly identified with equality of extensions.
- Characterization: PASS on the source's stated parameter domain; the note's formulas also accurately state the broader Lean definitions. They do not prove or claim a representation theorem outside that domain.
- Arbitrary choices: PASS on the source domain. No representative or witness is chosen by the definitions. The witnesses φ,u are existential and may depend on h, lam, z and the candidate f, precisely as in the source. Outside that domain, h<0 uses the real empty-supremum convention, explicitly disclosed by the note; it has no source interpretation as a maximum.

For h>0, continuity of each velocity slice on the compact nonempty ball makes the supremum finite and attained. Thus the unbounded-cost problem in the companion note cannot enter evalSet membership. The pair (0,0) belongs for every lam: H_0(y,0)=0 and the superdifferential of the constant zero function is {0}. Conversely the constant cost -1 and u=0 fail the subsolution inequality, since H_{-1}(y,0)=1. These demonstrate nonvacuity and a genuine constraint. There is no use of a totalized derivative or integral, nor a support, scalar-duality, vector-target or L1 compactness trap. These are the full sets needed for the source's subsequent cone theorems, not weakened theorem targets. The separately audited false unrestricted-supremum sentence in the companion note is not needed here: this note correctly restricts costs by continuity.

Verdict: PASS
The four definitions match the source through the disclosed periodic-lift representation; the note accurately distinguishes the total parameter extension from the source's positive-radius setting.

## Mechanical checks and scope

Ran `mfg.py coherence` without writes. It emitted no mechanical warning for these declarations (in particular, no argument-free Prop in their closure). It returned failure only because `docs/ledger.csv` is stale, and reported 459 upstream declarations lacking notes globally; neither is evidence of a fidelity failure here. No ledger was regenerated. This is a source/text fidelity audit, not a new compilation or kernel replay. There is no challenge assigned to this definition audit. No other system's comparison was read.

The citation key `tranHamiltonJacobiEquationsTheory2021` matches the canonical bibliography entry for Hung Vinh Tran, AMS GSM 213 (2021). The author's LaTeX in `literature/books/Tran2021/` was read from the main checkout's literature directory because this worktree has no literature directory. The recorded misprints in `paper_registry/misprints/Tran2021.md` do not alter these definitions. Source locations below are repository-relative.

Validation: `mfg.py audit-form` accepted this comparison, including its verdict and binder table. Only the four requested comparison files were written; no audit record, approval or git write was made.
