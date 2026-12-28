# Static viscosity subsolutions: maximum and supremum

Auditor: codex (OpenAI). Date: 2026-12-10.

## Source premises, recorded before reading the note or Lean

I read the source and wrote this section before opening the target note, its Lean,
or its challenge. No other auditor's comparison was consulted.
The worktree has no `literature/` directory; I read the source in the main
checkout's literature collection. All source references below use its
repository-relative names.

The bibliography entry `tranHamiltonJacobiEquationsTheory2021` identifies Hung
Vinh Tran, *Hamilton--Jacobi Equations: Theory and Applications*, GSM 213, AMS,
2021. The primary passage is `literature/books/Tran2021/chapter1-HJ.tex:1442-1499`,
the Perron subsection, equation `Lec9-Static` and lemma
`inf of subsolution is subsolution` (Lemma 1.29).

The printed equation is `u(x) + H(x, Du(x)) = 0` on all of real Euclidean
space R^n. The lemma quantifies over a continuous real Hamiltonian
`H : R^n × R^n → R`, an arbitrary family indexed by `I`, and continuous
real functions `u_i`, each a viscosity subsolution of this same equation.
Define `u(x) = sup_i u_i(x)` for every x. Assume this supremum is finite
and continuous; conclude that u is a viscosity subsolution. Nonemptiness
of I is implicit in the finite real supremum: the empty extended-real
supremum is minus infinity. Finiteness means pointwise boundedness above,
not a uniform bound in x or a bound on the absolute values of the family.
No coercivity, convexity, bounded domain, uniform continuity, countability
of I, or common Lipschitz constant is assumed. The earlier comparison and
Bernstein hypotheses do not carry into this explicitly stated lemma.
The preceding sentence states closure under the maximum of two subsolutions.
The following paragraph mentions the semicontinuous-envelope extension,
but the printed lemma itself assumes continuity of the supremum.

Standing conventions: `appendix-HJ-notions.tex:19-39` specifies finite-dimensional
real Euclidean space, its Euclidean inner product and norm. Chapter 1,
`chapter1-HJ.tex:392-486`, defines superdifferentials at interior points of an
open set Ω by the upper first-order difference-quotient condition, proves
equivalence with C^1 touching functions, and defines continuous static
subsolutions by `F(x,u(x),p) ≤ 0` for every x in Ω and every p in D^+u(x).
For this lemma, F is `r + H(x,p)` and Ω is all of R^n. The test quantifiers
are universal: every C^1 test function and every local upper contact point.
Strict contacts can be replaced by local contacts, and equality of test
value and solution value can be arranged by a constant shift
(`chapter1-HJ.tex:333-335,378-387`). No boundary condition is imposed.

The source proof chooses, for each fixed contact point and test function,
members approaching the supremum there, then maximizers after adding a
quadratic strictification. These witnesses may depend on that contact,
test, radius, family and approximation index. There is no asserted uniform
constant or universal maximizing member. Its final displayed subsolution
test at line 1495 has `H(x_n, φ(x_n))`; the type-correct argument is
`Dψ(x_n)`, converging to `Dφ(x_0)`. This is a proof misprint, not a premise.

## Verdict and scope

Verdict: PASS

All five statements faithfully implement the note. The full printed continuous
supremum result is present as `isStaticViscositySubsolution_add_iSup`; the other
forms are explicitly disclosed generalizations or reindexings, with the
independent proofs below. In particular, the note now correctly describes the
relative superdifferential on arbitrary sets, including its larger value at
isolated points. No hypothesis is excess, and no counterexample to any of the
five statements was found.

I compared `vault/PDEBase/HamiltonJacobi/Static-Viscosity-Subsolution-Supremum.md`
with `lean/PDEBase/HamiltonJacobi/StaticSupremum.lean:55,88,238,275,290` and
`Challenges/PDEBase/HamiltonJacobi/StaticSupremum.lean:29,45,63,83,98`.
The five challenge signatures are identical to the production signatures
after whitespace normalization. The challenge imports Mathlib and the shared
Spec definition, not the solution. I also inspected the definitions in
`lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:49,73` and the open-set
and C^1-test bridges in `StaticViscosity.lean` and `StaticViscosityTest.lean`
under `lean/PDEBase/HamiltonJacobi/`.

## Binder and hypothesis inventory

Write E = `EuclideanSpace ℝ (Fin n)`. Every row below is assigned exactly one
classification. A `ruled` entry names its authority; the proof sketches below
justify use of plan.md section 14 for generalizations. Repeated predicate
arguments and their internal quantifiers are expanded in the last table.
There are no project-defined structure fields hidden in these statements:
their exported local definition closures contain only
`IsStaticViscositySubsolution` and `frechetSuperdiffWithin`.
`IsCoerciveStaticHamiltonian`, although defined in the same Spec file, is not
used and contributes no fields or assumptions.

### Maximum: `isStaticViscositySubsolution_max`

| Binder or hypothesis | Classification | Meaning and evidence |
| --- | --- | --- |
| `n : ℕ` | standing | Finite Euclidean dimension; the zero-dimensional case is checked below. |
| `Ω : Set E` | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026) | Arbitrary set, with relative tests; no open-set assumption. |
| `F : E → ℝ → E → ℝ` | ruled (plan.md section 14; pending_decisions.md, R13) | General static equation; no regularity is needed for this maximum argument. |
| `u₁ : E → ℝ` | ruled (pending_decisions.md, R13) | First candidate, without continuity. |
| `u₂ : E → ℝ` | ruled (pending_decisions.md, R13) | Second candidate, without continuity. |
| `hu₁` | source | First function satisfies the subsolution inequality; relative interpretation is expanded below. |
| `hu₂` | source | Second function satisfies the same inequality for the same F and Ω. |

### Indexed supremum: `isStaticViscositySubsolution_iSup`

| Binder or hypothesis | Classification | Meaning and evidence |
| --- | --- | --- |
| `n : ℕ` | standing | Finite Euclidean dimension. |
| `ι : Type*` | source | The arbitrary index set I; its universe level is only typing. |
| `[Nonempty ι]` | standing | Explicitly excludes the empty family implicit in the source's finite real supremum. |
| `Ω : Set E` | ruled (plan.md section 14) | Local open Euclidean domain rather than just all of E. |
| `hΩ : IsOpen Ω` | ruled (plan.md section 14) | Allows compact balls inside the domain; source Definition 1.9 uses open domains. |
| `F : E → ℝ → E → ℝ` | ruled (plan.md section 14) | General equation rather than just r + H(x,p). |
| `hF_cont` | ruled (plan.md section 14) | Joint continuity on Ω × ℝ × E, extending source continuity of H; proof below. |
| `f : ι → E → ℝ` | source | Arbitrary indexed family of real functions. Values outside Ω are immaterial. |
| `hf_cont : ∀ i, ContinuousOn (f i) Ω` | source | Every family member is continuous on its domain. |
| `hf_sub : ∀ i, IsStaticViscositySubsolution Ω F (f i)` | source | Every member solves the same subsolution inequality. |
| `hbdd : ∀ x ∈ Ω, BddAbove (range (fun i => f i x))` | source | Finiteness of the supremum at each point, not a common global bound. |
| `hu_cont` | source | Continuity on Ω of the actual pointwise supremum. |

### Set supremum: `isStaticViscositySubsolution_sSup`

| Binder or hypothesis | Classification | Meaning and evidence |
| --- | --- | --- |
| `n : ℕ` | standing | Finite Euclidean dimension. |
| `Ω : Set E` | ruled (plan.md section 14) | The same open-domain generalization. |
| `hΩ : IsOpen Ω` | ruled (plan.md section 14) | The same interior-ball argument. |
| `F : E → ℝ → E → ℝ` | ruled (plan.md section 14) | The same general static equation. |
| `hF_cont` | ruled (plan.md section 14) | Joint continuity on Ω × ℝ × E. |
| `ℱ : Set (E → ℝ)` | source | Family represented by its members, with index type the subtype ℱ. |
| `hℱ_ne : ℱ.Nonempty` | standing | Nonempty family implicit in a finite real supremum. |
| `hℱ_cont : ∀ v ∈ ℱ, ContinuousOn v Ω` | source | Every member is continuous. |
| `hℱ_sub : ∀ v ∈ ℱ, IsStaticViscositySubsolution Ω F v` | source | Every member is a subsolution. |
| `hbdd : ∀ x ∈ Ω, BddAbove ((fun v => v x) '' ℱ)` | source | Pointwise upper boundedness of the set of values. |
| `hu_cont` | source | Continuity of x ↦ sSup of the value image of ℱ. |

### Additive maximum: `isStaticViscositySubsolution_add_max`

| Binder or hypothesis | Classification | Meaning and evidence |
| --- | --- | --- |
| `n : ℕ` | standing | Finite Euclidean dimension. |
| `H : E → E → ℝ` | ruled (pending_decisions.md, R13) | Source Hamiltonian; continuity is omitted where the maximum proof does not need it. |
| `u₁ : E → ℝ` | ruled (pending_decisions.md, R13) | First real function, without continuity. |
| `u₂ : E → ℝ` | ruled (pending_decisions.md, R13) | Second real function, without continuity. |
| `hu₁` | source | Subsolution of r + H(x,p) = 0 on all of E. |
| `hu₂` | source | Subsolution of the identical equation on all of E. |

### Additive supremum: `isStaticViscositySubsolution_add_iSup`

| Binder or hypothesis | Classification | Meaning and evidence |
| --- | --- | --- |
| `n : ℕ` | standing | Finite Euclidean dimension. |
| `ι : Type*` | source | Arbitrary index set I. |
| `[Nonempty ι]` | standing | Makes explicit the nonemptiness implicit in finiteness. |
| `H : E → E → ℝ` | source | The real Hamiltonian on E × E. |
| `hH_cont : Continuous (Function.uncurry H)` | source | Joint continuity of H in position and momentum. |
| `f : ι → E → ℝ` | source | The indexed family in Lemma 1.29. |
| `hf_cont : ∀ i, Continuous (f i)` | source | Continuity of every member on all of E. |
| `hf_sub` | source | Every member is a subsolution of r + H(x,p) = 0 on all of E. |
| `hbdd : ∀ x, BddAbove (range (fun i => f i x))` | source | The supremum is finite at every x. |
| `hu_cont` | source | The pointwise supremum is continuous on all of E. |

### Expanded definitions and nested quantifiers

The following rows apply at every occurrence in both hypotheses and conclusions.
They also cover the parameters of the two project definitions, so that packaging
does not hide a hypothesis. Predicate arguments Ω, F and u are the data already
listed above, not existentially supplied new objects.

| Binder or hypothesis | Classification | Meaning and evidence |
| --- | --- | --- |
| `IsStaticViscositySubsolution`: `n : ℕ` | standing | Finite Euclidean dimension. |
| Predicate parameter `Ω : Set E` | ruled (pending_decisions.md, R13) | Relative domain; source setting is open. |
| Predicate parameter `F : E → ℝ → E → ℝ` | source | Static operator in Definition 1.9. |
| Predicate parameter `u : E → ℝ` | ruled (pending_decisions.md, R13) | Ambient representative of a function on Ω, with continuity outside the predicate. |
| `x : E` in every subsolution assertion | source | Every test location. |
| `hx : x ∈ Ω` | source | Only points of the equation's domain. |
| `p : E` in every subsolution assertion | source | Every candidate supergradient. |
| `hp : p ∈ frechetSuperdiffWithin Ω u x` | ruled (pending_decisions.md, R13) | Relative supergradient condition; agrees with Definition 1.7 at interior points. |
| `frechetSuperdiffWithin`: `E : Type*` | typing | Carrier parameter, instantiated by finite Euclidean space here. |
| `[NormedAddCommGroup E]` | typing | Standard Euclidean addition, subtraction, norm and topology. |
| `[InnerProductSpace ℝ E]` | typing | Standard real Euclidean inner product. No arbitrary extra geometry is assumed. |
| Differential parameter `Ω : Set E` | ruled (pending_decisions.md, R13) | Set along which the limit is taken. |
| Differential parameter `u : E → ℝ` | source | The function whose first-order upper behavior is tested. |
| Differential parameter `x : E` | source | Base point, restricted by x ∈ Ω in all subsolution uses. |
| Set-comprehension parameter `p : E` | source | Vector in the superdifferential under test. |
| `ε : ℝ` | source | Every error tolerance in the limsup characterization. |
| `0 < ε` | source | Strictly positive tolerance, with arbitrarily small values allowed. |
| Eventual variable `y : E` | source | Nearby comparison point. |
| `y` tends to `x` through `𝓝[Ω] x` | ruled (pending_decisions.md, R13) | Relative neighborhood quantifier; its radius may depend on ε, p, x, u and Ω. |
| `i : ι` in `hf_cont` and `hf_sub` | source | Universal quantification over every family member. |
| `v : E → ℝ` in `hℱ_cont` and `hℱ_sub` | source | Universal quantification over candidate members. |
| `v ∈ ℱ` in those hypotheses | source | Restricts that quantification to the given family. |
| `x : E` in `hbdd` | source | Every point in the domain has its own finite bound. |
| `x ∈ Ω` in the general `hbdd` hypotheses | source | Domain restriction, absent in the whole-space specialization. |
| Bound `b : ℝ` implicit in `BddAbove` | source | Exists separately for each x; no uniform bound is asserted. |
| `a : ℝ`, `a ∈ range (fun i => f i x)` or the value image of ℱ | source | Every member value is ≤ b. |
| `i`, respectively `v` with `v ∈ ℱ`, inside `range` or `image` | source | Existential representation of a member value; no attainment of the supremum is assumed. |
| Product dummy `q : E × ℝ × E` in `hF_cont` | typing | Uncurrying of joint continuity; its three coordinates are x, r and p. |
| Dummy `x`, `r`, `p` in `fun x r p => r + H x p` | typing | Substitution of the source operator, without extra hypotheses. |
| Evaluation dummy `x` and index `i` in maximum/supremum expressions | typing | Binding the pointwise operations; same universal function arguments as above. |
| Universe levels of `Type*` and canonical Euclidean instances | typing | No restriction to finite or countable index families. |

## Source against note, and independent proofs of the generalizations

The Fidelity section identifies the exact lemma and preceding maximum remark,
and distinguishes the general F/open-domain form, arbitrary-set maximum,
set-family form, and whole-space additive specializations. It does not claim
the semicontinuous-envelope extension. Although the metadata `sources` list is
empty, the prose citation is unambiguous and was checked against the actual
source and canonical bibliography entry. The recorded proof misprint is indeed
row 32 of `paper_registry/misprints/Tran2021.md`; the note uses its corrected
gradient reading without changing the theorem.

For the maximum, put w = max(u₁,u₂). At each x ∈ Ω choose j ∈ {1,2} with
w(x) = u_j(x). If p is a relative supergradient of w, for every ε > 0 its
eventual upper inequality also bounds u_j(y), because u_j(y) ≤ w(y) and
their values agree at x. Thus p is a relative supergradient of u_j. Evaluate
the assumed inequality for u_j: F(x,w(x),p) ≤ 0. This proves the general
statement without openness, continuity, monotonicity in r, or convexity in p.
It also proves the additive maximum by substitution. R13 expressly leaves
continuity out of this predicate, and the note says so in its Statement.

For the general continuous supremum, fix x₀ ∈ Ω and a C^1 upper test φ for u.
Choose a positive radius so the closed ball K lies inside Ω and the contact
inequality holds on K. Set ψ(x) = φ(x) + ‖x − x₀‖². Nonemptiness and the
pointwise upper bound give i_k with f_{i_k}(x₀) > u(x₀) − 1/(k+1).
Continuity on compact K gives a maximizer x_k of f_{i_k} − ψ. Comparing
at x₀ and using f_{i_k} ≤ u gives

`‖x_k − x₀‖² < 1/(k+1)`.

The same inequalities squeeze f_{i_k}(x_k) between
`u(x₀) − 1/(k+1) + φ(x_k) − φ(x₀)` and
`u(x₀) + φ(x_k) − φ(x₀)`. Hence x_k → x₀ and f_{i_k}(x_k) → u(x₀).
For large k these maximizers lie in the interior of K, so subsolution testing
gives F(x_k,f_{i_k}(x_k),Dψ(x_k)) ≤ 0. Joint continuity of F and continuity
of Dψ imply F(x₀,u(x₀),Dφ(x₀)) ≤ 0. Continuity of u on the open domain
allows the equivalence of C^1 tests with all Fréchet supergradients, so this
is precisely the asserted predicate. No sign or monotonicity assumption on
F's r dependence is needed, since the r values converge, rather than merely
being compared by order. This proof justifies the generalization under
plan.md section 14 in the explicit Euclidean setting. Its identified use is
the local static Perron closure property, with the source's additive case
retained as a concrete corollary.

For the set form, take the index type to be ℱ itself, with f_i the underlying
function. Its range of values is exactly the evaluation image of ℱ. This is
a literal reindexing of the source family concept, not a new mathematical
assumption or a weaker surrogate theorem. The note clearly discloses that
the book does not print this separate formulation.

For the additive supremum, let Ω = E and F(x,r,p) = r + H(x,p); continuity
of H supplies precisely joint continuity of F. This recovers the entire
printed Lemma 1.29, not just a finite or countable supremum case.

## Definition checks, with separate assessments

`frechetSuperdiffWithin`:

- Body — PASS. The inequality has the correct upper sign, the base value u(x),
  the linear term ⟨p,y−x⟩, and a positive ε‖y−x‖ error for every ε > 0.
  At y = x it is an identity, so using an unpunctured neighborhood imposes
  no spurious condition. For y ≠ x, division by the positive norm yields
  exactly the source's upper first-order quotient condition.
- Carrier/type — PASS. The theorem uses real finite-dimensional Euclidean
  space throughout. The definition's inner-product-space parameters introduce
  no additional assumption when instantiated here.
- Independence of representatives — PASS on the domain used by the predicate.
  If u and v agree on Ω and x ∈ Ω, then their base values agree and all eventual
  comparisons along Ω agree, so their relative jets agree. F likewise matters
  only at x ∈ Ω. At an x outside Ω the raw definition can inspect u(x), but
  none of these subsolution statements tests such an x.
- Characterization — PASS under R13. On an open Ω and x ∈ Ω,
  `𝓝[Ω] x = 𝓝 x`, so these are precisely the ordinary Fréchet jets in Tran's
  Definition 1.7. On general sets they are relative jets, as the note now says.
  For Ω = {0}, every p qualifies because the only nearby domain point is 0.
- Arbitrary choice/junk — PASS. This is a directly defined set of vectors,
  with no chosen derivative, representative, supremum or zero fallback.

`IsStaticViscositySubsolution`:

- Body — PASS. It universally requires F(x,u(x),p) ≤ 0 at every domain point
  and every relative supergradient; the quantifiers are neither existential
  nor reversed, and the sign is the subsolution sign.
- Carrier/type — PASS. A predicate on the specified equation, domain and real
  function; no extra bundle or hidden field narrows the theorem.
- Independence of representatives — PASS, by the preceding equality-on-Ω
  argument. Values outside Ω do not change this predicate, even for (1).
- Characterization — PASS with the explicitly recorded convention. R13
  separates continuity from the predicate. On open Ω, with the separately
  assumed continuity in (2), (3) and (5), it characterizes exactly the source
  notion. In (1) and (4) the note explicitly uses the more general inequality
  predicate without continuity, and the maximum proof is valid for it.
- Arbitrary choice/junk — PASS. There is no choice or fallback in the body;
  the two project definitions have genuine arguments, not a fixed unproved
  proposition hidden behind a name.

## Quantifiers, witnesses, vacuity and boundary cases

All five conclusions are predicates of the specified pointwise function.
They assert no newly chosen solution, uniform constant or maximizing index.
The pointwise upper bound in `hbdd` may depend on x and the family. The
relative-jet neighborhood may depend on ε and the contact data. In the proof,
the active maximum branch may depend on x; the radius, approximating members
and contact points may depend on x₀, φ, the domain, family and k. These are
exactly the dependencies allowed in the source proof. Choosing a countable
approximating sequence at one fixed point does not restrict the original
index set to be countable.

The assumptions are satisfiable on nonempty domains with nonempty jets.
For example take Ω = E, H(x,p) = ‖p‖², F(x,r,p) = r + ‖p‖² and
f_i(x) = −i for i ∈ ℕ. Each constant's superdifferential is {0}, so its
subsolution inequality is −i ≤ 0; the supremum is 0, with bound 0 and
continuity. The set {constant(−i) : i ∈ ℕ} witnesses the set form, and the
constants 0 and −1 witness both maximum forms. On arbitrary sets an even
simpler witness is F ≡ −1, for which every relative jet satisfies the
inequality. Thus no theorem relies on an empty collection of admissible data.

Empty Ω is allowed and gives the expected vacuous equation on the empty
domain; it does not make the nonempty-domain results vacuous. Nonempty
families are still required. Dimension n = 0 is harmless: E has one point
and the only momentum is 0. The maximum proof remains the same; the supremum
claim reduces to passing a continuous real inequality to a finite real
supremum. No positive dimension assumption was silently lost.

The arbitrary-set maximum genuinely needs relative jets in its prose.
For Ω = {0} in R, the predicate requires F(0,u(0),p) ≤ 0 for every p,
not merely p = 0. Both the note's opening paragraph and the actual Lean
definition say this. The theorem remains true by selecting the active
function. The supremum results instead assume open Ω, so they do not
silently assert this stronger boundary statement on a closed domain.

Real `iSup` and `sSup` are conditional suprema. Nonemptiness and `hbdd`
make every supremum at a point of Ω the genuine least upper bound.
Outside Ω the total real-valued function can take a fallback value, but
`ContinuousOn` and the relative jets only use values on Ω. No proof step
imports an exterior fallback into the equation. Even in the ambient-test
bridge, openness supplies a neighborhood contained in Ω. The finite maximum
needs no boundedness assumption. There are no integrals or division operations
in the target predicates; the superdifferential avoids division entirely.
The proof's denominators k+1 and positive radii/tolerances do not vanish.
Its uses of `fderiv` and `gradient` are on C^1 tests, including the C^1
quadratic perturbation, so they do not exploit a nondifferentiability fallback.

An empty jet at an individual nonsmooth point is legitimate in viscosity
theory. It is not a global assumption making the conclusion automatic:
the nonempty-jet witnesses above test the inequality, and the compact-ball
argument supplies actual contacts for the supremum proof.

## Readability, target strength and mechanical checks

The note states every assumption in ordinary mathematical language. It
distinguishes the five results and explains both the relative-domain
convention and the extra generality. The full printed continuous-supremum
theorem is included. No endpoint exponent, boundary condition, coercivity,
convexity or uniform bound is being suppressed. The known traps involving
compact support under restricted measures, L-infinity duality, vector-valued
target assumptions and L1 weak compactness do not arise: these are scalar
real equations on finite Euclidean space, with ordinary finite-dimensional
compactness used only for a closed ball.

I first checked that the existing export's input hash matches this worktree,
then ran `mfg.py coherence`: 1078 notes, 0 problems. It printed no mechanical
warning for this note and no fixed-Prop warning. I separately checked the
exported local closures of all five declarations: each consists of the target
theorem and the two parameterized definitions expanded above; the
`disguised_theorems` result for this note was empty.

The command's informational notice says 426 upstream declarations across the
project lack notes. For these statements specifically, that informational
backlog includes `BddAbove`, `Continuous`, `ContinuousOn`, `ENNReal`,
`EuclideanSpace`, `IsOpen`, `Real`, `Set`, `Set.Nonempty`, `Set.image`,
`Set.range`, `Set.univ` and `iSup`. These are standard upstream types and
operations, not assumed unproved project claims. In particular `ENNReal`
appears through upstream infrastructure; the unknowns and their suprema in
these targets have codomain ℝ. The meaningful conditional-supremum issue
has been checked above. The missing upstream notes do not conceal extra
mathematical hypotheses.

This is a fidelity audit using the current export and source inspection;
I did not rebuild Lean or record an audit. Only this comparison was changed.
The comparison's verdict, binder tables and repository-relative references
were checked with `mfg.py audit-form`.

