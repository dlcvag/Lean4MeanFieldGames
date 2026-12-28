# Monotone-Scheme-Convergence — Codex fidelity comparison

## Source reconstruction

Process disclosure: my first read accidentally included the note and its generated Lean
signature before this reconstruction. The source reconstruction below was written before
opening the implementation or challenge files, but the requested fully source-first
reading order was not met. No other auditor's comparison was read.

Source: `literature/books/Tran2021/chapter3-HJ.tex:810–889`, Theorem 3.16,
label `thm:monotone approximation`, with assumptions (3.27)–(3.31).
The worktree has no literature directory; I read the main checkout's supplied source.
The bibliography entry `tranHamiltonJacobiEquationsTheory2021` identifies Tran's
Hamilton–Jacobi Equations: Theory and Applications (2021). The registry identifies
this supplied author manuscript as the source, with numbering potentially different
from the publisher's edition.

Before inspecting the implementation, the source gives the following quantifiers:

1. Fix a finite Euclidean dimension n, an open U in R^n, and a continuous
   F: U × R × R^n → R. The notation appendix uses the Euclidean inner product and norm.
2. For every natural k, X_k is locally finite and M_k acts on arbitrary real functions
   on X_k, returning values evaluated at grid points. The printed codomain R omits
   this spatial dependence; the immediately following formulas use M_k v(x).
3. There exists a real sequence δ_k → 0 with sup over x in U of dist(x,X_k ∩ U)
   strictly less than δ_k for every k.
4. There exists a real sequence ε_k → 0 such that, for every k, every pair of grid
   functions v,w, and every x in X_k ∩ U, equality on X_k ∩ B(x,ε_k) implies
   M_k v(x)=M_k w(x). One radius sequence works for all functions and points.
5. For every k,v,w,x as above, if v touches w from above at x, M_k v(x) ≤ M_k w(x).
   The proof invokes locality when only local touching is available.
6. For every real sequence s_k → 0, every φ in C^1(U), every x in U, and every
   sequence x_k in X_k converging to x, M_k(φ+s_k)(x_k) tends to
   F(x,φ(x),Dφ(x)). No rate is required and no fixed test or fixed point suffices.
7. Take any maps π_k: U → X_k ∩ U with sup over U of |π_k(x)-x| < δ_k.
   The printed condition does not require fixing grid points or surjectivity.
8. For each k take u_k on X_k solving M_k u_k=0 on X_k ∩ U. Assume the compositions
   u_k ∘ π_k converge uniformly on each compact subset of U to a continuous u.
   Then this same u is a viscosity solution on U. No subsequence, rate, uniqueness,
   boundary value or existence of the approximating solutions is concluded.

The static convention is `literature/books/Tran2021/chapter1-HJ.tex:468–490`:
continuous subsolutions satisfy F(x,u(x),p) ≤ 0 for every supergradient;
continuous supersolutions satisfy F(x,u(x),p) ≥ 0 for every subgradient.
A solution satisfies both. The differential definitions and their C^1
touching characterization occur at lines 380–406 and in the notation appendix.

The source proof first takes a strict local upper contact, finds discrete maxima
converging to the contact point with vanishing value offsets, applies locality and
monotonicity, and uses consistency. The passage from convergence on the image of π_k
to control at all grid points is a separate issue to check, not a source hypothesis.

## Verdict and scope

Verdict: PASS

The current mathematical Statement and Lean target agree and establish the explicitly
restricted, owner-authorized version with projections onto the grid. This is not a pass
for the full printed theorem with arbitrary maps satisfying (3.31). The added assumption
is expressly authorized in `docs/SPEC_CHANGES.md`, entry of 11 December 2026 headed
“projections that reach every grid point”, and recorded as deviation
`TRAN-THM-3-16-PROJECTION-ONTO` in `paper_registry/Tran2021.toml:50`.
The Statement displays the restriction and Fidelity expressly says it proves less,
meeting `plan.md` section 7, “Restricted statements and project lemmas”. The record's
open finding is not a claim that the unrestricted printed theorem has been proved.
No unclassified additional hypothesis remains.

One editorial defect remains: the note's front-matter summary still says the projections
fix grid points. The Statement, Fidelity discussion, generated signature, implementation
and challenge instead require surjectivity. Fixing grid points implies surjectivity,
so the summary states a true narrower corollary, but understates the current result.
The pass concerns the mathematical Statement; the summary should be synchronized.
I have not changed it, as instructed. The reading-order disclosure above also remains
part of this comparison; it must not be mistaken for compliance with the source-first
process requirement.

## Binder and hypothesis table

Here E denotes R^n with its Euclidean inner product. The table expands every project
predicate in the target, including all of its quantified conditions. There is no custom
structure or bundle in the statement: the conditions are explicit predicates and
conjunctions. In particular `IsCoerciveStaticHamiltonian`, although in an imported
file, is not used and contributes no hypotheses.

| Binder or hypothesis | Classification | Source correspondence or justification |
|---|---|---|
| `n : ℕ` | standing | Finite Euclidean dimension; notation appendix. Zero dimension is checked below. |
| `U : Set E` | source | The domain in the section's equation. |
| `hU : IsOpen U` | source | Explicit at source line 814. |
| `F : E → ℝ → E → ℝ` | source | The Hamiltonian; values outside U are immaterial. Lack of continuity is justified below. |
| Ambient extensions and curried function types for F, M, π, uSeq, u | typing | Encode the source's functions on their domains; restriction invariance is proved below. |
| `X : ℕ → Set E` | source | Sequence of locally finite grids. |
| `M : ℕ → (E → ℝ) → E → ℝ` | source | Sequence of grid operators, with printed codomain corrected by misprint row 27. |
| `hfin : ∀ k, IsLocallyFiniteSet (X k)` | source | Local finiteness at line 818. |
| `hfin`: universal grid index k | source | Every grid is locally finite. |
| `IsLocallyFiniteSet`: universal compact-test set K | standing | Standard locally finite subset of Euclidean space. |
| `IsLocallyFiniteSet`: `IsCompact K` | standing | Compact-test characterization; finite subcover of local finite neighborhoods. |
| `IsLocallyFiniteSet`: `(X k ∩ K).Finite` | standing | Equivalent to local finiteness, not merely discreteness. |
| `hloc : IsLocalScheme U X M` | source | Condition (3.28). |
| `IsLocalScheme`: existential radius sequence ε | source | One sequence for every function pair and point. |
| `IsLocalScheme`: `∀ k, 0 < ε k` | standing | Radius convention; also harmless by enlarging any signed radii to positive radii tending to zero. |
| `IsLocalScheme`: `Tendsto ε atTop (𝓝 0)` | source | Stencil radius tends to zero. |
| `IsLocalScheme`: universal k | source | Locality for each scheme. |
| `IsLocalScheme`: universal u | source | Arbitrary first grid function. |
| `IsLocalScheme`: universal v | source | Arbitrary second grid function. |
| `IsLocalScheme`: universal x | source | Arbitrary evaluation point. |
| `IsLocalScheme`: `x ∈ X k ∩ U` | source | Locality only required at interior grid points. |
| `IsLocalScheme`: universal y and `y ∈ X k ∩ ball x (ε k)` | source | Quantifies every point of the stencil. |
| `IsLocalScheme`: `u y = v y` on that stencil | source | Premise of the locality implication. |
| `IsLocalScheme`: equality of operator values | source | Conclusion of (3.28). |
| `hmono : IsMonotoneScheme U X M` | source | Condition (3.29). |
| `IsMonotoneScheme`: universal k | source | Every scheme. |
| `IsMonotoneScheme`: universal u | source | Upper touching function. |
| `IsMonotoneScheme`: universal v | source | Lower touching function. |
| `IsMonotoneScheme`: universal x | source | Contact point. |
| `IsMonotoneScheme`: `x ∈ X k ∩ U` | source | Interior grid contact. |
| `IsMonotoneScheme`: `u x = v x` | source | Equality at contact, not an order assumption in the scalar argument. |
| `IsMonotoneScheme`: universal y, `y ∈ X k`, `v y ≤ u y` | source | Global touching convention; locality supplies the local version used by the proof. |
| `IsMonotoneScheme`: `M k u x ≤ M k v x` | source | Correct sign for (3.29). |
| `hcons : IsConsistentScheme U F X M` | source | Condition (3.30). |
| `IsConsistentScheme`: conjunct `IsOpen U` | source | Repeats hU; prevents a gradient of an arbitrary extension being used on a nonopen domain. |
| `IsConsistentScheme`: universal s | source | Every real offset sequence. |
| `IsConsistentScheme`: `Tendsto s atTop (𝓝 0)` | source | Vanishing offsets. |
| `IsConsistentScheme`: universal φ | source | Every test function. |
| `IsConsistentScheme`: `ContDiffOn ℝ 1 φ U` | source | C^1(U), not globally C^1. |
| `IsConsistentScheme`: universal x | source | Every limiting point. |
| `IsConsistentScheme`: `x ∈ U` | source | Interior limit. |
| `IsConsistentScheme`: universal xSeq | source | Every approximating grid-point sequence. |
| `IsConsistentScheme`: `∀ k, xSeq k ∈ X k` | source | Exactly X_k, not an extra all-k requirement of membership in U. |
| `IsConsistentScheme`: `Tendsto xSeq atTop (𝓝 x)` | source | Sequence converges to the chosen x. |
| `IsConsistentScheme`: limit equals `F x (φ x) (gradient φ x)` | source | Full perturbed consistency, with the derivative of φ, not u. |
| `δ : ℕ → ℝ` | source | Projection error bound sequence. |
| `hδ : Tendsto δ atTop (𝓝 0)` | source | Bound tends to zero. |
| `π : ℕ → E → E` | source | Sequence of maps as in (3.31), extended outside U. |
| `hπ`: universal k | source | Bound and membership for each map. |
| `hπ`: universal x | source | Bound at every domain point. |
| `hπ`: `x ∈ U` | source | Restricts the condition to U. |
| `hπ`: `π k x ∈ X k ∩ U` | source | The source's codomain. |
| `hπ`: `dist (π k x) x < δ k` | source | Pointwise version of the uniform error bound; its harmless strict-sup difference is checked below. |
| `hπ_onto` | ruled (docs/SPEC_CHANGES.md, 11 December 2026, projections that reach every grid point) | Authorized restriction, explicitly disclosed in the Statement and Fidelity. |
| `hπ_onto`: universal k | ruled (docs/SPEC_CHANGES.md, 11 December 2026, projections that reach every grid point) | Every projection is onto the interior grid. |
| `hπ_onto`: universal z and `z ∈ X k ∩ U` | ruled (docs/SPEC_CHANGES.md, 11 December 2026, projections that reach every grid point) | Every interior grid point is reached. |
| `hπ_onto`: existential x, `x ∈ U`, `π k x = z` | ruled (docs/SPEC_CHANGES.md, 11 December 2026, projections that reach every grid point) | Preimage may depend on k and z; no fixed-point condition. |
| `uSeq : ℕ → E → ℝ` | source | The sequence of discrete solutions. |
| `hsol`: universal k | source | Every discrete equation is solved. |
| `hsol`: universal x and `x ∈ X k ∩ U` | source | Every interior grid point. |
| `hsol`: `M k (uSeq k) x = 0` | source | Exact, not asymptotic, scheme equation. |
| `u : E → ℝ` | source | The specified limit, not an existentially chosen different function. |
| `hu : ContinuousOn u U` | source | u belongs to C(U). |
| `hloc_unif` | source | Local uniform convergence in the theorem. |
| `hloc_unif`: universal K, `K ⊆ U`, `IsCompact K` | source | Every compact subset of U. |
| `hloc_unif`: universal ε and `0 < ε` | source | Every positive error tolerance. |
| `hloc_unif`: eventually k atTop | source | Threshold can depend on K and ε, not the tested x. |
| `hloc_unif`: universal x, `x ∈ K`, absolute-error inequality | source | Uniform control of `uSeq k (π k x) - u x`. |
| `IsStaticViscositySolution`: subsolution conjunct | source | Definition 1.9. |
| `IsStaticViscositySolution`: supersolution conjunct | source | Definition 1.9. |
| `IsStaticViscositySubsolution`: universal x and `x ∈ U` | source | Every interior point. |
| `IsStaticViscositySubsolution`: universal p and membership in the superdifferential | source | Every upper Fréchet differential. |
| `IsStaticViscositySubsolution`: `F x (u x) p ≤ 0` | source | Required subsolution inequality. |
| `IsStaticViscositySupersolution`: universal x and `x ∈ U` | source | Every interior point. |
| `IsStaticViscositySupersolution`: universal p and membership in the subdifferential | source | Every lower Fréchet differential. |
| `IsStaticViscositySupersolution`: `0 ≤ F x (u x) p` | source | Required supersolution inequality. |
| Relative differential carrier E and its normed additive group and real inner product instances | typing | At this target E is exactly finite Euclidean space; no arbitrary-space assumption is imposed. |
| Relative differential parameters Ω=U, u, x and set element p | source | Domain, function, contact point and differential vector. |
| Both relative differentials: universal ε and `0 < ε` | source | Epsilon form of the source limsup/liminf condition. |
| Both relative differentials: eventually y in `𝓝[U] x` | ruled (pending_decisions.md, R13) | Relative differential convention; equals the ambient condition at x in open U. |
| Superdifferential: `u y ≤ u x + inner ℝ p (y-x) + ε * ‖y-x‖` | source | Equivalent to upper normalized remainder limsup ≤ 0. |
| Subdifferential: `u x + inner ℝ p (y-x) - ε * ‖y-x‖ ≤ u y` | source | Equivalent to lower normalized remainder liminf ≥ 0. |

The omission of continuity of F is a generalization, not an extra premise. It is
permitted by `plan.md` section 14's concrete Euclidean setting and weakest-hypothesis
rule, with the independent proof sketch below. It leaves the application to the cited
continuous Hamiltonians intact. No coercivity, ellipticity, properness in the scalar
argument, mesh regularity, boundedness of U, or solution existence has been smuggled in.

## Source against note, and note against Lean

I compared `lean/NumericsBase/Schemes/MonotoneSchemes.lean:320` with
`Challenges/NumericsBase/Schemes/MonotoneSchemes.lean:37`. Their signatures match,
including hπ_onto. The note's displayed Statement and generated signature have these
same quantifiers. The challenge imports the specifications, not its solution.

The source's strict supremum bound implies the Lean pointwise strict bounds. The
converse at exactly the same δ need not hold, since a supremum can equal δ while
every value is smaller. This is harmless here: replace δ_k by δ_k + 1/(k+1), still
tending to zero, and the same maps satisfy the source's strict supremum bound.
The δ sequence appears in no conclusion and is only a convergence bound. Positivity
of δ follows from hπ whenever U is nonempty. The maps themselves imply density,
including nonemptiness of each X_k ∩ U for nonempty U; no empty-set distance fallback
is needed.

The surjectivity restriction is genuinely weaker than fixing grid points. In dimension
one, let U=R, h_k=1/(k+1), X_k=h_k Z, δ_k=2h_k and
π_k(x)=h_k(floor(x/h_k)+1). Its displacement is at most h_k, it maps onto X_k,
and π_k(jh_k)=(j+1)h_k, so it fixes no grid point. Thus the present statement covers
the previously excluded example. Conversely, π_k(x)=2h_k floor(x/(2h_k)) maps into
X_k, has supremum displacement 2h_k < 3h_k, and misses all odd grid points.
With F(x,r,p)=r, M_k v(x)=v(x), and u_k=u=0 it meets all the printed theorem's
premises and fails hπ_onto. This demonstrates the remaining restriction without
claiming to refute the printed conclusion. No counterexample to the audited
restricted theorem was found.

The note's proof idea uses precisely the new surjectivity-to-grid-control step. The
implementation proves it in `eventually_abs_sub_lt_on_grid` at line 118. Its later
finite-grid extrema construction at line 166 does not assume differentiability of u,
compactness of all U, a uniform convergence rate, or that π fixes the grid.

## Independent proof sketch and dependence of witnesses

Fix y in U and a C^1 upper test φ, normalized so φ(y)=u(y). Add |x-y|² to make
contact strict without changing its value or gradient at y. Choose a closed ball
B about y and a slightly larger compact neighborhood K contained in U. For every
grid point z in B, surjectivity gives x in U with π_k(x)=z. The displacement bound
gives |x-z|<δ_k, so eventually x lies in K. Therefore

    |u_k(z)-u(z)| ≤ |u_k(π_k(x))-u(x)| + |u(x)-u(z)| → 0

uniformly for grid points z in B, by local uniform convergence and uniform continuity
of u on K. The preimage can vary with k,z; no continuous or measurable selection
is necessary. Density puts π_k(y) in B for all sufficiently large k, so its finite
grid intersection is nonempty. Maximize u_k-φ there. The strict maximum and the
uniform grid estimate force every choice of maximizing points x_k to tend to y,
with offsets s_k=u_k(x_k)-φ(x_k) tending to zero. The positive stencil radii tend
to zero, so eventually the whole stencil at x_k lies in B. Extend φ+s_k outside
that stencil by max(φ+s_k,u_k) to get global upper touching; locality preserves
its operator value. Monotonicity and the scheme equation give
M_k(φ+s_k)(x_k) ≤ 0. Consistency yields F(y,u(y),Dφ(y)) ≤ 0 directly.
Lower tests use a strictifying negative square, minima, and a min extension, yielding
the opposite inequality. The Fréchet touching characterization gives the stated result.

This argument never takes a limit of F at moving arguments: consistency already
specifies the desired fixed value. Thus continuity of F is unnecessary, justifying
the generalization independently of Lean's proof. For n=0, E has a single point;
nonempty U and the projection condition force the grids to contain it. All test
gradients are zero and the same consistency argument gives F(y,u(y),0)=0. Empty U
has the expected empty-domain conclusion. Hence no positive-dimension endpoint
has been lost or rendered false.

The conclusion contains no new constants or existential witnesses: it is the solution
predicate for the already given u, U and F. The proof's ball radii and thresholds may
depend on y, φ, U, u, the two shrinking radius sequences and the convergence data.
The locality radius sequence is chosen once for the whole scheme, before test functions
or points. Discrete maximizing choices may depend on the test and k, and the preimages
on k,z. No assertion of universal rates, measurable selectors or dimension-only bounds
is made in either source or Lean.

## Definitions, vacuity, junk values, and known traps

Definition body checks: PASS. The four scheme predicates in
`lean/NumericsBase/Spec/Schemes/MonotoneSchemes.lean:34` express finite compact
intersections, shrinking-stencil locality, the correct order at contact, and perturbed
C^1 consistency. Local finiteness on compact subsets equals the usual local condition
in Euclidean space: finite neighborhoods give a finite subcover of a compact set,
and the compact-set condition gives a finite closed unit neighborhood at any point.
It is stronger than mere isolatedness, as required to exclude accumulating grids.
Signed source radii, if allowed, can be replaced by |ε_k|+1/(k+1); agreement on the
larger ball implies agreement on the original one, so positivity adds no restriction.

Carrier/type checks: PASS. These are predicates on actual functions, not equivalence
classes. The real Euclidean norm and inner product agree with the notation appendix.
Whole-space functions represent functions on U or X_k without demanding smoothness
outside U. Every function on U has an arbitrary set-theoretic extension and the
`ContDiffOn` requirement tests only its restriction.

Independence from representatives/extensions: PASS in this theorem's setting. For
x in X_k ∩ U, locality makes M_k v(x) depend only on the grid restriction. Along
x_k → x in open U, eventually x_k is in U and its shrinking stencil is wholly in U;
thus the consistency limit cannot depend on the extension of φ outside U or on
operator values outside U. The gradient at x is determined locally because U is
open. Projections outside U and discrete solutions away from X_k have no effect.

Characterization checks: PASS under hU and hu. The definitions in
`lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:53` use Fréchet remainder
inequalities, not the global convex subdifferential. The y=x case is equality, so
including it in the neighborhood does not strengthen the punctured-limit condition.
At x in open U the within-filter is the ambient neighborhood filter. The solution
predicate at line 108 is both inequalities, not just a single half. It does not itself
include continuity, but the theorem explicitly supplies `hu`; this exactly restores
the source's continuous-solution meaning. The relevant ruling is
`pending_decisions.md`, R13.

Arbitrary-choice checks: PASS. No definition in the target's semantic closure uses
`Classical.choose`, a default solution, or a zero fallback. The proof does choose a
finite-grid maximizer and uses y when its finite set is empty. Density makes the set
nonempty eventually, and all limit arguments disregard that finite prefix. To apply
consistency's all-k membership premise, the proof repairs any non-grid prefix with
π_k(y), whose membership is guaranteed. Those proof choices cannot weaken the conclusion.

Vacuity check: take n=1, U=R, h_k=1/(k+1), X_k=h_k Z, δ_k=2h_k, and the shifted
rounding above. Let M_k v(x)=v(x), F(x,r,p)=r, u_k=u=0 and locality radii ε_k=h_k.
The grids are locally finite. Locality follows because x is in its own positive-radius
stencil. Monotonicity holds with equality at a contact point. Consistency is
φ(x_k)+s_k → φ(x), from continuity of each C^1 test. The discrete equation and local
uniform convergence hold identically. This is a nonempty-domain witness with genuinely
shrinking infinite grids, and even shows non-vacuity when the maps fix no grid point.
This witness was checked mathematically, not compiled as a new Lean file.

The only derivative in the consistency body is a genuine derivative:
`ContDiffOn ℝ 1 φ U` plus openness and x∈U imply differentiability at x. No junk
`fderiv` value can enter. There is no integral or division in the target predicates;
the illustrative 1/(k+1) has strictly positive denominator. The conclusion does not
assert a derivative of u. The known traps concerning compact support relative to a
measure, L-infinity duality, vector-valued integrability and weak compactness in L^1
do not occur. Grid compactness comes from finite-dimensional geometry and local
finiteness, not from an unsupported weak-compactness claim.

Readability and target strength: PASS for the disclosed restriction. Each hypothesis
has the standard mathematical reading in the table. Both viscosity inequalities for
the full given limit are proved; no smooth-limit assumption or assumed limiting
inequality replaces the theorem. The result is conditional on convergence, just as
Tran's theorem is; neither promises convergence or stability estimates by itself.

## Mechanical checks

The existing export was checked current before invoking `mfg.py coherence`, so no
rebuild was needed. It returned `coherence: 1210 notes, 0 problems`. It printed no
statement-specific warning and no zero-argument Prop warning. Its sole informational
notice was that 458 upstream declarations across the project have no note yet; this
does not identify a defect in the present statement. Inspection of the target's
project predicates likewise finds no fixed, argument-free claim hidden as an assumption.

The current exported challenge record reports PASS for
`NumericsBase.Schemes.monotoneScheme_limit_isStaticViscositySolution`, with no unproved
target in that challenge. This was inspection of existing evidence, not a new build
or kernel replay. No other auditor's comparison or seeded-test expectations were read.
Only this requested comparison was edited; no audit or approval was recorded.

`mfg.py audit-form reviews/Monotone-Scheme-Convergence.codex.comparison.md` returned
“the form is right (PASS)”.
