# Fidelity comparison: Contraction-Semigroup-Differential-Properties

Auditor: codex. Date: 2026-11-24.

## Source premises reconstructed before reading the note body or Lean

The citation `evansPartialDifferentialEquations2010` resolves to Evans,
*Partial Differential Equations*, second edition (2010). I inspected
`literature/books/foundations/Evans2010.pdf`, §7.4.1, printed pp. 434–436,
especially Theorem 1 on p. 435 (PDF page 449, checked as an image).
The standing space X is an arbitrary real Banach space. A contraction
semigroup S consists of bounded linear maps S(t): X → X for t ≥ 0,
S(0)=Id, S(t+s)=S(t)S(s) for nonnegative s,t, continuous orbits on [0,∞),
and operator norm at most 1. The generator domain D(A) is exactly the set
of u for which the right limit (S(h)u-u)/h as h→0+ exists in X, and Au
is that limit. For EVERY u∈D(A), S(t)u∈D(A) and AS(t)u=S(t)Au for EVERY
t≥0. The orbit is differentiable at EVERY t>0 and its derivative is AS(t)u.
The proof uses the semigroup identity for the right quotient and the
contraction bound and strong continuity for the left quotient. Neither a
bounded generator nor operator-norm continuity nor a pre-existing derivative
of the orbit is assumed. There is no existential constant; the derivative
and generator value are uniquely determined by S,u,t. No assertion of a
two-sided derivative at t=0 is made.

This section was written before opening the note body or Lean.


## Binder and hypothesis inventory

Reviewed `lean/AnalysisBase/TimeSpaces/ContractionSemigroup.lean:81` and the
entire relevant definitions in `lean/AnalysisBase/Spec/TimeSpaces/Semigroup.lean`.
There is no challenge for this note. The generator is constructed by the
project; its constructed fields are included below so its meaning is explicit.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level of X | typing | Universe bookkeeping. |
| `X : Type*` | standing | Evans's real vector space X. |
| `[NormedAddCommGroup X]` | ruled | `plan.md` section 14 permits normed spaces where completeness is unnecessary; independent proof below. |
| `[NormedSpace ℝ X]` | standing | Real scalars and norm compatibility are source conventions. |
| `S : ℝ → X →L[ℝ] X` | typing | Bounded linear operators with a harmless total-time extension, explained below. |
| `hS : IsContractionSemigroup S` | standing | Source's standing contraction-semigroup assumption. |
| `hS.toIsC0Semigroup` | standing | Inherited semigroup properties, individually expanded next. |
| `map_zero : S 0 = id` | standing | Source equation (4). |
| `map_add`: real time t | standing | First time parameter in source equation (5). |
| `map_add`: real time s | standing | Second time parameter in source equation (5). |
| `map_add`: `0 ≤ t` | standing | First time is nonnegative. |
| `map_add`: `0 ≤ s` | standing | Second time is nonnegative. |
| `map_add`: `S(t+s)=S(t)∘S(s)` | standing | Source equation (5). |
| `strong_continuous`: every `u : X` | standing | Strong, not operator-norm, continuity for each initial vector. |
| `strong_continuous`: `ContinuousOn (fun t => S t u) (Ici 0)` | standing | Source equation (6). |
| `norm_le_one`: every real t | standing | Time parameter in source equation (7). |
| `norm_le_one`: `0 ≤ t` | standing | Contraction is required for nonnegative times. |
| `norm_le_one`: `‖S t‖ ≤ 1` | standing | Source equation (7). |
| `u : (semigroupGenerator S).domain` | source | Theorem 1 assumes u∈D(A); subtype membership carries precisely this premise. |
| Generator `domain.carrier`: u with `∃ v : X`, right quotient tends to v | source | Exact domain in source equation (8), with an actual X-valued limit. |
| Generator `domain.zero_mem'` | typing | Proved closure at zero of that exact carrier. |
| Generator `domain.add_mem'` with u₁,u₂ and their limit witnesses | typing | Proved closure under addition, not an assumed hypothesis. |
| Generator `domain.smul_mem'` with c,u and its limit witness | typing | Proved closure under real scalar multiplication. |
| Generator `toFun.toFun`: choose the limit for each domain element | source | Equation (9); limit uniqueness removes any choice dependence. |
| Generator `toFun.map_add'` | typing | Proved additivity of the selected limits. |
| Generator `toFun.map_smul'` | typing | Proved homogeneity of the selected limits. |
| First conclusion: `∀ t : ℝ` | source | Time parameter of Theorem 1(i),(ii). |
| First conclusion: `0 ≤ t → ...` | source | Theorem 1(i),(ii) include time zero. |
| First conclusion: `∃ ht : S t u ∈ D(A)` | typing | Membership proof needed to apply the partial generator; expresses assertion (i). |
| Second conclusion: `∀ t : ℝ` | source | Time parameter of Theorem 1(iii),(iv). |
| Second conclusion: `0 < t → ...` | source | Strictly positive times of Theorem 1(iii),(iv). |
| Second conclusion: `∃ ht : S t u ∈ D(A)` | typing | The same domain proof, not a new analytic assumption. |
| Orbit function binder `s : ℝ` | typing | Real variable in the derivative of the orbit at the fixed t>0. |

The time variables in the limit defining the generator run to zero through
positive real numbers. They do not include zero or negative times. The
membership proof `ht` is logically irrelevant to the partial map's value.
No field adds an unprinted regularity, bounded-generator, or existence premise.

## Source against note; note against Lean

The note reproduces all four source conclusions, combining differentiability
and the value of the derivative in `HasDerivAt`. The note openly drops Banach
completeness; the Lean does likewise. The change is allowed by `plan.md`
section 14's functional-analysis setting and target-space rule, and is justified
by the independent proof below. It preserves the use for semigroup evolution
on normed spaces and needs no formal infinite-dimensional convention.

Although Evans indexes S only by nonnegative time, the project uses a total
real-time function. Its values at negative times are unconstrained and cannot
affect the domain, generator, invariance, or derivative at a strictly positive
time. Conversely every source family admits an arbitrary extension there, so
this is a typing choice, not a stronger premise. The initial time endpoint is
retained in invariance/commutation, and correctly excluded only for the two-sided
derivative. This is the full differential-properties theorem, not merely its
right-derivative half or a finite-dimensional substitute.

## Independent proof of the normed-space generalization

Write v=Au and q(h)=(S(h)u-u)/h for h>0. Domain membership supplies q(h)→v in X;
no completion or existence principle is needed. For t≥0, the semigroup law and
linearity give `(S(h)S(t)u-S(t)u)/h = S(t)q(h)`. Bounded linearity sends its limit
to S(t)v. Hence S(t)u is in D(A) and AS(t)u=S(t)Au, including t=0.

For t>0 the right difference quotient is S(t)q(h). The left quotient is
S(t-h)q(h), for 0<h<t. Its difference from S(t)v has norm at most
`‖q(h)-v‖ + ‖S(t-h)v-S(t)v‖`, since ‖S(t-h)‖≤1. Both terms tend to zero by
domain membership and strong continuity. The two one-sided limits coincide,
so the derivative exists and equals S(t)v=AS(t)u. Every limit in this proof
has its value already in X; no use of completeness is concealed.

There are no estimated constants or freely chosen analytic witnesses in the
conclusion. The only existential objects are proofs of membership. The
derivative's value is uniquely fixed by S,u,t, exactly as in Evans.

## Definitions, choice, nonvacuity and traps

Body: PASS for `IsC0Semigroup`, `IsContractionSemigroup` and `semigroupGenerator`:
the fields express the printed laws and right-difference-quotient generator.
Carrier/type: PASS: D(A) is a real subspace of X, and the generator is a linear
map on that exact domain. Well-definedness independent of representatives:
PASS: no quotient representative is involved; subtype proof irrelevance makes
A(S(t)u) independent of ht. Characterization: PASS: domain membership is
literally existence of the source limit, and the graph characterization proves
that the output is exactly that limit. Choice dependence: PASS: `u.2.choose`
is used, but X is Hausdorff and `𝓝[>] 0` is nontrivial, so two such witnesses
must coincide. There is no fallback value outside D(A).

For a nonvacuity witness take X=ℝ and S(t)x=e^(-t)x for all real t. For t≥0
these are contractions satisfying all four fields; D(A)=ℝ and Ax=-x. Thus
nonzero initial data and a nonzero generator are allowed. The identity
semigroup gives another witness in any real normed space, complete or not.

No `deriv`/`fderiv` junk value is relied on: `HasDerivAt` includes genuine
differentiability. The inverse h⁻¹ is only used along h>0. No integral,
compact-support assertion, scalar duality, weak-L1 compactness, or vector
Bochner integration is used. The normed vector target is sufficient, as the
proof demonstrates. Unpacking the bundle gives ordinary textbook hypotheses
without hidden analytic content.

## Mechanical check

`python3 tools/mfg.py coherence` emitted no warning for this declaration and
no parameterless-Prop warning. `IsContractionSemigroup` is a predicate with an
operator-family argument, not a fixed unproved theorem. The two stale-edition
failures, the three GPSM task warnings and aggregate 388 missing-upstream-note
count are unrelated to this claim. No build or audit-recording command was run.

Verdict: PASS — source, note and Lean agree on all four differential properties;
the disclosed extension from Banach to normed spaces is valid and section-14
permitted, and the generator's selected limit is uniquely characterized.
