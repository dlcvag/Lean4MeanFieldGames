# Fidelity comparison: Sobolev-Differentiability-Large-Exponent

Auditor: codex. Date: 2026-12-19.

## Source reconstruction (written before opening the note, Lean, or challenge)

Source: Evans and Gariepy, *Measure Theory and Fine Properties of Functions*,
revised edition (2015), `literature/books/foundations/EvansGariepy2015.pdf`,
bibliography key `evansgariepy2015`. The shared main-checkout copy was read;
this worktree has no `literature/` directory. Printed page = PDF page minus 16.
Definitions 4.1-4.2 (pp. 143-144) use real scalar functions on open Euclidean
sets, locally integrable weak derivatives satisfying integration by parts
against every compactly supported C1 test function, and Lp integrability of
both function and derivatives. Local W1p means W1p on every relatively compact
open subset. The book explicitly does not identify a.e.-equal functions.
The book's B(x,r) is closed; B0(x,r) is open. Lebesgue measure is understood,
radii in ball averages are positive, and limits of radii are from above.

Theorem 6.5, section 6.2, pp. 265-266: for every real scalar f in locally
W1p(R^n), with n < p <= infinity, f is classically differentiable a.e.,
and its classical derivative agrees with its weak derivative a.e. The
proof reduces infinity to finite p on bounded balls, then applies Morrey
to the first-order remainder at Lebesgue points of the weak gradient.
There is a representative convention needed here: Definition 4.2(iv)
does not identify a.e.-equal functions, while arbitrary null modifications
of a smooth function need not be continuous anywhere. The mathematically
valid conclusion concerns the continuous/precise representative supplied
by Morrey (Theorem 4.10, pp. 167-168), or existence of a continuous a.e.-equal
representative, not every raw representative. For example, the indicator
of the rational-coordinate points is zero a.e., locally W1p for every p,
and nowhere continuous. Definition 1.26 (p. 56) sets f* to the limit of
ball averages when it exists and to zero otherwise; Morrey makes that
limit exist everywhere in this range. Check whether the note acknowledges
this necessary reading. The witness may depend on f; the exceptional set
may also depend on the representative of Df. No arbitrary nonzero
fallback derivative may be substituted for an actual derivative.
Definition 6.2 on p. 265 prints L(x-y); its intended L(y-x) sign is confirmed
by the proof on p. 266 and recorded in the misprint list, row 6. The printed
page was inspected as an image. The endpoint infinity must be retained.

## Source against note and note against Lean

The note's Fidelity section expressly explains the source's representative
issue and states existence of a continuous a.e.-equal version. This is
the valid reading supplied by Morrey; it is not an assumption that the
input f is continuous. The source's printed wording without that reading
would be false for the dense-null-set modification given above. The
separate sign misprint in Definition 6.2 is recorded in the source's
misprint list; `HasFDerivAt` uses the intended positive derivative sign.
The note does not claim that every raw representative is differentiable.
The representative caveat is recorded in the note, though it is not a
separate row in the current source misprint table. No source or record
file was changed during this audit.

The local declaration is at
`lean/AnalysisBase/Sobolev/Differentiability.lean:285`; the open-domain
one is at `:236`. Their challenge counterparts are
`Challenges/AnalysisBase/Sobolev/DifferentiabilitySobolev.lean:35` and
`:23`. I compared all binders and conclusions. The local target asserts
`Continuous f'`, `f' = f` a.e., and `HasFDerivAt f' (innerSL Real (g x)) x`
a.e. The open-domain target uses the precise representative and a.e.
restricted volume on Omega. The map `innerSL` evaluates as the real inner
product with g(x); symmetry of the real inner product makes the order of
its two entries immaterial. There is no conclusion merely identifying a
possibly junk `fderiv` with g.

| Binder or hypothesis | Classification | Meaning and justification |
|---|---|---|
| `{n : Nat}`, positive dimensions in both targets | standing | Euclidean dimension in the source. |
| The allowed case `n=0`, both targets | ruled (plan.md, section 14) | Harmless Euclidean zero-dimensional extension; proof sketch below. |
| `{p : ENNReal}`, both targets | source | Includes the infinite exponent in Theorem 6.5. |
| `[Fact (1 <= p)]`, including `out`, both targets | standing | Definition 4.2 defines W1p only for 1<=p<=infinity. For n>=1 this also follows from hp. |
| `hp : (n : ENNReal) < p`, both targets | source | Strict supercritical bound, including p=infinity. |
| `{f : EuclideanSpace Real (Fin n) -> Real}`, local target | source | Arbitrary fixed representative of the local Sobolev function. |
| `{g : EuclideanSpace Real (Fin n) -> EuclideanSpace Real (Fin n)}`, local target | source | A representative of the weak gradient, constrained by hloc. |
| `hloc`, local target | source | Equivalent neighborhood formulation of locally W1p with weak gradient g. |
| Universal point `x` inside hloc | source | Local Sobolev membership near every point. |
| Existential `U`, its `Opens.carrier` | source | A neighborhood carrying a Sobolev value-gradient pair. |
| `U.is_open'` | standing | Open Sobolev domains, Definition 4.2. |
| `x in U` | source | The local neighborhood contains the point. |
| Existential `w : W1p volume U p` | source | The local Sobolev pair; its contents are expanded below. |
| `value w = f` a.e. on U | source | Correct identification of the input function. |
| `gradient w = g` a.e. on U | source | Correct identification of its weak gradient. |
| Existential output `f'` | source | The continuous version supplied by Morrey, made explicit in the note. |
| Output `Continuous f'` | source | The continuous representative underlying the source's Morrey argument. |
| Output `f' = f` a.e. | source | The output is a version of the given Sobolev function. |
| A.e. output point `x`, local target | source | Lebesgue-a.e. differentiability with the prescribed weak derivative. |
| `{Omega : Opens (EuclideanSpace Real (Fin n))}`, open-domain target | ruled (plan.md, section 14) | Open Euclidean domain localization; proof sketch below. |
| `Omega.carrier` | ruled (plan.md, section 14) | The domain in the same localized assertion. |
| `Omega.is_open'` | standing | Openness required for Sobolev spaces and for interior differentiability. |
| `u : W1p volume Omega p`, open-domain target | source | Sobolev value-gradient pair on the indicated open set. |
| A.e. output point `x` under restricted volume, open-domain target | ruled (plan.md, section 14) | Localized source conclusion on Omega. |
| Increment `h` in the derivative functional | source | Every Euclidean increment in the Fréchet derivative, not only coordinate or a.e. directions. |

## Definitions and bundled hypotheses

`AnalysisBase.Sobolev.W1p` is an abbreviation, not an assumption of an
embedding or differentiability theorem:
`lean/AnalysisBase/Interface/Sobolev/WholeSpace.lean:72`.
Its upstream carrier is the subtype of Lp value-gradient jets satisfying the
weak derivative relation. I inspected the actual definitions at
`.lake/packages/TauCeti/TauCeti/Analysis/Sobolev/W1p/Basic.lean:103`,
`:107`, `:321`, `:366`, `:378`, and `:389`. Membership is characterized by
integration by parts at `:327`, and by `HasWeakFDerivOn` at `:567`;
`W1p.mk` at `:582` gives the converse construction from a value and weak
gradient. Thus this is a characterization, not just a space whose members
happen to have some desired properties.

The following rows expand each occurrence of `u` or `w`. The project adds
no record fields to this upstream carrier. The table also expands the
underlying test-function and weak-derivative conditions so that no
substantive premise is hidden in the abbreviation.

| Binder or hypothesis | Classification | Meaning and justification |
|---|---|---|
| `u.val` / `w.val`: value-gradient jet, first coordinate | source | Scalar function in Lp of the stated domain, Definition 4.2. |
| Jet second coordinate | source | Euclidean weak gradient in Lp, Definition 4.2. |
| Lp a.e.-strong measurability of the jet, hence both coordinates | source | Lebesgue measurability in the source's Lp condition; finite-dimensional codomains make the formulations equivalent. |
| Lp finite eLpNorm property of the jet | source | Equivalent to finite Lp norms of both coordinates; for infinity, essential boundedness. |
| AEEqFun quotient representation and chosen pointwise coercion | typing | Implementation of Lp classes; not an extra restriction on source functions. |
| `u.property` / `w.property`: membership in `w1pSubmodule` | source | Distributional integration by parts for the value with the recorded gradient. |
| Every direction `v` in the weak derivative identity | standing | Equivalent to all coordinate derivatives by linearity in finite-dimensional Euclidean space. |
| Every test function `phi.toFun` | source | Scalar compactly supported test function inside the open domain. |
| `phi.contDiff'` | standing | Smooth tests are equivalent to the source's C1 tests: mollify any C1 compactly supported test inside the domain, with uniform convergence of the test and its first derivatives. |
| `phi.hasCompactSupport'` | source | Compact support of the test in the ambient space. |
| `phi.tsupport_subset'` | source | The support is contained in the open domain, not merely compact for a restricted measure. |
| Integration-by-parts identity for every `phi` and `v` | source | Integral of value times directional derivative plus test times the gradient component is zero. |
| `HasWeakLineDerivOn`: local integrability of the value | source | Definition 4.1; also follows from Lp on compact subsets with p >= 1. |
| `HasWeakLineDerivOn`: local integrability of each gradient component | source | Definition 4.1; follows in the same way. |
| `HasWeakLineDerivOn`: completeness of scalar target | typing | The fixed target is the complete space R. |
| Euclidean Borel, finite-dimensional real inner-product, and volume Haar instances | standing | The source's Euclidean space and Lebesgue measure; none is quantified over arbitrary pathological spaces or measures here. |
| Closed-submodule zero/addition/scalar-closure and closedness proofs | typing | Established properties of the fixed weak-derivative graph, not premises supplied by the user. |

Definition judgments for the carrier and its projections:

- **Body: PASS.** The field interpreted by `innerSL` really is the
  distributional gradient. The graph is the preimage of kernels of test
  pairings, not a predicate assuming the theorem to be proved.
- **Carrier/type: PASS.** Real scalar values, finite-dimensional Euclidean
  gradients, and the correct restricted Lebesgue Lp space. The product norm
  on jets changes the equivalent Sobolev norm, not its membership. No
  zero trace, bounded domain, smoothness of the value, or Lipschitz boundary
  is hidden in `W1p`.
- **Independence of representatives: PASS.** Both graph membership and
  integral pairings respect a.e. equality. The source's raw representatives
  can be packaged as Lp jets; the statement's treatment of pointwise values
  is checked separately below.
- **Characterization: PASS.** Testing coordinate directions gives precisely
  the source's weak partial derivatives. Conversely those identities imply
  every directional identity; C1 and smooth tests are equivalent by the
  approximation just described. The finite Lp conditions are explicit.
- **Arbitrary choice: PASS in these uses.** Pointwise Lp coercions select
  representatives, but the integrals and asserted a.e. properties have the
  necessary invariance. No conclusion is inferred from the arbitrary
  classical derivative of a raw representative.

The weak-derivative definition was also checked at
`.lake/packages/TauCeti/TauCeti/Analysis/Sobolev/WeakDeriv/Basic.lean:217`
and `:256`; the test fields are at
`.lake/packages/mathlib/Mathlib/Analysis/Distribution/TestFunction.lean:67`.
The local integrability and support conditions prevent junk Bochner
pairings. All pairings have complete scalar codomain.

## Precise representative: separate definition checks

I inspected
`.lake/packages/TauCeti/TauCeti/MeasureTheory/Function/PreciseRepresentative.lean:81`.
The body is `limUnder` of the real averages over closed balls for positive
radii tending to zero. The source, Definition 1.26, uses the same limit,
with an explicitly prescribed zero where the limit does not exist.

- **Body: PASS on the asserted domain.** For p>n the local Morrey estimate
  makes the averages converge at every point inside Omega. Thus the body
  is the actual ball-average limit throughout the open domain, not merely
  at almost every point.
- **Carrier/type: PASS.** It is a real-valued function on Euclidean space.
  The theorem about u on Omega only claims differentiability at a.e.
  interior point; it does not assert regularity outside Omega or on its
  boundary.
- **Independence of representatives: PASS.** On each neighborhood contained
  in Omega, a.e.-equal values give equal ball averages for all sufficiently
  small radii, hence the same representative there. The upstream
  `preciseRepresentative_congr_ae_nhds` at `:93` states this locality.
  Arbitrary values of the Lp coercion outside Omega do not affect it inside.
- **Characterization: PASS.** Local Morrey supplies a continuous function
  equal a.e. to u. Small-ball averages of that continuous function converge
  to its value, so the precise representative equals it at every interior
  point. A continuous a.e.-equal version is unique there: a nonzero
  difference at any point would persist on a nonempty open set of positive
  Lebesgue measure. The global witness f' is consequently also the precise
  representative of f, although the existential conclusion need not name it.
- **Arbitrary choice: PASS in these statements, with a scope distinction.**
  Upstream `limUnder` can choose a junk value where no limit exists; this
  need not match the book's prescribed zero in general. No such point
  occurs inside the domain under p>n, and differentiation at an interior
  point only uses a smaller neighborhood inside the domain. These
  theorems therefore do not depend on that fallback. This is not a claim
  that the upstream definition equals Definition 1.26 for every arbitrary
  non-Sobolev input at every point.

The interface records a.e. equality and continuity on the domain at
`lean/AnalysisBase/Interface/Sobolev/Boundary.lean:766` and `:773`.
These are proved facts, not fields smuggled into W1p.

## Generalizations, proof sketch, and witness dependence

The neighborhood version of local W1p is equivalent to Definition 4.2:
source membership supplies jets on relatively compact balls; conversely a
finite subcover of each compact set gives Lp bounds, and a partition of
unity patches the distributional identities for the fixed f and g. For
p=infinity a finite maximum of the local essential bounds suffices.

For the open-domain extension allowed by plan.md section 14, work on balls
with closure in Omega. Local Morrey gives their continuous versions,
which agree on overlaps by a.e. equality and continuity. At a Lebesgue
point x of the gradient choose a finite q with n<q<=p and q>=1. On a
small ball, Lp embeds in Lq, including when p=infinity. For
v(y)=f'(y)-f'(x)-g(x) dot (y-x), Morrey on B(x,2r) gives
norm(v(y)-v(x)) <= C r^(1-n/q) norm(g-g(x))_(Lq(B(x,2r)))
when r=norm(y-x). The last norm is o(r^(n/q)) by the q-Lebesgue-point
property. Thus the remainder is o(norm(y-x)) in every direction,
which is precisely the asserted Fréchet derivative. A countable cover of
Omega combines the null exceptional sets. This proves the open-domain
variant and patches the local whole-space continuous version without
any boundary assumption or global integrability requirement.

For n=0 the domain is a singleton, or an empty open subset thereof.
Every real function is continuous, the only linear functional from the
zero space is zero, every function has that derivative, and the weak
gradient is the unique zero vector. This proves the permitted Euclidean
extension directly. In this case the standard 1<=p assumption still
applies: the note's W1p notation does not define a new p<1 space merely
because n<p would permit such a number.

The witness f' depends on the a.e. class of f and is uniquely fixed by
continuity and a.e. equality; no choice of g can alter it. The exceptional
set may depend on the chosen representative of g and on f. There is no
uniform quantitative constant or convergence rate in the conclusion.
Local neighborhoods and jets may depend on the point, as they must for
local W1p. The finite q above is an auxiliary proof choice, not a hidden
finite-p assumption in the statement.

## Vacuity, junk values, readability, and known traps

The zero function and zero gradient satisfy hloc with the zero Sobolev
jet, for every allowed exponent. Smooth nonconstant functions restricted
to bounded neighborhoods give nontrivial examples; affine functions with
constant gradient satisfy the local theorem even though they need not be
globally Lp. At p=infinity they remain locally admissible. A countable
dense-set modification of any such function is also admitted as f;
the conclusion correctly returns its continuous version, rather than
claiming the modified raw function is differentiable.

On small balls the Sobolev value is integrable, because p>=1 and ball
measure is finite. The ball-average limit is therefore not a junk real
integral. The balls have positive finite measure. There is no finite-real
conversion of p=infinity in the final statement, no division by p or
n-p in it, and no zero-valued `fderiv` in place of `HasFDerivAt`.
The latter asserts existence of the actual first-order approximation
with exactly the specified linear functional. On an empty Omega the
restricted a.e. assertion is naturally vacuous, but nonempty domains are
unrestricted and give the substantive theorem.

The statement is readable as ordinary scalar Euclidean Sobolev
regularity. It contains the genuine local theorem and its derivative
identification; it is not just continuity, differentiability of a smooth
subclass, or approximate differentiability. It retains infinity and does
not include the invalid critical range p=n. Tests in the weak derivative
have support inside the open set; no L-infinity duality identification,
incomplete vector target, infinite-dimensional vacuity of test functions,
or weak L1 compactness is used.

## Mechanical evidence and scope

Both production/challenge pairs have identical statement digests in the
current export. The saved challenge check passes 2/2 targets with no
unproved target. I used this existing evidence and did not rebuild or
record an audit. The challenge imports only Mathlib and the interface;
its local transitive imports stay in Spec/Interface and do not reach
its solution. The exported statement closures contain the target,
`W1p`, and its generated proof constant; there is no zero-argument Prop
definition. `mfg.py coherence` printed no disguised-theorem warning for
this note.

Coherence did report that
`book/AnalysisBase/Sobolev/Sobolev-Differentiability-Large-Exponent.tex`
does not match its note, as well as the analogous two other pages in this
audit and a stale built status edition. These generated-book problems do
not add a premise or change the inspected note/Lean mathematical match.
They are left unchanged. The aggregate backlog of 435 upstream declarations
without notes is not a warning about a hidden assumption in these targets.

Verdict: PASS
The note makes the necessary continuous-representative reading explicit,
and Lean proves that reading with the actual weak derivative, for the
full supercritical range including infinity. The precise representative's
fallback is irrelevant on the domain, and the open-domain and
zero-dimensional extensions have the proof sketches required by the ruling.

Form check: `mfg.py audit-form` was run on this comparison and passed.
