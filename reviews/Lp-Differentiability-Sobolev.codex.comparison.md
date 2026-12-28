# Fidelity comparison: Lp-Differentiability-Sobolev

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

Theorem 6.2, section 6.1.2, pp. 260-262: for every real scalar locally W1p
function f on R^n, for every exponent 1 <= p < n, at Lebesgue-a.e. x,
(average_B(x,r) |f(y)-f(x)-Df(x) dot (y-x)|^(p*))^(1/p*) = o(r)
as r decreases to zero, with p* = np/(n-p). The a.e. exceptional set may
depend on f and a chosen representative of its weak gradient. The
conclusion is an Lp* first-order remainder, not merely an Lp remainder or
approximate differentiability. No continuity or selected precise
representative is required: null modifications of f and Df preserve the
a.e. statement. Global W1p is a corollary, not a substitute for local W1p.
The endpoint p=1 is included; p=n and infinity are outside this theorem.
The proof's reference to Theorem 4.9(ii) is a recorded misprint: 4.9 has
no part (ii), as `paper_registry/misprints/EvansGariepy2015.md`, row 5 notes.

## Source against note and note against Lean

The printed p. 260 was also inspected as an image. The note preserves
Theorem 6.2's full locally W1p conclusion. Its local hypothesis is
expressed through neighborhoods carrying W1p jets for the same fixed
functions f and g. This is equivalent to the book's definition, not an
assumption of differentiability or of a favorable representative.

For the forward implication take a relatively compact ball about each
point. For the reverse implication, a compact subset of R^N has a finite
cover by these neighborhoods. The local Lp bounds combine into a finite
bound on the compact subset; the weak-derivative identities agree on
overlaps because they concern the same f and g, and a smooth partition of
unity combines them into the distributional identity for every compactly
supported test. This proves local W1p in the source's sense.

I compared the statements at
`lean/AnalysisBase/Sobolev/LpDifferentiability.lean:536` and `:598` with
`Challenges/AnalysisBase/Sobolev/LpDifferentiability.lean:24` and `:38`.
Both conclusions use the q=Np/(N-p) power, its reciprocal outer exponent,
and multiplication by the reciprocal radius. The right-hand limit is
zero in ENNReal; the source's o(r) is exactly this nonnegative normalized
remainder limit. The open-domain target uses restricted volume on Omega;
the locally W1p target uses volume on all R^N.

| Binder or hypothesis | Classification | Meaning and justification |
|---|---|---|
| `{n : Nat}`, ambient dimension `n+1`, both targets | standing | Dimension reindexing; the exponent bounds force N>=2. |
| `{p : Real}`, both targets | source | The finite exponent in Theorem 6.2. |
| `hp : 1 <= p`, both targets | source | Includes p=1. |
| `hpn : p < n+1`, both targets | source | The source's strict subcritical range. |
| `[Fact (1 <= ENNReal.ofReal p)]`, including `out`, both targets | typing | Follows from hp; needed by W1p. |
| `{f : Ambient (n+1) -> Real}`, local target | source | Arbitrary fixed scalar representative of the Sobolev function. |
| `{g : Ambient (n+1) -> Ambient (n+1)}`, local target | source | Arbitrary fixed representative of its weak gradient, constrained by hloc. |
| `hloc`, local target | source | Equivalent neighborhood formulation of locally W1p with gradient g, proved above. |
| Universal `x` inside hloc | source | Local Sobolev membership holds near every point. |
| Existential neighborhood `U`, its `Opens.carrier` | source | An open neighborhood on which f and g form a Sobolev pair. |
| `U.is_open'` | standing | Open sets in Definition 4.2. |
| `x in U` | source | The neighborhood really contains the point. |
| Existential `w : W1p volume U (ofReal p)` | source | Bundled local value and weak gradient; expanded below. |
| `value w = f` a.e. on U | source | Identifies the jet's value with the given function, without a pointwise regularity restriction. |
| `gradient w = g` a.e. on U | source | Pins the gradient to the supplied weak gradient. |
| `{Omega : Opens (Ambient (n+1))}`, open-domain target | ruled (plan.md, section 14) | Explicit Euclidean open-domain version; its localization proof is given below. |
| `Omega.carrier` | ruled (plan.md, section 14) | The arbitrary open Euclidean domain in that same localization. |
| `Omega.is_open'` | standing | Sobolev domains are open, Definition 4.2. |
| `u : W1p volume Omega (ofReal p)`, open-domain target | source | Sobolev function with its genuine weak gradient; expanded below. |
| A.e. conclusion variable `x`, local target | source | The source's Lebesgue-a.e. point, with exceptional set depending on f and g. |
| A.e. conclusion variable `x`, open-domain target | ruled (plan.md, section 14) | Same a.e. assertion restricted to the open domain, justified by localization. |
| Radius `r : Real` in the limit function | source | Small positive radii tending to zero. |
| Filter `nhdsWithin 0 (Ioi 0)` | standing | One-sided limit through nonzero positive radii. |
| Integration variable `y` on `ball x r` | source | The source's ball average variable; open versus closed is immaterial. |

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

## Local extension, witnesses, and limits

The open-domain formulation is justified independently as follows. Around
any x in Omega choose a smaller ball with closure in Omega and a smooth
cutoff supported in Omega which is one on that ball. The cutoff times u,
extended by zero, is a whole-space W1p function; apply the source theorem
there. A countable cover by these smaller balls gives the a.e. assertion
on Omega. This uses exactly the Euclidean open-domain setting permitted
by plan.md section 14. It requires no boundary regularity and no extension
operator for arbitrary domains. For sufficiently small r, the full ball
around x lies in Omega, so arbitrary values of the Lp coercion outside
Omega cannot affect the limit.

There is no existential constant in the final statements and no assertion
of a uniform convergence rate over all functions or points. The exceptional
set may depend on the function, gradient representative, p, and domain.
Neighborhoods U and jets w may depend on the local point, but are chosen
before the a.e. conclusion; they do not encode the desired small-o result.
All radius limits at a good point quantify over all sufficiently small
positive radii, not just a selected sequence.

For positive small radii the measure of the ball is positive and finite.
The quantity `ENNReal.ofReal r^-1` means `ofReal (r^-1)` and is then finite
and positive. N-p and Np are nonzero and the outer power is positive.
Hence no zero denominator, negative-radius truncation, or 0 times infinity
can fake the limit. The integrals are nonnegative `lintegral`s; divergent
power integrals remain infinity. Convergence to zero makes the normalized
quantity eventually bounded, hence finite. Local Sobolev embedding also
supplies finite q norms on small balls. No `fderiv` occurs in the conclusion.

Representative independence is an a.e. assertion, not a claim that f(x)
is independent of all choices at every x. If f and g are changed on null
sets, discard those sets from the good x's; the point values then agree,
and the integration variable changes only on a null set. The integrals
at all radii agree. Thus the full a.e. conclusion survives arbitrary raw
representatives, as required by the source.

Nonvacuity: N=2, p=1, f=0, g=0 admits the zero jet on every ball.
Nonconstant affine f with its constant gradient also satisfies hloc,
although f need not belong to global W1p on all R^N. Its remainder is
identically zero. This confirms that the local hypothesis does not sneak
in global integrability. Replacing f by its modification on a countable
dense set is still admitted; the a.e. integral conclusion is unchanged.
Conversely, g cannot be an arbitrary vector field unrelated to f: both
the W1p graph and the gradient a.e. equality constrain it.

An independent proof sketch: at a Lebesgue point of f and a p-Lebesgue
point of g put v(y)=f(y)-f(x)-g(x) dot (y-x). Poincare-Sobolev gives
q-oscillation of v about its ball mean bounded by r times the p-oscillation
of g. That last normalized oscillation tends to zero. Holder bounds the
difference of v's means on B_r and B_(r/2) by the same small constant
times r. The means tend to zero; summing these differences gives
mean_Br(v)=o(r). The triangle inequality in Lq gives the full q remainder
o(r). This verifies both the exponent and the absence of an extra
Lebesgue-point hypothesis in the final a.e. theorem.

Readability and weak-target check: this states the source's actual
L^(p-star) tangent-plane approximation, including p=1 and local W1p.
It is stronger than merely approximate differentiability and is not
replaced by the intermediate Lp estimate. The critical case p=N is not
silently dropped from a broader source claim; it is outside Theorem 6.2.
The pointwise theorem used in the proof is not the final public target.
Known traps: test support lies inside the domain; no claim about the dual
of L-infinity is used; targets are scalar and finite-dimensional; and
no weak L1 compactness is asserted.

## Mechanical evidence and scope

Both production/challenge pairs have identical statement digests in the
current export. The saved challenge check passes 2/2 targets, with no
unproved target. This is existing formal evidence, not a new build or
audit record. The challenge's local imports are confined to Spec and
Interface and do not reach the solution. The exported local statement
closures contain only each target, `Ambient`, `W1p`, and its generated
proof constant. None has a zero-argument Prop definition.
`mfg.py coherence` printed no disguised-theorem warning for this note.

Coherence did report that
`book/AnalysisBase/Sobolev/Lp-Differentiability-Sobolev.tex` does not match
its note, plus the analogous two other pages in this audit and an
out-of-date built status edition. Those generated-artifact discrepancies
are separate from the fidelity of the note against the inspected Lean.
They remain unchanged. The aggregate warning about 435 upstream
declarations lacking notes is not a disguised premise of either target.

Verdict: PASS
The local and open-domain statements accurately express the source's
full subcritical Lp-star differentiability theorem, with justified
localization, the correct representatives and exponent, and no junk
integral or hidden regularity premise.

Form check: `mfg.py audit-form` was run on this comparison and passed.
