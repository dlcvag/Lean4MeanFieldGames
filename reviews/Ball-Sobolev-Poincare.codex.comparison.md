# Fidelity comparison: Ball-Sobolev-Poincare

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

Theorem 4.9, section 4.5.2, pp. 165-166: for every exponent 1 <= p < n
there exists a finite constant C depending only on n and p, such that for
every center x, every radius r > 0, and every f in W1p(B0(x,r)),
(average_B |f-average_B f|^(p*))^(1/p*) <= C r
(average_B |Df|^p)^(1/p), where p* = np/(n-p).
The weak gradient is that of f; it is not an independent arbitrary field.
There is no zero-boundary, mean-zero, smoothness, or global W1p assumption.
The exponent condition itself forces n >= 2. Integrals over closed/open
balls coincide since the boundary sphere is Lebesgue-null. The constant
must precede, and be independent of, x, r, f and its weak gradient.

## Source against note and note against Lean

The source's printed p. 165 was also inspected as an image. The citation,
exponents, mean subtraction, radius factor, and universal quantifiers
match. The notation N=n+1 loses no admissible dimension, since 1 <= p < N
forces N >= 2. Open-ball integration agrees with the book's closed-ball
integration. The note expressly explains this change and its use of
extended nonnegative integrals.

The declaration is at
`lean/AnalysisBase/Sobolev/BallPoincareSobolevAvg.lean:68`; its challenge is
`Challenges/AnalysisBase/Sobolev/BallSobolevPoincare.lean:25`.
I compared both signatures. The arithmetic expressions are exactly
q=Np/(N-p) and 1/q=(N-p)/(Np), with gradient exponent p and outer power
1/p. The theorem quantifies over the full W1p space on each ball, not just
smooth functions or functions with zero boundary trace.

| Binder or hypothesis | Classification | Meaning and justification |
|---|---|---|
| `{n : Nat}` with ambient dimension `n+1` | standing | Reindexing of Euclidean dimension; hp and hpn exclude dimension one and zero. |
| `{p : Real}` | source | Every finite real exponent in Theorem 4.9's range. |
| `hp : 1 <= p` | source | Includes p=1. |
| `hpn : p < n+1` | source | Strict upper bound in Theorem 4.9. |
| `[Fact (1 <= ENNReal.ofReal p)]` and its `out` field | typing | A duplicate of hp required by the carrier; hp supplies this instance. |
| Existential `C : ENNReal` | source | A nonnegative constant depending on dimension and exponent only. |
| `C != top` | source | The source's finite constant, excluding a tautological infinite bound. |
| Universal center `x : Ambient (n+1)` | source | Every center of a ball. |
| Universal radius `{r : Real}` | source | Every ball radius. |
| Anonymous hypothesis `0 < r` | standing | Nondegenerate balls in the source's averages. |
| `u : W1p volume (ball x r) (ofReal p)` | source | Every Sobolev function on the open ball. Expanded below. |
| Ball `Opens.carrier` | source | Exactly the open ball; no replacement by its boundary or a smaller region. |
| Ball `Opens.is_open'` | typing | The canonical proof that a metric ball is open. |
| Integral variables `y` and `z` | source | Lebesgue variables in the ball; z defines the mean and y the oscillation/gradient averages. |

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

## Constants, junk values, and adversarial checks

The order is `n,p,hp,hpn,Fact -> exists C -> forall x,r,hr,u`.
Consequently C cannot depend on the ball, radius, value, gradient, or an
unadvertised domain parameter. Dependence on proof objects adds no
mathematical freedom. Allowing C=0 is harmless; existence of a finite
nonnegative C is equivalent to existence of a finite positive bound by
increasing C. `Ambient` is exactly `EuclideanSpace Real (Fin N)` at
`lean/AnalysisBase/Spec/Domains/LipschitzBoundary.lean:25`; it contributes
no chart or boundary hypotheses.

For r>0 the ball has strictly positive finite Lebesgue measure. Its Lp
value is L1 by Holder on a finite-measure set, including p=1. Thus the
Bochner mean is the actual mean, not the zero fallback for a divergent
integral. The outer integrals are `lintegral` averages (Mathlib
`MeasureTheory/Integral/Average.lean:71` under `.lake/packages/mathlib/Mathlib/`),
so a divergent q-power integral would be infinity, not zero. The gradient
average is finite by membership, C is finite, and r is finite. Therefore
the inequality proves finiteness of the q-power average as claimed.
All real and ENNReal exponents are positive: p>=1, N-p>0, Np>0.
Neither division by zero nor a zero exponent can trivialize the claim.

The assumptions are satisfiable: take N=2, p=1, any positive radius and
the zero W1p element. More substantially, restrictions of nonconstant
affine functions to a ball belong to this space and have nonzero weak
gradient. For u(y)=a dot y+b their left-hand side is a positive
constant times r times the norm of a, while the right-hand side has
exactly the same scaling. A constant function has zero oscillation and
zero gradient. These tests rule out a missing mean, spurious zero trace,
or an incorrectly scaled radius. This is the full p-star inequality,
not the weaker same-exponent Poincare estimate. The endpoint p=1 is
retained; p=N and infinity do not belong to this source theorem.

An independent proof check: on the unit ball use the ordinary Poincare
bound for u minus its mean, followed by W1p to Lq Sobolev embedding with
q=Np/(N-p). Scale by y=x+r z. In unnormalized norms the powers cancel
because 1/p-1/q=1/N; converting to averages supplies precisely one power
of r. This also establishes the required constant dependence.

Readability: the binders state a standard scalar Euclidean Sobolev
inequality. The NNReal-infinity arithmetic only prevents junk integrals.
Known traps: tests have support inside the domain, no L-infinity duality
identification is made, the scalar/gradient targets are complete and
finite-dimensional, and the statement assumes no weak compactness from
an L1 bound. The note's proof summary uses compactness only to obtain a
same-exponent Poincare estimate; it does not assert weak L1 compactness.

## Mechanical evidence and scope

The current export gives identical production/challenge statement digests
for this target. Its saved challenge check is PASS, 1/1 targets, with no
unproved target. I did not rebuild or record an audit. The challenge's
local import graph reaches only Spec and Interface modules, not its
solution. The exported local statement closure consists of this theorem,
`Ambient`, `W1p`, and the latter's generated proof constant; none is a
zero-argument Prop definition. `mfg.py coherence` printed no disguised-
theorem warning for this note.

Coherence did report that `book/AnalysisBase/Sobolev/Ball-Sobolev-Poincare.tex`
does not match its note; it also reported the analogous two other pages
in this audit and an out-of-date built status edition. These are generated
book synchronization failures, not an additional mathematical premise or
a discrepancy between the inspected note and Lean. They are left unchanged
under this audit's file restriction. The command also reports the aggregate
backlog of 435 upstream declarations without notes; this is not a
statement-specific disguised-theorem warning.

Verdict: PASS
The source, note, and challenge/production statement agree, including the
critical exponent, endpoint p=1, genuine weak Sobolev carrier, finite
uniform constant, and non-junk integral meaning.

Form check: `mfg.py audit-form` was run on this comparison and passed.
