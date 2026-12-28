# Fidelity comparison: Flux-Derivative-Inverse

Auditor: codex. Date: 2026-11-28. No other system's comparison was read.

## Source premises reconstructed before inspecting Lean bodies

Evans (2010), local `literature/books/foundations/Evans2010.pdf`, §3.4.2 p. 144 equation (28) and §3.4.4 pp. 153-154: F is smooth (C2 suffices here) and uniformly convex, F''>=theta>0. Consequently F' is strictly increasing and onto R. G=(F')^{-1} assigns to every real slope s the unique real u with F'(u)=s. Uniform convexity implies the two infinite limits of F'; the intermediate value theorem gives existence and strict increase gives uniqueness. A choice-based inverse is harmless on that domain, but an arbitrary fallback outside it is not a classical inverse.

Verdict: PASS — the total choice function is described accurately and becomes exactly Evans's inverse on the stated source domain.

## Binder table

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| F : real → real | source | Scalar flux; the note explicitly distinguishes arbitrary F from the source's admissible class. |
| y : real in the returned function | source | Slope at which a preimage is sought. |
| z : real in the preimage existence test | typing | Witness searched for by upstream invFun. |
| deriv F z = y, branch condition | typing | Precisely the equation specifying a preimage, not an extra theorem hypothesis. |
| Nonempty real used by invFun | typing | Gives the announced default if there is no preimage. |

No project structure is used. C2 regularity, theta>0 and the lower bound on F'' are not formal binders of this definition; they are the source-domain conditions for interpreting it as an inverse, stated in the note and in the separate specification theorem.

## Comparisons and definition verdicts

The body in `lean/PDEBase/Spec/Hyperbolic/ConservationLaw.lean` is `Function.invFun (deriv F)`. The pinned upstream `Logic/Function/Basic.lean` chooses a preimage when one exists and otherwise uses `Classical.arbitrary`. The note's Statement describes precisely this operation, including the default. It does not assert a right-inverse equation at values outside the range. The note also correctly places all genuine inverse and C1 assertions under the source's hypotheses, via `fluxDerivInv_spec` in `RiemannProblem.lean` (lines 119 onward).

- Body: PASS. It is exactly the declared preimage selector.
- Carrier/type: PASS. Real flux, real derivative and real preimages; the total extension is explicit.
- Representative independence: PASS for actual real functions; no quotient or a.e. flux representation is used.
- Characterization: PASS. On Evans's source domain, it is the unique two-sided inverse, not merely a map compatible with some inverse equations.
- Arbitrary choice: PASS with the stated distinction. It does depend on choice for noninjective derivatives or missing preimages. Under the source hypotheses every fiber is a singleton, eliminating all such dependence.

**Independent source-domain proof.** If F is C2 and F''≥theta>0, the mean value theorem gives F'(b)-F'(a)≥theta(b-a) for a<b. Thus F' is injective and tends to opposite infinities at opposite ends of the line. Its continuity gives surjectivity. For each y there is exactly one preimage, so any `invFun` choice is that preimage. The inverse-function theorem gives its C1 regularity. The separate Lean theorem uses exactly these hypotheses; no unproved Prop-valued constant is substituted for bijectivity.

For F(t)=t²/2, the derivative and inverse are both the identity, a non-vacuous source instance. For F=0 and y=1 there is no derivative preimage; the output is only the disclosed arbitrary default and cannot satisfy the inverse equation. This is not a counterexample to the actual qualified note. For rough F, `deriv` itself can also be a zero fallback; no classical assertion is made for that case. No integral, reciprocal denominator, support, duality, reflexivity or weak subsequence trap occurs in this definition. It supplies the intended rarefaction ingredient; the inverse-properties theorem and rarefaction theorem are separate rather than being claimed here.


## Mechanical warnings and scope of this audit

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this declaration and no argument-free Prop warning in its closure. Its two failures concern stale generated book editions; its five task-status warnings concern other papers. These do not certify or refute this statement. The relevant definition closure was inspected directly. No other comparison, seeded-answer fixture, audit-record command, or git-writing command was used. This is a fidelity audit, not a new build or proof-check receipt.
