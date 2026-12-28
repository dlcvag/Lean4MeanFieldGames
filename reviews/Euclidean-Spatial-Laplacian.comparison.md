# Fidelity comparison: Euclidean-Spatial-Laplacian

Auditor: codex. Date: 2026-11-28. No other system's comparison was read.

## Source premises reconstructed before inspecting Lean bodies

GPV, local `literature/books/GomesPimentelVoskanyan2016.pdf`, Chapter 1 p. 9 equations (1.1),(1.3), and Chapter 3 p. 19 equations (3.1)-(3.4): the spatial Laplacian is the sum of second spatial partial derivatives at fixed time. The classical solution context supplies spatial C2 regularity. Dimension d is finite, x is Euclidean, and u is scalar valued; no time second derivative belongs to Delta. Its sign is the usual positive sum of pure second derivatives, not its negative. A totalized operator on rough functions must not be mistaken for a classical Laplacian.

Verdict: FAIL — the displayed smooth Laplacian is correct, but the note incorrectly says nondifferentiability of u forces its iterated totalized second derivative to vanish.

## Binder table

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| d : Nat | standing | Finite Euclidean dimension. |
| u : EuclideanSpace real (Fin d) → real | source | Scalar spatial function. |
| x : EuclideanSpace real (Fin d) | source | Evaluation point. |
| i : Fin d in sum | source | Each pure spatial second derivative once. |
| d in partialDeriv | typing | Same ambient dimension. |
| i in partialDeriv | source | Standard coordinate direction. |
| f in the inner partialDeriv | typing | Instantiated by u. |
| f in the outer partialDeriv | typing | Instantiated by the whole function partialDeriv i u. |
| evaluation point in each partialDeriv | typing | The derivative functions are evaluated at their argument. |

There is no ContDiff or Differentiable hypothesis in this definition and no project bundle supplying one.

## Comparison and counterexample

The Lean body is exactly `∑ i, partialDeriv i (partialDeriv i u) x`. For C2 functions it is the classical positive-sign spatial Laplacian, as in GPV and in the note's displayed formula. However, the note's Fidelity says it is zero in a coordinate whenever **u or partialDeriv i u** fails to be differentiable. The alternative concerning u is false. A zero value of the inner derivative at one point is not a locally zero derivative function, and the outer derivative acts on that entire function.

**Explicit counterexample.** In dimension one, write the Euclidean coordinate as t and define u(t)=t² for t≠0, but u(0)=1. It is discontinuous, hence not differentiable, at 0. Therefore the totalized first partial at 0 is zero. At every nonzero t it is the usual derivative 2t. Consequently the entire totalized function `partialDeriv 0 u` is t↦2t, including at zero. Its derivative at zero is 2, and `spatialLaplacian u 0 = 2`, not 0. This argument uses the defining `fderiv_zero_of_not_differentiableAt` and local agreement with the polynomial away from zero; it is a mathematical counterexample, not a claimed new kernel-checked refutation.

The correct rule is that the i-summand is zero if **the inner derivative function** is not differentiable at x. Failure of differentiability of u at x alone does not determine its outer derivative.

## Separate definition verdicts

- Body: PASS for the iterated totalized formula and for the classical C2 source regime.
- Carrier/type: PASS. Real-valued operator on Euclidean space with the correct sign and spatial indices.
- Representative independence: PASS as an operator on actual functions; no a.e.-class invariance is claimed.
- Characterization: FAIL for the note's asserted behavior off the smooth domain. On C2 functions the characterization is exact.
- Arbitrary choice/default: FAIL in the human account of the default's propagation. Lean has a fixed zero fallback at each differentiation, not a rule that zeros every later derivative once u is nondifferentiable.

For a non-vacuous smooth check, u(x)=sum_i x_i² has Laplacian 2d; constants have zero Laplacian; d=0 yields the empty sum zero. No time derivative, integrability, division or hidden regularity occurs. This is not a weakness of the classical operator itself, nor an objection merely to totalization. The failure is a specific false statement in its description. No compact-support, duality, vector-target or weak-L1 trap applies. The old non-Spec location claim is also stale but is not the mathematical reason for failure.


## Mechanical warnings and scope of this audit

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this declaration and no argument-free Prop warning in its closure. Its two failures concern stale generated book editions; its five task-status warnings concern other papers. These do not certify or refute this statement. The relevant definition closure was inspected directly. No other comparison, seeded-answer fixture, audit-record command, or git-writing command was used. This is a fidelity audit, not a new build or proof-check receipt.
