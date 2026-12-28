# Fidelity comparison: Wave-Duhamel-Initial-Velocity-1D

Auditor: codex. Date: 2026-12-04.

Source premises reconstructed before opening the target Lean or challenge: Evans,
Partial Differential Equations, second edition, local
`literature/books/foundations/Evans2010.pdf`, printed p. 81 (PDF page 97),
§2.4.2, Theorem 4 and Example (i). The printed theorem assumes n >= 2 and
f in C^{floor(n/2)+1}(R^n x [0,infinity)); its PDE holds for every x and t>0,
and both limits are joint limits with t>0 to every (x0,0). Example (i)
separately treats n=1 with u(x,t)=1/2 integral_0^t integral_{x-t+s}^{x+t-s}
f(y,s) dy ds, for every real x and t>=0. For this one-dimensional formula,
C^1 forcing suffices for the classical PDE and zero initial data. No decay,
compact support, uniform bound or integrability over the whole space is assumed.
Continuity alone gives genuine integrability on each compact integration cone.
The equation, displacement, velocity and integrability are separate assertions;
the last is implicit in the formula, not a numbered theorem in the book.

The inspected implementation is `lean/PDEBase/Hyperbolic/WaveDuhamel.lean`;
`waveDuhamel` itself is in `lean/PDEBase/Spec/Hyperbolic/Wave.lean:41`.
Its body is exactly the iterated integral above divided by 2, not a solution
chosen by an existence theorem. Its carrier is real-valued forcing and real
space/time. It uses no quotient representative or arbitrary choice. Values at
negative times are irrelevant to these statements; totalizing f there does
not add a regularity requirement or change any asserted value. Under hf the
integrals are genuinely integrable on the relevant finite intervals, by the
explicit integrability theorem (and independently by continuity on compact
cones). The divisor is the nonzero real number 2.

Mechanical check: `python3 tools/mfg.py coherence` printed no warning for this
statement, including no nullary Prop warning. It exited 1 for the unrelated
out-of-date built book; the five open-task warnings concerned other papers.
No records or generated files were refreshed. This is a source/statement audit,
not a new build or kernel replay. No other system's comparison was read.

Known traps: this is scalar classical calculus, with neither compact-support
density, dual identification, vector-valued extension, nor weak L1 compactness.
There is no hidden structure hypothesis or theorem-shaped Prop assumption.

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| f : R -> R -> R | source | Forcing of the one-dimensional example. |
| hf : C1 on R x [0,infinity) | source | Classical solution regime up to initial time. |
| x0 : R | source | Arbitrary initial point. |
| r in HasDerivWithinAt and deriv | typing | Scalar time variable. |
| derivative domain Ici 0 and base time 0 | source | One-sided initial derivative on the closed time half-line. |
| p : R x R in the limit map and set | typing | Encodes the joint space-time limit. |
| 0 < p.2 in the approach set | source | Only interior derivatives are evaluated in the limit. |

Source against note: this is the zero initial velocity of Example (i), with the
joint-limit form of Theorem 4(iii); the latter's printed theorem header is n>=2,
so the example is essential to the citation. The note explicitly chooses the
right derivative at time zero, the correct interpretation without any regularity
of f at negative times. It does not claim a two-sided derivative there.

Note against Lean: line 965 has HasDerivWithinAt (u x0) 0 (Ici 0) 0 and a joint
Tendsto assertion about the interior time derivative. Both conjuncts match the
note. There is no independent challenge for this requested declaration.

Independent proof: |u(x0,t)| <= M t^2/2 gives the right derivative zero. For
t>0 differentiating gives u_t(x,t)=(1/2) integral_0^t
[f(x+t-s,s)+f(x-t+s,s)] ds. Local continuity bounds this by M t uniformly near
x0, proving the joint derivative limit. The implementation explicitly proves
HasDerivWithinAt and turns it into HasDerivAt when t>0. Thus the deriv appearing
under Tendsto is a genuine derivative at every point in the approach set.
Unique differentiation within Ici 0 prevents a degenerate boundary derivative;
this is not differentiation on a singleton or empty set.

Vacuity: f=1 gives u=t^2/2 and u_t=t, so both conclusions are nontrivial and
true. The approach filter has the sequence (x0,1/(n+1)), hence is not bottom.
There is no existential witness or uniform constant in the target. All
quantifiers use ordinary real calculus. This is the full velocity component,
not a substitute for the PDE or an assertion about the totalized derivative
at arbitrary negative times.

Verdict: PASS
The right initial derivative and the joint limit of genuine interior derivatives
faithfully express zero initial velocity.
