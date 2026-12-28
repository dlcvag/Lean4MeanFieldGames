# Fidelity comparison: Wave-Duhamel-Initial-Value-1D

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
| hf : C1 on R x [0,infinity) | source | Retains the regularity of the classical solution statement. |
| x0 : R | source | Every initial spatial point, not a fixed distinguished point. |
| p : R x R in the limit map and set | typing | Encodes the joint space-time limit. |
| 0 < p.2 in the approach set | source | Approach from positive time, with space also free to vary. |

Source against note: Example (i) supplies the n=1 formula and the zero initial
condition of (42); Theorem 4(iii) gives the corresponding joint-limit formulation
for n>=2. The note explicitly covers the 1D example only. Its extra equality at
time zero follows from the formula and the boundary-continuity convention, not
from arbitrary assigned data. C1 is stronger than needed for this component,
but is the stated source solution regime, not a newly imposed restriction.

Note against Lean: line 946 states the conjunction of the exact value zero and
Tendsto along nhdsWithin (x0,0) {p | 0<p.2}. It is a joint limit, not merely
pointwise convergence along a fixed spatial line. There is no challenge for
this requested declaration.

Independent proof: on a sufficiently small cone near (x0,0), continuity bounds
|f| by M. The area of the cone gives |u(x,t)| <= M t^2/2 for small t>=0,
uniformly for x near x0. This proves the joint limit. At t=0 the interval is
empty and the ordinary integral is zero. This is a legitimate zero integral,
not the nonintegrable-integrand fallback. The implementation instead uses the
proved ContDiffOn/ContinuousOn result for the same formula.

Vacuity: f=1 gives u=t^2/2. The approach filter is not bottom: points
(x0,1/(n+1)) lie in the approach set and tend to (x0,0). Consequently the
limit is informative. There are no existential constants in the conclusion;
the local M in this proof may depend on f and x0 and is not asserted universal.
The note is a complete initial-displacement component, not a claim to prove the
whole wave theorem or uniqueness. No derivative fallback occurs in its target.

Verdict: PASS
Both the initial value and the nontrivial joint limit match the intended
one-dimensional Duhamel solution.
