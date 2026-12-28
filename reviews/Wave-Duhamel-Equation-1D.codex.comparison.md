# Fidelity comparison: Wave-Duhamel-Equation-1D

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
| f : R -> R -> R | source | Forcing in Example (i), total outside nonnegative times only for typing. |
| hf : C1 on R x [0,infinity) | source | One-dimensional regularity for the displayed Duhamel solution. |
| x : R | source | Every spatial point. |
| t : R | source | Time of the PDE evaluation. |
| ht : 0 < t | source | Interior-time PDE, not an assertion across the initial boundary. |
| s and r in the nested time derivatives | typing | Bound time arguments of the same scalar function. |
| y and z in the nested spatial derivatives | typing | Bound spatial arguments of the same scalar function. |

Source against note: the precise source for n=1 is Example (i); Theorem 4's
header itself excludes n=1. Reading both references together supports this
one-dimensional result; it must not be counted as a formalization of all
n-dimensional cases. The note clearly says 1D and states exactly the forced
PDE with coefficient 1 and the correct sign. Its use of “specialization” is
imprecise bibliographic wording, not a mathematical restriction hidden in Lean.

Note against Lean: the actual declaration at line 900 agrees with the generated
signature, including the order of the iterated derivatives, t>0, and f x t on
the right. There is no independent challenge in the requested configuration.
No conclusion, smoothness assumption, or bound on f is assumed as a premise.

Independent proof: write a=x+t-s and b=x-t+s. Differentiation of the compact
integrals gives u_t=(1/2) integral_0^t [f(a,s)+f(b,s)] ds and
u_x=(1/2) integral_0^t [f(a,s)-f(b,s)] ds. Differentiating again gives
u_tt=f(x,t)+(1/2) integral_0^t [f_x(a,s)-f_x(b,s)] ds and the same integral
without f(x,t) for u_xx. Subtraction proves the equation. C1 on the closed
half-plane supplies these operations locally at every t>0. The implementation
also constructs genuine HasDerivAt witnesses for these formulas; the equality
is not obtained from the zero fallback of deriv. Regularity supplies C2 in the
interior independently of that fallback.

Vacuity and dependence: f=1 gives u=t^2/2 and u_tt-u_xx=1 for every x and t>0;
f=0 also works. There is no existential constant or witness to hide dependence.
The statement is readable ordinary classical calculus and proves the advertised
PDE component, not merely an integrability lemma standing in for it.

Verdict: PASS
The source example, note, and actual Lean equation agree; the derivatives and
integrals are genuine under the stated hypotheses.
