# Fidelity comparison: SDE-Deterministic-Examples

## Source premises and quantifiers

Source checked directly: `literature/books/foundations/Oksendal2003.pdf`,
Øksendal, *Stochastic Differential Equations*, sixth edition (2003),
bibliography key `MR2001996` checked against `bibliography/mfgv10_nn.bib`.
The following premises were written before opening any target Lean file or challenge.
Only citation-location snippets of the notes had been consulted to locate the source.

Standing conventions: Chapter 2, printed p. 9, fixes a complete probability
space and measurable Euclidean-valued random variables. Brownian motion starts
at zero; time is nonnegative, paths are continuous, and statements identifying
solutions are almost-sure statements. Finite-dimensional distributions mean
joint laws at every finite list of times, not just individual marginals.

Remarks after Theorem 5.2.1, pp. 70–71: b(x)=x² admits no uniform
linear-growth constant. The initial-value problem X′=X², X₀=1 has its unique
solution X(t)=1/(1-t) on 0≤t<1 and no global solution across t=1.
The coefficient b(x)=3x^(2/3) is not Lipschitz at zero. For every a>0,
the function X(t)=0 for t≤a and (t-a)³ for t>a solves X′=3X^(2/3), X₀=0.
Distinct positive waiting times give distinct solutions. These examples
have σ=0 and require no probability assumptions. The fractional power on
these trajectories is evaluated only at nonnegative arguments. Every
claimed derivative includes the join t=a; explosion includes the endpoint
of a putative closed interval [0,T] with T≥1.


## Verdict and comparison

Verdict: PASS

All six targets match the source examples and the note's explicit readings.
The registered PDF is the sixth edition, sixth corrected printing (2013),
with the DOI and theorem numbering of bibliography entry MR2001996. Printed
pp. 70–71 were read directly and inspected as rendered pages. There are no
project-defined structures or bundles in this challenge.

The exact statement sites are
`Challenges/AnalysisBase/Stochastic/SDEDeterministicExamples.lean:40`, `:45`,
`:54`, `:62`, `:69`, and `:77`, in the order requested. The handwritten
Statement and those targets agree, including right derivatives at the left
endpoint, continuity at the right endpoint, the initial values, the
waiting-time join, the absolute value inside the real fractional power,
and function-level injectivity on positive waiting times.

## Binder inventory

There are no outer binders in targets 1, 2, 4 and 6; the rows below include
their quantified conclusions and the binders obtained by unfolding InjOn.

| Binder or hypothesis | Classification | Meaning and evidence |
|---|---|---|
| Target 1 constant C | source | Negated existence of a single real growth constant. |
| Target 1 state x | source | Universal real state in the proposed growth bound. |
| Target 1 proposed inequality | source | Absolute square bounded by C times one plus absolute x, exactly the failed growth condition. |
| Target 2 time t | ruled (plan.md, section 14) | Every real time below 1; extending to negative time is valid by the derivative calculation below. |
| Target 2 hypothesis t < 1 | source | Excludes the explosion time. |
| Target 2 function binder s | typing | Dummy real argument of the displayed solution in HasDerivAt. |
| Target 3 function X | source | Arbitrary candidate scalar solution. |
| Target 3 endpoint T | ruled (plan.md, section 14) | Arbitrary real endpoint; negative endpoints add only an empty-interval case. |
| Target 3 hc | source | Continuity on the closed interval [0,T], as every classical solution has. |
| Target 3 hd | ruled (plan.md, section 14) | Right derivative suffices, justified by the independent reciprocal argument below. |
| Target 3 derivative time t | source | Every time in the half-open interval [0,T). |
| Target 3 membership t in Ico 0 T | source | At each time strictly before the right endpoint. |
| Target 3 h0 | source | X(0)=1. |
| Target 3 conclusion time t | source | Every time in the closed interval [0,T]. |
| Target 3 conclusion membership t in Icc 0 T | source | Includes both endpoints, in particular the alleged explosion endpoint. |
| Target 4 constant D | source | Negated existence of a uniform Lipschitz bound against zero. |
| Target 4 state x | source | Every real x in the proposed bound. |
| Target 4 proposed inequality | source | Absolute difference from b(0), bounded by D times distance from zero. |
| Target 5 waiting time a | source | Arbitrary real waiting time. |
| Target 5 ha | source | a > 0, as printed. |
| Target 5 time t | ruled (plan.md, section 14) | All real times, justified by the zero extension and join calculation below. |
| Target 5 function binder s | typing | Dummy real argument of the waiting-time function. |
| Target 6 first waiting time a | source | First element in the injectivity assertion. |
| Target 6 membership a in Ioi 0 | source | Positive waiting time. |
| Target 6 second waiting time a-prime | source | Independently chosen second waiting time. |
| Target 6 membership a-prime in Ioi 0 | source | Second waiting time is positive. |
| Target 6 equality of the two functions | source | Premise of injectivity; implies the waiting times are equal. |
| Target 6 function argument t | source | A real time at which the two trajectories can be compared. |


## Independent checks, generalizations and witness dependence

1. The first target has no hypotheses to make it vacuous. For any proposed
   C≤0, x=1 refutes its bound. For C>0 choose x=2C+2; then
   x²-C(1+x)=2C²+5C+4>0. The counterexample x is allowed to depend on C.
2. For t<1 the denominator is strictly positive and the reciprocal derivative
   is (1-t)^(-2), including negative t. The initial value is one. The total
   Lean function also has a value at t=1, but this target never differentiates
   or claims to solve the equation there.
3. For T<0 the conclusion T<1 is immediate and [0,T] is empty. For T=0 it
   follows from h0. If T>0, the right-derivative comparison theorem on a
   compact interval gives X(t)≥1 from X'_+(t)=X(t)²≥0 and continuity.
   Consequently F(t)=1/X(t)+t is continuous on [0,T] and has right derivative
   zero for t<T. The same comparison theorem applied to F and -F makes it
   constant, so F(t)=1. Hence 1-t=1/X(t)>0 throughout [0,T]; in particular
   T<1, and reciprocal inversion gives the claimed formula. The one-sided
   comparison theorem follows by applying the usual extremum argument to
   F(t)-epsilon*t and then letting epsilon decrease to zero; two-sided
   differentiability is unnecessary. Thus the broader solution class is
   legitimate. A hypothetical global solution restricts to [0,1] and
   contradicts T<1: the target really proves nonexistence across explosion.
4. For x>0 the slope ratio from zero is 3x^(-1/3), unbounded as x decreases
   to zero. This supplies, for every D, a violating x arbitrarily close to
   zero, not merely a violation far away. The target phrases this as failure
   of a global anchored bound. For this particular coefficient that also
   implies failure of every local anchored bound: if such a bound held for
   norm(x)<delta, the ratio for norm(x)≥delta would be at most
   3delta^(-1/3), producing a global bound by taking the maximum. Thus the
   source's local assertion is not lost. The absolute-value real power is
   the square of the real cube root, as the note explicitly says.
5. For t<a the trajectory and derivative are zero; for t>a the derivative
   is 3(t-a)², equal to 3 times the two-thirds power of (t-a)³. At t=a the
   difference quotient is zero to the left and h² to the right, tending to
   zero. The initial value is zero since a>0. This proof includes all real
   t and justifies the harmless extension beyond nonnegative time.
6. If 0<a<a-prime, evaluation at t=a-prime gives a positive cube for the
   first function and zero for the second. The reversed ordering is symmetric.
   Therefore the solutions are pairwise distinct; the functions indexed by
   a=1 and a=2 are explicit witnesses of nonuniqueness. The source does not
   assert that this list exhausts all solutions, and neither does Lean.

The only solution witnesses are the explicit functions and the varying
waiting time a. They do not depend on hidden constants or approximations.
For example T=1/2 and X(t)=1/(1-t) satisfy the explosion target's premises,
so its universal conclusion is not vacuous. Contradictions for T≥1 are the
intended nonexistence result. Each section-14 extension above retains a
concrete real ODE setting and directly serves these source examples.

## Definitions, junk values, readability and strength

For the explicit reciprocal and waiting-time functions: **body PASS**
(the displayed formulas), **carrier PASS** (real scalar functions),
**representatives PASS** (ordinary pointwise functions, no quotient),
**characterization PASS** (the derivative calculations and initial conditions
establish the exact ODEs), and **arbitrary-choice PASS** (there is no choice).
At the waiting-time join the condition uses ≤, exactly as the book does.
All real powers have nonnegative bases. `HasDerivAt` and
`HasDerivWithinAt` assert actual derivatives; a totalized `deriv` or `fderiv`
value of zero cannot satisfy them spuriously. No assertion relies on the
junk value 1/0; the closed-interval theorem rules out ever reaching that
point. There are no Bochner or stochastic integrals in these targets.

Each hypothesis has a standard elementary mathematical meaning. The targets
include both failures of coefficient conditions, actual initial-value
solutions, uniqueness and finite-time obstruction for the first equation,
and a pairwise-distinct family for the second. They are not merely derivative
lemmas standing in for those results. The compact-support, L-infinity duality,
vector-space, and L1 weak-compactness traps do not arise here.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. It printed no zero-argument
`Prop` warning and no other warning for these targets. It exited with two
unrelated failures: the built book edition and built status edition are out
of date. It also reported the project-wide count of 430 upstream declarations
without notes. None of those messages is evidence of a fault in this statement.
No generated file was refreshed. The inspected definition closure contains
no assumed fixed proposition masquerading as a mathematical hypothesis.

This is a fidelity audit of the current statements, not a proof certification.
The named declarations are currently challenge targets with `sorry`; no
implementation of these targets was found under `lean/`. No other system's
comparison was read, and no audit record or git state was written. The final
comparison was checked with `mfg.py audit-form`.
