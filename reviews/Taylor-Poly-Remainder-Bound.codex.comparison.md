# Taylor-Poly-Remainder-Bound

## Premises reconstructed before reading the statement

From `delegated/PHO-TAYLOR-REMAINDER/TASK.md` and
`docs/proposals/PHO-TAYLOR-REMAINDER.md`, take arbitrary real normed spaces E and F,
a map u from E to F and a centre x₀ in E. Derivatives are real Fréchet derivatives
with the operator norm. No finite dimension is needed.

For every natural k, convex open U containing x₀ and x, C^(k+1) regularity on U and a real uniform bound M on the operator norm of D^(k+1) there should give error at most M‖x−x₀‖^(k+1)/(k+1)!. The proposal uses complete F for integration along the closed segment.

## Source and scope

The key `Die` in `bibliography/mfgv10_nn.bib` identifies the 1969 book.
I found no copy in the shared `literature/` tree, so I cannot verify the
attribution to §8.14 or ascribe the project's hypotheses to Dieudonné.
The note identifies this formulation as a project lemma. I use the project
brief and proposal as the source for the table and check the mathematics
independently under plan.md §7. This review does not certify book coverage.

## Binders

Shared rows apply to every occurrence. The normed space instances express
the standing real scalar convention. No project bundle adds any fields.

| Binder or hypothesis | Classification |
| --- | --- |
| E : Type* | source |
| NormedAddCommGroup E | standing |
| NormedSpace ℝ E | standing |
| F : Type* | source |
| NormedAddCommGroup F | standing |
| NormedSpace ℝ F | standing |
| u : E → F | source |
| k natural | source |
| U ⊆ E | source |
| x₀ ∈ E | source |
| x ∈ E | source |
| hU, U open | source |
| hconv, U convex over ℝ | source |
| hx₀, x₀ ∈ U | source |
| hx, x ∈ U | source |
| CompleteSpace F (integral formula in the proposal) | source |
| M real | source |
| hu, C^(k+1) on U | source |
| hM, uniform bound by M on the norm of D^(k+1)u | source |
| z ∈ E in hM | source |
| z ∈ U in hM | source |

## Comparison and independent check

I compared the statements in `lean/AnalysisBase/Holder/TaylorJets.lean`
with `Challenges/AnalysisBase/Holder/TaylorJets.lean`. The signatures agree
after expanding the section variables. Both use the same specification in
`lean/AnalysisBase/Spec/Holder/Taylor.lean`.

Line 232 uses the full operator norm at every z in U, both endpoints in U,
and natural order k+1 throughout. The conclusion has exactly the note's
factorial and integer power. M may be any bound for the given data, uniform
on U. It is nonnegative by evaluation at x₀. No further witness, dimension
factor or endpoint-dependent multiplier occurs.

Set h=x−x₀. Convexity puts x₀+t h in U for 0≤t≤1. Openness gives genuine
derivatives there. In Mathlib's `Analysis/Calculus/TaylorIntegral.lean:69`,
take n=k and increment h. Continuity on the closed interval and completeness
of F justify the integral. The operator bound gives integrand norm at most
M(1−t)^k‖h‖^(k+1). The weight integrates to 1/(k+1), giving the required
coefficient after division by k!. This proves the norm estimate without
assuming a vector-valued Lagrange equality at an intermediate point.
Every denominator is positive. At h=0 the error vanishes. On ℝ take
u(z)=z^(k+1), centre zero and M=(k+1)!. Equality holds for every x,
including the linear example k=0. Thus the bound has nontrivial sharp cases.

The hypotheses are readable in ordinary normed-space calculus and serve
uniform polynomial approximation.
No support, duality or weak compactness assertion enters.
`mfg.py coherence` emitted no statement-specific warning or closed Prop
warning. It reported a stale ledger and a global count of 452 upstream
declarations without notes. Neither is a premise of this statement.

Verdict: PASS

The full uniform estimate follows with the stated sharp coefficient.
