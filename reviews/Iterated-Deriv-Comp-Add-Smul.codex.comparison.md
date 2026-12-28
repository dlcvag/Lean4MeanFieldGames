# Iterated-Deriv-Comp-Add-Smul

## Premises reconstructed before reading the statement

From `delegated/PHO-TAYLOR-REMAINDER/TASK.md` and
`docs/proposals/PHO-TAYLOR-REMAINDER.md`, take arbitrary real normed spaces E and F,
a map u from E to F and a centre x₀ in E. Derivatives are real Fréchet derivatives
with the operator norm. No finite dimension is needed.

For every natural j, direction e and real t, assume C^j at x₀+t e. For the open-set version, take any open U containing that point and C^j regularity on U. The jth derivative along the line should equal the j-fold diagonal evaluation there. No condition on the rest of the line.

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
| j natural | source |
| x₀ ∈ E | source |
| e ∈ E | source |
| t real | source |
| hu, C^j at x₀+t e (first) | source |
| U ⊆ E (second) | source |
| hU, U open | source |
| hu, C^j on U (second) | source |
| hx, x₀+t e ∈ U | source |
| s real in the line parametrization | source |
| _ in Fin j indexing e | typing |

## Comparison and independent check

I compared the statements in `lean/AnalysisBase/Holder/TaylorJets.lean`
with `Challenges/AnalysisBase/Holder/TaylorJets.lean`. The signatures agree
after expanding the section variables. Both use Mathlib derivatives.

Lines 54 and 73 give exactly the two readings of the premise. For finite
j, Mathlib's `ContDiffAt.eventually` gives local regularity, including the
neighbourhood continuity in `contDiffAt_zero`. Openness turns the second
premise into the first at the specified point. Neither the origin nor the
whole ray has to belong to U. The parameter ranges over all reals.

For j=0 both evaluations give the function value. Induct locally along the
affine line. The lower derivative formula holds near t by continuity of the
line and local regularity. Differentiating the evaluated multilinear map
inserts the velocity e in one new slot, since the existing e's are fixed.
This proves the exact identity, with no factorial or existential constant.
Composition ensures actual derivatives on both sides. No Banach hypothesis
or integration is needed. With U=ℝ and u(x)=x², order two gives 2e² even
when e=0. The note's motivation mentions a one-variable route, while the
remainder implementation directly uses Mathlib's multivariable integral
formula. That distinction does not change either target.

The hypotheses are readable in ordinary normed-space calculus and serve
the extraction of diagonal jets.
No support, duality or weak compactness assertion enters.
`mfg.py coherence` emitted no statement-specific warning or closed Prop
warning. It reported a stale ledger and a global count of 452 upstream
declarations without notes. Neither is a premise of this statement.

Verdict: PASS

Both local hypotheses yield the stated exact line derivative.
