# Taylor-Poly-Remainder-Holder

## Premises reconstructed before reading the statement

From `delegated/PHO-TAYLOR-REMAINDER/TASK.md` and
`docs/proposals/PHO-TAYLOR-REMAINDER.md`, take arbitrary real normed spaces E and F,
a map u from E to F and a centre x₀ in E. Derivatives are real Fréchet derivatives
with the operator norm. No finite dimension is needed.

For k≥1, any open convex U containing x₀ and x, assume C^k on U and a real C bounding differences of D^k at every pair by C times distance to the power β, 0<β≤1. Expect error ≤ C‖x−x₀‖^(k+β)/k!, also bounding the function if all jets through k vanish there. The integral approach takes complete F. The project report extends β to all positive reals.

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
| hk, 1 ≤ k | source |
| C real | source |
| β real | source |
| hβ, 0 < β | source |
| hu, C^k on U | source |
| hC, operator norm difference bounded by C times distance^β | source |
| a ∈ E in hC | source |
| a ∈ U in hC | source |
| b ∈ E in hC | source |
| b ∈ U in hC | source |
| hjet, zero multilinear maps (second result only) | source |
| j natural in hjet | source |
| j ≤ k in hjet | source |

## Comparison and independent check

I compared the statements in `lean/AnalysisBase/Holder/TaylorJets.lean`
with `Challenges/AnalysisBase/Holder/TaylorJets.lean`. The signatures agree
after expanding the section variables. Both use the same specification in
`lean/AnalysisBase/Spec/Holder/Taylor.lean`.

Lines 271 and 363 match the two conclusions, with the same C for every
pair in U. C and β are inputs, independent of the evaluation pair once the
uniform hypothesis is fixed. No additional constant is chosen. The real cast
precedes addition of β. The extra premise in the second result annihilates
whole maps for every j≤k, including the value at zero order.

Write h=x−x₀. For h≠0 the pair of endpoints forces C≥0. Convexity and
openness give actual derivatives along the closed segment. Apply Mathlib's
`Analysis/Calculus/TaylorIntegral.lean:69` at n=k−1. The weight
(1−t)^(k−1) integrates to 1/k, so subtracting the degree k term replaces
D^k u along the segment by its difference from D^k u(x₀). This continuous
integrand is integrable in the Banach target. Evaluation costs ‖h‖^k and
the difference costs at most C t^β ‖h‖^β. Dropping t^β≤1 and dividing
by (k−1)! yields C/k! as claimed. All divisors are positive. Vanishing jets
kill the sum termwise. At h=0 both conclusions give zero even if C is negative
in a singleton domain, since the exponent is positive.

The brief starts at k=1, where the weight is one. Order zero would be the
original difference hypothesis directly. The note retains β=1 and extends
to β>1 as in the report. Subdivision into N equal segments then forces the
top derivative to be constant by the factor N^(1−β). For a nonzero error
example satisfying both sets of hypotheses take u(z)=z² on ℝ, k=1, β=1,
C=2 and centre zero.

The hypotheses are readable in ordinary normed-space calculus and serve
decay at a point with vanishing jets.
No support, duality or weak compactness assertion enters.
`mfg.py coherence` emitted no statement-specific warning or closed Prop
warning. It reported a stale ledger and a global count of 452 upstream
declarations without notes. Neither is a premise of this statement.

Verdict: PASS

Both bounds follow for the full stated exponent range with the same constant.
