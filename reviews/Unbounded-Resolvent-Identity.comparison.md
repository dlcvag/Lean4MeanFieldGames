# Fidelity comparison: Unbounded-Resolvent-Identity

Auditor: codex. Date: 2026-11-28.

## Premises reconstructed before opening Lean or challenges

Evans2010.pdf §7.4.1(c), printed pp. 437–438: let A be a closed linear operator on a real Banach space X with domain D(A). A real lambda belongs to rho(A) precisely when lambda I-A:D(A)->X is one-to-one and onto; closed graph makes its inverse bounded. For every lambda,mu in rho(A), R_lambda-R_mu=(mu-lambda)R_lambda R_mu and R_lambda R_mu=R_mu R_lambda. No positivity or lambda != mu is assumed. This part is algebraic and does not require the contraction semigroup used in part (ii). The inverse is uniquely determined by A and its parameter.

Sources checked locally under `literature/books/foundations/`; bibliography keys were checked in `bibliography/mfgv10_nn.bib`. This section was written before reading the formal declarations. Other reviewers' comparisons were not read.

## Binder inventory

| Binder or hypothesis | Classification |
|---|---|
| universe parameter for X | typing |
| X : Type* | source |
| NormedAddCommGroup X | standing |
| NormedSpace ℝ X | standing |
| CompleteSpace X | standing |
| A : LinearPMap ℝ X X | source |
| A.domain (upstream submodule carrier and closure laws) | source |
| A.toFun (upstream linear map on that domain) | source |
| hA : A.IsClosed | source |
| l : ℝ | source |
| m : ℝ | source |
| hl : l ∈ unboundedResolventSet A | source |
| hm : m ∈ unboundedResolventSet A | source |
| resolvent-set membership: injectivity of lI−A (respectively mI−A) | source |
| resolvent-set membership: surjectivity of lI−A (respectively mI−A) | source |

## Source, note, and Lean

Evans introduces a general closed operator before Theorem 3(i), independently of the semigroup representation in (ii). The note and `lean/AnalysisBase/TimeSpaces/SemigroupGenerator.lean:358` retain exactly this scope, the sign (m-l), the order of composition, and the conjunction with commutativity. There is no challenge supplied; its absence is not evidence of statement mismatch or of a checked challenge. No density, positivity, bounded-generator assumption, or l≠m is smuggled in. “Unbounded operator” here means possibly unbounded, partially defined; it does not exclude bounded operators.

Unfolding `unboundedResolventSet` in `Spec/TimeSpaces/Semigroup.lean` gives actual bijectivity of l times the domain inclusion minus A. `unboundedResolvent` in the production module constructs that inverse, composes it with the inclusion into X, and uses closed graph to obtain a bounded operator. It returns zero only if closedness or membership fails. **Both branch conditions are explicit hypotheses here**, for both parameters.

Definition sub-verdicts in this theorem's domain: body PASS (correct signed inverse); carrier PASS (bounded map X→X with range in D(A)); well-definedness PASS (the subtype inclusion is canonical); characterization PASS (left and right inverse equations, checked in `unboundedResolvent_spec`, identify the actual inverse); arbitrary-choice PASS (inverse uniqueness eliminates dependence on the noncomputable bijective-inverse choice, and the zero fallback is unreachable). No project-specific structure fields are hidden; LinearPMap is upstream and its relevant fields are listed.

Independent algebra: put w=R_m u. Then (lI-A)w=u-(m-l)w. Apply R_l and rearrange to obtain R_l u-R_m u=(m-l)R_l R_m u. Swap l,m; if l≠m cancel the nonzero scalar to obtain commutation, and if l=m it is reflexive. The proof uses no illegal cancellation at equal parameters. There are no existential constants; the operators depend only on A,l,m. Example X=R, A=0, l=1, m=2 gives inverses 1 and 1/2 and a nontrivial identity. Resolvent sets of some operators can be empty without making the general theorem vacuous. All hypotheses and conclusions have standard Banach-space meanings; no junk derivatives or integrals occur.

Verdict: PASS

The note faithfully states Evans's resolvent identities, and the formal definition's potentially dangerous zero branch is excluded by exactly the source hypotheses.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with exit 1 solely because the generated book edition is out of date. It printed no warning for this statement and no zero-argument Prop warning in this batch. The five task-status warnings concern FGU/GPSM notes outside this batch. No book was regenerated. This is a fidelity audit by source and code inspection, not a new compilation or kernel replay. No other comparison was read. The compact-support-on-restricted-measure, L-infinity-dual, missing vector-target hypotheses and weak compactness of L1 traps do not enter this claim.
