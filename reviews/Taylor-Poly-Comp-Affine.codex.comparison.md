# Taylor-Poly-Comp-Affine

## Premises reconstructed before reading the statement

From `delegated/PHO-TAYLOR-REMAINDER/TASK.md` and
`docs/proposals/PHO-TAYLOR-REMAINDER.md`, take arbitrary real normed spaces E and F,
a map u from E to F and a centre x₀ in E. Derivatives are real Fréchet derivatives
with the operator norm. No finite dimension is needed.

For every natural k and invertible affine coordinate change from another real normed space, expect the polynomial of the pullback at any centre to be the pulled-back polynomial at the image centre, evaluated at any point. In particular take y ↦ x₀+ρy at zero for any real ρ≠0. No smoothness is stipulated.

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
| G : Type* (affine case) | source |
| NormedAddCommGroup G | standing |
| NormedSpace ℝ G | standing |
| L continuous linear equivalence G → E | source |
| b ∈ E | source |
| z₀ ∈ G | source |
| z ∈ G | source |
| y ∈ G in the affine pullback | source |
| ρ real (scaling case) | source |
| hρ, ρ ≠ 0 | source |
| x₀ ∈ E (scaling centre in the image) | source |
| y ∈ E (evaluation) | source |
| y ∈ E (local argument of the scaled map) | source |

## Comparison and independent check

I compared the statements in `lean/AnalysisBase/Holder/TaylorJets.lean`
with `Challenges/AnalysisBase/Holder/TaylorJets.lean`. The signatures agree
after expanding the section variables. Both use the same specification in
`lean/AnalysisBase/Spec/Holder/Taylor.lean`.

Lines 385 and 399 use precisely an affine isomorphism between possibly
different spaces and its nonzero scalar specialization. The image centre
and image evaluation point occur in the right order. The first premise uses
Mathlib's continuous linear equivalence, including continuity of the inverse.
In the first formula the generic centre in the premises is b+L z₀.
There are no existential choices, estimates or completeness assumptions.

Induct on the derivative order, starting with composition of values. At
order j, pulling back a j-linear map in every slot by L is itself a bounded
linear isomorphism with inverse induced by L⁻¹. Thus differentiability of
the preceding derivative map transfers in both directions under this target
isomorphism and the affine change of domain. When it fails, both next maps
are zero. When it holds, the chain rule inserts L in the new slot as well.
Since A z−A z₀=L(z−z₀), the summands agree including order zero. This
explains why ordinary one-way chain rule reasoning alone would be insufficient
for arbitrary u. For instance restricting (x,y) ↦ x+abs(y) to the x-axis
would recover a nonzero linear term at zero from a function whose total
first derivative there is zero.

Take L=ρ id with inverse scaling by 1/ρ, b=x₀ and z₀=0. This includes
negative scales, for example ρ=−2 and u(x)=x² on ℝ at order two.
The excluded zero scale is explicitly discussed in Fidelity and would give
the constant value directly. The scope matches the brief's invertible changes.

The hypotheses are readable in ordinary normed-space calculus and serve
rescaling around a point.
No support, duality or weak compactness assertion enters.
`mfg.py coherence` emitted no statement-specific warning or closed Prop
warning. It reported a stale ledger and a global count of 452 upstream
declarations without notes. Neither is a premise of this statement.

Verdict: PASS

Invertibility preserves even the recursive zero convention, giving both identities.
