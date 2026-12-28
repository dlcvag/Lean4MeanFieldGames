# Taylor-Poly-Iterated-FDeriv

## Premises reconstructed before reading the statement

From `delegated/PHO-TAYLOR-REMAINDER/TASK.md` and
`docs/proposals/PHO-TAYLOR-REMAINDER.md`, take arbitrary real normed spaces E and F,
a map u from E to F and a centre x₀ in E. Derivatives are real Fréchet derivatives
with the operator norm. No finite dimension is needed.

For any natural k, freeze the total derivative coefficients at x₀. Expect smoothness, vanishing in every order j>k at every x, constancy in order k, and equality on all diagonals w through order k at the centre, including the value. Restriction to x₀+t w for any real t should give the corresponding power sum. The brief also discusses full jet agreement under C^k, explicitly deferred in the proposal.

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
| x₀ ∈ E | source |
| n in WithTop ℕ∞ (including analyticity) | ruled (plan.md section 7, project lemmas, 22 November 2026) |
| m natural (vanishing) | source |
| hm, k < m | source |
| x ∈ E (vanishing, successor and both constancy statements) | source |
| w ∈ E (both diagonal formulas and the line) | source |
| s real (line) | source |
| j in range (k+1) (line) | source |
| i natural (centre diagonal) | source |
| hi, i ≤ k | source |
| _ indexing the repeated w in Fin j, Fin i or Fin k respectively | typing |

## Comparison and independent check

I compared the statements in `lean/AnalysisBase/Holder/TaylorJets.lean`
with `Challenges/AnalysisBase/Holder/TaylorJets.lean`. The signatures agree
after expanding the section variables. Both use the same specification in
`lean/AnalysisBase/Spec/Holder/Taylor.lean`.

Lines 108, 114, 126, 131, 143, 154, 179 and 185 cover all five numbered
clauses. The regularity index allows finite orders, smoothness and analyticity.
The last strengthens the brief's smoothness claim. The zero and constancy
claims concern entire multilinear maps. The comparisons with u in positive
order fix repeated arguments, exactly as advertised. The brief's further
symmetry-based full jet result is explicitly deferred in the proposal and
excluded in Fidelity. These eight targets give the advertised diagonal result.

Freeze each coefficient, possibly a totalized zero as specified in Taylor-Poly.
Expansion by multilinearity at any new centre is a finite power series, hence
analytic without completeness. Differentiating a degree j term more than j
times kills it. At order k only the degree k term can contribute and all its
slots have been differentiated, so the resulting map is constant. On the line
the j slots contribute s^j, giving the displayed sum with inverse factorial.
Differentiating i times at zero selects exactly the ith coefficient times i!,
proving the centre identity and hence the constant diagonal formula for i=k.
For i=0 this is the centre value, also valid for k=0 and s=0. All factorials
are nonzero. The polynomial's derivatives are genuine even for nonsmooth u.
For u(x)=x², k=2 on ℝ, the constant second diagonal is 2w². There are no
unspecified constants or witnesses.

The hypotheses are readable in ordinary normed-space calculus and serve
polynomial jet calculations.
No support, duality or weak compactness assertion enters.
`mfg.py coherence` emitted no statement-specific warning or closed Prop
warning. It reported a stale ledger and a global count of 452 upstream
declarations without notes. Neither is a premise of this statement.

Verdict: PASS

All eight claims hold for the specified polynomial and the advertised diagonal scope.
