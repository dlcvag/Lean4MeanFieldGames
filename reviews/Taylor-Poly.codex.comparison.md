# Taylor-Poly

## Premises reconstructed before reading the statement

From `delegated/PHO-TAYLOR-REMAINDER/TASK.md` and
`docs/proposals/PHO-TAYLOR-REMAINDER.md`, take arbitrary real normed spaces E and F,
a map u from E to F and a centre x₀ in E. Derivatives are real Fréchet derivatives
with the operator norm. No finite dimension is needed.

For each natural k and point x, sum the evaluations of D^j u at the centre on j copies of x−x₀, divided by j!, from j=0 through k. The empty tuple gives u(x₀). This gives the classical polynomial when the derivatives exist. For arbitrary u the brief uses total iterated derivatives, so missing derivatives need a convention.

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
| x ∈ E | source |
| j in range (k+1) | source |
| _ in Fin j indexing the repeated displacement | typing |

## Comparison and independent check

The sole declaration is in `lean/AnalysisBase/Spec/Holder/Taylor.lean`.
It has no separate challenge.

**Body — pass.** The range ends at k inclusive. The inverse of the real
cast of j! acts on the entire F-valued diagonal evaluation. Each factorial is
positive. Order zero evaluates on the unique empty tuple, giving u(x₀).
Positive orders vanish at x₀ by multilinearity. These are precisely the
coefficients and displacement in the brief and the note.

**Carrier — pass.** Partial application at k, u and x₀ gives E → F. Every
term is a continuous homogeneous polynomial in the displacement, even in
infinite dimension. A finite sum needs no completeness.

**Representatives — pass.** The arguments are actual points and functions.
Equal functions have the same derivative maps at every recursive step.

**Characterization — pass.** For genuine jets, substituting x=x₀+t h gives
the coefficient D^j u(x₀)[h]^j/j! of t^j for every h. This determines
the polynomial by taking t=1, including the constant polynomial for k=0.
For example u(x)=x² on ℝ at zero gives x² at order two.

**Choice — pass with the stated convention.** At each successor step
Mathlib differentiates the preceding total map and reinterprets its derivative
as a multilinear map. The derivative on the whole space is unique when it exists.
Failure gives the fixed zero map, explicitly disclosed in the Statement.
For absolute value at zero the linear coefficient is thus zero despite the
absence of a linear approximation. The definition makes no such approximation
claim and does not choose an arbitrary witness.

The hypotheses are readable in ordinary normed-space calculus and serve
the two remainder estimates.
No support, duality or weak compactness assertion enters.
`mfg.py coherence` emitted no statement-specific warning or closed Prop
warning. It reported a stale ledger and a global count of 452 upstream
declarations without notes. Neither is a premise of this statement.

Verdict: PASS

The body uniquely implements the disclosed total polynomial convention.
