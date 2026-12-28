# Fidelity comparison: Quadratic-Sup-Convolution

## Source premises reconstructed before reading the statement

Source: `literature/books/Tran2021/appendix-sup-convolution.tex:21–34`,
the opening definition in the Sup-convolutions appendix of Hung Vinh Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (2021), bibliography key
`tranHamiltonJacobiEquationsTheory2021`. The source is available in the main
checkout's literature collection; this worktree has no literature directory.
Only the note's citation metadata was inspected to locate this source.

Fix a finite Euclidean dimension n, with the usual Euclidean norm on R^n.
For every bounded function u : R^n → R and every real parameter ε > 0,
the source defines two real-valued functions, at every x ∈ R^n, by
supremizing u(y) − |y − x|²/(2ε), respectively infimizing
u(y) + |y − x|²/(2ε), over every y ∈ R^n. Bounded means pointwise
bounded here; no continuity, semicontinuity, measurability, differentiability,
or maximizer is assumed in this definition. Upper semicontinuity is introduced
only in the subsequent proposition, and must not be imported into the definition.
The norm and all operations are the ordinary real Euclidean ones. The index
set is nonempty (take y = x). Boundedness of u and positivity of ε make the
supremum finite above and the infimum finite below; y = x supplies the other
finite bound. Thus both extrema are genuine real order extrema, even if not attained.

## Comparison and binder table

The note's Statement reproduces both source formulas on the source domain and
explicitly defines a total extension outside it. Its Fidelity section discloses
the omission of boundedness and positivity from the definition's arguments.
This is not a claim that a real supremum exists for an unbounded-above set.
The source citation and the recorded move to Spec agree with the source and
`docs/SPEC_CHANGES.md:1019–1024`. No challenge is attached to these definitions.

The following rows cover each binder in each definition separately, including
the bound variable inside each extremum. There are no project-defined bundles
or structure fields to unpack. The EuclideanSpace type and its canonical norm
are Mathlib's finite-dimensional real inner product space.

| Binder or hypothesis | Classification |
| --- | --- |
| Sup: implicit `n : ℕ`, the finite Euclidean dimension | standing |
| Sup: `ε : ℝ`, the real parameter | source |
| Sup: `u : EuclideanSpace ℝ (Fin n) → ℝ` | source |
| Sup: `x : EuclideanSpace ℝ (Fin n)` | source |
| Sup: indexed `y : EuclideanSpace ℝ (Fin n)` over the whole space | source |
| Inf: implicit `n : ℕ`, the finite Euclidean dimension | standing |
| Inf: `ε : ℝ`, the real parameter | source |
| Inf: `u : EuclideanSpace ℝ (Fin n) → ℝ` | source |
| Inf: `x : EuclideanSpace ℝ (Fin n)` | source |
| Inf: indexed `y : EuclideanSpace ℝ (Fin n)` over the whole space | source |
| Source-domain condition for both formulas: u is bounded (not a Lean binder) | source |
| Source-domain condition for both formulas: ε > 0 (not a Lean binder) | source |

The last two rows distinguish source conditions from actual Lean hypotheses;
there are no hidden Lean hypotheses. Totality is explicitly described by the
note, rather than asserted to be an analytic generalization of Tran's domain.
Dimension zero introduces no failure: the space has a single point and both
formulas reduce to u(0). No ruling for an abstract-space generalization is used.

## Separate definition verdicts

For `AnalysisBase.Convex.quadraticSupConvolution`,
`lean/AnalysisBase/Spec/Convex/QuadraticSupConvolution.lean:30`:

- Body: PASS. The indexed supremum is exactly over the range of
  y ↦ u(y) − ‖y − x‖²/(2ε), with the source's sign, square and factor 2.
- Carrier/type: PASS. It is a real number for each real Euclidean input.
  On the source domain, if |u| ≤ M, the set is nonempty, bounded above by M,
  and contains u(x). Completeness therefore gives the required finite supremum.
- Independence of representatives: PASS. Inputs are pointwise functions and
  Euclidean vectors, not almost-everywhere equivalence classes or chosen lifts.
- Characterization: PASS. On the source domain this is the unique least upper
  bound, not merely an arbitrary upper bound. On the additional domain it is
  precisely the total operation stated in the note.
- Arbitrary choice/junk: PASS with the stated domain distinction. An
  unbounded-above range gives 0, explicitly disclosed in the Statement. No
  chosen maximizing point is used; foundational noncomputability does not
  change the uniquely characterized value on the source domain.

For `AnalysisBase.Convex.quadraticInfConvolution`,
`lean/AnalysisBase/Spec/Convex/QuadraticSupConvolution.lean:37`:

- Body: PASS. The indexed infimum uses u(y) + ‖y − x‖²/(2ε).
- Carrier/type: PASS. On the source domain the set is nonempty, bounded below
  by −M, and contains u(x), so its infimum is a finite real number.
- Independence of representatives: PASS. The same pointwise-input argument
  applies; no quotient representative or optimizer is selected.
- Characterization: PASS. The value is the unique greatest lower bound on the
  source domain and matches the declared total extension elsewhere.
- Arbitrary choice/junk: PASS with the stated domain distinction. The 0 for an
  unbounded-below range is explicitly part of the note's definition. No
  `Classical.choose` witness introduces an unspecified convolution value.

Mathlib confirms the fallbacks in
`.lake/packages/mathlib/Mathlib/Algebra/Order/Archimedean/Real/Basic.lean:179–204`
(`Real.iSup_of_not_bddAbove`, `Real.iInf_of_not_bddBelow`). Boundedness on the
opposite side is not required: for u = 0 and ε > 0 the sup range is unbounded
below in positive dimension, but its supremum is still 0.

## Boundary cases, vacuity, readability and traps

There are no theorem conclusions or existential constants to audit here. The
outputs depend exactly on n, ε, u and x; no extraneous parameter or witness
appears. No regularity theorem is substituted for either definition.
The source assumptions are satisfiable: u identically c and ε = 1 give both
convolutions identically c, since the penalty is nonnegative and vanishes at
y = x. This also verifies that these are not universally zero operations.

The note correctly handles ε = 0: real division by zero drops the penalty,
so for bounded u the values are sup u and inf u, rather than necessarily 0.
For n = 1, ε = 1, x = 0 and u(y) = y, completing the square gives sup
(y − y²/2) = 1/2 despite unbounded u. For u(y) = y⁴ the same penalized range
is unbounded above, hence the documented fallback is 0. For bounded u,
negative ε and positive dimension the sup range is unbounded above and the
inf range unbounded below. These are examples of the explicitly declared
extension, not counterexamples to the source-domain agreement.

The note's last Fidelity paragraph loosely groups ε = 0 with fallback cases;
its Statement and Behaviour make clear that this refers to division's zero
convention and does not force the entire convolution to zero. No mathematical
ambiguity remains in the stated definition. The Lean docstrings are terse but
the public note expressly distinguishes the source domain from totalization.

All binders have familiar mathematical meanings. There is no integral,
derivative, measure, compact-support predicate, duality assertion, vector-valued
codomain, or compactness/subsequence conclusion: the listed known traps do not
arise. The norm is Euclidean, not the supremum norm on coordinate functions.
No hidden proposition or theorem premise occurs in either definition.

`mfg.py coherence` completed with 1561 notes and 0 problems; it printed no
statement-specific warnings and no disguised-theorem warning. Its only notice
was the global count of 367 upstream declarations without notes, which does
not identify a fault in either definition. No build or proof replay was needed
for this textual and mathematical comparison.

Verdict: PASS

Both definitions faithfully represent Tran's Definition F.1 on its stated
domain. Their total extension, including the otherwise junk values, is
explicitly and accurately characterized in the note. Neither definition adds
an excessive hypothesis or replaces the source's object by a weaker one.

Validation: `mfg.py audit-form` checks this comparison's verdict and binder table.
