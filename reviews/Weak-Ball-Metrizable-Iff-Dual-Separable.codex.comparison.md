# Fidelity comparison: Weak-Ball-Metrizable-Iff-Dual-Separable

Auditor: codex. Date: 2026-11-23.

## Source premises recorded before reading the note body or Lean

Source: `literature/books/foundations/Brezis2011.pdf`, Theorem 3.29,
printed pp. 74–76 (PDF pp. 89–91), with Exercise 3.24, printed p. 85
(PDF p. 100). The bibliography key `brezisFunctionalAnalysisSobolev2010`
identifies this 2011 Springer volume; the key's suffix is not its publication year.

For every real Banach space E, write E′ for the continuous real linear dual with
its operator norm, and B_E for the closed unit ball. The topology on B_E is the
subspace topology inherited from σ(E,E′). If E′ is norm separable, this ball is
metrizable; conversely, metrizability of this ball implies norm separability of
E′. Completeness is explicitly assumed in the source, not deduced from
separability. Neither reflexivity nor finite dimension is assumed. Exercise 3.24
proves the converse via finite families of functionals determining countably
many neighborhoods of zero, separation in E′, and approximation of a bidual
element on finitely many functionals. A witnessing metric may depend on E and
on the chosen dense family; no canonical metric is asserted.

These premises were written before opening the mathematical body of the note,
its Lean implementation, or its challenge. Only citation metadata had been
inspected to locate the source.


## Binder and hypothesis inventory

The implementation is in `lean/AnalysisBase/FunctionalAnalysis/Separability.lean:302`;
the independent target is in `Challenges/AnalysisBase/FunctionalAnalysis/Separability.lean:49`.
Their signatures agree. There are no project-defined structures or bundles in
this statement, and no hidden project fields to accept as hypotheses.

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| Universe parameter `u_1` | typing | Size of the arbitrary carrier. |
| `{E : Type u_1}` | source | Arbitrary space E in Theorem 3.29. |
| `[NormedAddCommGroup E]` | ruled | The normed, possibly incomplete setting is permitted by plan.md section 14; independent proof below. The norm separates points. |
| `[NormedSpace ℝ E]` | standing | Real vector-space convention of Brezis, with norm compatibility. |
| Metrizability of the closed ball, as the left side of the equivalence | source | The exact reverse-direction premise of Theorem 3.29 and Exercise 3.24. |
| Norm separability of `StrongDual ℝ E`, as the right side | source | The exact forward-direction premise of Theorem 3.29. |

There is no completeness, reflexivity, finite-dimension, preselected metric,
or dual-separability instance assumed outside the biconditional. The ball's
subtype and its membership proof encode the source's restriction to the closed
unit ball, not an extra hypothesis on E.

## Source against note and the permitted generalization

The note expressly says real **normed** space and discloses dropping
completeness in Fidelity. This is a genuine generalization, justified under
plan.md section 14's functional-analysis setting, with an identified use in the
registered Brezis coverage. No restriction is hidden. The source theorem
already states both directions; Exercise 3.24 supplies the omitted converse
proof. Reading the Fidelity section's directional terminology relative to the
note's biconditional is consistent with those references.

Independent proof without completeness: if E′ is norm separable, choose a
countable norm-dense family (f_n) in its unit ball. On B_E the metric
sum_{n≥1} 2^{-n} |f_n(x-y)| induces the weak topology. It separates points by
Hahn–Banach and density; finite initial sums are weakly continuous, the tail
is uniformly bounded, and norm approximation of any functional gives the
reverse inclusion of topologies.

Conversely, from a countable neighborhood base of zero in B_E choose finite
families D_n of functionals and positive tolerances whose weak neighborhoods,
intersected with B_E, refine that base. Let D be their countable union. If the
norm-closed linear span of D were proper in E′, Hahn–Banach in E′ would give
ξ in E″ of norm one vanishing on D, and a functional g with ξ(g)>1. Choose a
base neighborhood contained in {x in B_E : |g(x)|<1/2}. Finite-set Goldstine
approximates ξ on that neighborhood's finite family and on g by evaluation at
some x in B_E. It makes x belong to the neighborhood while g(x)>1/2, a
contradiction. Finite-set Goldstine itself needs only Hahn–Banach separation
in a finite-dimensional evaluation space, not completeness of E. Hence the
real span of D is norm dense, and rational finite combinations of D form a
countable dense subset of E′. This proves the stated generalization, including
the delicate converse, rather than assuming reflexivity.

## Note against Lean; definitions and witnesses

`(toWeakSpace ℝ E).symm` is the identity linear equivalence from the weak
topology type synonym back to E. Its inverse image of `Metric.closedBall 0 1`
is exactly the norm-closed unit ball as a subset of `WeakSpace ℝ E`. The
subtype inherits the weak topology; the expression does **not** equip the
ball with its norm topology. `StrongDual ℝ E` is the full continuous real
linear dual, with its usual operator norm and norm topology. Thus the right
side asserts norm separability, not weak-star separability. `MetrizableSpace`
requires a compatible genuine metric (including separation), and
`SeparableSpace` requires a countable dense set.

The relevant upstream definitions were checked in Mathlib's
`Topology/Algebra/Module/Spaces/WeakDual.lean`,
`Topology/Algebra/Module/ContinuousLinearMap/Basic.lean`,
`Topology/Metrizable/Basic.lean`, and `Topology/Bases.lean`.
Definition body: correct evaluation topology. Carrier: correct E and its
continuous dual. Representatives: type synonyms, not quotient representatives.
Characterization: exact weak topology and norm separability, not merely
compatible properties. Arbitrary choice: no choice-dependent value occurs in
the statement. The proof may choose a metric, finite neighborhoods, and dense
sets; the existence witnesses may depend on E and the assumed property,
exactly as in the source. No numerical constant with restricted dependence is
asserted.

## Vacuity, junk values, readability, and weak-target checks

E=ℝ is an inhabited nonzero example with both sides true; the zero space
also has a singleton metrizable ball and separable dual. Infinite-dimensional
nonreflexive spaces are admitted. Neither side is assumed for free. There are
no integrals, derivatives, real-valued dimensions, divisions, or fallback
branches in the statement. Norm inverses in proof-internal normalizations are
used only after nonzero norms are established. The target is the full
biconditional for the actual weak ball, not a sequential or norm-topology
substitute. The translated binders are standard functional-analysis language.
No compact-support, vector-valued duality, `(L∞)′=L¹`, or L¹ sequential
compactness claim appears. In particular, metrizability is not compactness.

## Mechanical warnings and scope

`python3 tools/mfg.py coherence` completed with no warning for this statement
and no zero-argument Prop warning in its closure. Its global exit status was
1 solely because the built book edition is out of date. It also reported three
unrelated GPSM task-status warnings and 331 upstream declarations globally
without notes. Those are not additional premises or defects in this statement.
No build or audit-recording command was run. This is a fidelity comparison,
not a fresh kernel replay. No other system's comparison was read.

Verdict: PASS — the source, disclosed normed-space generalization, note, and
independent Lean target agree; the generalization has the proof above and no
excess hypothesis or junk-value dependency was found.
