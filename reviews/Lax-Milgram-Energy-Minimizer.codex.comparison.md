# Fidelity comparison: Lax-Milgram-Energy-Minimizer

## Source premises reconstructed first

Source: `literature/books/foundations/Brezis2011.pdf`, Corollary 5.8, printed p. 140; definitions of continuity and coercivity on p. 138 and the real Hilbert convention in §5.1. The bibliography key `brezisFunctionalAnalysisSobolev2010` identifies this book.

Before opening the target Lean and challenge, the source premises are: H is any real Hilbert space; a:H×H→ℝ is bilinear and continuous (∃C, ∀u,v, |a(u,v)|≤C‖u‖‖v‖), coercive (∃α>0, ∀v, a(v,v)≥α‖v‖²), and for the minimization assertion symmetric (∀u,v, a(u,v)=a(v,u)). For every continuous real linear functional φ∈H′, there is a unique u∈H satisfying ∀v∈H, a(u,v)=φ(v). In the symmetric case this u is characterized equivalently as the global minimizer of E(v)=a(v,v)/2−φ(v). Constants C and α depend on a and H, not on vectors or φ; the unique u depends on a and φ. The conclusion is minimization on all H, not a chosen constrained subset.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| Universe level `u_1` | typing | Carrier universe only. |
| `H : Type u_1` | source | Arbitrary real Hilbert space in Corollary 5.8. |
| `[NormedAddCommGroup H]` | standing | Normed additive structure of H. |
| `[InnerProductSpace ℝ H]` | standing | Chapter 5 uses real scalar products. |
| `[CompleteSpace H]` | standing | Completeness in the definition of Hilbert space. |
| `a : H →L[ℝ] H →L[ℝ] ℝ` | source | Continuous real bilinear form; linearity and continuity in the curried operator-norm form bundle the source bounded bilinear condition. |
| `ha : IsCoercive a` | source | The source's coercivity condition. |
| Existential `C : ℝ` in `IsCoercive a` | source | Positive coercivity constant, uniform in the vector. |
| `0 < C` in `IsCoercive a` | source | Strict positivity. |
| Universal `w : H` inside `IsCoercive a` | source | Every vector is quantified after C is chosen. |
| Bound `C * ‖w‖ * ‖w‖ ≤ a w w` | source | The source's lower bound by squared norm. |
| `hsym : ∀ u v, a u v = a v u` | source | Symmetry for the energy characterization, explicitly the symmetric clause. |
| `u : H` in `hsym` | source | Arbitrary first argument. |
| `v : H` in `hsym` | source | Arbitrary second argument. |
| `φ : StrongDual ℝ H` | source | Arbitrary continuous real linear functional. |
| Existential unique `u : H` in the first conjunct | source | Unique solution, depending on a and φ. |
| Universal `v : H` in its equation `a u v = φ v` | source | Equation tested against every vector. |
| Competing solution in the expanded uniqueness predicate | source | Any other vector satisfying the same equation equals u. |
| Universal `u : H` in the second conjunct | source | Characterization applies to every candidate. |
| Universal `v : H` in the equation side of the iff | source | The complete variational equation. |
| Universal `v : H` in the energy inequality side | source | Global minimization over all H. |

There are no project-defined structures. `IsCoercive` is upstream, but its entire quantified content has nevertheless been expanded in the table.

## Source, note, and Lean

The note's title and Fidelity section explicitly select Corollary 5.8's symmetric case. Symmetry is exactly the source premise for the energy characterization, not an undisclosed restriction of a claim to prove the nonsymmetric energy theorem. Both existence/uniqueness and the iff with global minimization are present in the production declaration at `lean/AnalysisBase/FunctionalAnalysis/HilbertProjection.lean:75` and identically in the challenge. The note's Statement reproduces both conjuncts.

The upstream `IsCoercive` definition in `Mathlib/Analysis/Normed/Operator/NormedSpace.lean:321` is ∃C>0, ∀u, C‖u‖‖u‖≤a(u,u). It is the source's condition, with no hidden coercivity package fields. A curried continuous linear map to the normed dual is the standard continuous bilinear form: its operator norm provides a joint bound, and conversely a joint bound makes the curried map continuous. `StrongDual ℝ H` is the continuous real dual. The expression `(1 / 2 : ℝ)` is the real number one half, not natural-number division.

Independent check: Lax–Milgram gives the unique solution u₀. Symmetry and bilinearity yield E(v)−E(u₀)=a(v−u₀,v−u₀)/2≥(C/2)‖v−u₀‖². Thus u₀ minimizes E, and any minimizer equals u₀, proving the claimed equivalence and uniqueness of the energy minimizer. No differentiability assumption or evaluation of a junk derivative is required.

## Definitions, vacuity, and dependencies

Definition body: PASS for continuous bilinear form, coercivity and the explicit quadratic energy. Carrier: PASS; H is real Hilbert and energy is real-valued. Representative independence: PASS; no quotients or chosen representatives. Characterization: PASS; `IsCoercive` and global minimization mean precisely the source notions, and the iff is proved rather than assumed. Arbitrary choice: PASS; the public statement has an existential unique solution, not a default chosen value. The proof's inverse Riesz map is defined on every functional because H is complete.

The constants controlling continuity and coercivity may depend on a and H, never on the test vector; the solution may depend on a and φ. The single chosen solution works for every test v. The energy comparison ranges over every candidate u and competitor v. This exactly matches the source. For a(u,v)=⟨u,v⟩ and any φ, all assumptions hold with coercivity constant 1, providing nonzero-space instances. The only division in the conclusion is by the nonzero real number 2. No junk integral, derivative or infinite-dimensional dimension convention appears. The compact-support, scalar-L∞-duality and weak-L¹ compactness traps are absent, and the Hilbert-space completeness needed for the vector-valued solvability is explicit.

## Mechanical warnings and review scope

`python3 tools/mfg.py coherence` was run read-only for this batch. It emitted no warning for this statement and no nullary-`Prop` warning for its definition closure. Its exit status 1 was due to an out-of-date built book edition; the other reported warnings concerned unrelated paper tasks and uncovered upstream declarations. None is a hidden premise of this theorem. The production declaration and its independent challenge were inspected; no compilation or audit-recording command was run. No other system's comparison was read.

Verdict: PASS

The source clause, note and Lean target agree, with all setting changes explicitly justified above and no excess hypothesis.
