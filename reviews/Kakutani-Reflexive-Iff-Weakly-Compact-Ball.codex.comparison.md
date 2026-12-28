# Fidelity comparison: Kakutani-Reflexive-Iff-Weakly-Compact-Ball

## Source premises reconstructed first

Source: `literature/books/foundations/Brezis2011.pdf`, Theorem 3.17 and definition of reflexivity, printed pp. 67–69. The bibliography key `brezisFunctionalAnalysisSobolev2010` identifies this book.

Before opening the target Lean and challenge, the source premises are: E is any real Banach space. Let E′ be its continuous real dual, E′′ the continuous dual of that normed dual, and J:E→E′′ the canonical evaluation embedding J(x)(f)=f(x). Reflexivity means that this particular J is surjective (not that an arbitrary isometry onto E′′ exists). The theorem asserts J(E)=E′′ iff {x∈E:‖x‖≤1} is compact for σ(E,E′), the coarsest topology making all f∈E′ continuous. Both implications are universal in E; no separability or nontriviality assumption, sequential-compactness replacement, or constants are present.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| Universe level `u_1` | typing | Carrier universe only. |
| `E : Type u_1` | source | Arbitrary space in Theorem 3.17. |
| `[NormedAddCommGroup E]` | standing | Normed additive structure of a Banach space. |
| `[NormedSpace ℝ E]` | standing | Real scalars in Chapter 3. |
| `[CompleteSpace E]` | source | E is explicitly Banach. |
| `Φ : StrongDual ℝ (StrongDual ℝ E)` in expanded surjectivity | source | Every element of the continuous bidual. |
| Existential `x : E` with `J x = Φ` | source | Surjectivity of the canonical evaluation embedding. |
| `f : StrongDual ℝ E` in `J x f = f x` | source | Every continuous real functional defines the canonical map and weak topology. |
| `x : E` with `‖x‖ ≤ 1` in the closed-ball set | source | The whole closed unit ball, without an open-ball or sequential replacement. |

No local structure or hypothesis bundle occurs. The nested variables listed above expand standard upstream predicates rather than add assumptions.

## Source, note, and Lean

The note is an exact restatement of Theorem 3.17. Its reflexivity is surjectivity of the canonical J, addressing the source's explicit warning that an arbitrary isometry E≃E′′ is insufficient. The production target at `lean/AnalysisBase/FunctionalAnalysis/Kakutani.lean:63` and the independent challenge agree exactly. The right side is `IsCompact (toWeakSpace ℝ E '' Metric.closedBall (0 : E) 1)`: the image really lives in the weak-space topology, not the norm topology or the weak-* topology of a different carrier. Both directions of the equivalence are present.

The pinned upstream definitions were inspected: `Analysis/Normed/Module/DoubleDual.lean` defines `inclusionInDoubleDual` by evaluation and proves definitionally `J x f = f x`; `Topology/Algebra/Module/Spaces/WeakDual.lean` defines `WeakSpace` by the flipped continuous-dual pairing and `toWeakSpace` as the identity linear equivalence on the underlying carrier. Hence the topology is exactly σ(E,E′). The occurrence of a *strong* dual in J concerns its operator-norm structure, not the topology in which the ball is claimed compact.

## Definitions, vacuity, and dependencies

Definition body: PASS for canonical evaluation and weak topology. Carrier: PASS for the continuous real bidual and the original vectors equipped with weak topology. Representative independence: PASS; the type synonym does not choose representatives. Characterization: PASS; reflexivity and compactness match the source's definitions, not merely sufficient conditions. Arbitrary choice: PASS; evaluation and the identity conversion are canonical; no fallback values occur. There are no project-defined fields needing expansion.

No universal constants or selected witnesses are claimed. Surjectivity permits x to depend on Φ (and E), exactly as it should. A real finite-dimensional space, for instance ℝ, realizes the true side non-vacuously. The zero space is a valid trivial instance. Non-reflexive Banach spaces such as ℓ¹ realize the false side of both equivalent properties; the statement is not made tautological by assuming reflexivity. No integrals, derivatives, dimensions with zero fallbacks, or division appear. In particular this is genuine topological compactness, not a claim that boundedness alone in L¹ gives a weakly convergent subsequence. None of the compact-support or scalar-L∞-duality traps arises, and all required vector-space completeness is explicit.

## Mechanical warnings and review scope

`python3 tools/mfg.py coherence` was run read-only for this batch. It emitted no warning for this statement and no nullary-`Prop` warning for its definition closure. Its exit status 1 was due to an out-of-date built book edition; the other reported warnings concerned unrelated paper tasks and uncovered upstream declarations. None is a hidden premise of this theorem. The production declaration and its independent challenge were inspected; no compilation or audit-recording command was run. No other system's comparison was read.

Verdict: PASS

The source clause, note and Lean target agree, with all setting changes explicitly justified above and no excess hypothesis.
