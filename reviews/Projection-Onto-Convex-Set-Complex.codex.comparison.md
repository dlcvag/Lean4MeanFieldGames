# Fidelity comparison: Projection-Onto-Convex-Set-Complex

Auditor: codex. Source-first reconstruction recorded before reading the note body, Lean declaration, or challenge.

## Source premises and quantifiers

Brezis (2011), §11.4, Proposition 11.26, pp.364–365. H is a complex Hilbert space: a complex inner-product space complete in its associated norm. The source inner product is linear in its first argument; its real part gives the real Hilbert structure on H. For every nonempty closed convex K ⊆ H (convexity uses real coefficients in [0,1]) and every f ∈ H, there is exactly one u ∈ K attaining inf_{v∈K} ‖f−v‖. Moreover, u is characterized by u∈K and Re(f−u,v−u) ≤ 0 for every v∈K. The minimizer depends on H,K,f only. No complex-linear-subspace condition or separability is present.

Source inspected: `literature/books/foundations/Brezis2011.pdf`; citation key `brezisFunctionalAnalysisSobolev2010` resolves in `bibliography/mfgv10_nn.bib` to this 2011 book (the key is unchanged).


## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level of `H` | typing | Lean universe bookkeeping. |
| `{H : Type*}` | standing | Complex Hilbert space in §11.4. |
| `[NormedAddCommGroup H]` | standing | Norm associated with the complex inner product. |
| `[InnerProductSpace ℂ H]` | standing | Complex inner-product structure. |
| `[CompleteSpace H]` | standing | Completeness in the definition of Hilbert space. |
| `{K : Set H}` | source | Arbitrary set in Proposition 11.26. |
| `hne : K.Nonempty` | source | Nonemptiness is explicit. |
| `hK : IsClosed K` | source | Closedness is explicit. |
| `hconv : Convex ℝ K` | source | Convexity is real convexity in the source, not closure under all complex coefficients. |
| `f : H` | source | Arbitrary point whose projection is sought. |
| `u : H` in `∃! u` | source | Unique nearest point, chosen after H,K,f. |
| `u ∈ K` in the existence predicate | source | The nearest point must belong to K. |
| Other candidate `w : H` in the expansion of uniqueness | source | Every competing minimizer must equal u. |
| `w ∈ K` in that uniqueness predicate | source | The competing minimizer belongs to K. |
| Its minimizing equality in that uniqueness predicate | source | Exactly the same distance-minimizing requirement. |
| `v : K` in the other candidate’s uniqueness infimum | source | The bound infimum variable ranges over all competitors in K. |
| `v : K` in the existence infimum | source | All competitors in K. |
| `u : H` in the concluding `∀ u` | source | Characterization applies to every candidate. |
| `u ∈ K` on the characterization's left | source | Candidate membership accompanies minimization. |
| `v : K` in the characterization infimum | source | All competitors in K. |
| `u ∈ K` on the characterization's right | source | Candidate membership accompanies the inequality. |
| `v : H` in `∀ v ∈ K` | source | Every variational competitor. |
| `v ∈ K` in that bounded quantifier | source | Competitor is restricted exactly to K. |

The uniqueness binder expands to any other candidate satisfying the same membership and minimizing equality being equal to u; this is the source's explicit uniqueness, not an extra hypothesis. There are no project-defined bundle fields in the statement.

## Source, note, and Lean

Both the nearest-point existence/uniqueness and the full variational characterization of Proposition 11.26 are present in the note and in `lean/AnalysisBase/FunctionalAnalysis/ComplexHilbert.lean:45`; the challenge in `Challenges/AnalysisBase/FunctionalAnalysis/ComplexHilbert.lean:23` repeats them. The universal characterization is not merely a necessary condition. Membership in K is conjoined on both sides. The source's notation `min = dist` becomes an attained infimum; it does not lose attainment or uniqueness.

Brezis uses an inner product linear in its first argument; Mathlib is conjugate-linear there. The pairings are complex conjugates, so their real parts are equal. The inequality's sign and order are therefore correct. The note's Fidelity section explicitly documents this convention. Convexity is over ℝ as required for the underlying real Hilbert space. A restriction to complex subspaces would have lost most convex sets, and is absent here.

The unique u depends on H,K,f. The statement imposes no uniform choice across f and no unmentioned dependence on competitors v. No estimate constant is introduced. Independent proof: the real part of the complex inner product gives a complete real Hilbert space with the same norm and topology. The minimizing-sequence/parallelogram proof gives a minimizer; one-sided real segment variations give Re⟨f−u,v−u⟩≤0, and expanding squared distances gives the converse. Testing two minimizers against one another forces their squared distance to be zero. This covers the source's full theorem.

## Definitions, vacuity, junk values, and traps

Definition-body check: PASS. The nearest-point predicate and real-part variational predicate express the stated geometry. Carrier/type check: PASS. The norm is the complex Hilbert norm and its real scalar restriction is compatible. Representative independence: PASS; no quotient representatives are used. Characterization check: PASS; the displayed equivalence covers exactly all candidates in K. Arbitrary-choice check: PASS; a unique existential witness is asserted, without `Classical.choose` or an arbitrary fallback in the statement.

The distance-value set is nonempty and bounded below by 0. Both real infima therefore have their standard mathematical values. A concrete witness is H=ℂ and K the real interval [0,1] embedded in ℂ: for f=i its nearest point is 0, and Re⟨i,v⟩=0 for all real v∈[0,1]. This also tests that K need not be a complex subspace. K=H gives u=f; K={0} gives the unique zero minimizer. These rule out vacuity and mishandling of singleton sets. No integral, derivative, or division occurs in the target. The familiar compact-support, dual-L∞, vector-valued regularity and L¹ compactness traps are inapplicable. The theorem is readable and is the complete cited projection result.

## Mechanical warnings

The root auditor ran read-only `python3 tools/mfg.py coherence` for this batch. It exited 1 because the built book edition is out of date. Its only open-task warnings concerned unrelated GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, and GPSM16-Lemma-Parameters; it also summarized 331 upstream declarations without notes. It emitted no statement-specific warning for this note and no zero-argument `Prop` warning for its statement closure. These unrelated repository findings do not supply a premise or alter this statement. No build or ledger write was performed for this comparison.

Verdict: PASS — The complex projection theorem and both directions of its characterization faithfully match Proposition 11.26.
