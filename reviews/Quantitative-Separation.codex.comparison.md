# Fidelity comparison: Quantitative-Separation

Auditor: codex (OpenAI). Date: 2026-11-27.

## Source premises, recorded before reading Lean or the challenge

Brezis Theorem 1.7 and its proof, printed p. 7, work in a real normed vector space. Disjoint nonempty closed convex A and compact convex B are strictly separated by a nonzero continuous linear functional. In the point case B={x₀}, an excluded open ball B(x₀,r), r>0, yields the quantitative gap r||ℓ|| by taking the supremum over that ball. The lecture thm:strict-separation states explicitly: nonempty closed convex C, x₀ outside C, and any such positive r admit nonzero x* with x*(x₀)−x*(c) ≥ r||x*|| for every c∈C. No maximizing vector, compactness of C, finite dimension, or completeness is required. The separator can depend on C,x₀,r, and is uniform in c.

The source reconstruction above was written before opening the full note, production target, or challenge. Citation metadata alone was used to locate sources. No other system’s comparison or audit fixture was read.

## Reviewed target

Note: `vault/AnalysisBase/Convex/Quantitative-Separation.md`. Production: `AnalysisBase.Convex.quantitative_strict_separation` in `lean/AnalysisBase/Convex/Interfaces.lean`. Challenge: `Challenges.AnalysisBase.Convex.Interfaces`. The cached checker explicitly lists this declaration as passed; its production and challenge exported signatures are identical.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / source correspondence |
|---|---|---|
| E : Type u | standing | Real normed ambient space and its norm topology in the verified source. |
| universe u for E | typing | Universe polymorphism has no mathematical restriction. |
| [NormedAddCommGroup E] | standing | Real normed ambient space and its norm topology in the verified source. |
| [NormedSpace ℝ E] | standing | Real normed ambient space and its norm topology in the verified source. |
| C : Set E | source | Arbitrary closed convex set. |
| hC : C.Nonempty | source | Required nonempty set. |
| hcl : IsClosed C | source | Closedness as stated in both source and note; although the supplied disjoint ball makes it unnecessary for this proof. |
| hcv : Convex ℝ C | source | Convexity of C. |
| x : E | source | Center to be separated. |
| r : ℝ | source | Specified excluded-ball radius. |
| hr : 0 < r | source | Positive radius, so a nonzero functional gives a positive margin. |
| hdis : Disjoint (Metric.ball x r) C | source | Open ball does not meet C; x∉C follows. |
| p : StrongDual ℝ E in conclusion | source | Existential continuous linear separator. |
| p ≠ 0 in conclusion | source | Nontrivial separation, not the zero-functional tautology. |
| y : E under the supremum | source | All ambient points. |
| membership proof y ∈ C under the supremum | typing | Restricts that supremum exactly to C; each actual membership is the source restriction. |

The table expands every top-level input and each logical component of project predicates used by the target; variables local to those components have their full ranges written in the corresponding row. Source weights range over the closed interval, including both endpoints. Upstream typeclasses encode the stated normed or inner-product structure and are not project bundles.

Verdict: PASS

Source against note: this is exactly the excluded-ball estimate in the lecture and the quantitative step of Brezis 1.7, not a replacement by a merely non-strict separator. Closedness and nonemptiness appear in both. Completeness, finite dimension and boundedness/compactness of C are absent, as they should be. The note's “continuous p” denotes a continuous linear functional by its immediately stated dual convention.

Note against Lean: the supremum and additions are in EReal, and `r * ‖p‖` is a real quantity cast into it. The real operator norm is the correct norm of a continuous linear functional. Two nested suprema mean sup over y∈C; for y outside C the inner supremum contributes bottom, not zero. Thus negative-valued supports are not accidentally truncated at zero. The same nonzero p satisfies the full gap inequality.

## Independent proof and witness dependence

Separate the open convex ball B(x,r) from C by a nonzero continuous L with L(b)≤L(c) for all b in the ball and c∈C. The supremum of L on the ball is L(x)+r||L||, even if no maximizing unit vector exists. It follows that L(x)+r||L||≤inf_C L. Put p=−L and rearrange. This proves the exact weak inequality with the full radius r. The separator depends on C,x,r but is uniform on C; no universal norm normalization or dimension-dependent constant is asserted.

## Vacuity, junk values and strength

Example attaining the margin: E=ℝ, C={−1}, x=0, r=1, p(t)=t. The open ball misses C and sup_C p+r||p||=0=p(x). This also tests a negative supremum. Nonemptiness supplies a finite lower bound for the supremum and separation supplies a finite upper bound, so the resulting supremum is a genuine real number embedded in EReal. The margin is positive because p≠0 and r>0; no zero-functional vacuity remains. In the zero-dimensional space the premises cannot all hold, appropriately, but the ℝ example shows the theorem is not globally vacuous. There is no integral, derivative, division, quotient representative, or arbitrary junk value. No compact-support, L∞-dual or L¹ weak-subsequence argument is being used.

## Definition closure

There are no project-defined structures or predicates in this target's local statement closure. The carriers and operations are upstream Mathlib objects. The dual is the continuous real dual. There is no quotient representative, arbitrary selected functional, or hidden bundle of mathematical assumptions. The existential functional in the conclusion is a witness, not an input assumption.

## Mechanical evidence and scope

The current production and challenge exports were checked against the repository input hash before using them. Production and challenge signatures were compared, along with their JSON target configurations and the source declarations. `mfg.py coherence` was run without `--write`: it emitted no statement-specific warning or problem for this note, including no argument-free `Prop` in its local closure. The global run reported 986 notes and one problem: “the built book edition is out of date.” Its three warnings concern open tasks for GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, not these targets. There is also a backlog of 388 upstream declarations without notes. No argument-free-Prop warning was emitted for any of the twelve audited targets. This is therefore not a clean repository-wide coherence certification; these unrelated conditions do not add mathematical hypotheses to the target.

This is a fidelity audit, not a new kernel replay or rebuild. The current cached challenge evidence is distinguished from this written mathematical review. I wrote only the twelve requested comparison files in the repository. I did not change any audit/approval record, note, specification, challenge, proof, Git index, branch or commit. Concurrent work by other auditors was left untouched. No other auditor's comparison was consulted.

## Source copies and citation check

Book passages were checked in `literature/books/foundations/Brezis2011.pdf` and, where cited above, the scanned pages of `literature/books/foundations/EkelandTemam1999.pdf`. Printed page numbers above are book pages, not PDF indices; Ekeland–Témam printed p. 21 is PDF page 36 (one-based). The lecture copy is `literature/notes/ConvexDuality/convex_duality_lecture.tex`; its conventions in lines 100–141 were checked before the target. Bibliography keys `brezisFunctionalAnalysisSobolev2010` and `Ekeland` resolve to the 2011 Brezis book and 1999 SIAM edition respectively. The digits in the established Brezis key do not change its publication year. The independently verified book passages, rather than the lecture's AI provenance, support the mathematical comparison.
