# Fidelity comparison: Uniform-Lp-Tails

Auditor: codex. Date: 2026-11-27.

## Source premises reconstructed before formal inspection

Source inspected: literature/books/foundations/Brezis2011.pdf, Corollary 4.27, condition (27), printed p.113. For a bounded family F⊂L^p(R^N), finite 1<=p<infinity, the tail condition is: for every real epsilon>0 there exists a bounded measurable Omega⊂R^N such that ||f||_{L^p(R^N\Omega)}<epsilon for every f∈F. The radius/set is uniform in f. Translation equicontinuity (22) is an additional hypothesis of the compactness theorem, not part of the tail condition. Functions are scalar a.e. equivalence classes and measure is Lebesgue. Replacing bounded Omega by a sufficiently large ball preserves precisely this condition. No claim at p=0 or infinity is made by that source.

These premises were written before opening the Lean statement or challenge. Citation metadata and source-location prose were consulted to locate the sources; no other comparison was read.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason / scope |
|---|---|---|
| d : ℕ | source | Euclidean dimension; d=0 is harmless and separately checked below. |
| ι : Type* | typing | Arbitrary indexing of the source family F. |
| E : Type* | ruled | Norm-valued extension under plan.md section 14; equivalence argument below. |
| [NormedAddCommGroup E] | ruled | Norm structure needed by eLpNorm; plan.md section 14 target-space rule. |
| p : ℝ≥0∞ | ruled | All exponents; plan.md section 14 explicitly retains 0≤p<1 for uniform tails; other boundary behavior is stated explicitly. |
| f : ι → EuclideanSpace ℝ (Fin d) → E | ruled | Raw representatives with membership imposed separately; plan.md section 14 norm-only extension, justified below. |
| ε : ℝ | source | Every positive error tolerance. |
| 0 < ε | source | The tail condition concerns positive tolerances. |
| R : ℝ | source | A radius encoding the source bounded measurable set. |
| 0 < R | source | Radius may always be enlarged to a positive number. |
| i : ι | source | All members share the chosen radius. |
| eLpNorm (f i) p (volume.restrict (closedBall 0 R)ᶜ) < ofReal ε | source | The small-tail inequality, with the explicitly ruled extension of carrier/exponents above. |

## Comparison and independent argument

Verdict: PASS

The body at `lean/AnalysisBase/Spec/Lp/Tails.lean:32` has exactly the note's quantifier order: for every epsilon choose one positive R, then quantify over every i. The ambient space is EuclideanSpace R (Fin d), the measure is Lebesgue measure, and the set is the complement of the CLOSED ball, namely norm(x)>R. There is no challenge for this definition. No other project-defined bundle is used.

Body verdict: PASS. It is uniform spatial tail decay, not uniform amplitude truncation or a separate radius for each member. Monotonicity in R makes 'there exists a sufficiently large radius' equivalent to smallness at every larger radius.

Carrier/type verdict: PASS. On the source range, bounded measurable sets and balls give equivalent conditions: enclose the source set in a closed ball and use monotonicity of the restricted norm; conversely the closed ball itself is a bounded measurable set. This uses only the target norm, so the same proof holds for normed groups and serves vector densities. The definition deliberately does not bundle global L^p membership, family boundedness, or translation equicontinuity. Those belong to the compactness theorem, not this predicate. Thus allowing raw functions does not silently discard a compactness premise.

Representative independence verdict: PASS. If each member is replaced by a Lebesgue-a.e.-equal function, equality persists for every restricted tail measure; both a.e. strong measurability and eLpNorm are invariant. No uniform exceptional set across all i is needed, since the condition is checked for each i under the same radius.

Characterization verdict: PASS. It is equivalent to Brezis condition (27) in the cited range. Outside that range the note expressly defines its convention instead of attributing it to Brezis. At p=0, the pinned eLpNorm definition first checks a.e. strong measurability; only then does it return 0. Taking epsilon=1 proves the existence of one common measurable-tail radius, and that radius works for every positive epsilon. At p=infinity it is uniform decay of essential suprema at spatial infinity. For 0<p<1 it is decay of the standard quasi-norm, not a triangle-inequality claim. For d=0 a positive-radius ball is the whole one-point space, so every tail has zero measure and the condition is correctly trivial.

Arbitrary-choice/junk-value verdict: PASS. The definition uses no Classical.choose, selected representative, derivative or Bochner integral. The explicit p=0 convention is faithfully disclosed, and nonmeasurable tails yield infinity rather than false zero. No division is performed outside the positive finite exponent branch of eLpNorm. The source formula is recovered exactly for 1≤p<infinity.

Nonvacuity: the zero family has uniform tails at every exponent, as proved in `TailsExamples.lean`. The scalar constant-one family in positive dimension fails for 0<p<infinity, because each complement of a ball has infinite measure; it also fails at infinity by taking epsilon<1. Translated unit bumps show why individual integrability does not imply uniform tails. R may depend on epsilon, the entire family, p and d, but never on i. None of the compact-support/duality/vector-completeness traps is being used: no compactness or integrability theorem is concluded by this definition.

## Mechanical checks and review scope

Ran `python3 -B tools/mfg.py coherence` without `--write`. It reported no statement-specific warning for this note, and no no-argument Prop in any of the ten audited statement closures. The run exited 1 because the built book edition is out of date. Its three open-task warnings concern GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; none is a premise or dependency of this statement. The aggregate message that 388 upstream declarations lack notes is a documentation backlog, not an extra hypothesis or a semantic pass certificate. These global issues were not changed.

This is a source/statement fidelity audit, not a fresh Lean build or an audit-record operation. The production signatures and definitions were read directly and compared with their challenges where present. No other review comparison or seeded-test fixture was read. Only the ten requested comparison files were written; no audit, approve, review, commit or other Git write was run.
