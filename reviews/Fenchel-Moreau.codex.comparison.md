# Fidelity comparison: Fenchel-Moreau

Auditor: codex. Date: 2026-11-27.

## Source premises recorded before opening Lean or challenges

Brezis, Theorem 1.11, printed p. 13 (PDF p. 28), with Section 1.4 conventions pp. 10–11: E is a real normed vector space, f:E→(−infinity,+infinity] is convex, lower semicontinuous, and not identically +infinity. For every x in E, f**(x)=f(x); the bidual expression is restricted to canonical evaluations at x, with no reflexivity assumption. Equivalently, f is the supremum of all continuous affine minorants l(x)+c, where l ranges over E*, c over R, and the minorant inequality holds at every y. Vertical separators must be handled even at points outside dom f. The identically +infinity case is an additional easy case, not part of the printed proper hypothesis.

These premises were written before reading the complete note, its Lean statement, or its challenge. Only citation lines from the notes were inspected to locate sources. Local PDFs were inspected directly (the Ekeland–Témam scan visually); no other auditor comparison was read.

Verdict: PASS — The affine-minorant representation is equivalent to the cited theorem, with a justified disclosed extension.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / source or ruling |
|---|---|---|
| universe u | typing | Universe levels do not impose a mathematical size restriction. |
| X : Type* | standing | Real ambient space in the cited source; normed setting under plan.md section 14. |
| [NormedAddCommGroup X] | standing | Additive group and norm of the ambient real normed space. |
| [NormedSpace ℝ X] | standing | Compatible real scalar multiplication. |
| f : X → EReal | ruled | plan.md section 14 permits the elementary extension to f identically +infinity; proof below, explicitly disclosed in the note. |
| hconv : convex real-height epigraph | source | Equivalent source convexity. |
| hclosed : closed real-height epigraph | source | Equivalent source lower semicontinuity. |
| hbot : ∀ y, f y ≠ ⊥ | standing | Brezis codomain excludes minus infinity. |
| x : X | source | Every primal point. |
| φ : StrongDual ℝ X in supremum | source | All continuous linear slopes. |
| c : ℝ in supremum | source | All real offsets. |
| minorant guard: ∀ y, φ y+c ≤ f y | source | Global affine minorant, for every y, not just x. |

The table expands the project-defined predicates used by this target. There is no additional project-defined structure with hidden fields; `StrongDual`, `ContinuousLinearMap`, `ConvexOn`, and normed-space instances are upstream types. In particular `ConvexOn` includes convexity of the domain as well as the Jensen inequality.

## Source against note; note against Lean

The note accurately identifies Brezis Theorem 1.11 and states the whole affine-envelope conclusion at every point. Using a closed convex real epigraph is an equivalent formulation, not an extra regularity premise. The only extension is allowing f identically +infinity, which the Fidelity section explicitly states. No completeness or reflexivity is added.

**Independent proof of equivalence and extension (plan.md section 14).** For proper f, a slope φ and offset c define a minorant exactly when c≤−f*(φ). For each φ with finite conjugate, the largest allowed offset is −f*(φ); if the conjugate is +infinity, no real offset is allowed, contributing bottom to the supremum. Thus the envelope is f** restricted to X, so Brezis applies. For f identically +infinity, every constant c is a minorant and their supremum is +infinity at each x. Alternatively, separating each (x,t) below a nonempty closed convex epigraph yields the needed minorants; a vertical separator is combined with one existing affine minorant. This validates points where f(x)=+infinity as well as finite-domain points. The general normed-space envelope serves the registered convex-duality chain.

## Definition checks

**Body: PASS.** The real epigraph and affine minorants are written directly, with no project predicate. **Carrier/type: PASS.** Supremum is in EReal; c and φ(x) are real. **Representatives: PASS.** No quotient. **Characterization: PASS.** The global guard quantifies over every y, and the outer equality is pointwise for every x. **Choice: PASS.** No selection of a supporting plane or chosen coefficient enters the definition.

## Quantifiers and witness dependence

There is no fixed witness claimed. The indexing φ,c can vary throughout the envelope; the admissibility guard holds everywhere, not merely at the point of evaluation. In a separating-plane proof the constructed minorant may depend on f,x and the chosen lower level t, exactly as required.

## Vacuity, junk values, and known traps

f=0 on any real normed space is an inhabited test. Indicators of closed convex sets test infinite values; f identically +infinity tests the empty epigraph. The EReal supremum correctly handles empty inner indexing types as −infinity. No real unbounded-supremum fallback, toReal, or differentiability assumption is used.

The compact-support/restricted-measure trap, the false identification of the dual of L-infinity with L1, weak compactness from an L1 bound, and missing vector-valued integration hypotheses do not occur here. The dual is the actual continuous real dual, not a representation by integrable functions. No integral, `fderiv`, or arbitrary `Classical.choose` value occurs in the statement or its local definitions.

## Mechanical warnings and scope of verification

`python3 tools/mfg.py coherence` completed with exit code 1: the built book edition is out of date. It printed three unrelated open-task warnings (GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, GPSM16-Lemma-Parameters) and the aggregate notice that 388 upstream declarations have no note. It printed **no warning for this statement**, including no zero-argument Prop warning. Inspection of the actual local definition closure found no fixed proposition smuggled in as a hypothesis. The book failure is not a mathematical failure of this target.

The production and challenge signatures were compared directly, with whitespace normalized, and match. This was a statement/definition audit, not a new compilation or proof certification. No other auditor comparison or seeded-test fixture was read. No audit/approval record was made.
