# Fidelity comparison: Linear-Coarea-Slice-Measurable

Auditor: codex. Sources and premises recorded before opening the Lean declaration or challenge; no other comparison consulted.

## Source reconstruction (premises first)

Evans–Gariepy (2015), literature/books/foundations/EvansGariepy2015.pdf, §3.4.1, Lemma 3.4(i), printed p.126. The standing convention immediately preceding the lemma is n ≥ m. Universally quantify a linear map L:Rⁿ→Rᵐ and a Lebesgue-measurable subset A of Rⁿ. The conclusion is Lebesgue measurability of y↦Hⁿ⁻ᵐ(A∩L⁻¹{y}); there is no surjectivity, full-rank, finiteness-of-A, or finite-slice assumption. The proof separately treats rank deficiency, where the slice measure is zero almost everywhere, and full rank, by orthogonal coordinates and Fubini. Lebesgue measurability here is completed measurability, not necessarily Borel measurability.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe levels of E and F | typing | Universe-polymorphic carriers. |
| E | ruled | plan.md section 14: finite-dimensional inner-product reformulation; coordinate proof below. |
| F | ruled | plan.md section 14: the same coordinate reformulation. |
| NormedAddCommGroup E | standing | Euclidean additive and metric structure. |
| InnerProductSpace ℝ E | standing | Euclidean inner product. |
| FiniteDimensional ℝ E | source | Finite domain dimension n. |
| MeasurableSpace E | typing | Supplies a sigma-algebra. |
| BorelSpace E | standing | Borel space, with Lebesgue completion handled by null measurability. |
| NormedAddCommGroup F | standing | Euclidean additive and metric structure. |
| InnerProductSpace ℝ F | standing | Euclidean inner product. |
| FiniteDimensional ℝ F | source | Finite codomain dimension m. |
| MeasurableSpace F | typing | Supplies a sigma-algebra. |
| BorelSpace F | standing | Borel sigma-algebra underlying completed Lebesgue measure. |
| L : E →ₗ[ℝ] F | source | Arbitrary linear map, with no rank restriction. |
| hmn : finrank F ≤ finrank E | standing | Section 3.4's n≥m. |
| A : Set E | source | Arbitrary candidate set. |
| hA : NullMeasurableSet A volume | source | Lebesgue-measurable, not merely Borel A. |
| y : F in the slice function | source | All fibers; the conclusion is measurability modulo null sets. |

No project-defined bundle or predicate occurs. `LinearMap` is the upstream bundle of a function preserving addition and real scalar multiplication; these laws are exactly the source's linearity.

## Source → note → Lean

The note and the actual theorem at `lean/AnalysisBase/Lp/LinearCoarea.lean:212` agree with the corresponding challenge at line 18, including `NullMeasurableSet`, the natural-number dimension difference, and `AEMeasurable`. The source's completed-Lebesgue measurability is correctly represented by a.e. Borel measurability of an extended nonnegative real-valued function. Replacing this by strict Borel measurability would strengthen the source improperly.

The section-14 reformulation is justified as follows. Choose orthonormal bases to identify E and F isometrically with Rⁿ and Rᵐ. These maps preserve canonical volume, Hausdorff measure, null measurability and fibers; apply Lemma 3.4(i) in coordinates and transport the result. This is a basis-independent expression of the same finite-dimensional geometry, useful for orthogonal splittings in coarea, not an infinite-dimensional extension. In dimension zero canonical volume is counting measure on the singleton; with F zero the slice function is a function on a singleton, and with E zero hmn forces F zero.

`euclideanHausdorffMeasure` is the normalized Hausdorff measure matching Lebesgue measure in its own dimension. Since hmn holds, natural subtraction does not truncate a negative dimension. The ENNReal codomain preserves infinite slice measures. There is no `toReal` collapse, integral default, derivative default, or division. Rank-deficient L is allowed: outside its proper linear image the slices are empty and the function is a.e. zero, exactly the source's first case. Empty A is an immediate witness; projection with a box A gives a nonzero example.

There are no constants or existential witnesses in the conclusion whose allowed dependence could be weakened. The target is precisely Lemma 3.4(i), not a substitute for the whole coarea formula, which has its own target. The statement is readable in standard finite-dimensional measure theory; none of the four known compact-support/duality/vector-compactness traps applies.

Verdict: PASS — the hypotheses and completed-measurability conclusion match Lemma 3.4(i), with a justified coordinate-free presentation.

## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this target or an argument-free project `Prop` in its statement closure. Its two failures were the pre-existing generated book and ledger being out of date; five open-task warnings concerned other notes. No audit/approval command or writing Git command was run. This is a fidelity review of the source, current Lean text and challenge where present, not a new kernel replay. No other system's comparison was read.
