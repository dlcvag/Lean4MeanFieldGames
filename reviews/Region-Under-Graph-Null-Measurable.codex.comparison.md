# Fidelity comparison: Region-Under-Graph-Null-Measurable

Auditor: codex. Date: 2026-11-23.

## Source premises reconstructed before Lean inspection

Source: Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), Lemma 2.3, in `literature/books/foundations/EvansGariepy2015.pdf`; canonical key `evansgariepy2015` checked in `bibliography/mfgv10_nn.bib`. Citation metadata was inspected for identification; this reconstruction was written before opening the note body, implementation, or challenge.

For every Euclidean dimension n and every Lebesgue-measurable function f: R^n -> [0,+infinity], the set A = {(x,y): x in R^n, y in R, 0 <= y <= f(x)} is Lebesgue-measurable in R^(n+1). No finiteness, boundedness, integrability, continuity, or positivity away from zero is assumed. Infinite values of f are permitted. The measure convention is Caratheodory measurability for Lebesgue outer measure: Definition 1.3 and Theorem 1.1(iii) include subsets of null sets. The conclusion is completed Lebesgue measurability, not necessarily Borel measurability. All f and dimensions are universally quantified; there is no chosen witness or numerical constant. The proof writes g(x,y)=f(x)-y and intersects two measurable inequalities.

The source page was also visually checked: printed p.87, PDF page 103. Only after the preceding reconstruction was saved did I read the note body, `lean/AnalysisBase/Lp/RegionUnderGraph.lean`, and `Challenges/AnalysisBase/Lp/RegionUnderGraph.lean`.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | standing | Euclidean dimension in the source; dimension zero is the harmless one-point case. |
| `{f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}` | source | Every function into the nonnegative extended reals, including infinity. |
| `hf : AEMeasurable f volume` | source | Measurability for completed Lebesgue measure, expressed through a Borel representative. |
| Set-comprehension binder `p : EuclideanSpace ℝ (Fin n) × ℝ` | source | The arbitrary pair `(x,y)` in the source's definition of the region. |
| Membership condition `0 ≤ p.2` | source | The lower boundary is included; negative heights are excluded. |
| Membership condition `ENNReal.ofReal p.2 ≤ f p.1` | source | The upper boundary is included, with the nonnegative real coordinate embedded into the extended reals. |
| Canonical Borel measurable-space and volume instances on the Euclidean spaces and their product | standing | The source's Euclidean Lebesgue setting; these are inferred instances, not extra variable hypotheses. |

There are no project-defined bundles or structures in the signature or its definition closure. All ambient instances are the standard Euclidean ones.

## Source against note; note against Lean and challenge

The note explicitly distinguishes Borel measure from its completion and defines null measurability. This is precisely what the source's Lebesgue measurability means. `AEMeasurable` is not a weakened numerical assertion about an integral: it requires an actual measurable function equal almost everywhere to `f`. Because `[0,infinity]` is a standard countably generated Borel target, this is equivalent to measurability for the completed measure. `NullMeasurableSet` similarly expresses completed set measurability. The product volume is the product of the two Lebesgue measures; the standard coordinate identification with R^(n+1) preserves that measure. No Borel-only restriction or claim is substituted for the source's result.

The implementation and independent challenge have the same binders, hypothesis and conclusion. The note's lower and upper weak inequalities agree with both. The source permits `f=∞`, and the formal target does too. Dimension zero adds no substantive restriction or problematic extension: the product is a copy of R and the region is an interval or a half-line.

## Definitions, dependence, vacuity and junk values

Definition-body check: `AEMeasurable f μ` is `∃ g, Measurable g ∧ f =ᵐ[μ] g`; `NullMeasurableSet` is measurability in the almost-everywhere completed measurable space. Carrier check: `ENNReal` is exactly `[0,infinity]`, and the vertical coordinate is real, as in the source. Characterization and representative-independence checks pass: if two functions agree off a null set N, their regions differ only inside `N × R`, which is product-null by sigma-finiteness of Lebesgue measure on R. Thus arbitrary representatives cannot change the conclusion. Choice check: the proof chooses a Borel representative, but the theorem's region uses the original `f`, and its assertion is independent of this choice.

`ENNReal.ofReal` sends negative reals to zero, but the separate condition `0 ≤ p.2` prevents that convention from enlarging the region. Infinite values of `f` produce the intended whole nonnegative vertical half-line. There is no derivative, division, Bochner integral or default zero value in the target.

The hypotheses are satisfiable: `f≡0`, `f≡1`, and `f≡∞` are measurable for every n; their regions are respectively a hyperplane, a closed strip, and a half-space. For a sharper completion test, let N be a non-Borel subset of a Lebesgue-null Borel set and take `f=1_N`: the theorem still applies and asserts null measurability, appropriately not Borel measurability. There is no existential constant or witness in the conclusion whose dependence could be hidden.

The statement is readable standard measure theory, with a use in the cited isodiametric argument and layer-cake formulas. It is the full cited measurability assertion, not a bounded-function substitute. The compact-support, duality, vector-valued-target and L1 weak-compactness traps are absent.

## Mechanical checks and verdict

`python3 tools/mfg.py coherence` emitted no warning for this statement and no argument-free `Prop` warning. Its exit status was 1 solely because the built book edition is out of date; its three open-task warnings concern GPSM15/GPSM16 notes, and its upstream-note count is a repository-wide backlog. These do not supply hidden hypotheses here. No build, audit recording, or generated-file update was performed. No other comparison was read.

Verdict: PASS

The source, note, implementation and challenge agree, including completion of Lebesgue measure and the treatment of zero and infinite heights. No excess hypothesis or weakened target was found.

