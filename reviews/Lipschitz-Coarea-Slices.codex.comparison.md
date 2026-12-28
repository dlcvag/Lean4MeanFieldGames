# Fidelity comparison: Lipschitz-Coarea-Slices

## Source premises reconstructed first

Source: `literature/books/foundations/EvansGariepy2015.pdf`, Section 3.4, printed p. 126, standing n>=m; the sentence on p. 127 fixes an arbitrary Lipschitz f:R^n->R^m. Lemma 3.5, p. 128, assumes only a Lebesgue-measurable A subset R^n. For almost every y with respect to L^m, A intersect f^{-1}{y} is H^{n-m}-measurable. The function y->H^{n-m}(A intersect f^{-1}{y}) is Lebesgue measurable, and its nonnegative integral is at most alpha(n-m)alpha(m)/alpha(n) times Lip(f)^m times L^n(A). A need not be bounded or Borel and f need not be injective or differentiable everywhere. The coefficient is prescribed by the dimensions, not an existential constant. H is the normalized Hausdorff outer measure of Definition 2.1, p. 81; measurability of sets is Caratheodory measurability, including completion.

These premises were recorded before opening the challenge or implementation. Citation metadata was used only to locate the source.


## Verdict and comparison

Verdict: PASS — all three assertions of Lemma 3.5 are present, with an additional valid null-measurability form of (i), and the exact dimensional constant.

Reviewed the four targets at `lean/AnalysisBase/GeometricMeasure/LipschitzCoareaSlices.lean:77`, `:93`, `:106`, and `:120`, against the corresponding targets at `Challenges/AnalysisBase/GeometricMeasure/LipschitzCoareaSlices.lean:22`, `:34`, `:46`, and `:57`. Their common hypotheses are identical. Part (i) has both the Borel-completion formulation and the source's literal Caratheodory formulation. Part (ii) asserts measurability rather than assuming it. Part (iii) has exponent m on the Lipschitz constant and integrates over R^m, not R^n.

## Binder inventory

The rows apply separately to each of the four signatures wherever the indicated binder occurs; none has an additional argument.

| Binder or hypothesis | Classification | Meaning and source correspondence |
|---|---|---|
| `n : ℕ` | source | Domain dimension in Lemma 3.5. |
| `m : ℕ` | source | Target dimension in Lemma 3.5. |
| `hmn : m ≤ n` | source | Explicit in Lemma 3.5 and standing throughout Section 3.4. |
| `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` | standing | Arbitrary globally Lipschitz map fixed on p. 127. |
| `K : ℝ≥0` | source | A Lipschitz bound, in the equivalent all-bounds formulation explained below. |
| Nonnegativity stored in the subtype `K` | typing | Encodes the nonnegative bound without a separate real inequality. |
| `hf : LipschitzWith K f` | standing | The bound holds for every pair of domain points. |
| `A : Set (EuclideanSpace ℝ (Fin n))` | source | Arbitrary set, not assumed bounded. |
| `hA : NullMeasurableSet A volume` | source | Complete Lebesgue measurability. |
| `y` in the two almost-everywhere conclusions | source | L^m-almost every target point. |
| `y` in the slice-measure function | source | Its argument ranges over all of R^m. |
| `y` bound by the lower integral | source | Integration over R^m with Lebesgue measure. |

There is no project-defined structure or bundle in these statements. In particular, neither slice measurability nor the integral bound is hidden inside a bundled premise. `LipschitzWith K f` expands to the usual distance inequality; it has no independent theorem-shaped field.

## Source-to-note and note-to-Lean details

Chapter 1, Definition 1.3 defines measurable sets by the Caratheodory equality for every test set. `MeasurableSet[μ.toOuterMeasure.caratheodory]` expresses this literally. `NullMeasurableSet` for the Borel measure is potentially stronger for a non-sigma-finite Hausdorff measure. The note states that distinction. The stronger assertion is valid here: choose a Borel W containing A with volume(W minus A)=0; the coarea bound makes the slices of W minus A Hausdorff-null for almost every y. The Borel slice of W then differs from the slice of A by a null set. The proof of the implication to Caratheodory measurability at line 34 explicitly decomposes that symmetric difference; it does not assume a false equivalence for arbitrary Hausdorff-measurable sets.

For the target variable y, Lebesgue measure is sigma-finite, and `AEMeasurable` of an extended nonnegative function is precisely measurability in the Lebesgue completion. No unannounced Borel assumption on A or on the original slice function is imposed. With part (ii), the lower integral in (iii) agrees with the source integral; no measurability-junk loophole remains.

Definition 3.1(ii), p. 102 supplies the least constant Lip(f), which is itself a Lipschitz bound. The universally quantified K formulation recovers the printed inequality by choosing K=Lip(f); conversely monotonicity of K^m gives every larger bound. This does not weaken the target by existentially choosing an arbitrarily large K.

Definition checks for `μHE[d]`: body PASS (the source factor alpha(d)/2^d times diameter-power Hausdorff measure); carrier PASS (dimension d measure on the domain R^n); representative independence PASS (sets, not chosen representatives); characterization PASS (same covering measure, not merely a measure agreeing on one ball); choice independence PASS (the normalization scalar is uniquely determined). The defining Mathlib file is `.lake/packages/mathlib/Mathlib/Geometry/Euclidean/Volume/Measure.lean:67`; the scalar identity is `lean/AnalysisBase/GeometricMeasure/CoareaSliceBound.lean:32`. `μHE[0]` counts points. The displayed alpha factors are actual unit-ball volumes, and 0<alpha(n)<infinity, including alpha(0)=1. Hence the quotient has no zero-denominator or infinite-denominator fallback.

## Independent argument, edge cases, and dependency check

The source covering argument bounds every slice by a measurable majorant obtained from increasingly fine ball covers. Its integral is bounded using the isodiametric estimate in R^m; the three ball-volume factors are exactly alpha(n-m)alpha(m)/alpha(n). Applying this to a null set proves almost every null slice is null. For compact A, compactness of fibres yields Borel slice measure; exhaust open sets by compact sets, approximate finite-volume Borel sets by decreasing open supersets, and exhaust general Borel sets by bounded pieces. The null-slice reduction then treats complete Lebesgue-measurable A. This supplies the asserted strengthening and verifies the constant independently of the declaration's wording. The registered misprint on printed p. 131 concerns a proof integral's domain and does not alter Lemma 3.5.

For n=2,m=1, projection onto the first coordinate and the unit square have slice length one on a unit interval; the finite bound is 4/pi. For m=n the coefficient is one and H^0 counts fibres. For m=0 the target is a singleton of volume one, K^0=1 and the inequality is volume(A)<=volume(A); the other conclusions are just measurability of A. This also handles n=m=0 and justifies the explicitly allowed natural-number endpoints without a negative Hausdorff dimension. If K=0 and m>0, f is constant and the possible nonzero or infinite slice lies over a Lebesgue-null singleton; the integral is zero, correctly matching 0 times infinity. No premise requires K>0 or finite volume(A).

The coefficient depends only on n and m; the bound additionally depends only on the displayed K and volume(A). The exceptional set and Borel representatives may depend on f and A, as permitted by the source. There is no arbitrary witness in the numeric bound, no derivative fallback, and no Bochner integral. The targets state all of Lemma 3.5, not the full coarea equality masquerading as an inequality or vice versa. The note's title and stated coverage are accurate.

## Mechanical evidence and scope

The existing export was checked to be current before running `mfg.py coherence`; no rebuild was needed. The exported production statement agrees with its challenge statement, and the existing challenge-check record lists the target(s) as passed, with none unproved. This is existing compiled evidence, not a new kernel replay. Each target's exported local statement closure contains only that target theorem: no project-defined bundle, hidden structure field, or argument-free proposition occurs. `coherence.disguised_theorems` reports no warning for these targets.

The full coherence run reports an out-of-date ledger, two unrelated citation-relation errors, and the gradient-norm note's citation-locus error. It also reports the aggregate backlog of 388 upstream declarations without notes. These are not assertions that the present hypotheses include unproved theorems. No records or source files were changed. No other system's comparison was read.

Known traps checked: there is no compact-support/density claim, no identification of the dual of L-infinity, and no inference of weak compactness from an L1 bound. The ambient spaces are explicit finite-dimensional real Euclidean spaces; no missing infinite-dimensional or vector-valued integration hypothesis is hidden in the notation.

Form validation: `mfg.py audit-form` accepted all seven requested comparisons, including this one. A valid comparison form does not change its stated mathematical or metadata verdict.
