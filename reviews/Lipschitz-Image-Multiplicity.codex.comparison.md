# Fidelity comparison: Lipschitz-Image-Multiplicity

## Source premises reconstructed first

Source: `literature/books/foundations/EvansGariepy2015.pdf`, Section 3.3, p. 114, standing n<=m; p. 115 fixes arbitrary Lipschitz f:R^n->R^m. Lemma 3.2, p. 115, assumes an arbitrary Lebesgue-measurable A subset R^n. It concludes (i) f(A) is H^n-measurable; (ii) y->H^0(A intersect f^{-1}{y}) is H^n-measurable on R^m; (iii) its integral against H^n is at most Lip(f)^n L^n(A). Definition 3.7 names this function multiplicity. H^0 counts points with value infinity on infinite sets, without an injectivity or finite-fibre assumption. H^n on the target is not replaced by m-dimensional Lebesgue measure. Neither finite measure nor Borel measurability of A is assumed. Normalization and complete measurability are as in Definition 2.1 and Chapter 1.

These premises were recorded before opening the challenge or implementation. Citation metadata was used only to locate the source.


## Verdict and comparison

Verdict: PASS — the four declarations preserve all of Lemma 3.2, including multiplicity, the Hausdorff measure on the target, and the coefficient K^n without an extra dimensional factor.

Reviewed `lean/AnalysisBase/GeometricMeasure/LipschitzMultiplicity.lean:88`, `:108`, `:167`, and `:179`, against `Challenges/AnalysisBase/GeometricMeasure/LipschitzMultiplicity.lean:25`, `:33`, `:45`, and `:56`. The first two declarations give two forms of assertion (i); the next two are (ii) and (iii). The note's Statement says n<=m even though its shorter summary omits that condition. There is no injectivity hypothesis and no restriction to finite fibres or finite-volume A.

## Binder inventory

Every row for the common hypotheses applies to each of the four target declarations separately.

| Binder or hypothesis | Classification | Meaning and source correspondence |
|---|---|---|
| `n : ℕ` | source | Domain dimension. |
| `m : ℕ` | source | Target dimension. |
| `hnm : n ≤ m` | standing | Section 3.3, printed p. 114. |
| `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` | standing | Arbitrary globally Lipschitz map fixed immediately before Lemma 3.2. |
| `K : ℝ≥0` | source | A bound for the Lipschitz constant; universally quantified, including the least one. |
| Nonnegativity stored in `K` | typing | Subtype encoding of a nonnegative constant. |
| `hf : LipschitzWith K f` | standing | Global distance inequality of Definition 3.1. |
| `A : Set (EuclideanSpace ℝ (Fin n))` | source | Arbitrary domain set. |
| `hA : NullMeasurableSet A volume` | source | Complete Lebesgue measurability of A. |
| `y` in the function of assertion (ii) | source | Arbitrary target point. |
| `y` in the lower integral of assertion (iii) | source | Integration against H^n on R^m. |

No project bundle or structure occurs. Euclidean and measure instances are fixed by the types. The only bundled nonnegativity is the standard nonnegative-real subtype, not a hidden restriction on the map.

## Definitions and source correspondence

`f '' A` is the full image. `μHE[0] (A ∩ f ⁻¹' {y})` is the extended number of preimages, not the indicator of the image and not a selected inverse. Its value is infinity for every infinite fibre, including uncountable fibres. The integration measure is `μHE[n]` on R^m, not volume on that target. For n<m replacing it with target volume would lose the theorem by making many intended images null.

Body, carrier, representative independence, characterization, and choice-independence checks all PASS: the fibres are literal set intersections; the measures are the normalized Hausdorff measures of Definition 2.1; no representative or chosen preimage enters the multiplicity. The normalization defined at `.lake/packages/mathlib/Mathlib/Geometry/Euclidean/Volume/Measure.lean:67` is alpha(n)/2^n times diameter-power measure, as verified at `lean/AnalysisBase/GeometricMeasure/CoareaSliceBound.lean:32`. In dimension zero it is counting measure; in dimension n on R^n it is Lebesgue measure. Thus no additional dimensional coefficient is missing.

The stronger Borel-completion forms of (i) and (ii) are valid, not a confusion with the possibly larger Caratheodory sigma-algebra. For (i), exhaust A up to a Lebesgue-null remainder by countably many compact subsets; their continuous images form a Borel set, and the remaining image is H^n-null by the Lipschitz image estimate. Consequently the image is null measurable and therefore Caratheodory measurable. For (ii), partition the domain into countably many half-open dyadic cubes. The number of cubes meeting the fibre is a countable sum of indicators of images of A intersected with these cubes, hence has a Borel representative. The counts increase to the true extended cardinality, so their supremum also has a Borel representative. No sigma-finiteness of H^n on the target is assumed in this argument.

Definition 3.1(ii) ensures Lip(f) itself is admissible. Specializing the universal K to that value gives the source bound. Conversely increasing K increases the right side. The source's unused dimension inequality remains a legitimate standing hypothesis, not an excess assumption invented for the proof.

## Independent check, junk values, and edge cases

Continuing the dyadic argument, monotone convergence and countable additivity bound the integral of each cube count by the sum over cubes of K^n volume(A intersect cube), which is K^n volume(A). This avoids any invocation of product-measure Tonelli for a non-sigma-finite target measure. It also fixes the source proof's nonnested 1/k grid: for a fibre {0.3,0.34}, the source's counts are 2 at k=3 and 1 at k=4. This is a defect of that monotonicity argument, not a false Lemma 3.2; Fatou or dyadic grids repairs it. The note describes this openly.

Part (ii) prevents the lower integral from hiding nonmeasurability. The ENNReal convention 0 times infinity=0 is correct here: if n>0 and K=0, f is constant and its possible infinite multiplicity is concentrated on a singleton of H^n-measure zero. At n=0, K^0=1, the domain is a point of volume one, and nonempty A gives a unit mass at f(0), so the inequality is 1<=1 even if K=0. Thus no false endpoint is obtained from 0^0 or a zero measure convention. There are no derivatives or divisions in the target.

Non-vacuity: n=m=1, f(x)=|x|, K=1, A=[-1,1] gives multiplicity two on (0,1] and integral two, exactly volume(A). For n=1,m=2, the isometric inclusion t->(t,0) on [0,1] yields a target set of H^1-measure one, displaying the substantive lower-dimensional measure. Constants depend only on n and the supplied K; Borel representative witnesses may depend on f,A,n,m, as allowed. The complete lemma is stated, with readable Euclidean hypotheses.

## Minor prose correction outside the Statement

The note's circular non-vacuity example for A=[0,4pi] says multiplicity is two at every point of the unit circle. At y=(1,0) the three preimages 0,2pi,4pi lie in A, so the correct multiplicity there is three. It is two at every other point, and this one H^1-null point does not change the integral 4pi. This is a concrete counterexample to that example's word “every,” not to any audited theorem or the note's Statement; it should be corrected to “almost every.” The PASS is for the statement fidelity and does not endorse that ancillary sentence.

## Mechanical evidence and scope

The existing export was checked to be current before running `mfg.py coherence`; no rebuild was needed. The exported production statement agrees with its challenge statement, and the existing challenge-check record lists the target(s) as passed, with none unproved. This is existing compiled evidence, not a new kernel replay. Each target's exported local statement closure contains only that target theorem: no project-defined bundle, hidden structure field, or argument-free proposition occurs. `coherence.disguised_theorems` reports no warning for these targets.

The full coherence run reports an out-of-date ledger, two unrelated citation-relation errors, and the gradient-norm note's citation-locus error. It also reports the aggregate backlog of 388 upstream declarations without notes. These are not assertions that the present hypotheses include unproved theorems. No records or source files were changed. No other system's comparison was read.

Known traps checked: there is no compact-support/density claim, no identification of the dual of L-infinity, and no inference of weak compactness from an L1 bound. The ambient spaces are explicit finite-dimensional real Euclidean spaces; no missing infinite-dimensional or vector-valued integration hypothesis is hidden in the notation.

Form validation: `mfg.py audit-form` accepted all seven requested comparisons, including this one. A valid comparison form does not change its stated mathematical or metadata verdict.
