# Fidelity comparison: Distance-Level-Sets-Measure

## Source premises reconstructed first

Source: `literature/books/foundations/EvansGariepy2015.pdf`, Theorem 3.14, printed pp. 141–142. For Euclidean dimension n, every nonempty compact K subset R^n, and every pair of real numbers 0<a<b, put d(x)=dist(x,K). Then the integral from a to b of H^{n-1}({x:d(x)=t}) is L^n({x:a<=d(x)<=b}). The shell on the right includes both endpoints. No smoothness, convexity, connectedness, or nonempty interior of K is assumed. The Hausdorff normalization is Definition 2.1, printed p. 81: alpha(s)=pi^{s/2}/Gamma(s/2+1) times diameter/2 to power s; L^n is Lebesgue measure.

These premises were recorded before opening the challenge or implementation. Citation metadata was used only to locate the source.


## Verdict and comparison

Verdict: PASS — the full shell identity in Theorem 3.14 is preserved, with the correct normalized surface measure, strict positive lower radius, and closed shell.

Reviewed `lean/AnalysisBase/GeometricMeasure/DistanceLevelSets.lean:110` against `Challenges/AnalysisBase/GeometricMeasure/DistanceLevelSets.lean:35`. The source, note, and Lean all assume nonempty compact K and 0<a<b. The formal integral uses `Icc a b`, which differs from integration over the open interval only at two Lebesgue-null points. This observation concerns the radius integral; it does not, by itself, discard spatial level sets at the shell endpoints. The Lean conclusion retains the closed shell exactly as printed.

## Binder inventory

| Binder or hypothesis | Classification | Meaning and source correspondence |
|---|---|---|
| `n : ℕ` | source | Euclidean dimension; zero-dimensional case checked separately below. |
| `K : Set (EuclideanSpace ℝ (Fin n))` | source | Arbitrary compact-set parameter. |
| `hK : IsCompact K` | source | Compactness. |
| `hne : K.Nonempty` | source | Nonemptiness. |
| `a : ℝ` | source | Lower radius, universally quantified. |
| `b : ℝ` | source | Upper radius, universally quantified. |
| `ha : 0 < a` | source | Positive lower radius. |
| `hab : a < b` | source | Strict ordering from the source. |
| `t` bound by the lower integral | source | Radius variable ranging over [a,b]. |
| `x` in the level-set comprehension | source | All spatial points with d(x)=t. |
| `x` in the shell comprehension | source | All spatial points with a<=d(x)<=b. |

There are no additional structure fields or hidden hypotheses. The measures, metric and Euclidean instances are fixed by the displayed types.

## Definitions and independent check

Definition checks: the body of `infDist` is the genuine distance for nonempty K; its carrier is the Euclidean space; the function is independent of any choice of nearest point; it characterizes the source distance, rather than a proxy for it; no arbitrary choice affects its values. The empty-set junk branch is excluded. `μHE[n-1]` uses natural subtraction. In positive dimension this is precisely H^{n-1}. At n=0 the note explicitly explains that positive-radius level sets and the shell are empty, so this extension does not pretend to define a source H^{-1}.

The normalization is substantive: `.lake/packages/mathlib/Mathlib/Geometry/Euclidean/Volume/Measure.lean:67` scales diameter-power Hausdorff measure by the Haar normalization from R^d. `lean/AnalysisBase/GeometricMeasure/CoareaSliceBound.lean:32` identifies this scalar as alpha(d)/2^d on every set, agreeing with Definition 2.1, p. 81. It is positive and finite. For d=0 it equals one and the measure is counting measure. These are uniquely determined measures, with no dependence on coordinate or representative choices.

My proof sketch: d is 1-Lipschitz. The shell A is closed, bounded, and contained in K's complement since a>0. Its derivative has norm one almost everywhere on A. Scalar coarea on A gives volume(A)=integral H^{n-1}(A intersect {d=t}) dt. For t in [a,b] that slice is the whole level set; for every other t it is empty. This proves the displayed formula directly. Almost-everywhere measurability of the slice function follows from Lipschitz coarea for the Borel shell, so the lower integral is the actual nonnegative Lebesgue integral, not a value produced by a nonmeasurable integrand. Compactness also makes the common value finite, though finiteness need not be an extra premise.

The note correctly avoids assuming a global positive essential infimum of |Dd|. Such an assumption fails when K has positive volume. The printed final reference to Theorem 3.13 is not a license to add that hypothesis: its part (i), applied to a clipped distance, or coarea on the shell suffices. The proof implements the latter.

## Edge cases, dependencies, and strength

For n=1 and K=[0,1], each positive level has two points and both sides equal 2(b-a). For n=2 and K={0}, both sides equal pi(b^2-a^2). These are non-vacuous instances, including a K of positive measure in dimension one. At n=0, nonempty K is the singleton space and both sides are zero. There is no hidden assertion that volume is zero in dimension zero.

The excluded endpoint a=0 cannot be added: for n=1, K=[0,1], b=1, the radius integral is 2, while the closed shell has length 3. This confirms the source restriction has mathematical content. The source's a<b is retained even though the proof can handle degenerate intervals. No constants or unspecified witnesses are present; the formula depends exactly on n,K,a,b. There are no Bochner integrals, totalized derivatives, or divisions in the target. Every term has the usual geometric meaning, and the target is the entire source theorem rather than a preliminary estimate.

## Mechanical evidence and scope

The existing export was checked to be current before running `mfg.py coherence`; no rebuild was needed. The exported production statement agrees with its challenge statement, and the existing challenge-check record lists the target(s) as passed, with none unproved. This is existing compiled evidence, not a new kernel replay. Each target's exported local statement closure contains only that target theorem: no project-defined bundle, hidden structure field, or argument-free proposition occurs. `coherence.disguised_theorems` reports no warning for these targets.

The full coherence run reports an out-of-date ledger, two unrelated citation-relation errors, and the gradient-norm note's citation-locus error. It also reports the aggregate backlog of 388 upstream declarations without notes. These are not assertions that the present hypotheses include unproved theorems. No records or source files were changed. No other system's comparison was read.

Known traps checked: there is no compact-support/density claim, no identification of the dual of L-infinity, and no inference of weak compactness from an L1 bound. The ambient spaces are explicit finite-dimensional real Euclidean spaces; no missing infinite-dimensional or vector-valued integration hypothesis is hidden in the notation.

Form validation: `mfg.py audit-form` accepted all seven requested comparisons, including this one. A valid comparison form does not change its stated mathematical or metadata verdict.
