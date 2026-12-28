# Fidelity comparison: Interval-Dirichlet-Maximum-Principle

Auditor: codex (OpenAI family), 2026-11-21.

## Source premises recorded before reading the note statement or Lean

Source checked: Brezis (2011), §8.5 Theorem 8.19 and footnote 16, printed pp. 229–230 (local `literature/books/foundations/Brezis2011.pdf`). For every f in L²(I), I=(0,1), and the H² solution u of -u″+u=f with prescribed real endpoint values α,β, one has min{α,β,ess inf f}≤u(x)≤max{α,β,ess sup f} at every x of the interval. The proof uses only the weak identity against H¹₀(I), and continuity gives endpoint bounds as well. Equivalently, for each real M with f≤M a.e., u≤max{α,β,M}; for each real m with m≤f a.e., min{α,β,m}≤u. M and m are arbitrary bounds, with no sign restriction. Essential bounds may be infinite in the source; finite-bound implications retain all their nontrivial content.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| u : ℝ → ℝ | typing | Total representative of the source solution on the interval. |
| u′ : ℝ → ℝ | typing | Representative of the solution weak derivative. |
| f : ℝ → ℝ | typing | Representative of the source datum. |
| α : ℝ | source | Arbitrary left datum. |
| β : ℝ | source | Arbitrary right datum. |
| hu_cont : ContinuousOn u [0,1] | standing | Canonical continuous representative of the one-dimensional Sobolev solution. |
| hu0 : u 0 = α | source | Left boundary value. |
| hu1 : u 1 = β | source | Right boundary value. |
| hu : MemLp u 2 | source | The source solution is in H², hence H¹ and L². |
| hu′ : MemLp u′ 2 | source | The weak derivative is square-integrable. |
| hf : MemLp f 2 | source | The source assumes square-integrable forcing. |
| hu_weak : weak derivative identity | source | The defining identity for the source Sobolev derivative. |
| hu_weak — φ : ℝ → ℝ | typing | Global extension of a source C¹ compactly supported test function. |
| hu_weak — ContDiff ℝ 1 φ | source | The source defines weak derivatives using C¹ tests. |
| hu_weak — HasCompactSupport φ | source | Compact support of the test. |
| hu_weak — tsupport φ ⊆ (0,1) | source | The support is compactly contained in the open interval, not merely compact in ambient space. |
| hu_sol : weak solution identity for every test pair | source | Equation (34) in the source. |
| hu_sol test — v : ℝ → ℝ | typing | Total representative of a Sobolev function on the interval. |
| hu_sol test — v' : ℝ → ℝ | typing | Total representative of its L² weak derivative. |
| hu_sol test — ContinuousOn v [0,1] | standing | The canonical continuous representative of a one-dimensional H¹ function. |
| hu_sol test — v 0 = 0 | source | Zero left trace in H¹₀. |
| hu_sol test — v 1 = 0 | source | Zero right trace in H¹₀. |
| hu_sol test — MemLp v 2 | source | The L² part of the source H¹ membership. |
| hu_sol test — MemLp v' 2 | source | The L² weak-derivative part of H¹ membership. |
| hu_sol test — weak derivative identity | source | The defining distributional identity for the weak derivative. |
| hu_sol test weak derivative — φ : ℝ → ℝ | typing | Global extension of a source C¹ compactly supported test function. |
| hu_sol test weak derivative — ContDiff ℝ 1 φ | source | The source defines weak derivatives using C¹ tests. |
| hu_sol test weak derivative — HasCompactSupport φ | source | Compact support of the test. |
| hu_sol test weak derivative — tsupport φ ⊆ (0,1) | source | The support is compactly contained in the open interval, not merely compact in ambient space. |
| upper-bound M : ℝ | source | Arbitrary finite essential upper bound, equivalent to the source essential-supremum inequality. |
| f ≤ M almost everywhere | source | Meaning of an essential upper bound. |
| a.e. x in upper bound for f | standing | Lebesgue-a.e. quantification on (0,1). |
| x in upper conclusion | source | Every point of the interval. |
| x ∈ [0,1] in upper conclusion | source | Source bound plus continuous endpoint traces. |
| lower-bound m : ℝ | source | Arbitrary finite essential lower bound. |
| m ≤ f almost everywhere | source | Meaning of an essential lower bound. |
| a.e. x in lower bound for f | standing | Lebesgue-a.e. quantification on (0,1). |
| x in lower conclusion | source | Every point of the interval. |
| x ∈ [0,1] in lower conclusion | source | Source bound plus continuous endpoint traces. |
| integral dummy x, occurrence 1 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 2 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 3 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 4 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 5 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 6 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 7 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |

## Source versus note and note versus Lean

Brezis Theorem 8.19, printed pp. 229–230, including footnote 16, uses extended essential suprema/infima, not pointwise extrema of arbitrary representatives. The note and Lean preserve that content by quantifying over every real essential upper and lower bound. For a finite essential supremum S, f≤S a.e. and choosing M=S yields the exact source bound; conversely the source bound implies the result for every M. The lower side is identical. If the relevant essential extremum is infinite there is no finite-bound hypothesis to instantiate, exactly matching the source's automatic extended-real inequality. No value 0 for an unbounded real supremum is used.

The source states an H² solution; the note gives the equivalent weak H¹ form. This loses no hypothesis governing the equation: in distributions the weak identity gives u″=u−f∈L², so u′∈H¹ and u∈H². Conversely an H² solution satisfies the displayed identity by integration by parts. Pointwise bounds extend to endpoints by continuity and the stated endpoint data. My independent check of the maximum argument is to test with (u−K)⁺, K=max{α,β,M}. This test has zero trace and yields integral over {u>K} of abs(u′)²+(u−K)² ≤ integral (f−K)(u−K)⁺ ≤0. Thus u≤K a.e. and, by continuity, everywhere; applying the result to −u gives the lower bound. There is no sign restriction on K,M or m. The same argument can use the source's smooth truncation.

Both bounds hold for the same u and all admissible bounds; no new witness or estimate constant may depend on a test. The coefficient is 1, exactly as in the source. The formal nesting `max α (max β M)` and `min α (min β m)` has the correct signs and is the three-element maximum/minimum. Constant data u=f=c, α=β=c saturate both bounds, including c<0. For unbounded L² data only a side without a finite essential bound is vacuous, which is intentional and matches the source. No integrability assumption is lost and there is no division.

## Shared representation, vacuity and junk-value checks

The source uses H¹ and H¹₀ as a.e. classes. The inline pairs characterize exactly these spaces on (0,1): an L² function with an L² distributional derivative has an absolutely continuous representative; conversely its integration-by-parts identity gives the distributional derivative. Specifying continuity on [0,1] chooses the unique continuous representative, and endpoint values are its traces. Weak derivatives remain a.e. objects, so arbitrary modifications on null sets do not affect any identity. Every such pair can be extended arbitrarily outside [0,1], imposing no exterior condition. `MemLp` includes a.e. strong measurability; it is not merely a finite formal norm. The redundant L² requirement on a continuous function over the compact interval is already part of the source H¹ membership and removes no case.

The source C¹ compactly supported tests are exactly global `ContDiff ℝ 1` functions with compact support contained in (0,1): zero extension across the boundary is C¹ since the support stays away from the endpoints. Both `HasCompactSupport` and `tsupport φ ⊆ Set.Ioo 0 1` are present at every occurrence, so the known compact-support trap is avoided. The derivative `deriv φ` has a genuine value because of that regularity. All displayed integral products are integrable by L²×L²→L¹, or bounded continuous factors times an L² function on this finite-measure interval. Endpoint changes do not affect the interval integral: Lebesgue restriction to (0,1) and to the interval-integral carrier (0,1] agree. Neither the weak derivative identities nor the PDE identities can hold merely through nonintegrable-integral fallback zeros.

The zero data and zero functions give a concrete nonempty example of the hypotheses/test class; smooth compactly supported functions give many nonzero tests. There is no assumption of a conclusion in a hidden project structure. These are real scalar results; no vector-space completeness, L∞ dual identification, or weak compactness from L¹ boundedness is invoked. The inline signatures are long but each clause has the standard Sobolev meaning explained above. They state the named existence/regularity/maximum assertions themselves, not a substitute proof lemma.

## Mechanical warnings and scope of verification

`python3 -B tools/mfg.py coherence` completed with exit 0: 671 notes, 0 problems. Its only note-specific warnings concerned unrelated GPSM15/GPSM16 open tasks; the generic missing-upstream-note count did not identify this statement as a problem. There was no warning for this note and no zero-argument Prop-valued definition warning in its closure. Inspection agrees: the signature uses only Mathlib definitions, with no project bundle fields or hidden proposition assumptions. I compared the actual production signature with its independent challenge signature; they are textually identical. I did not infer fidelity merely from the generated note or from a green build, and did not rebuild or record an audit.

Verdict: PASS — The source estimates, all quantifiers and the weak Sobolev representation agree with the note and actual formal statements.
