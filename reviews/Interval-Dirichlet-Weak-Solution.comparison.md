# Fidelity comparison: Interval-Dirichlet-Weak-Solution

Auditor: codex (OpenAI family), 2026-11-21.

## Source premises recorded before reading the note statement or Lean

Source checked: Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), §8.4 Proposition 8.15, printed p. 221, together with §8.2 and §8.3 conventions (local `literature/books/foundations/Brezis2011.pdf`). Fix I=(0,1), real-valued functions, Lebesgue measure. For every f in L²(I), there exists a unique u in H¹₀(I) such that integral(u′v′)+integral(uv)=integral(fv) for every v in H¹₀(I). The same u minimizes E(v)=one half integral(|v′|²+|v|²)-integral(fv) over H¹₀(I). Sobolev elements are a.e. classes with their canonical continuous representatives when endpoint values are used; H¹₀ imposes zero trace. Derivatives are weak derivatives, and the L² hypotheses make all displayed integrals integrable. The witness u may depend on f only, with the interval and operator fixed.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| f : ℝ → ℝ | typing | A representative of the arbitrary source datum in L²(0,1). |
| hf : MemLp f 2 (volume.restrict (0,1)) | source | The sole input hypothesis in Proposition 8.15. |
| existential solution — u : ℝ → ℝ | typing | Total representative of a Sobolev function on the interval. |
| existential solution — u' : ℝ → ℝ | typing | Total representative of its L² weak derivative. |
| existential solution — ContinuousOn u [0,1] | standing | The canonical continuous representative of a one-dimensional H¹ function. |
| existential solution — u 0 = 0 | source | Zero left trace in H¹₀. |
| existential solution — u 1 = 0 | source | Zero right trace in H¹₀. |
| existential solution — MemLp u 2 | source | The L² part of the source H¹ membership. |
| existential solution — MemLp u' 2 | source | The L² weak-derivative part of H¹ membership. |
| existential solution — weak derivative identity | source | The defining distributional identity for the weak derivative. |
| existential solution weak derivative — φ : ℝ → ℝ | typing | Global extension of a source C¹ compactly supported test function. |
| existential solution weak derivative — ContDiff ℝ 1 φ | source | The source defines weak derivatives using C¹ tests. |
| existential solution weak derivative — HasCompactSupport φ | source | Compact support of the test. |
| existential solution weak derivative — tsupport φ ⊆ (0,1) | source | The support is compactly contained in the open interval, not merely compact in ambient space. |
| variational and energy test — v : ℝ → ℝ | typing | Total representative of a Sobolev function on the interval. |
| variational and energy test — v' : ℝ → ℝ | typing | Total representative of its L² weak derivative. |
| variational and energy test — ContinuousOn v [0,1] | standing | The canonical continuous representative of a one-dimensional H¹ function. |
| variational and energy test — v 0 = 0 | source | Zero left trace in H¹₀. |
| variational and energy test — v 1 = 0 | source | Zero right trace in H¹₀. |
| variational and energy test — MemLp v 2 | source | The L² part of the source H¹ membership. |
| variational and energy test — MemLp v' 2 | source | The L² weak-derivative part of H¹ membership. |
| variational and energy test — weak derivative identity | source | The defining distributional identity for the weak derivative. |
| variational and energy test weak derivative — φ : ℝ → ℝ | typing | Global extension of a source C¹ compactly supported test function. |
| variational and energy test weak derivative — ContDiff ℝ 1 φ | source | The source defines weak derivatives using C¹ tests. |
| variational and energy test weak derivative — HasCompactSupport φ | source | Compact support of the test. |
| variational and energy test weak derivative — tsupport φ ⊆ (0,1) | source | The support is compactly contained in the open interval, not merely compact in ambient space. |
| uniqueness competitor — v : ℝ → ℝ | typing | Total representative of a Sobolev function on the interval. |
| uniqueness competitor — v' : ℝ → ℝ | typing | Total representative of its L² weak derivative. |
| uniqueness competitor — ContinuousOn v [0,1] | standing | The canonical continuous representative of a one-dimensional H¹ function. |
| uniqueness competitor — v 0 = 0 | source | Zero left trace in H¹₀. |
| uniqueness competitor — v 1 = 0 | source | Zero right trace in H¹₀. |
| uniqueness competitor — MemLp v 2 | source | The L² part of the source H¹ membership. |
| uniqueness competitor — MemLp v' 2 | source | The L² weak-derivative part of H¹ membership. |
| uniqueness competitor — weak derivative identity | source | The defining distributional identity for the weak derivative. |
| uniqueness competitor weak derivative — φ : ℝ → ℝ | typing | Global extension of a source C¹ compactly supported test function. |
| uniqueness competitor weak derivative — ContDiff ℝ 1 φ | source | The source defines weak derivatives using C¹ tests. |
| uniqueness competitor weak derivative — HasCompactSupport φ | source | Compact support of the test. |
| uniqueness competitor weak derivative — tsupport φ ⊆ (0,1) | source | The support is compactly contained in the open interval, not merely compact in ambient space. |
| uniqueness competitor — weak solution identity for every test pair | source | The other function is a solution of the same variational equation, not an arbitrary competitor. |
| test of uniqueness competitor — w : ℝ → ℝ | typing | Total representative of a Sobolev function on the interval. |
| test of uniqueness competitor — w' : ℝ → ℝ | typing | Total representative of its L² weak derivative. |
| test of uniqueness competitor — ContinuousOn w [0,1] | standing | The canonical continuous representative of a one-dimensional H¹ function. |
| test of uniqueness competitor — w 0 = 0 | source | Zero left trace in H¹₀. |
| test of uniqueness competitor — w 1 = 0 | source | Zero right trace in H¹₀. |
| test of uniqueness competitor — MemLp w 2 | source | The L² part of the source H¹ membership. |
| test of uniqueness competitor — MemLp w' 2 | source | The L² weak-derivative part of H¹ membership. |
| test of uniqueness competitor — weak derivative identity | source | The defining distributional identity for the weak derivative. |
| test of uniqueness competitor weak derivative — φ : ℝ → ℝ | typing | Global extension of a source C¹ compactly supported test function. |
| test of uniqueness competitor weak derivative — ContDiff ℝ 1 φ | source | The source defines weak derivatives using C¹ tests. |
| test of uniqueness competitor weak derivative — HasCompactSupport φ | source | Compact support of the test. |
| test of uniqueness competitor weak derivative — tsupport φ ⊆ (0,1) | source | The support is compactly contained in the open interval, not merely compact in ambient space. |
| x in pointwise uniqueness | source | Every point of the closed interval for the continuous representatives. |
| x ∈ [0,1] in pointwise uniqueness | source | Equality on the interval including endpoint traces. |
| a.e. x in derivative uniqueness | standing | Equality of weak derivatives is equality almost everywhere. |
| integral dummy x, occurrence 1 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 2 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 3 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 4 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 5 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 6 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 7 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 8 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 9 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 10 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 11 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 12 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 13 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 14 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 15 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 16 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 17 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 18 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |

## Source versus note and note versus Lean

The source citation is exact: Proposition 8.15, printed p. 221, is the homogeneous Dirichlet existence, uniqueness and minimization statement. The bibliography entry `brezisFunctionalAnalysisSobolev2010` points to the 2011 Springer book found locally; the key's suffix is not the edition year. The note preserves all three conclusions. The variational identity is required for every admissible pair, not just for a single selected witness; the minimization uses the same pair u,u′ and the correct factor 1/2, positive derivative and mass squares, and negative forcing term. The nested uniqueness hypothesis is the weak equation for the competitor v against every admissible w. Its conclusion is pointwise equality of u and v on [0,1] and a.e. equality of u′ and v′; it never asserts equality of arbitrary exterior extensions or pointwise equality of derivative representatives.

Witness dependence: u and u′ are chosen after f and before all test/competitor pairs, so they may depend on f (with operator and interval fixed), but not on a test. The continuous representative on [0,1] and weak derivative class are unique; exterior values and null-set derivative values need not be unique. This is exactly the source's Sobolev uniqueness, with no arbitrary choice entering its mathematical content. No estimate constant is existentially supplied. The only numerical division is the fixed nonzero denominator 2.

## Shared representation, vacuity and junk-value checks

The source uses H¹ and H¹₀ as a.e. classes. The inline pairs characterize exactly these spaces on (0,1): an L² function with an L² distributional derivative has an absolutely continuous representative; conversely its integration-by-parts identity gives the distributional derivative. Specifying continuity on [0,1] chooses the unique continuous representative, and endpoint values are its traces. Weak derivatives remain a.e. objects, so arbitrary modifications on null sets do not affect any identity. Every such pair can be extended arbitrarily outside [0,1], imposing no exterior condition. `MemLp` includes a.e. strong measurability; it is not merely a finite formal norm. The redundant L² requirement on a continuous function over the compact interval is already part of the source H¹ membership and removes no case.

The source C¹ compactly supported tests are exactly global `ContDiff ℝ 1` functions with compact support contained in (0,1): zero extension across the boundary is C¹ since the support stays away from the endpoints. Both `HasCompactSupport` and `tsupport φ ⊆ Set.Ioo 0 1` are present at every occurrence, so the known compact-support trap is avoided. The derivative `deriv φ` has a genuine value because of that regularity. All displayed integral products are integrable by L²×L²→L¹, or bounded continuous factors times an L² function on this finite-measure interval. Endpoint changes do not affect the interval integral: Lebesgue restriction to (0,1) and to the interval-integral carrier (0,1] agree. Neither the weak derivative identities nor the PDE identities can hold merely through nonintegrable-integral fallback zeros.

The zero data and zero functions give a concrete nonempty example of the hypotheses/test class; smooth compactly supported functions give many nonzero tests. There is no assumption of a conclusion in a hidden project structure. These are real scalar results; no vector-space completeness, L∞ dual identification, or weak compactness from L¹ boundedness is invoked. The inline signatures are long but each clause has the standard Sobolev meaning explained above. They state the named existence/regularity/maximum assertions themselves, not a substitute proof lemma.

## Mechanical warnings and scope of verification

`python3 -B tools/mfg.py coherence` completed with exit 0: 671 notes, 0 problems. Its only note-specific warnings concerned unrelated GPSM15/GPSM16 open tasks; the generic missing-upstream-note count did not identify this statement as a problem. There was no warning for this note and no zero-argument Prop-valued definition warning in its closure. Inspection agrees: the signature uses only Mathlib definitions, with no project bundle fields or hidden proposition assumptions. I compared the actual production signature with its independent challenge signature; they are textually identical. I did not infer fidelity merely from the generated note or from a green build, and did not rebuild or record an audit.

Verdict: PASS — Existence, variational characterization, energy minimization and the correct representative-level uniqueness faithfully express Proposition 8.15.
