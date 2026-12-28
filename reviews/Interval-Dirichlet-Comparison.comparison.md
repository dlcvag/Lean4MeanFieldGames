# Fidelity comparison: Interval-Dirichlet-Comparison

Auditor: codex (OpenAI family), 2026-11-21.

## Source premises recorded before reading the note statement or Lean

Source checked: Brezis (2011), §8.5 Corollary 8.20 following Theorem 8.19, printed p. 230 (local `literature/books/foundations/Brezis2011.pdf`). Standing conventions: I=(0,1), f in L²(I), u the real weak/H² Dirichlet solution with endpoint values α,β. (i) For nonnegative f a.e. and nonnegative boundary data, u≥0 on I. (ii) For zero endpoint data and f in L∞(I), the L∞ norm of u is at most the L∞ norm of f. Equivalently every nonnegative finite bound C for |f| a.e. bounds |u| pointwise. (iii) For f=0, |u| is bounded by max{|α|,|β|}. The coefficient in all estimates is exactly 1, independent of f,u and the boundary values. No compactness or weak-subsequence claim is involved.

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
| part (i): 0 ≤ α | source | Nonnegative left datum. |
| part (i): 0 ≤ β | source | Nonnegative right datum. |
| part (i): 0 ≤ f almost everywhere | source | Nonnegative forcing. |
| part (i): a.e. x for f | standing | Forcing is an a.e. L² datum. |
| part (i): x in the conclusion | source | Every point of the interval. |
| part (i): x ∈ [0,1] | source | Positivity including the endpoint traces. |
| part (ii): M : ℝ | source | An arbitrary essential bound on abs(f), equivalent to the source L∞ norm bound. |
| part (ii): α = 0 | source | Homogeneous left datum. |
| part (ii): β = 0 | source | Homogeneous right datum. |
| part (ii): abs(f) ≤ M almost everywhere | source | The asserted L∞ bound on the forcing. |
| part (ii): a.e. x for f | standing | Essential bound is with respect to Lebesgue measure. |
| part (ii): x in conclusion | source | Every point of the interval. |
| part (ii): x ∈ [0,1] | source | Pointwise form of the bound for the continuous representative. |
| part (iii): f = 0 almost everywhere | source | The homogeneous differential equation. |
| part (iii): a.e. x for f | standing | The L² datum is zero as an equivalence class. |
| part (iii): x in conclusion | source | Every point of the interval. |
| part (iii): x ∈ [0,1] | source | Boundary norm controls the closed interval. |
| integral dummy x, occurrence 1 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 2 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 3 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 4 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 5 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 6 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |
| integral dummy x, occurrence 7 | typing | Bound integration variable; occurrences counted in the challenge signature in reading order. |

## Source versus note and note versus Lean

The exact citation is Brezis Corollary 8.20, printed p. 230. All three parts appear in the note and in both formal signatures. The source's L∞ bound is expressed using every real M with abs(f)≤M a.e.; this is equivalent to the norm assertion, since bounded measurable f satisfies that inequality with M=its essential-supremum norm. Continuity converts an a.e. bound for u to the stated pointwise bound on [0,1]. If M<0, the premise is impossible because (0,1) has measure 1; permitting such M under implication does not remove any nonnegative bound or produce a false estimate. The third part has precisely max{abs(α),abs(β)}, not a signed boundary maximum. Vanishing f is correctly a.e., as the weak equation requires.

The H¹ weak formulation is equivalent to the source H²-solution setting: testing against compactly supported smooth functions gives u″=u−f in distributions, which lies in L², hence u∈H². No extra regularity premise is assumed. All three conclusions follow from the two-sided maximum theorem, with lower bound 0 for positivity, bounds ±M for the homogeneous-data estimate, and forcing bounds 0 for the boundary estimate. Thus there is no loss from using that weak form. The constant multiplying the forcing/boundary norm is fixed to 1 and independent of every datum. There are no existential constants or witnesses whose dependencies could weaken this statement.

The zero solution supplies a concrete instance of all three parts. Nonzero nonnegative constant data with matching endpoints show positivity is not an empty implication; the homogeneous equation also admits nonzero solutions, for example u(x)=cosh(x−1/2) with α=β=cosh(1/2), whose maximum is exactly the boundary value. The interval is nondegenerate and all integrals below are genuine. There is no division, real essSup default, or pointwise constraint on a null-set representative of f.

## Shared representation, vacuity and junk-value checks

The source uses H¹ and H¹₀ as a.e. classes. The inline pairs characterize exactly these spaces on (0,1): an L² function with an L² distributional derivative has an absolutely continuous representative; conversely its integration-by-parts identity gives the distributional derivative. Specifying continuity on [0,1] chooses the unique continuous representative, and endpoint values are its traces. Weak derivatives remain a.e. objects, so arbitrary modifications on null sets do not affect any identity. Every such pair can be extended arbitrarily outside [0,1], imposing no exterior condition. `MemLp` includes a.e. strong measurability; it is not merely a finite formal norm. The redundant L² requirement on a continuous function over the compact interval is already part of the source H¹ membership and removes no case.

The source C¹ compactly supported tests are exactly global `ContDiff ℝ 1` functions with compact support contained in (0,1): zero extension across the boundary is C¹ since the support stays away from the endpoints. Both `HasCompactSupport` and `tsupport φ ⊆ Set.Ioo 0 1` are present at every occurrence, so the known compact-support trap is avoided. The derivative `deriv φ` has a genuine value because of that regularity. All displayed integral products are integrable by L²×L²→L¹, or bounded continuous factors times an L² function on this finite-measure interval. Endpoint changes do not affect the interval integral: Lebesgue restriction to (0,1) and to the interval-integral carrier (0,1] agree. Neither the weak derivative identities nor the PDE identities can hold merely through nonintegrable-integral fallback zeros.

The zero data and zero functions give a concrete nonempty example of the hypotheses/test class; smooth compactly supported functions give many nonzero tests. There is no assumption of a conclusion in a hidden project structure. These are real scalar results; no vector-space completeness, L∞ dual identification, or weak compactness from L¹ boundedness is invoked. The inline signatures are long but each clause has the standard Sobolev meaning explained above. They state the named existence/regularity/maximum assertions themselves, not a substitute proof lemma.

## Mechanical warnings and scope of verification

`python3 -B tools/mfg.py coherence` completed with exit 0: 671 notes, 0 problems. Its only note-specific warnings concerned unrelated GPSM15/GPSM16 open tasks; the generic missing-upstream-note count did not identify this statement as a problem. There was no warning for this note and no zero-argument Prop-valued definition warning in its closure. Inspection agrees: the signature uses only Mathlib definitions, with no project bundle fields or hidden proposition assumptions. I compared the actual production signature with its independent challenge signature; they are textually identical. I did not infer fidelity merely from the generated note or from a green build, and did not rebuild or record an audit.

Verdict: PASS — The source estimates, all quantifiers and the weak Sobolev representation agree with the note and actual formal statements.
