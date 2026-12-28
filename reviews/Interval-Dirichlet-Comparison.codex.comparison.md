# Fidelity audit: Interval-Dirichlet-Comparison

## Source premises reconstructed first

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations (2011), local literature/books/foundations/Brezis2011.pdf in the main checkout. The bibliography key brezisFunctionalAnalysisSobolev2010 actually records year 2011, consistently with this PDF. Chapter 8 uses real functions on the open interval I=(0,1), Lebesgue measure, H¹=W¹,², and weak derivatives tested against every C¹ function compactly supported inside I (p. 202). Theorem 8.2 and Remarks 5–6 (p. 204) select the unique continuous representative on the closed interval. Theorem 8.12 identifies H¹₀ by its zero endpoint traces. H² requires both the function and its first weak derivative in H¹. Equations with L² data are almost everywhere equations. Classical solutions are C² on the closed interval; values outside that interval have no significance.

Section 8.5, Theorem 8.19 and Corollary 8.20(i), pp. 229–230: for every f∈L²(I) and H² Dirichlet solution u with endpoint data α,β, u lies between min(α,β,ess inf f) and max(α,β,ess sup f). In particular nonnegative forcing and endpoint data imply nonnegative u. Applied to the difference of two solutions, ordered forcing almost everywhere and ordered endpoint data imply ordered solutions everywhere on the interval. No continuity of the forcing is required. Supremum and infimum are essential, possibly infinite.

## Binder and hypothesis inventory

Here I=(0,1); L² and a.e. use volume.restrict I. Output binders and their qualifying conditions are also listed, to make the witness and uniqueness scopes explicit. “Standing” includes the source definitions of Sobolev membership, compactly supported tests and continuous representatives.

| Binder or hypothesis | Classification |
|---|---|
| f : ℝ → ℝ (forcing) | source |
| α : ℝ (left boundary datum) | source |
| β : ℝ (right boundary datum) | source |
| hf : MemLp f 2 on I | source |
| u : ℝ → ℝ (given solution) | source |
| u' : ℝ → ℝ (given weak derivative) | standing |
| hu_cont : ContinuousOn u [0,1] | standing |
| hu0 : u(0)=α | source |
| hu1 : u(1)=β | source |
| hu : MemLp u 2 on I | standing |
| hu' : MemLp u' 2 on I | standing |
| hu_weak: weak derivative identity ∫u φ′ = −∫u' φ | standing |
| hu_weak: φ : ℝ → ℝ (universally quantified) | standing |
| hu_weak: ContDiff ℝ 1 φ | standing |
| hu_weak: HasCompactSupport φ | standing |
| hu_weak: tsupport φ ⊆ Ioo 0 1 | standing |
| hu_sol : weak equation for every H¹₀ test | source |
| hu_sol test: v : ℝ → ℝ | source |
| hu_sol test: v' : ℝ → ℝ (weak derivative) | standing |
| hu_sol test: ContinuousOn v [0,1] | standing |
| hu_sol test: v(0)=0 | source |
| hu_sol test: v(1)=0 | source |
| hu_sol test: MemLp v 2 on I | standing |
| hu_sol test: MemLp v' 2 on I | standing |
| hu_sol test: weak derivative identity ∫v φ′ = −∫v' φ | standing |
| hu_sol test: φ : ℝ → ℝ (universally quantified) | standing |
| hu_sol test: ContDiff ℝ 1 φ | standing |
| hu_sol test: HasCompactSupport φ | standing |
| hu_sol test: tsupport φ ⊆ Ioo 0 1 | standing |
| positivity: 0≤α | source |
| positivity: 0≤β | source |
| positivity: 0≤f almost everywhere on I | source |
| positivity conclusion: x : ℝ | source |
| positivity conclusion: x ∈ Icc 0 1 | standing |
| stability: M : ℝ | source |
| stability: α=0 | source |
| stability: β=0 | source |
| stability: abs(f)≤M almost everywhere on I | source |
| stability conclusion: x : ℝ | source |
| stability conclusion: x ∈ Icc 0 1 | standing |
| homogeneous equation: f=0 almost everywhere on I | source |
| boundary bound conclusion: x : ℝ | source |
| boundary bound conclusion: x ∈ Icc 0 1 | standing |
| Integral dummy binder x : ℝ, occurrence 1 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 2 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 3 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 4 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 5 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 6 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 7 in signature order | typing |
| A.e. dummy binder x : ℝ, occurrence 1 in signature order | typing |
| A.e. dummy binder x : ℝ, occurrence 2 in signature order | typing |
| A.e. dummy binder x : ℝ, occurrence 3 in signature order | typing |

## Source against note; note against Lean

The weak H¹ formulation in the note is equivalent to the source's H² solution hypothesis: compactly supported tests give D(u′)=u−f∈L², hence u∈H²; conversely an H² solution gives the weak equation by integration by parts with H¹₀ tests. Continuity fixes the representative and endpoint traces. Thus no extra smoothness hypothesis is smuggled into the maximum principle and no spurious weak solution is admitted. No solution is existentially chosen here; the conclusions apply to every given solution with the listed data.

This target is the three explicit assertions of Corollary 8.20, not merely a two-solution comparison slogan. The note retains positivity, the sharp homogeneous-Dirichlet L∞ estimate, and the boundary bound for zero forcing. In clause (ii), quantifying over every M with abs(f)≤M a.e. is equivalent to the source norm inequality: an L∞ function admits its norm as such a bound, and that norm is at most any other such M. Continuity turns an essential bound on u into a bound at every point of [0,1]. For M<0 the premise is impossible on a positive-measure interval; that harmless branch does not weaken the nonnegative-M cases. Clause (iii) has max(abs α,abs β), the correct two-point boundary sup norm. There is no free or data-dependent loss factor; the stability constant is exactly 1.

For clause (i), u=f=1, u′=0,α=β=1 is nonzero and positive. For clause (ii), u=x(1−x),u′=1−2x,f=2+x(1−x),α=β=0, M=9/4 supplies a nonzero example. For clause (iii), u=exp(x),u′=exp(x),f=0,α=1,β=exp(1) supplies a nonzero solution and the sharp endpoint bound. The all-zero data also satisfy all assumptions. The preliminary source reconstruction mentioned the two-solution consequence; inspection of the actual note confirms that its stated scope is all three parts of Corollary 8.20, including the norm parts, which were separately checked on printed p. 230.

## Definitions, vacuity, junk values, readability and traps

These are theorems, not definition targets. No project-defined structure, bundle, predicate, or argument-free Prop occurs in any audited signature: the Sobolev conditions are written out. Thus there are no hidden structure fields to classify. For the inline Sobolev representation: body PASS (distributional integration by parts); carrier PASS (real functions restricted to the nonempty open interval); independence of representatives PASS (Lebesgue integrals and MemLp ignore null sets); characterization PASS (exactly W¹,², with H¹₀ characterized by zero traces); arbitrary-choice check PASS (endpoint values use the unique continuous representative, never an arbitrary representative). The H² version repeats the weak-derivative condition for the first derivative. Values outside the interval are immaterial. The statements do not select a solution with Classical.choose or a default value.

The test class is genuinely C¹_c((0,1)): both HasCompactSupport and tsupport φ ⊆ Ioo 0 1 occur at every occurrence. Conversely a source test function extends by zero to a global C¹ test. In particular the tests are not just the zero function: smooth bumps supported strictly inside (0,1) qualify. They determine the weak derivative uniquely almost everywhere. A prime on an independently bound function denotes a weak derivative only because the integral identity links it to the preceding function; this link is present everywhere it is needed.

MemLp at exponent 2 includes the required a.e. measurability. Products of two L² functions are L¹ by Cauchy–Schwarz; continuous coefficients and test functions (and their derivatives) are bounded on [0,1]. Thus every product, weighted square, and finite sum integrated here is integrable. The oriented interval 0..1 is in its positive orientation; its Ioc measure agrees with the restricted Ioo measure because singleton endpoints are null. There is no default-zero Bochner integral. All occurrences of deriv apply to a C¹ function, or to a C¹ derivative/flux of a C² function. No fderiv occurs. Where energy is present the only division in the signature is 1/2, with nonzero denominator 2; statements that have no energy have no division. In particular the notes' occasional claim “no division” in an energy statement overlooks this harmless literal.

The expanded signatures are long but readable as ordinary H¹, H¹₀ and H² assertions. There is no scalar-duality claim, vector-valued target, or L¹ weak compactness inference. No known trap of that kind is used.

## Mechanical evidence and scope

Ran `python3 tools/mfg.py coherence` without --write: exit 0, 1078 notes, 0 problems. It printed five unrelated paper-task warnings and a global count of 426 upstream declarations without notes, but no warning for this statement and no argument-free-Prop warning for it. Direct signature inspection also finds no local predicate that could hide a fixed claim. Both module contexts were inspected: no section variables silently add hypotheses to these targets. Each production signature was compared as text, from its theorem name through the final type before `:= by`, with the specified independent challenge: they are identical, including every binder, connective, exponent and endpoint. This is a fidelity review, not a new build or kernel-replay certificate. No audit/approve/review command or writing git command was run; no other system's comparison of these targets was used.

Verdict: PASS — The stated source clause, note and Lean agree under the explicitly justified interval representations; no excess hypothesis or weak substitute target was found.
