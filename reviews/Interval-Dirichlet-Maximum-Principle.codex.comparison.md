# Fidelity audit: Interval-Dirichlet-Maximum-Principle

## Source premises reconstructed first

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations (2011), local literature/books/foundations/Brezis2011.pdf in the main checkout. The bibliography key brezisFunctionalAnalysisSobolev2010 actually records year 2011, consistently with this PDF. Chapter 8 uses real functions on the open interval I=(0,1), Lebesgue measure, H¹=W¹,², and weak derivatives tested against every C¹ function compactly supported inside I (p. 202). Theorem 8.2 and Remarks 5–6 (p. 204) select the unique continuous representative on the closed interval. Theorem 8.12 identifies H¹₀ by its zero endpoint traces. H² requires both the function and its first weak derivative in H¹. Equations with L² data are almost everywhere equations. Classical solutions are C² on the closed interval; values outside that interval have no significance.

Theorem 8.19, pp. 229–230: for every f∈L²(I), every α,β∈ℝ and its H² Dirichlet solution u, min(α,β,ess inf f)≤u(x)≤max(α,β,ess sup f) for all x∈I, extending to endpoints by continuity. For each real upper bound M on f almost everywhere, u≤max(α,β,M), and similarly every real lower bound m gives min(α,β,m)≤u. The essential extrema may be infinite, in which case the corresponding inequality is automatic. Corollary 8.20 gives positivity and norm consequences.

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
| upper bound: M : ℝ | source |
| upper bound: f≤M almost everywhere on I | source |
| upper conclusion: x : ℝ | source |
| upper conclusion: x ∈ Icc 0 1 | standing |
| lower bound: m : ℝ | source |
| lower bound: m≤f almost everywhere on I | source |
| lower conclusion: x : ℝ | source |
| lower conclusion: x ∈ Icc 0 1 | standing |
| Integral dummy binder x : ℝ, occurrence 1 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 2 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 3 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 4 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 5 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 6 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 7 in signature order | typing |
| A.e. dummy binder x : ℝ, occurrence 1 in signature order | typing |
| A.e. dummy binder x : ℝ, occurrence 2 in signature order | typing |

## Source against note; note against Lean

The weak H¹ formulation in the note is equivalent to the source's H² solution hypothesis: compactly supported tests give D(u′)=u−f∈L², hence u∈H²; conversely an H² solution gives the weak equation by integration by parts with H¹₀ tests. Continuity fixes the representative and endpoint traces. Thus no extra smoothness hypothesis is smuggled into the maximum principle and no spurious weak solution is admitted. No solution is existentially chosen here; the conclusions apply to every given solution with the listed data.

The two independent universal bounds M and m exactly encode the extended essential sup and inf. If the essential supremum is finite, f≤ess sup f a.e. and it can be used as M; alternatively take upper bounds decreasing to it. If it is +∞, the source's upper inequality is automatic, just as the Lean implication has no real upper-bound instance. Apply the same reasoning to −f for the lower bound. Since f is real a.e. on a positive-measure interval, essential sup=−∞ and essential inf=+∞ cannot create missing cases. The nesting max α (max β M) and min α (min β m) has the right association and values; no extra zero is inserted. Each bound is uniform in x and depends only on the boundary data and the corresponding forcing bound. It does not depend on an arbitrarily chosen proof or on x.

For a sign-sensitive nonzero example take u=f=−1, u′=0, α=β=−1, and M=m=−1: both bounds are sharp at −1. The zero solution is another witness. Unbounded f on one side makes only that side's assertion automatic, precisely as in the source; it does not make the whole theorem vacuous. No real-valued essSup or essInf is used, so their empty/unbounded fallback cannot corrupt the result.

## Definitions, vacuity, junk values, readability and traps

These are theorems, not definition targets. No project-defined structure, bundle, predicate, or argument-free Prop occurs in any audited signature: the Sobolev conditions are written out. Thus there are no hidden structure fields to classify. For the inline Sobolev representation: body PASS (distributional integration by parts); carrier PASS (real functions restricted to the nonempty open interval); independence of representatives PASS (Lebesgue integrals and MemLp ignore null sets); characterization PASS (exactly W¹,², with H¹₀ characterized by zero traces); arbitrary-choice check PASS (endpoint values use the unique continuous representative, never an arbitrary representative). The H² version repeats the weak-derivative condition for the first derivative. Values outside the interval are immaterial. The statements do not select a solution with Classical.choose or a default value.

The test class is genuinely C¹_c((0,1)): both HasCompactSupport and tsupport φ ⊆ Ioo 0 1 occur at every occurrence. Conversely a source test function extends by zero to a global C¹ test. In particular the tests are not just the zero function: smooth bumps supported strictly inside (0,1) qualify. They determine the weak derivative uniquely almost everywhere. A prime on an independently bound function denotes a weak derivative only because the integral identity links it to the preceding function; this link is present everywhere it is needed.

MemLp at exponent 2 includes the required a.e. measurability. Products of two L² functions are L¹ by Cauchy–Schwarz; continuous coefficients and test functions (and their derivatives) are bounded on [0,1]. Thus every product, weighted square, and finite sum integrated here is integrable. The oriented interval 0..1 is in its positive orientation; its Ioc measure agrees with the restricted Ioo measure because singleton endpoints are null. There is no default-zero Bochner integral. All occurrences of deriv apply to a C¹ function, or to a C¹ derivative/flux of a C² function. No fderiv occurs. Where energy is present the only division in the signature is 1/2, with nonzero denominator 2; statements that have no energy have no division. In particular the notes' occasional claim “no division” in an energy statement overlooks this harmless literal.

The expanded signatures are long but readable as ordinary H¹, H¹₀ and H² assertions. There is no scalar-duality claim, vector-valued target, or L¹ weak compactness inference. No known trap of that kind is used.

## Mechanical evidence and scope

Ran `python3 tools/mfg.py coherence` without --write: exit 0, 1078 notes, 0 problems. It printed five unrelated paper-task warnings and a global count of 426 upstream declarations without notes, but no warning for this statement and no argument-free-Prop warning for it. Direct signature inspection also finds no local predicate that could hide a fixed claim. Both module contexts were inspected: no section variables silently add hypotheses to these targets. Each production signature was compared as text, from its theorem name through the final type before `:= by`, with the specified independent challenge: they are identical, including every binder, connective, exponent and endpoint. This is a fidelity review, not a new build or kernel-replay certificate. No audit/approve/review command or writing git command was run; no other system's comparison of these targets was used.

Verdict: PASS — The stated source clause, note and Lean agree under the explicitly justified interval representations; no excess hypothesis or weak substitute target was found.
