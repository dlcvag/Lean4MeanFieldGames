# Fidelity audit: Interval-Neumann-Inhomogeneous-Solution

## Source premises reconstructed first

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations (2011), local literature/books/foundations/Brezis2011.pdf in the main checkout. The bibliography key brezisFunctionalAnalysisSobolev2010 actually records year 2011, consistently with this PDF. Chapter 8 uses real functions on the open interval I=(0,1), Lebesgue measure, H¹=W¹,², and weak derivatives tested against every C¹ function compactly supported inside I (p. 202). Theorem 8.2 and Remarks 5–6 (p. 204) select the unique continuous representative on the closed interval. Theorem 8.12 identifies H¹₀ by its zero endpoint traces. H² requires both the function and its first weak derivative in H¹. Equations with L² data are almost everywhere equations. Classical solutions are C² on the closed interval; values outside that interval have no significance.

Proposition 8.18, p. 226: for every f∈L²(I) and every α,β∈ℝ, exactly one u∈H²(I) solves −u″+u=f almost everywhere with u′(0)=α,u′(1)=β. The weak identity for every v∈H¹ is ∫u′v′+∫uv=∫fv−αv(0)+βv(1). The minimizing energy adds αv(0)−βv(1). Continuous f yields C² regularity. Dependence is on f,α,β; no compatibility restriction.

## Binder and hypothesis inventory

Here I=(0,1); L² and a.e. use volume.restrict I. Output binders and their qualifying conditions are also listed, to make the witness and uniqueness scopes explicit. “Standing” includes the source definitions of Sobolev membership, compactly supported tests and continuous representatives.

| Binder or hypothesis | Classification |
|---|---|
| f : ℝ → ℝ (forcing) | source |
| α : ℝ (left boundary datum) | source |
| β : ℝ (right boundary datum) | source |
| hf : MemLp f 2 on I | source |
| existential u : ℝ → ℝ | source |
| existential u' : ℝ → ℝ | standing |
| existential u'' : ℝ → ℝ | standing |
| solution: ContinuousOn u [0,1] | standing |
| solution: ContinuousOn u' [0,1] | standing |
| solution: u'(0)=α | source |
| solution: u'(1)=β | source |
| solution: MemLp u 2 on I | standing |
| solution: MemLp u' 2 on I | standing |
| solution: MemLp u'' 2 on I | standing |
| solution first derivative: weak derivative identity ∫u φ′ = −∫u' φ | standing |
| solution first derivative: φ : ℝ → ℝ (universally quantified) | standing |
| solution first derivative: ContDiff ℝ 1 φ | standing |
| solution first derivative: HasCompactSupport φ | standing |
| solution first derivative: tsupport φ ⊆ Ioo 0 1 | standing |
| solution second derivative: weak derivative identity ∫u' φ′ = −∫u'' φ | standing |
| solution second derivative: φ : ℝ → ℝ (universally quantified) | standing |
| solution second derivative: ContDiff ℝ 1 φ | standing |
| solution second derivative: HasCompactSupport φ | standing |
| solution second derivative: tsupport φ ⊆ Ioo 0 1 | standing |
| solution: −u″+u=f almost everywhere on I | source |
| weak equation and energy competitor: v : ℝ → ℝ | source |
| weak equation and energy competitor: v' : ℝ → ℝ (weak derivative) | standing |
| weak equation and energy competitor: ContinuousOn v [0,1] | standing |
| weak equation and energy competitor: MemLp v 2 on I | standing |
| weak equation and energy competitor: MemLp v' 2 on I | standing |
| weak equation and energy competitor: weak derivative identity ∫v φ′ = −∫v' φ | standing |
| weak equation and energy competitor: φ : ℝ → ℝ (universally quantified) | standing |
| weak equation and energy competitor: ContDiff ℝ 1 φ | standing |
| weak equation and energy competitor: HasCompactSupport φ | standing |
| weak equation and energy competitor: tsupport φ ⊆ Ioo 0 1 | standing |
| uniqueness competitor: v : ℝ → ℝ | source |
| uniqueness competitor: v' : ℝ → ℝ | standing |
| uniqueness competitor: v'' : ℝ → ℝ | standing |
| uniqueness competitor: ContinuousOn v [0,1] | standing |
| uniqueness competitor: ContinuousOn v' [0,1] | standing |
| uniqueness competitor: v'(0)=α | source |
| uniqueness competitor: v'(1)=β | source |
| uniqueness competitor: MemLp v 2 on I | standing |
| uniqueness competitor: MemLp v' 2 on I | standing |
| uniqueness competitor: MemLp v'' 2 on I | standing |
| competitor first derivative: weak derivative identity ∫v φ′ = −∫v' φ | standing |
| competitor first derivative: φ : ℝ → ℝ (universally quantified) | standing |
| competitor first derivative: ContDiff ℝ 1 φ | standing |
| competitor first derivative: HasCompactSupport φ | standing |
| competitor first derivative: tsupport φ ⊆ Ioo 0 1 | standing |
| competitor second derivative: weak derivative identity ∫v' φ′ = −∫v'' φ | standing |
| competitor second derivative: φ : ℝ → ℝ (universally quantified) | standing |
| competitor second derivative: ContDiff ℝ 1 φ | standing |
| competitor second derivative: HasCompactSupport φ | standing |
| competitor second derivative: tsupport φ ⊆ Ioo 0 1 | standing |
| uniqueness competitor: −v″+v=f almost everywhere on I | source |
| pointwise uniqueness of value: x : ℝ | source |
| pointwise uniqueness of value: x ∈ Icc 0 1 | standing |
| pointwise uniqueness of first derivative: x : ℝ | source |
| pointwise uniqueness of first derivative: x ∈ Icc 0 1 | standing |
| Integral dummy binder x : ℝ, occurrence 1 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 2 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 3 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 4 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 5 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 6 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 7 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 8 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 9 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 10 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 11 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 12 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 13 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 14 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 15 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 16 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 17 in signature order | typing |
| Lambda dummy binder, occurrence 1 in signature order | typing |
| Lambda dummy binder, occurrence 2 in signature order | typing |

## Source against note; note against Lean

The note and Lean include the full H² existence, strong a.e. equation, boundary conditions, weak formulation, quadratic minimization, and uniqueness clauses of Proposition 8.18. Its additional continuous-forcing C² clause is separately formalized by Interval-Neumann-Classical-Regularity. Both weak derivative links are present: u′ is the derivative of u, and u″ of u′. Endpoint conditions apply to the continuous u′. Uniqueness tests every competing H² triple and concludes equality of u and u′ on the closed interval and of u″ almost everywhere; no meaningless global uniqueness is claimed. The solution triple depends on f,α,β, not on any later test pair or competitor. The second derivative is determined only up to null sets, as it should be. There is no unspecified constant.

The weak equation has −αv(0)+βv(1); the energy has +αv(0)−βv(1). These signs are opposite because energy is quadratic form minus the forcing functional. ContinuousOn v is essential here for interpreting its endpoint evaluations and entails no Sobolev restriction by Theorem 8.2. There is no zero-trace condition on v. For a nonzero example choose u=x, u′=1,u″=0,f=x,α=β=1. A constant test yields ∫u=∫f−α+β, which checks the sign independently. In general the +u term accommodates arbitrary f,α,β; the mean-zero compatibility restriction of the pure Neumann Laplacian would be an erroneous extra hypothesis, and is absent.

The data f=0 and zero boundary fluxes with the zero solution witness non-vacuity as well. Inhomogeneous energy minimization follows by the same expansion, with the linear boundary terms cancelling through the weak identity.

## Definitions, vacuity, junk values, readability and traps

These are theorems, not definition targets. No project-defined structure, bundle, predicate, or argument-free Prop occurs in any audited signature: the Sobolev conditions are written out. Thus there are no hidden structure fields to classify. For the inline Sobolev representation: body PASS (distributional integration by parts); carrier PASS (real functions restricted to the nonempty open interval); independence of representatives PASS (Lebesgue integrals and MemLp ignore null sets); characterization PASS (exactly W¹,², with H¹₀ characterized by zero traces); arbitrary-choice check PASS (endpoint values use the unique continuous representative, never an arbitrary representative). The H² version repeats the weak-derivative condition for the first derivative. Values outside the interval are immaterial. The statements do not select a solution with Classical.choose or a default value.

The test class is genuinely C¹_c((0,1)): both HasCompactSupport and tsupport φ ⊆ Ioo 0 1 occur at every occurrence. Conversely a source test function extends by zero to a global C¹ test. In particular the tests are not just the zero function: smooth bumps supported strictly inside (0,1) qualify. They determine the weak derivative uniquely almost everywhere. A prime on an independently bound function denotes a weak derivative only because the integral identity links it to the preceding function; this link is present everywhere it is needed.

MemLp at exponent 2 includes the required a.e. measurability. Products of two L² functions are L¹ by Cauchy–Schwarz; continuous coefficients and test functions (and their derivatives) are bounded on [0,1]. Thus every product, weighted square, and finite sum integrated here is integrable. The oriented interval 0..1 is in its positive orientation; its Ioc measure agrees with the restricted Ioo measure because singleton endpoints are null. There is no default-zero Bochner integral. All occurrences of deriv apply to a C¹ function, or to a C¹ derivative/flux of a C² function. No fderiv occurs. Where energy is present the only division in the signature is 1/2, with nonzero denominator 2; statements that have no energy have no division. In particular the notes' occasional claim “no division” in an energy statement overlooks this harmless literal.

The expanded signatures are long but readable as ordinary H¹, H¹₀ and H² assertions. There is no scalar-duality claim, vector-valued target, or L¹ weak compactness inference. No known trap of that kind is used.

## Mechanical evidence and scope

Ran `python3 tools/mfg.py coherence` without --write: exit 0, 1078 notes, 0 problems. It printed five unrelated paper-task warnings and a global count of 426 upstream declarations without notes, but no warning for this statement and no argument-free-Prop warning for it. Direct signature inspection also finds no local predicate that could hide a fixed claim. Both module contexts were inspected: no section variables silently add hypotheses to these targets. Each production signature was compared as text, from its theorem name through the final type before `:= by`, with the specified independent challenge: they are identical, including every binder, connective, exponent and endpoint. This is a fidelity review, not a new build or kernel-replay certificate. No audit/approve/review command or writing git command was run; no other system's comparison of these targets was used.

Verdict: PASS — The stated source clause, note and Lean agree under the explicitly justified interval representations; no excess hypothesis or weak substitute target was found.
