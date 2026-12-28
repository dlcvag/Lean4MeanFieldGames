# Fidelity audit: Interval-Dirichlet-Classical-Regularity

## Source premises reconstructed first

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations (2011), local literature/books/foundations/Brezis2011.pdf in the main checkout. The bibliography key brezisFunctionalAnalysisSobolev2010 actually records year 2011, consistently with this PDF. Chapter 8 uses real functions on the open interval I=(0,1), Lebesgue measure, H¹=W¹,², and weak derivatives tested against every C¹ function compactly supported inside I (p. 202). Theorem 8.2 and Remarks 5–6 (p. 204) select the unique continuous representative on the closed interval. Theorem 8.12 identifies H¹₀ by its zero endpoint traces. H² requires both the function and its first weak derivative in H¹. Equations with L² data are almost everywhere equations. Classical solutions are C² on the closed interval; values outside that interval have no significance.

Section 8.4, pp. 221–222, Steps A–D following Proposition 8.15: for every f∈L²(I), the homogeneous Dirichlet weak solution exists uniquely in H¹₀ and is H². If f is continuous on [0,1], it is C² there and satisfies −u″+u=f with u(0)=u(1)=0. Every classical solution is weak, so uniqueness follows. Proposition 8.16 additionally permits arbitrary endpoint data α,β. Classical uniqueness is on the interval, not on all of ℝ.

## Binder and hypothesis inventory

Here I=(0,1); L² and a.e. use volume.restrict I. Output binders and their qualifying conditions are also listed, to make the witness and uniqueness scopes explicit. “Standing” includes the source definitions of Sobolev membership, compactly supported tests and continuous representatives.

| Binder or hypothesis | Classification |
|---|---|
| f : ℝ → ℝ (forcing) | source |
| α : ℝ (left boundary datum) | source |
| β : ℝ (right boundary datum) | source |
| hf : ContinuousOn f [0,1] | source |
| existential u : ℝ → ℝ | source |
| solution: ContDiff ℝ 2 u (C² extension representation) | source |
| solution: u 0 = α | source |
| solution: u 1 = β | source |
| solution: pointwise differential equation on [0,1] | source |
| solution equation: x : ℝ | source |
| solution equation: x ∈ Icc 0 1 | standing |
| weak compatibility test: v : ℝ → ℝ | source |
| weak compatibility test: v' : ℝ → ℝ (weak derivative) | standing |
| weak compatibility test: ContinuousOn v [0,1] | standing |
| weak compatibility test: v(0)=0 | source |
| weak compatibility test: v(1)=0 | source |
| weak compatibility test: MemLp v 2 on I | standing |
| weak compatibility test: MemLp v' 2 on I | standing |
| weak compatibility test: weak derivative identity ∫v φ′ = −∫v' φ | standing |
| weak compatibility test: φ : ℝ → ℝ (universally quantified) | standing |
| weak compatibility test: ContDiff ℝ 1 φ | standing |
| weak compatibility test: HasCompactSupport φ | standing |
| weak compatibility test: tsupport φ ⊆ Ioo 0 1 | standing |
| uniqueness competitor: w : ℝ → ℝ | source |
| uniqueness competitor: ContDiff ℝ 2 w (C² extension representation) | source |
| uniqueness competitor: w 0 = α | source |
| uniqueness competitor: w 1 = β | source |
| uniqueness competitor: satisfies the pointwise differential equation | source |
| competitor equation: x : ℝ | source |
| competitor equation: x ∈ Icc 0 1 | standing |
| pointwise uniqueness conclusion: x : ℝ | source |
| pointwise uniqueness conclusion: x ∈ Icc 0 1 | standing |
| Integral dummy binder x : ℝ, occurrence 1 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 2 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 3 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 4 in signature order | typing |
| Integral dummy binder x : ℝ, occurrence 5 in signature order | typing |

## Source against note; note against Lean

The note precisely states existence, weak compatibility, and interval uniqueness of the classical solution for continuous forcing. This is the classical clause of the cited source, not a claim to reproduce its L² theory in the same declaration. The Lean conclusion retains all three assertions, with the solution chosen before the weak test or uniqueness competitor. u may depend on f,α,β; it cannot depend on v,v′ or w. No uniform estimate constant is asserted. The weak identity has all H¹₀ tests; their zero endpoints eliminate the boundary term even for nonzero boundary values of u.

The ambient real line is a representation of interval data, not a demand that the book's functions were originally defined away from the interval. Every C¹ function on [0,1] extends to C¹(ℝ): use the endpoint tangent lines on the two complementary half-lines. Every C² function extends to C²(ℝ) by its endpoint quadratic Taylor polynomials. Values and all needed derivatives match at the joins. Conversely restriction recovers the book's function. In particular no source coefficient or classical solution is excluded, and equality is only asserted on [0,1]. For a C¹ coefficient, the derivative of any two C¹ extensions agrees at the endpoints by the one-sided derivative limits; all flux derivatives in the conclusion are therefore independent of the extension. Positivity is required only on [0,1], so the linear extension need not stay positive elsewhere. The table classifies the differentiability condition as the source C¹/C² condition under this explicit, surjective representation; merely saying “deriv is global” would not suffice. No ruling that restricts the source's coefficient class is being presumed.

Every classical solution restricts to H² and satisfies the weak identity by integration by parts. Conversely uniqueness of the weak solution identifies its continuous representative with the constructed classical solution. Thus the existence formulation really supplies regularity of the weak solution, not merely a second unrelated solution. The fixed forcing needs continuity only on [0,1]; its off-interval values are unused. The pointwise equation also holds at endpoints by continuity of its terms.

Example: u(x)=x, f(x)=x, α=0,β=1 is a nonzero solution. Arbitrary α,β are retained, unlike a homogeneous-only specialization. The note's “Restricted case” paragraph correctly warns that this declaration alone does not prove all of Proposition 8.16. Its indicator-forcing example is not a counterexample to this target: the title and statement explicitly identify the continuous-forcing classical clause. It would be wrong to advertise this as the entire L² existence/minimization proposition, but that is not its stated target.

## Owner's comments

2026-11-28: “Re-audit”. I treated the request as requiring a fresh source-to-note-to-Lean comparison, without credit from an earlier audit. The current theorem quantifies over arbitrary α and β, includes weak compatibility, and states uniqueness only on [0,1]. I explicitly checked the global-C² representation by the quadratic extension argument above, the genuine derivative conditions at endpoints, the complete H¹₀ test class, and the scope of the continuous-forcing clause. The comment provides no additional mathematical objection to resolve.

## Definitions, vacuity, junk values, readability and traps

These are theorems, not definition targets. No project-defined structure, bundle, predicate, or argument-free Prop occurs in any audited signature: the Sobolev conditions are written out. Thus there are no hidden structure fields to classify. For the inline Sobolev representation: body PASS (distributional integration by parts); carrier PASS (real functions restricted to the nonempty open interval); independence of representatives PASS (Lebesgue integrals and MemLp ignore null sets); characterization PASS (exactly W¹,², with H¹₀ characterized by zero traces); arbitrary-choice check PASS (endpoint values use the unique continuous representative, never an arbitrary representative). The H² version repeats the weak-derivative condition for the first derivative. Values outside the interval are immaterial. The statements do not select a solution with Classical.choose or a default value.

The test class is genuinely C¹_c((0,1)): both HasCompactSupport and tsupport φ ⊆ Ioo 0 1 occur at every occurrence. Conversely a source test function extends by zero to a global C¹ test. In particular the tests are not just the zero function: smooth bumps supported strictly inside (0,1) qualify. They determine the weak derivative uniquely almost everywhere. A prime on an independently bound function denotes a weak derivative only because the integral identity links it to the preceding function; this link is present everywhere it is needed.

MemLp at exponent 2 includes the required a.e. measurability. Products of two L² functions are L¹ by Cauchy–Schwarz; continuous coefficients and test functions (and their derivatives) are bounded on [0,1]. Thus every product, weighted square, and finite sum integrated here is integrable. The oriented interval 0..1 is in its positive orientation; its Ioc measure agrees with the restricted Ioo measure because singleton endpoints are null. There is no default-zero Bochner integral. All occurrences of deriv apply to a C¹ function, or to a C¹ derivative/flux of a C² function. No fderiv occurs. Where energy is present the only division in the signature is 1/2, with nonzero denominator 2; statements that have no energy have no division. In particular the notes' occasional claim “no division” in an energy statement overlooks this harmless literal.

The expanded signatures are long but readable as ordinary H¹, H¹₀ and H² assertions. There is no scalar-duality claim, vector-valued target, or L¹ weak compactness inference. No known trap of that kind is used.

## Mechanical evidence and scope

Ran `python3 tools/mfg.py coherence` without --write: exit 0, 1078 notes, 0 problems. It printed five unrelated paper-task warnings and a global count of 426 upstream declarations without notes, but no warning for this statement and no argument-free-Prop warning for it. Direct signature inspection also finds no local predicate that could hide a fixed claim. Both module contexts were inspected: no section variables silently add hypotheses to these targets. Each production signature was compared as text, from its theorem name through the final type before `:= by`, with the specified independent challenge: they are identical, including every binder, connective, exponent and endpoint. This is a fidelity review, not a new build or kernel-replay certificate. No audit/approve/review command or writing git command was run; no other system's comparison of these targets was used.

Verdict: PASS — The stated source clause, note and Lean agree under the explicitly justified interval representations; no excess hypothesis or weak substitute target was found.
