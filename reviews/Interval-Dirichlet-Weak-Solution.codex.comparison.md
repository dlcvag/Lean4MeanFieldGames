# Fidelity audit: Interval-Dirichlet-Weak-Solution

## Source premises reconstructed first

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations (2011), local literature/books/foundations/Brezis2011.pdf in the main checkout. The bibliography key brezisFunctionalAnalysisSobolev2010 actually records year 2011, consistently with this PDF. Chapter 8 uses real functions on the open interval I=(0,1), Lebesgue measure, H¹=W¹,², and weak derivatives tested against every C¹ function compactly supported inside I (p. 202). Theorem 8.2 and Remarks 5–6 (p. 204) select the unique continuous representative on the closed interval. Theorem 8.12 identifies H¹₀ by its zero endpoint traces. H² requires both the function and its first weak derivative in H¹. Equations with L² data are almost everywhere equations. Classical solutions are C² on the closed interval; values outside that interval have no significance.

Proposition 8.15, p. 221: for every f∈L²(I), there is exactly one u∈H¹₀(I) satisfying ∫u′v′+∫uv=∫fv for every v∈H¹₀(I). It minimizes (1/2)∫(v′²+v²)−∫fv over that space. The subsequent pp. 221–222 show H² regularity and C² regularity for continuous f. No smoothness hypothesis on f is needed for weak existence, and uniqueness is of the Sobolev class (equivalently its continuous representative on [0,1]).

## Binder and hypothesis inventory

Here I=(0,1); L² and a.e. use volume.restrict I. Output binders and their qualifying conditions are also listed, to make the witness and uniqueness scopes explicit. “Standing” includes the source definitions of Sobolev membership, compactly supported tests and continuous representatives.

| Binder or hypothesis | Classification |
|---|---|
| f : ℝ → ℝ (forcing) | source |
| hf : MemLp f 2 on I | source |
| existential solution: u : ℝ → ℝ | source |
| existential solution: u' : ℝ → ℝ (weak derivative) | standing |
| existential solution: ContinuousOn u [0,1] | standing |
| existential solution: u(0)=0 | source |
| existential solution: u(1)=0 | source |
| existential solution: MemLp u 2 on I | standing |
| existential solution: MemLp u' 2 on I | standing |
| existential solution: weak derivative identity ∫u φ′ = −∫u' φ | standing |
| existential solution: φ : ℝ → ℝ (universally quantified) | standing |
| existential solution: ContDiff ℝ 1 φ | standing |
| existential solution: HasCompactSupport φ | standing |
| existential solution: tsupport φ ⊆ Ioo 0 1 | standing |
| weak equation and energy competitor: v : ℝ → ℝ | source |
| weak equation and energy competitor: v' : ℝ → ℝ (weak derivative) | standing |
| weak equation and energy competitor: ContinuousOn v [0,1] | standing |
| weak equation and energy competitor: v(0)=0 | source |
| weak equation and energy competitor: v(1)=0 | source |
| weak equation and energy competitor: MemLp v 2 on I | standing |
| weak equation and energy competitor: MemLp v' 2 on I | standing |
| weak equation and energy competitor: weak derivative identity ∫v φ′ = −∫v' φ | standing |
| weak equation and energy competitor: φ : ℝ → ℝ (universally quantified) | standing |
| weak equation and energy competitor: ContDiff ℝ 1 φ | standing |
| weak equation and energy competitor: HasCompactSupport φ | standing |
| weak equation and energy competitor: tsupport φ ⊆ Ioo 0 1 | standing |
| uniqueness competitor: v : ℝ → ℝ | source |
| uniqueness competitor: v' : ℝ → ℝ (weak derivative) | standing |
| uniqueness competitor: ContinuousOn v [0,1] | standing |
| uniqueness competitor: v(0)=0 | source |
| uniqueness competitor: v(1)=0 | source |
| uniqueness competitor: MemLp v 2 on I | standing |
| uniqueness competitor: MemLp v' 2 on I | standing |
| uniqueness competitor: weak derivative identity ∫v φ′ = −∫v' φ | standing |
| uniqueness competitor: φ : ℝ → ℝ (universally quantified) | standing |
| uniqueness competitor: ContDiff ℝ 1 φ | standing |
| uniqueness competitor: HasCompactSupport φ | standing |
| uniqueness competitor: tsupport φ ⊆ Ioo 0 1 | standing |
| uniqueness competitor: solves the weak equation for every admissible (w,w′) | source |
| test in competitor equation: w : ℝ → ℝ | source |
| test in competitor equation: w' : ℝ → ℝ (weak derivative) | standing |
| test in competitor equation: ContinuousOn w [0,1] | standing |
| test in competitor equation: w(0)=0 | source |
| test in competitor equation: w(1)=0 | source |
| test in competitor equation: MemLp w 2 on I | standing |
| test in competitor equation: MemLp w' 2 on I | standing |
| test in competitor equation: weak derivative identity ∫w φ′ = −∫w' φ | standing |
| test in competitor equation: φ : ℝ → ℝ (universally quantified) | standing |
| test in competitor equation: ContDiff ℝ 1 φ | standing |
| test in competitor equation: HasCompactSupport φ | standing |
| test in competitor equation: tsupport φ ⊆ Ioo 0 1 | standing |
| pointwise uniqueness conclusion: x : ℝ | source |
| pointwise uniqueness conclusion: x ∈ Icc 0 1 | standing |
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
| Integral dummy binder x : ℝ, occurrence 18 in signature order | typing |

## Source against note; note against Lean

The note gives the entire weak existence, uniqueness and minimization clause, with both the weak equation and energy inequality quantified over every admissible pair. In uniqueness the competitor must solve the equation against every independent pair (w,w′), not only against itself. Equality of continuous values on [0,1] and a.e. equality of weak derivatives are exactly Sobolev uniqueness. The solution u and its weak derivative may depend on the forcing. They are chosen before, and cannot depend on, the arbitrary competitor or its test functions. There is no free estimate constant. Expanding the quadratic energy at v=u+h gives E(v)−E(u)=½B(h,h), because the cross term is cancelled by the weak equation. Thus the sign, factor 1/2 and quantifier order give the actual Dirichlet principle, not an unrelated lower bound.

The source's subsequent H²/C² discussion is not the claim of this note: Proposition 8.15 itself is fully represented. For a nonzero check take u=x(1−x), u′=1−2x and f=2+x(1−x); this gives the zero endpoint traces and the weak equation. f=0,u=u′=0 also witnesses consistency. There is no compatibility condition or restriction to smooth forcing in the theorem.

## Definitions, vacuity, junk values, readability and traps

These are theorems, not definition targets. No project-defined structure, bundle, predicate, or argument-free Prop occurs in any audited signature: the Sobolev conditions are written out. Thus there are no hidden structure fields to classify. For the inline Sobolev representation: body PASS (distributional integration by parts); carrier PASS (real functions restricted to the nonempty open interval); independence of representatives PASS (Lebesgue integrals and MemLp ignore null sets); characterization PASS (exactly W¹,², with H¹₀ characterized by zero traces); arbitrary-choice check PASS (endpoint values use the unique continuous representative, never an arbitrary representative). The H² version repeats the weak-derivative condition for the first derivative. Values outside the interval are immaterial. The statements do not select a solution with Classical.choose or a default value.

The test class is genuinely C¹_c((0,1)): both HasCompactSupport and tsupport φ ⊆ Ioo 0 1 occur at every occurrence. Conversely a source test function extends by zero to a global C¹ test. In particular the tests are not just the zero function: smooth bumps supported strictly inside (0,1) qualify. They determine the weak derivative uniquely almost everywhere. A prime on an independently bound function denotes a weak derivative only because the integral identity links it to the preceding function; this link is present everywhere it is needed.

MemLp at exponent 2 includes the required a.e. measurability. Products of two L² functions are L¹ by Cauchy–Schwarz; continuous coefficients and test functions (and their derivatives) are bounded on [0,1]. Thus every product, weighted square, and finite sum integrated here is integrable. The oriented interval 0..1 is in its positive orientation; its Ioc measure agrees with the restricted Ioo measure because singleton endpoints are null. There is no default-zero Bochner integral. All occurrences of deriv apply to a C¹ function, or to a C¹ derivative/flux of a C² function. No fderiv occurs. Where energy is present the only division in the signature is 1/2, with nonzero denominator 2; statements that have no energy have no division. In particular the notes' occasional claim “no division” in an energy statement overlooks this harmless literal.

The expanded signatures are long but readable as ordinary H¹, H¹₀ and H² assertions. There is no scalar-duality claim, vector-valued target, or L¹ weak compactness inference. No known trap of that kind is used.

## Mechanical evidence and scope

Ran `python3 tools/mfg.py coherence` without --write: exit 0, 1078 notes, 0 problems. It printed five unrelated paper-task warnings and a global count of 426 upstream declarations without notes, but no warning for this statement and no argument-free-Prop warning for it. Direct signature inspection also finds no local predicate that could hide a fixed claim. Both module contexts were inspected: no section variables silently add hypotheses to these targets. Each production signature was compared as text, from its theorem name through the final type before `:= by`, with the specified independent challenge: they are identical, including every binder, connective, exponent and endpoint. This is a fidelity review, not a new build or kernel-replay certificate. No audit/approve/review command or writing git command was run; no other system's comparison of these targets was used.

Verdict: PASS — The stated source clause, note and Lean agree under the explicitly justified interval representations; no excess hypothesis or weak substitute target was found.
