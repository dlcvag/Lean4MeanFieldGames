# Fidelity audit: Interval-Sturm-Liouville-Dirichlet-Weak-Solution

## Source premises reconstructed first

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations (2011), local literature/books/foundations/Brezis2011.pdf in the main checkout. The bibliography key brezisFunctionalAnalysisSobolev2010 actually records year 2011, consistently with this PDF. Chapter 8 uses real functions on the open interval I=(0,1), Lebesgue measure, H¹=W¹,², and weak derivatives tested against every C¹ function compactly supported inside I (p. 202). Theorem 8.2 and Remarks 5–6 (p. 204) select the unique continuous representative on the closed interval. Theorem 8.12 identifies H¹₀ by its zero endpoint traces. H² requires both the function and its first weak derivative in H¹. Equations with L² data are almost everywhere equations. Classical solutions are C² on the closed interval; values outside that interval have no significance.

Example 2, pp. 223–224: for every p∈C¹([0,1]), q∈C([0,1]), p≥α>0 and q≥0, and every f∈L²(I), exactly one u∈H¹₀ satisfies ∫pu′v′+∫quv=∫fv for every v∈H¹₀. It also minimizes (1/2)∫(pv′²+qv²)−∫fv. Poincaré supplies coercivity even when q=0. The subsequent H² and C² assertions are separate regularity clauses. No drift term is part of this statement.

## Binder and hypothesis inventory

Here I=(0,1); L² and a.e. use volume.restrict I. Output binders and their qualifying conditions are also listed, to make the witness and uniqueness scopes explicit. “Standing” includes the source definitions of Sobolev membership, compactly supported tests and continuous representatives.

| Binder or hypothesis | Classification |
|---|---|
| p : ℝ → ℝ (coefficient, represented by a C¹ extension) | source |
| q : ℝ → ℝ (potential) | source |
| f : ℝ → ℝ (forcing) | source |
| α : ℝ (uniform ellipticity bound) | source |
| hα : 0 < α | source |
| hp : ContDiff ℝ 1 p (C¹ interval data represented by extension; see proof below) | source |
| hp_coer : ∀ x∈[0,1], α ≤ p(x) | source |
| hp_coer: x : ℝ | source |
| hp_coer: x ∈ Icc 0 1 | standing |
| hq : ContinuousOn q [0,1] | source |
| hq_nonneg : ∀ x∈[0,1], 0 ≤ q(x) | source |
| hq_nonneg: x : ℝ | source |
| hq_nonneg: x ∈ Icc 0 1 | standing |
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

The note gives the entire weak existence, uniqueness and minimization clause, with both the weak equation and energy inequality quantified over every admissible pair. In uniqueness the competitor must solve the equation against every independent pair (w,w′), not only against itself. Equality of continuous values on [0,1] and a.e. equality of weak derivatives are exactly Sobolev uniqueness. The solution u and its weak derivative may depend on the forcing, p and q; α certifies coercivity but does not change the unique solution on I. They are chosen before, and cannot depend on, the arbitrary competitor or its test functions. There is no free estimate constant. Expanding the quadratic energy at v=u+h gives E(v)−E(u)=½B(h,h), because the cross term is cancelled by the weak equation. Thus the sign, factor 1/2 and quantifier order give the actual Dirichlet principle, not an unrelated lower bound.

The ambient real line is a representation of interval data, not a demand that the book's functions were originally defined away from the interval. Every C¹ function on [0,1] extends to C¹(ℝ): use the endpoint tangent lines on the two complementary half-lines. Every C² function extends to C²(ℝ) by its endpoint quadratic Taylor polynomials. Values and all needed derivatives match at the joins. Conversely restriction recovers the book's function. In particular no source coefficient or classical solution is excluded, and equality is only asserted on [0,1]. For a C¹ coefficient, the derivative of any two C¹ extensions agrees at the endpoints by the one-sided derivative limits; all flux derivatives in the conclusion are therefore independent of the extension. Positivity is required only on [0,1], so the linear extension need not stay positive elsewhere. The table classifies the differentiability condition as the source C¹/C² condition under this explicit, surjective representation; merely saying “deriv is global” would not suffice. No ruling that restricts the source's coefficient class is being presumed.

This audit concerns equations (18)–(19), not the subsequent drift equation (20); the note explicitly distinguishes them. H² and classical regularity are separate named targets in this audit batch. Splitting these identifiable source clauses does not weaken this weak-solution theorem. The bounds p≥α and q≥0 on the closed interval follow from the source's open-interval inequalities and continuity. q=0 is allowed: Poincaré and α>0 still yield coercivity. A concrete nonzero admissible solution is p=1, q=0, α=1, u=x(1−x), u′=1−2x, f=2; the zero forcing gives the zero solution as well.

## Definitions, vacuity, junk values, readability and traps

These are theorems, not definition targets. No project-defined structure, bundle, predicate, or argument-free Prop occurs in any audited signature: the Sobolev conditions are written out. Thus there are no hidden structure fields to classify. For the inline Sobolev representation: body PASS (distributional integration by parts); carrier PASS (real functions restricted to the nonempty open interval); independence of representatives PASS (Lebesgue integrals and MemLp ignore null sets); characterization PASS (exactly W¹,², with H¹₀ characterized by zero traces); arbitrary-choice check PASS (endpoint values use the unique continuous representative, never an arbitrary representative). The H² version repeats the weak-derivative condition for the first derivative. Values outside the interval are immaterial. The statements do not select a solution with Classical.choose or a default value.

The test class is genuinely C¹_c((0,1)): both HasCompactSupport and tsupport φ ⊆ Ioo 0 1 occur at every occurrence. Conversely a source test function extends by zero to a global C¹ test. In particular the tests are not just the zero function: smooth bumps supported strictly inside (0,1) qualify. They determine the weak derivative uniquely almost everywhere. A prime on an independently bound function denotes a weak derivative only because the integral identity links it to the preceding function; this link is present everywhere it is needed.

MemLp at exponent 2 includes the required a.e. measurability. Products of two L² functions are L¹ by Cauchy–Schwarz; continuous coefficients and test functions (and their derivatives) are bounded on [0,1]. Thus every product, weighted square, and finite sum integrated here is integrable. The oriented interval 0..1 is in its positive orientation; its Ioc measure agrees with the restricted Ioo measure because singleton endpoints are null. There is no default-zero Bochner integral. All occurrences of deriv apply to a C¹ function, or to a C¹ derivative/flux of a C² function. No fderiv occurs. Where energy is present the only division in the signature is 1/2, with nonzero denominator 2; statements that have no energy have no division. In particular the notes' occasional claim “no division” in an energy statement overlooks this harmless literal.

The expanded signatures are long but readable as ordinary H¹, H¹₀ and H² assertions. There is no scalar-duality claim, vector-valued target, or L¹ weak compactness inference. No known trap of that kind is used.

## Mechanical evidence and scope

Ran `python3 tools/mfg.py coherence` without --write: exit 0, 1078 notes, 0 problems. It printed five unrelated paper-task warnings and a global count of 426 upstream declarations without notes, but no warning for this statement and no argument-free-Prop warning for it. Direct signature inspection also finds no local predicate that could hide a fixed claim. Both module contexts were inspected: no section variables silently add hypotheses to these targets. Each production signature was compared as text, from its theorem name through the final type before `:= by`, with the specified independent challenge: they are identical, including every binder, connective, exponent and endpoint. This is a fidelity review, not a new build or kernel-replay certificate. No audit/approve/review command or writing git command was run; no other system's comparison of these targets was used.

Verdict: PASS — The stated source clause, note and Lean agree under the explicitly justified interval representations; no excess hypothesis or weak substitute target was found.
