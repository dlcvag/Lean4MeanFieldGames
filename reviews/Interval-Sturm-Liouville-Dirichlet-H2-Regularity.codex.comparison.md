# Fidelity audit: Interval-Sturm-Liouville-Dirichlet-H2-Regularity

## Source premises reconstructed first

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations (2011), local literature/books/foundations/Brezis2011.pdf in the main checkout. The bibliography key brezisFunctionalAnalysisSobolev2010 actually records year 2011, consistently with this PDF. Chapter 8 uses real functions on the open interval I=(0,1), Lebesgue measure, H¹=W¹,², and weak derivatives tested against every C¹ function compactly supported inside I (p. 202). Theorem 8.2 and Remarks 5–6 (p. 204) select the unique continuous representative on the closed interval. Theorem 8.12 identifies H¹₀ by its zero endpoint traces. H² requires both the function and its first weak derivative in H¹. Equations with L² data are almost everywhere equations. Classical solutions are C² on the closed interval; values outside that interval have no significance.

Example 2, pp. 223–224, equations (18)–(19): for every p∈C¹([0,1]), q∈C([0,1]), positive α with p≥α, nonnegative q, and f∈L²(I), the unique H¹₀ weak solution is H². The source argument first gives pu′∈H¹, then u′=(1/p)(pu′)∈H¹ by the product rule. The equation holds almost everywhere. No extra regularity of f is assumed. All H¹₀ test functions are quantified.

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
| hf : MemLp f 2 on I | source |
| u : ℝ → ℝ (given weak solution) | source |
| u' : ℝ → ℝ (given weak derivative) | standing |
| hu : MemLp u 2 on I | standing |
| hu' : MemLp u' 2 on I | standing |
| hu_weak: weak derivative identity ∫u φ′ = −∫u' φ | standing |
| hu_weak: φ : ℝ → ℝ (universally quantified) | standing |
| hu_weak: ContDiff ℝ 1 φ | standing |
| hu_weak: HasCompactSupport φ | standing |
| hu_weak: tsupport φ ⊆ Ioo 0 1 | standing |
| hu_sol : weak differential equation for every admissible (v,v′) | source |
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
| Dropping q≥0 and zero traces of u: generalization justified below | ruled (plan.md section 14) |
| existential u₁′ : ℝ → ℝ | standing |
| existential flux′ : ℝ → ℝ | standing |
| existential u″ : ℝ → ℝ | standing |
| ContinuousOn u₁′ [0,1] | standing |
| u′=u₁′ almost everywhere on I | standing |
| replacement first derivative: weak derivative identity ∫u φ′ = −∫u₁′ φ | standing |
| replacement first derivative: φ : ℝ → ℝ (universally quantified) | standing |
| replacement first derivative: ContDiff ℝ 1 φ | standing |
| replacement first derivative: HasCompactSupport φ | standing |
| replacement first derivative: tsupport φ ⊆ Ioo 0 1 | standing |
| MemLp (p*u₁′) 2 on I | standing |
| MemLp flux′ 2 on I | standing |
| flux derivative: weak derivative identity ∫p*u₁′ φ′ = −∫flux′ φ | standing |
| flux derivative: φ : ℝ → ℝ (universally quantified) | standing |
| flux derivative: ContDiff ℝ 1 φ | standing |
| flux derivative: HasCompactSupport φ | standing |
| flux derivative: tsupport φ ⊆ Ioo 0 1 | standing |
| −flux′+q*u=f almost everywhere on I | source |
| MemLp u₁′ 2 on I | standing |
| MemLp u″ 2 on I | standing |
| second derivative: weak derivative identity ∫u₁′ φ′ = −∫u″ φ | standing |
| second derivative: φ : ℝ → ℝ (universally quantified) | standing |
| second derivative: ContDiff ℝ 1 φ | standing |
| second derivative: HasCompactSupport φ | standing |
| second derivative: tsupport φ ⊆ Ioo 0 1 | standing |
| −(p′*u₁′+p*u″)+q*u=f almost everywhere on I | source |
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
| Lambda dummy binder, occurrence 1 in signature order | typing |
| Lambda dummy binder, occurrence 2 in signature order | typing |
| Lambda dummy binder, occurrence 3 in signature order | typing |

## Source against note; note against Lean

The note matches every part of the Lean output: the continuous representative u₁′ agrees with the given u′ a.e.; it is still a weak derivative of u; the flux p*u₁′ has an L² weak derivative flux′; and u₁′ itself has an L² weak derivative u″. The flux equation and expanded differential equation both hold a.e. The new representative is not disconnected from the original data. The witnesses may depend on p,q,f,u,u′ and the ellipticity bound; they are chosen before the arbitrary φ tests. They cannot depend on φ. No estimate constant is asserted.

The ambient real line is a representation of interval data, not a demand that the book's functions were originally defined away from the interval. Every C¹ function on [0,1] extends to C¹(ℝ): use the endpoint tangent lines on the two complementary half-lines. Every C² function extends to C²(ℝ) by its endpoint quadratic Taylor polynomials. Values and all needed derivatives match at the joins. Conversely restriction recovers the book's function. In particular no source coefficient or classical solution is excluded, and equality is only asserted on [0,1]. For a C¹ coefficient, the derivative of any two C¹ extensions agrees at the endpoints by the one-sided derivative limits; all flux derivatives in the conclusion are therefore independent of the extension. Positivity is required only on [0,1], so the linear extension need not stay positive elsewhere. The table classifies the differentiability condition as the source C¹/C² condition under this explicit, surjective representation; merely saying “deriv is global” would not suffice. No ruling that restricts the source's coefficient class is being presumed.

The omitted nonnegativity of q and omitted boundary traces of u are a genuine strengthening of the regularity clause. It remains on the concrete Euclidean interval and serves arbitrary weak solutions, the setting and reuse allowed by plan.md section 14. Here is my independent proof sketch: compactly supported C¹ tests in hu_sol imply D(pu′)=qu−f in distributions. Since q is bounded, qu−f∈L²; p is bounded too, so pu′∈L² and hence pu′∈H¹. Its continuous representative J exists. On [0,1], 1/p is C¹ with derivative −p′/p² bounded because p≥α>0. The Sobolev product rule gives J/p∈H¹ and weak derivative (qu−f)/p−Jp′/p²∈L². Choose u₁′=J/p, flux′=qu−f, and this last derivative as u″, extending off the interval arbitrarily. Then u₁′=u′ a.e. and both displayed equations follow. No boundary value of u or sign of q enters. This is regularity up to the boundary from a global L² estimate on the bounded interval, not just interior regularity with constants blowing up near the endpoints.

For a nonzero example not needing zero boundary values, use p=1, α=1, q=−1, u=1,u′=0,f=−1; choose u₁′=flux′=u″=0. This verifies the intended strengthening and its non-vacuity. It does not assert existence or uniqueness for negative q, which could fail. The H² membership is proved for the original Sobolev class, while continuity is asserted only for the newly chosen representative.

## Definitions, vacuity, junk values, readability and traps

These are theorems, not definition targets. No project-defined structure, bundle, predicate, or argument-free Prop occurs in any audited signature: the Sobolev conditions are written out. Thus there are no hidden structure fields to classify. For the inline Sobolev representation: body PASS (distributional integration by parts); carrier PASS (real functions restricted to the nonempty open interval); independence of representatives PASS (Lebesgue integrals and MemLp ignore null sets); characterization PASS (exactly W¹,², with H¹₀ characterized by zero traces); arbitrary-choice check PASS (endpoint values use the unique continuous representative, never an arbitrary representative). The H² version repeats the weak-derivative condition for the first derivative. Values outside the interval are immaterial. The statements do not select a solution with Classical.choose or a default value.

The test class is genuinely C¹_c((0,1)): both HasCompactSupport and tsupport φ ⊆ Ioo 0 1 occur at every occurrence. Conversely a source test function extends by zero to a global C¹ test. In particular the tests are not just the zero function: smooth bumps supported strictly inside (0,1) qualify. They determine the weak derivative uniquely almost everywhere. A prime on an independently bound function denotes a weak derivative only because the integral identity links it to the preceding function; this link is present everywhere it is needed.

MemLp at exponent 2 includes the required a.e. measurability. Products of two L² functions are L¹ by Cauchy–Schwarz; continuous coefficients and test functions (and their derivatives) are bounded on [0,1]. Thus every product, weighted square, and finite sum integrated here is integrable. The oriented interval 0..1 is in its positive orientation; its Ioc measure agrees with the restricted Ioo measure because singleton endpoints are null. There is no default-zero Bochner integral. All occurrences of deriv apply to a C¹ function, or to a C¹ derivative/flux of a C² function. No fderiv occurs. Where energy is present the only division in the signature is 1/2, with nonzero denominator 2; statements that have no energy have no division. In particular the notes' occasional claim “no division” in an energy statement overlooks this harmless literal.

The expanded signatures are long but readable as ordinary H¹, H¹₀ and H² assertions. There is no scalar-duality claim, vector-valued target, or L¹ weak compactness inference. No known trap of that kind is used.

## Mechanical evidence and scope

Ran `python3 tools/mfg.py coherence` without --write: exit 0, 1078 notes, 0 problems. It printed five unrelated paper-task warnings and a global count of 426 upstream declarations without notes, but no warning for this statement and no argument-free-Prop warning for it. Direct signature inspection also finds no local predicate that could hide a fixed claim. Both module contexts were inspected: no section variables silently add hypotheses to these targets. Each production signature was compared as text, from its theorem name through the final type before `:= by`, with the specified independent challenge: they are identical, including every binder, connective, exponent and endpoint. This is a fidelity review, not a new build or kernel-replay certificate. No audit/approve/review command or writing git command was run; no other system's comparison of these targets was used.

Verdict: PASS — The note and Lean faithfully express the source regularity argument, with the justified stronger scope described above and no hidden existence assumption.
