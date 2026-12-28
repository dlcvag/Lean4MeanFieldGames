# Fidelity comparison

Auditor: codex (OpenAI). Date: 2026-11-24.

## Source premises, recorded before the note body and Lean

I first inspected only the note's source metadata, checked the bibliography key
`brezisFunctionalAnalysisSobolev2010` against the local 2011 Brezis book, and read
`literature/books/foundations/Brezis2011.pdf`, Chapter 8, §§8.4–8.5. This section
was written before opening this note's body, its Lean, or its challenge. No other
system's comparison or audit test fixture was read.

The standing setting here is the real scalar interval I=(0,1), Lebesgue measure,
Sobolev functions identified almost everywhere, and boundary values of their
continuous representatives. H² functions have C¹ representatives on the closed
interval, so derivative traces make sense. H¹₀ imposes zero value traces, not zero
derivative traces. All data below are universally quantified; solution witnesses
may depend on the data, and the variational identity quantifies over every test
function in the stated Sobolev space.

Brezis §8.4 Example 2, pp. 223–224, assumes p∈C¹([0,1]),
q∈C([0,1]), f∈L²(I), and a number α>0 such that p(x)≥α for every
x∈I. With q≥0, there exists exactly one u∈H¹₀(I) satisfying
∫p u′v′+∫q uv=∫fv for every v∈H¹₀(I). This solution minimizes
(1/2)∫(p(v′)²+qv²)−∫fv. It belongs to H²(I), since the flux
p u′ is H¹ and division by the positive C¹ coefficient preserves H¹.
If additionally f∈C([0,1]), then u∈C²([0,1]) and
−(p u′)′+qu=f pointwise, with u(0)=u(1)=0. The later discussion
adds a drift r, which is a distinct problem; it is not silently assumed here.

## Binder and hypothesis table

Here μ = volume.restrict (0,1). Repeated quantifiers are distinguished by their
clause. No project bundle is hidden behind these expanded hypotheses.

| Binder or hypothesis | Classification | Source or explanation |
|---|---|---|
| `p : ℝ → ℝ` | source | Source coefficient or forcing; only its interval restriction enters the PDE. |
| `q : ℝ → ℝ` | source | Source coefficient or forcing; only its interval restriction enters the PDE. |
| `f : ℝ → ℝ` | source | Source coefficient or forcing; only its interval restriction enters the PDE. |
| `α : ℝ` | source | Uniform positive ellipticity lower bound. |
| `hα : 0 < α` | source | Strict positive lower bound, explicitly in Example 2. |
| `hp : ContDiff ℝ 1 p` | source | Representation of source C¹([0,1]) by a global C¹ extension; the explicit extension argument below proves no interval data are lost. |
| `hp_coer : ∀ x ∈ [0,1], α ≤ p x` | source | Source interior bound extends to the endpoints by continuity. |
| hp_coer: `x : ℝ` | source | Arbitrary point for the stated pointwise assertion. |
| hp_coer: `x ∈ [0,1]` | source | The closed interval, including both endpoint traces. |
| `hq : ContinuousOn q [0,1]` | source | Source q∈C(cl I). |
| `hf : MemLp f 2 μ` | source | Source f∈L²(I). |
| `u : ℝ → ℝ` | source | Given H¹ weak solution and its derivative; no boundary or sign condition is needed in the local regularity argument. |
| `u' : ℝ → ℝ` | source | Given H¹ weak solution and its derivative; no boundary or sign condition is needed in the local regularity argument. |
| `hu : MemLp u 2 μ` | source | Value part of H¹ membership. |
| `hu' : MemLp u' 2 μ` | source | Weak derivative part of H¹ membership. |
| hu_weak: weak derivative identity | source | Explicit definition of u' as the weak derivative of u; Brezis §8.2, p. 202. |
| `hu_weak.φ : ℝ → ℝ` | source | Arbitrary test function in the source weak derivative definition. |
| hu_weak: `ContDiff ℝ 1 φ` | source | C¹ test regularity; zero extension of a compactly supported interior test is globally C¹. |
| hu_weak: `HasCompactSupport φ` | source | Compact support required by C¹_c(I). |
| hu_weak: `tsupport φ ⊆ (0,1)` | source | Support stays inside the open interval, not merely compact in the ambient space. |
| `hu_sol` | source | Equation (19), used on H¹₀ tests; the source regularity argument uses precisely this identity. |
| `hu_sol.v : ℝ → ℝ` | source | Arbitrary H¹ test or competitor value representative. |
| `hu_sol.v' : ℝ → ℝ` | source | Its weak derivative representative. |
| hu_sol: `ContinuousOn v [0,1]` | standing | Brezis Theorem 8.2 and Remark 5, p. 204: continuous representative convention for traces. |
| hu_sol: `v 0 = 0` | source | Left H¹₀ trace. |
| hu_sol: `v 1 = 0` | source | Right H¹₀ trace. |
| hu_sol: `MemLp v 2 μ` | source | Value belongs to L²(I). |
| hu_sol: `MemLp v' 2 μ` | source | Weak derivative belongs to L²(I). |
| hu_sol.weak: weak derivative identity | source | Explicit definition of v' as the weak derivative of v; Brezis §8.2, p. 202. |
| `hu_sol.weak.φ : ℝ → ℝ` | source | Arbitrary test function in the source weak derivative definition. |
| hu_sol.weak: `ContDiff ℝ 1 φ` | source | C¹ test regularity; zero extension of a compactly supported interior test is globally C¹. |
| hu_sol.weak: `HasCompactSupport φ` | source | Compact support required by C¹_c(I). |
| hu_sol.weak: `tsupport φ ⊆ (0,1)` | source | Support stays inside the open interval, not merely compact in the ambient space. |
| `Existential u₁' : ℝ → ℝ` | source | Representative/weak derivative witnessing the source flux and H² regularity. |
| `Existential flux' : ℝ → ℝ` | source | Representative/weak derivative witnessing the source flux and H² regularity. |
| `Existential u'' : ℝ → ℝ` | source | Representative/weak derivative witnessing the source flux and H² regularity. |
| `Conclusion.u derivative.φ : ℝ → ℝ` | source | Arbitrary test function in the source weak derivative definition. |
| Conclusion.u derivative: `ContDiff ℝ 1 φ` | source | C¹ test regularity; zero extension of a compactly supported interior test is globally C¹. |
| Conclusion.u derivative: `HasCompactSupport φ` | source | Compact support required by C¹_c(I). |
| Conclusion.u derivative: `tsupport φ ⊆ (0,1)` | source | Support stays inside the open interval, not merely compact in the ambient space. |
| `Conclusion.flux derivative.φ : ℝ → ℝ` | source | Arbitrary test function in the source weak derivative definition. |
| Conclusion.flux derivative: `ContDiff ℝ 1 φ` | source | C¹ test regularity; zero extension of a compactly supported interior test is globally C¹. |
| Conclusion.flux derivative: `HasCompactSupport φ` | source | Compact support required by C¹_c(I). |
| Conclusion.flux derivative: `tsupport φ ⊆ (0,1)` | source | Support stays inside the open interval, not merely compact in the ambient space. |
| `Conclusion.second derivative.φ : ℝ → ℝ` | source | Arbitrary test function in the source weak derivative definition. |
| Conclusion.second derivative: `ContDiff ℝ 1 φ` | source | C¹ test regularity; zero extension of a compactly supported interior test is globally C¹. |
| Conclusion.second derivative: `HasCompactSupport φ` | source | Compact support required by C¹_c(I). |
| Conclusion.second derivative: `tsupport φ ⊆ (0,1)` | source | Support stays inside the open interval, not merely compact in the ambient space. |
| Integral #1: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Integral #2: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Integral #3: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Integral #4: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Integral #5: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Integral #6: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Integral #7: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Integral #8: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Integral #9: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Integral #10: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Integral #11: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Integral #12: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Integral #13: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Lambda #1: bound `x : ℝ` | typing | Pointwise function-expression dummy variable, numbered by occurrence in the Lean signature. |
| Lambda #2: bound `x : ℝ` | typing | Pointwise function-expression dummy variable, numbered by occurrence in the Lean signature. |
| Lambda #3: bound `x : ℝ` | typing | Pointwise function-expression dummy variable, numbered by occurrence in the Lean signature. |

## Source conventions and mathematical equivalence

The global smooth representation is equivalent to the source interval data, rather
than an unmentioned analytic regularity restriction on that data. Explicitly, for
p∈C¹([0,1]), extend to x<0 by p(0)+p′(0)x, and to x>1 by
p(1)+p′(1)(x−1); the pieces and first derivatives match at 0 and 1.
This yields a global C¹ function with precisely the original values and one-sided
jets on [0,1]. Positivity is required only on [0,1]. For a C² solution on [0,1],
extend by the degree-two endpoint Taylor polynomials; the values, first derivatives
and second derivatives match, giving a global C² extension. Conversely restriction
of a global Cᵏ function gives the source Cᵏ function. Neither the PDE nor uniqueness
constrains exterior values. For derivative expressions at the endpoints, the matching
jets ensure the ordinary `deriv` is the source one-sided derivative. Thus uniqueness
among globally smooth extensions recovers uniqueness of every source interval
solution, not just a smaller solution set. The notes disclose this representation.

## Note against Lean and independent checks

I checked the production declaration in `lean/PDEBase/Elliptic/IntervalSturmLiouville.lean`
and the independent challenge in `Challenges/PDEBase/Elliptic/IntervalSturmLiouville.lean`.
Their signatures agree exactly after whitespace normalization. The note's Statement
matches those binders, inequalities, trace conditions and quantifier order. The
challenge imports Mathlib alone. There are no project-defined structures, bundles,
or fixed zero-argument propositions in the statement: all Sobolev conditions are
expanded explicitly. Proof-internal subspaces are not assumed in the signature.

All interval integrals are oriented from 0 to 1. Lebesgue measure gives endpoints
measure zero, so integrability on `(0,1)` is equivalent to the integrability needed
by the `0..1` interval integrals. Products of L² functions are in L¹ by Cauchy–Schwarz;
continuous coefficients and test derivatives are bounded on the compact interval.
Thus none of the weak identities, energies or PDE tests can hold merely because a
nonintegrable integral was assigned zero. Every `deriv φ` has an explicit global
C¹ hypothesis. No fderiv fallback is used. The only numeric division in the energy,
where present, is 1/2, with nonzero denominator.

Definition-body check: PASS. The inline weak derivative identity is exactly
Brezis §8.2's definition, including support inside the open interval.
Carrier/type check: PASS. Real functions with the listed L²/weak-derivative
conditions present the real interval Sobolev spaces.
Representative-independence check: PASS. Integrals and a.e. equations ignore null
changes; every evaluated boundary trace or pointwise solution is required to be
continuous on the closed interval. Two continuous representatives equal a.e. in
the interval agree everywhere on its closure.
Characterization check: PASS. These are full weak derivative and Sobolev tests,
not arbitrary predicates compatible with the intended space. Compactly supported
global C¹ tests are exactly zero extensions of C¹_c((0,1)).
Arbitrary-choice check: PASS. The public statement contains no `Classical.choose`,
conditional fallback or selected junk representative. Existence witnesses may be
nonunique outside the interval, where no equation or uniqueness is claimed.

The concrete one-dimensional, scalar setting is readable and is the source setting.
No Banach-valued assertion, L∞ dual identification, or L¹ weak compactness inference
occurs. `HasCompactSupport` is accompanied by `tsupport φ ⊆ (0,1)` at every occurrence,
which closes the compact-support trap. The exponent 2 belongs to the source H¹/H²
problem; this is not a finite-p Sobolev theorem silently dropping p=∞.

Mechanical warnings: the read-only `python3 tools/mfg.py coherence` run inspected by
the coordinating auditor reported no warning for this statement and no fixed
zero-argument Prop warning. Its two reported failures concern stale generated
book and status editions, and its three unrelated warnings concern GPSM tasks;
none is a warning about these signatures. No build, audit-record
command, approval command, or git write was run for this comparison.

## Source against note, witnesses and nonvacuity

The note accurately exposes the regularity step in Example 2. It drops q≥0 and the
solution's Dirichlet traces, explaining that these were needed for existence, not
for this regularity implication. This true strengthening stays in the concrete
Euclidean interval setting permitted by plan.md §14. No restricting binder is
introduced. Here is my independent proof sketch of the strengthened assertion:
compact tests in hu_sol show J=p u′ has weak derivative F=qu−f∈L². Hence J∈H¹ and
has a continuous representative on [0,1]. Multiplication by 1/p, whose value and
derivative are bounded on [0,1], gives U′=J/p∈H¹, agreeing a.e. with u′. Its weak
derivative is U″=F/p−Jp′/p²∈L². Thus flux′=F and
−(p′U′+pU″)+qu=f a.e. Neither positivity of q nor boundary data for u were used.
This is global H² on the finite interval, not merely interior H²_loc, because p⁻¹,
p′,q are bounded on its closure and all data are globally L² there.

The three witnesses U′,flux′,u″ may depend on all given p,q,f,u,u′,α; their a.e.
classes are forced by the two weak derivative identities. No pointwise uniqueness
of the arbitrary L² second derivative or exterior extension is asserted. All tests
come after choosing the witnesses. Division by p is only in the proof sketch and
is protected by p≥α>0; the public statement contains no division by p.
Nonvacuity beyond the existence theorem's q≥0 setting: p≡1, α=1, q≡−1, u≡1,
u′≡0 and f≡−1 satisfy the full weak equation, with flux′=u″=0.

Verdict: PASS
The note, production declaration and challenge give actual H² regularity and both
flux and expanded equations. The disclosed removal of unnecessary existence
assumptions is justified by the proof sketch above.
