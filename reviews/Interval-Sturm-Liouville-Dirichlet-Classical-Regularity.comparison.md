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
| `hq_nonneg : ∀ x ∈ [0,1], 0 ≤ q x` | source | Source coercivity condition q≥0; endpoint values follow by continuity. |
| hq_nonneg: `x : ℝ` | source | Arbitrary point for the stated pointwise assertion. |
| hq_nonneg: `x ∈ [0,1]` | source | The closed interval, including both endpoint traces. |
| `hf : ContinuousOn f [0,1]` | source | Continuous forcing in the classical clause. |
| `Existential u : ℝ → ℝ` | source | Classical solution, chosen before all tests and all competing solutions. |
| Conclusion: `ContDiff ℝ 2 u` | source | Source C²([0,1]) solution represented by a C² extension; argument below. |
| PDE for u: `x : ℝ` | source | Arbitrary point for the stated pointwise assertion. |
| PDE for u: `x ∈ [0,1]` | source | The closed interval, including both endpoint traces. |
| `Weak compatibility.v : ℝ → ℝ` | source | Arbitrary H¹ test or competitor value representative. |
| `Weak compatibility.v' : ℝ → ℝ` | source | Its weak derivative representative. |
| Weak compatibility: `ContinuousOn v [0,1]` | standing | Brezis Theorem 8.2 and Remark 5, p. 204: continuous representative convention for traces. |
| Weak compatibility: `v 0 = 0` | source | Left H¹₀ trace. |
| Weak compatibility: `v 1 = 0` | source | Right H¹₀ trace. |
| Weak compatibility: `MemLp v 2 μ` | source | Value belongs to L²(I). |
| Weak compatibility: `MemLp v' 2 μ` | source | Weak derivative belongs to L²(I). |
| Weak compatibility.weak: weak derivative identity | source | Explicit definition of v' as the weak derivative of v; Brezis §8.2, p. 202. |
| `Weak compatibility.weak.φ : ℝ → ℝ` | source | Arbitrary test function in the source weak derivative definition. |
| Weak compatibility.weak: `ContDiff ℝ 1 φ` | source | C¹ test regularity; zero extension of a compactly supported interior test is globally C¹. |
| Weak compatibility.weak: `HasCompactSupport φ` | source | Compact support required by C¹_c(I). |
| Weak compatibility.weak: `tsupport φ ⊆ (0,1)` | source | Support stays inside the open interval, not merely compact in the ambient space. |
| `Uniqueness.w : ℝ → ℝ` | source | Arbitrary competing classical solution. |
| Uniqueness: `ContDiff ℝ 2 w` | source | Source C²([0,1]) competitor represented by a global C² extension; argument below. |
| Uniqueness: w 0 = 0 | source | The prescribed source boundary condition. |
| Uniqueness: w 1 = 0 | source | The prescribed source boundary condition. |
| Uniqueness: pointwise PDE for w | source | Competitor solves the same source equation with the same data. |
| PDE for w: `x : ℝ` | source | Arbitrary point for the stated pointwise assertion. |
| PDE for w: `x ∈ [0,1]` | source | The closed interval, including both endpoint traces. |
| Uniqueness equality: `x : ℝ` | source | Arbitrary point for the stated pointwise assertion. |
| Uniqueness equality: `x ∈ [0,1]` | source | The closed interval, including both endpoint traces. |
| Integral #1: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Integral #2: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Integral #3: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Integral #4: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Integral #5: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Lambda #1: bound `y : ℝ` | typing | Pointwise function-expression dummy variable, numbered by occurrence in the Lean signature. |
| Lambda #2: bound `y : ℝ` | typing | Pointwise function-expression dummy variable, numbered by occurrence in the Lean signature. |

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

This is the variable-coefficient Dirichlet classical-regularity clause. The source C² solution
and the note's global C² witness are equivalent by the extension argument above.
The note claims uniqueness only on [0,1], as required. The weak formulation is an
explicit compatibility assertion, not a substitute for the pointwise equation.
The solution may depend on p,q,f,α (the positive lower-bound witness), and is selected before all tests and
competitors. No estimate constant with narrower source dependency has been added.

Independent proof sketch: first obtain the weak H² solution. The flux J=p u′ has derivative qu−f, now continuous; hence J∈C¹ and u′=J/p∈C¹ because p is C¹ and bounded below. Thus u∈C².
Integration by parts gives the displayed weak identity. Applying weak uniqueness
to any C² competitor yields equality on the closed interval; extending endpoint
jets yields the global witnesses without changing the equation on that interval.
All derivatives of the witness and competitor are genuine classical derivatives,
including at 0 and 1, so no derivative fallback is possible.

Nonvacuity: p≡1, α=1, q≡0, u=x(1−x), f≡2 give a nonzero admissible classical solution with both value traces zero.

Verdict: PASS
The claimed classical solution, its endpoint equation, weak compatibility and
interval uniqueness are faithful to the source. The global-extension convention
is explicit and loses no source interval solution.
