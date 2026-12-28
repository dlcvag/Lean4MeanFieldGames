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
| `hf : MemLp f 2 μ` | source | Source f∈L²(I). |
| `Existential u : ℝ → ℝ` | source | Source weak solution and its weak derivative. |
| `Existential u' : ℝ → ℝ` | source | Source weak solution and its weak derivative. |
| `Conclusion.u weak derivative.φ : ℝ → ℝ` | source | Arbitrary test function in the source weak derivative definition. |
| Conclusion.u weak derivative: `ContDiff ℝ 1 φ` | source | C¹ test regularity; zero extension of a compactly supported interior test is globally C¹. |
| Conclusion.u weak derivative: `HasCompactSupport φ` | source | Compact support required by C¹_c(I). |
| Conclusion.u weak derivative: `tsupport φ ⊆ (0,1)` | source | Support stays inside the open interval, not merely compact in the ambient space. |
| `Variational identity and energy.v : ℝ → ℝ` | source | Arbitrary H¹ test or competitor value representative. |
| `Variational identity and energy.v' : ℝ → ℝ` | source | Its weak derivative representative. |
| Variational identity and energy: `ContinuousOn v [0,1]` | standing | Brezis Theorem 8.2 and Remark 5, p. 204: continuous representative convention for traces. |
| Variational identity and energy: `v 0 = 0` | source | Left H¹₀ trace. |
| Variational identity and energy: `v 1 = 0` | source | Right H¹₀ trace. |
| Variational identity and energy: `MemLp v 2 μ` | source | Value belongs to L²(I). |
| Variational identity and energy: `MemLp v' 2 μ` | source | Weak derivative belongs to L²(I). |
| Variational identity and energy.weak: weak derivative identity | source | Explicit definition of v' as the weak derivative of v; Brezis §8.2, p. 202. |
| `Variational identity and energy.weak.φ : ℝ → ℝ` | source | Arbitrary test function in the source weak derivative definition. |
| Variational identity and energy.weak: `ContDiff ℝ 1 φ` | source | C¹ test regularity; zero extension of a compactly supported interior test is globally C¹. |
| Variational identity and energy.weak: `HasCompactSupport φ` | source | Compact support required by C¹_c(I). |
| Variational identity and energy.weak: `tsupport φ ⊆ (0,1)` | source | Support stays inside the open interval, not merely compact in the ambient space. |
| `Uniqueness competitor.v : ℝ → ℝ` | source | Arbitrary H¹ test or competitor value representative. |
| `Uniqueness competitor.v' : ℝ → ℝ` | source | Its weak derivative representative. |
| Uniqueness competitor: `ContinuousOn v [0,1]` | standing | Brezis Theorem 8.2 and Remark 5, p. 204: continuous representative convention for traces. |
| Uniqueness competitor: `v 0 = 0` | source | Left H¹₀ trace. |
| Uniqueness competitor: `v 1 = 0` | source | Right H¹₀ trace. |
| Uniqueness competitor: `MemLp v 2 μ` | source | Value belongs to L²(I). |
| Uniqueness competitor: `MemLp v' 2 μ` | source | Weak derivative belongs to L²(I). |
| Uniqueness competitor.weak: weak derivative identity | source | Explicit definition of v' as the weak derivative of v; Brezis §8.2, p. 202. |
| `Uniqueness competitor.weak.φ : ℝ → ℝ` | source | Arbitrary test function in the source weak derivative definition. |
| Uniqueness competitor.weak: `ContDiff ℝ 1 φ` | source | C¹ test regularity; zero extension of a compactly supported interior test is globally C¹. |
| Uniqueness competitor.weak: `HasCompactSupport φ` | source | Compact support required by C¹_c(I). |
| Uniqueness competitor.weak: `tsupport φ ⊆ (0,1)` | source | Support stays inside the open interval, not merely compact in the ambient space. |
| Uniqueness: competitor solves variational identity | source | Uniqueness quantifies among solutions, not arbitrary competitors. |
| `Uniqueness competitor equation.w : ℝ → ℝ` | source | Arbitrary H¹ test or competitor value representative. |
| `Uniqueness competitor equation.w' : ℝ → ℝ` | source | Its weak derivative representative. |
| Uniqueness competitor equation: `ContinuousOn w [0,1]` | standing | Brezis Theorem 8.2 and Remark 5, p. 204: continuous representative convention for traces. |
| Uniqueness competitor equation: `w 0 = 0` | source | Left H¹₀ trace. |
| Uniqueness competitor equation: `w 1 = 0` | source | Right H¹₀ trace. |
| Uniqueness competitor equation: `MemLp w 2 μ` | source | Value belongs to L²(I). |
| Uniqueness competitor equation: `MemLp w' 2 μ` | source | Weak derivative belongs to L²(I). |
| Uniqueness competitor equation.weak: weak derivative identity | source | Explicit definition of w' as the weak derivative of w; Brezis §8.2, p. 202. |
| `Uniqueness competitor equation.weak.φ : ℝ → ℝ` | source | Arbitrary test function in the source weak derivative definition. |
| Uniqueness competitor equation.weak: `ContDiff ℝ 1 φ` | source | C¹ test regularity; zero extension of a compactly supported interior test is globally C¹. |
| Uniqueness competitor equation.weak: `HasCompactSupport φ` | source | Compact support required by C¹_c(I). |
| Uniqueness competitor equation.weak: `tsupport φ ⊆ (0,1)` | source | Support stays inside the open interval, not merely compact in the ambient space. |
| Uniqueness value equality: `x : ℝ` | source | Arbitrary point for the stated pointwise assertion. |
| Uniqueness value equality: `x ∈ [0,1]` | source | The closed interval, including both endpoint traces. |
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
| Integral #14: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Integral #15: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Integral #16: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Integral #17: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Integral #18: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |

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

The note reproduces Example 2, equations (18)–(19): existence, uniqueness and the
energy minimum for the symmetric equation. It explicitly excludes the separate
subsequent drift equation (20), rather than presenting this as that larger theorem.
The interval H² and C² conclusions are covered by separate notes. Witnesses u,u′
may depend on p,q,f and the ellipticity witness α and precede all competitors.
There is no numerical estimate constant whose allowed dependence is misrepresented.

Independent proof sketch: on H¹₀, B(v,v)=∫p(v′)²+∫qv² controls α‖v′‖²₂ and,
by Poincaré, the H¹ norm. B is bounded and symmetric and v↦∫fv is bounded.
Lax–Milgram gives the unique weak solution. Every H¹₀ class has a unique continuous
representative vanishing at both endpoints. Expanding B(v−u,v−u)/2 yields the energy
inequality. A second weak solution has zero difference norm and therefore the same
continuous value representative and a.e. derivative. These are precisely the stated
uniqueness conclusions. Nonvacuity: p≡1, q≡0, α=1, u=x(1−x), u′=1−2x and f≡2
are a nonzero example satisfying every hypothesis and variational identity.

Verdict: PASS
The weak solution, energy minimum and full variational uniqueness match the source.
The note states the global coefficient representation and the excluded drift case.
