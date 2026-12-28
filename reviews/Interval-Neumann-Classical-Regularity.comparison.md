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

Brezis Proposition 8.17, p. 225, assumes arbitrary f∈L²(I) and
asserts a unique u∈H²(I) satisfying −u″+u=f a.e. and
u′(0)=u′(1)=0. Its weak identity is ∫u′v′+∫uv=∫fv for
every v∈H¹(I), and its energy is (1/2)∫((v′)²+v²)−∫fv.
Proposition 8.18, p. 226, assumes arbitrary additional real data
α,β and changes the traces to u′(0)=α, u′(1)=β. Its right hand
side is ∫fv−αv(0)+βv(1), and the energy adds αv(0)−βv(1).
Both propositions add C²([0,1]) regularity when f∈C([0,1]).
Uniqueness is among the indicated Sobolev solutions; the positive
zeroth order term removes the compatibility condition and additive
constant ambiguity of the pure Neumann Laplacian.

## Binder and hypothesis table

Here μ = volume.restrict (0,1). Repeated quantifiers are distinguished by their
clause. No project bundle is hidden behind these expanded hypotheses.

| Binder or hypothesis | Classification | Source or explanation |
|---|---|---|
| `α : ℝ` | source | Arbitrary prescribed left derivative trace, Proposition 8.18. |
| `β : ℝ` | source | Arbitrary prescribed right derivative trace, Proposition 8.18. |
| `f : ℝ → ℝ` | source | Forcing data restricted to I. |
| `hf : ContinuousOn f [0,1]` | source | Continuous forcing for the classical clause. |
| `Existential u : ℝ → ℝ` | source | Classical solution, chosen before all tests and all competing solutions. |
| Conclusion: `ContDiff ℝ 2 u` | source | Source C²([0,1]) solution represented by a C² extension; argument below. |
| PDE for u: `x : ℝ` | source | Arbitrary point for the stated pointwise assertion. |
| PDE for u: `x ∈ [0,1]` | source | The closed interval, including both endpoint traces. |
| `Weak compatibility.v : ℝ → ℝ` | source | Arbitrary H¹ test or competitor value representative. |
| `Weak compatibility.v' : ℝ → ℝ` | source | Its weak derivative representative. |
| Weak compatibility: `ContinuousOn v [0,1]` | standing | Brezis Theorem 8.2 and Remark 5, p. 204: continuous representative convention for traces. |
| Weak compatibility: `MemLp v 2 μ` | source | Value belongs to L²(I). |
| Weak compatibility: `MemLp v' 2 μ` | source | Weak derivative belongs to L²(I). |
| Weak compatibility.weak: weak derivative identity | source | Explicit definition of v' as the weak derivative of v; Brezis §8.2, p. 202. |
| `Weak compatibility.weak.φ : ℝ → ℝ` | source | Arbitrary test function in the source weak derivative definition. |
| Weak compatibility.weak: `ContDiff ℝ 1 φ` | source | C¹ test regularity; zero extension of a compactly supported interior test is globally C¹. |
| Weak compatibility.weak: `HasCompactSupport φ` | source | Compact support required by C¹_c(I). |
| Weak compatibility.weak: `tsupport φ ⊆ (0,1)` | source | Support stays inside the open interval, not merely compact in the ambient space. |
| `Uniqueness.w : ℝ → ℝ` | source | Arbitrary competing classical solution. |
| Uniqueness: `ContDiff ℝ 2 w` | source | Source C²([0,1]) competitor represented by a global C² extension; argument below. |
| Uniqueness: deriv w 0 = α | source | The prescribed source boundary condition. |
| Uniqueness: deriv w 1 = β | source | The prescribed source boundary condition. |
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

This is the inhomogeneous Neumann classical-regularity clause. The source C² solution
and the note's global C² witness are equivalent by the extension argument above.
The note claims uniqueness only on [0,1], as required. The weak formulation is an
explicit compatibility assertion, not a substitute for the pointwise equation.
The solution may depend on f,α,β (the boundary derivatives), and is selected before all tests and
competitors. No estimate constant with narrower source dependency has been added.

Independent proof sketch: first obtain the weak H² solution. The second weak derivative u−f is continuous, so integrating it twice gives the C² representative with the prescribed first derivative traces.
Integration by parts gives the displayed weak identity. Applying weak uniqueness
to any C² competitor yields equality on the closed interval; extending endpoint
jets yields the global witnesses without changing the equation on that interval.
All derivatives of the witness and competitor are genuine classical derivatives,
including at 0 and 1, so no derivative fallback is possible.

Nonvacuity: for any α,β the polynomial u=αx+(β−α)x²/2 with f=u−(β−α) is continuous forcing and has precisely the prescribed derivative traces.

Verdict: PASS
The claimed classical solution, its endpoint equation, weak compatibility and
interval uniqueness are faithful to the source. The global-extension convention
is explicit and loses no source interval solution.
