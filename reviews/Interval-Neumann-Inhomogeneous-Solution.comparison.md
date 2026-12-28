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
| `hf : MemLp f 2 μ` | source | Source f∈L²(I). |
| `Existential u : ℝ → ℝ` | source | Source H² solution and its first and second weak derivatives. |
| `Existential u' : ℝ → ℝ` | source | Source H² solution and its first and second weak derivatives. |
| `Existential u'' : ℝ → ℝ` | source | Source H² solution and its first and second weak derivatives. |
| `Conclusion.u derivative.φ : ℝ → ℝ` | source | Arbitrary test function in the source weak derivative definition. |
| Conclusion.u derivative: `ContDiff ℝ 1 φ` | source | C¹ test regularity; zero extension of a compactly supported interior test is globally C¹. |
| Conclusion.u derivative: `HasCompactSupport φ` | source | Compact support required by C¹_c(I). |
| Conclusion.u derivative: `tsupport φ ⊆ (0,1)` | source | Support stays inside the open interval, not merely compact in the ambient space. |
| `Conclusion.second derivative.φ : ℝ → ℝ` | source | Arbitrary test function in the source weak derivative definition. |
| Conclusion.second derivative: `ContDiff ℝ 1 φ` | source | C¹ test regularity; zero extension of a compactly supported interior test is globally C¹. |
| Conclusion.second derivative: `HasCompactSupport φ` | source | Compact support required by C¹_c(I). |
| Conclusion.second derivative: `tsupport φ ⊆ (0,1)` | source | Support stays inside the open interval, not merely compact in the ambient space. |
| `Variational identity and energy.v : ℝ → ℝ` | source | Arbitrary H¹ test or competitor value representative. |
| `Variational identity and energy.v' : ℝ → ℝ` | source | Its weak derivative representative. |
| Variational identity and energy: `ContinuousOn v [0,1]` | standing | Brezis Theorem 8.2 and Remark 5, p. 204: continuous representative convention for traces. |
| Variational identity and energy: `MemLp v 2 μ` | source | Value belongs to L²(I). |
| Variational identity and energy: `MemLp v' 2 μ` | source | Weak derivative belongs to L²(I). |
| Variational identity and energy.weak: weak derivative identity | source | Explicit definition of v' as the weak derivative of v; Brezis §8.2, p. 202. |
| `Variational identity and energy.weak.φ : ℝ → ℝ` | source | Arbitrary test function in the source weak derivative definition. |
| Variational identity and energy.weak: `ContDiff ℝ 1 φ` | source | C¹ test regularity; zero extension of a compactly supported interior test is globally C¹. |
| Variational identity and energy.weak: `HasCompactSupport φ` | source | Compact support required by C¹_c(I). |
| Variational identity and energy.weak: `tsupport φ ⊆ (0,1)` | source | Support stays inside the open interval, not merely compact in the ambient space. |
| `Uniqueness.v : ℝ → ℝ` | source | Competing H² solution or one of its weak derivatives. |
| `Uniqueness.v' : ℝ → ℝ` | source | Competing H² solution or one of its weak derivatives. |
| `Uniqueness.v'' : ℝ → ℝ` | source | Competing H² solution or one of its weak derivatives. |
| Uniqueness: `ContinuousOn v [0,1]` | standing | Source H² has a C¹ representative; footnote 13 on p. 225. |
| Uniqueness: `ContinuousOn v' [0,1]` | standing | Source H² has a C¹ representative; footnote 13 on p. 225. |
| Uniqueness: v′(0) = α | source | The same prescribed Neumann boundary condition. |
| Uniqueness: v′(1) = β | source | The same prescribed Neumann boundary condition. |
| Uniqueness: `MemLp v 2 μ` | source | Full source H² membership, not an unconstrained formal derivative. |
| Uniqueness: `MemLp v' 2 μ` | source | Full source H² membership, not an unconstrained formal derivative. |
| Uniqueness: `MemLp v'' 2 μ` | source | Full source H² membership, not an unconstrained formal derivative. |
| Uniqueness.first derivative: weak derivative identity | source | Explicit definition of v' as the weak derivative of v; Brezis §8.2, p. 202. |
| `Uniqueness.first derivative.φ : ℝ → ℝ` | source | Arbitrary test function in the source weak derivative definition. |
| Uniqueness.first derivative: `ContDiff ℝ 1 φ` | source | C¹ test regularity; zero extension of a compactly supported interior test is globally C¹. |
| Uniqueness.first derivative: `HasCompactSupport φ` | source | Compact support required by C¹_c(I). |
| Uniqueness.first derivative: `tsupport φ ⊆ (0,1)` | source | Support stays inside the open interval, not merely compact in the ambient space. |
| Uniqueness.second derivative: weak derivative identity | source | Explicit definition of v'' as the weak derivative of v'; Brezis §8.2, p. 202. |
| `Uniqueness.second derivative.φ : ℝ → ℝ` | source | Arbitrary test function in the source weak derivative definition. |
| Uniqueness.second derivative: `ContDiff ℝ 1 φ` | source | C¹ test regularity; zero extension of a compactly supported interior test is globally C¹. |
| Uniqueness.second derivative: `HasCompactSupport φ` | source | Compact support required by C¹_c(I). |
| Uniqueness.second derivative: `tsupport φ ⊆ (0,1)` | source | Support stays inside the open interval, not merely compact in the ambient space. |
| Uniqueness: `−v″ + v = f` a.e. | source | Competitor must solve the source equation. |
| Uniqueness value equality: `x : ℝ` | source | Arbitrary point for the stated pointwise assertion. |
| Uniqueness value equality: `x ∈ [0,1]` | source | The closed interval, including both endpoint traces. |
| Uniqueness derivative equality: `x : ℝ` | source | Arbitrary point for the stated pointwise assertion. |
| Uniqueness derivative equality: `x ∈ [0,1]` | source | The closed interval, including both endpoint traces. |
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
| Lambda #1: bound `x : ℝ` | typing | Pointwise function-expression dummy variable, numbered by occurrence in the Lean signature. |
| Lambda #2: bound `x : ℝ` | typing | Pointwise function-expression dummy variable, numbered by occurrence in the Lean signature. |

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

The note includes the existence, H² regularity, uniqueness and energy minimum in
Proposition 8.18; it explicitly locates the continuous-forcing clause in the separate
classical-regularity note. Witnesses u,u′,u″ may depend on f,α,β, before all tests and
competitors; this is exactly the source quantifier order. Boundary signs match the
printed page: the weak right-hand side is ∫fv−αv(0)+βv(1), while the energy adds
αv(0)−βv(1). Arbitrary α,β are allowed because the operator has the positive term +u.

Independent proof sketch: the trace maps on H¹ are bounded, so
v↦∫fv−αv(0)+βv(1) is bounded. Riesz/Lax–Milgram gives the weak solution. Interior
tests yield u″=u−f and H² regularity; integration by parts and affine tests yield
the two derivative traces. The difference of two solutions has zero H¹ norm.
The energy difference is one half that norm squared. This proves the full statement.
For any α,β, take u(x)=αx+(β−α)x²/2, u′=α+(β−α)x, u″=β−α and f=u−u″;
all premises are satisfied, including arbitrary unequal boundary derivatives.

Verdict: PASS
The note and Lean reproduce Proposition 8.18's data, trace signs, minimization and
uniqueness. There is no hidden compatibility or regularity restriction.
