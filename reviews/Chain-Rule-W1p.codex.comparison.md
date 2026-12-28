# Fidelity comparison — Chain rule in W¹ᵖ

Auditor: codex. This comparison was prepared independently, without reading other
systems’ comparisons. Only the requested comparison file is changed.

## Source reconstruction (written before opening the note or Lean)

Source: `literature/books/foundations/Brezis2011.pdf`, bibliography key
`brezisFunctionalAnalysisSobolev2010`. Printed pages are used below (PDF offset 15).
Chapter 9, §9.1, p. 263 fixes an open subset of Euclidean R^N, real scalar
functions modulo almost-everywhere equality for Lebesgue measure, and 1 ≤ p ≤ ∞.
The weak derivatives are L^p functions characterized by integration by parts
against compactly supported smooth tests inside the open set. The displayed
Sobolev norm is the value norm plus the sum of coordinate derivative norms;
equivalent finite-dimensional gradient/product norms may change constants.

Proposition 9.5, p. 270: for every open Ω, every 1 ≤ p ≤ ∞, every real C¹ function G with G(0)=0 and a finite uniform derivative bound |G′(s)|≤M for every real s, and every u∈W¹ᵖ(Ω), G∘u belongs to W¹ᵖ(Ω). Each weak coordinate derivative equals (G′∘u)∂ᵢu almost everywhere. M is chosen for G, independently of u. No boundedness of Ω or of u is assumed.

Verdict: PASS — the complete exponent range and weak chain-rule formula agree with Proposition 9.5, under the recorded ambient-space ruling.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Meaning / justification |
|---|---|---|
| E : Type* | ruled (docs/SPEC_CHANGES.md, 25 November 2026, owner ruling on TauCeti Sobolev spaces) | Coordinate-free Euclidean ambient space. |
| [MeasurableSpace E] | typing | Measurable structure used by Lp. |
| [NormedAddCommGroup E] | ruled (docs/SPEC_CHANGES.md, 25 November 2026, owner ruling on TauCeti Sobolev spaces) | Euclidean norm and additive structure. |
| [InnerProductSpace ℝ E] | ruled (docs/SPEC_CHANGES.md, 25 November 2026, owner ruling on TauCeti Sobolev spaces) | Real inner product identifying derivative and gradient. |
| [FiniteDimensional ℝ E] | ruled (docs/SPEC_CHANGES.md, 25 November 2026, owner ruling on TauCeti Sobolev spaces) | Actual finite dimension; finrank is not an infinite-dimensional fallback. |
| [BorelSpace E] | typing | The measurable structure is the Borel structure. |
| mu : Measure E | ruled (docs/SPEC_CHANGES.md, 25 November 2026, owner ruling on TauCeti Sobolev spaces) | Positive scalar multiple of Lebesgue measure in orthonormal coordinates. |
| [mu.IsAddHaarMeasure] | ruled (docs/SPEC_CHANGES.md, 25 November 2026, owner ruling on TauCeti Sobolev spaces) | Translation invariant, locally finite and nonzero; not an arbitrary or zero measure. |
| Omega : Opens E | standing | Any open domain; carrier set and isOpen field encode the convention on p. 263. |
| p : ENNReal | source | Any exponent in the extended range. |
| [Fact (1 ≤ p)] | source | The source lower bound, including the field Fact.out. |
| F : ℝ → ℝ | source | The scalar nonlinearity G. |
| hF : ContDiff ℝ 1 F | source | G is C¹. |
| hF0 : F 0 = 0 | source | G(0)=0, needed on infinite-measure domains. |
| M : ℝ | source | A finite bound chosen with F. |
| hM : ∀ t, abs (deriv F t) ≤ M | source | Every t∈ℝ is quantified; implies M≥0. |
| u : W1p mu Omega p | source | Every input Sobolev class. |
| v : W1p mu Omega p (existential conclusion) | source | Composed class, permitted to depend on u and F. |
| x in the two a.e. equalities | source | Restricted-measure almost-everywhere quantifier. |
| W1p carrier: Lp jet (value, gradient) | source | Both components are in Lp of the restricted measure, not arbitrary functions. |
| W1p membership: weak integration-by-parts identity | source | For every smooth compactly supported scalar test and every direction; this is the weak-gradient graph. |
| TestFunction.toFun | source | Arbitrary real scalar test function. |
| TestFunction.contDiff' | source | Smoothness of the test. |
| TestFunction.hasCompactSupport' | source | Compact topological support. |
| TestFunction.tsupport_subset' | source | Topological support contained in the open domain. |

## Source against note; note against Lean

The note's Statement and Fidelity sections preserve every premise and both
conclusions of p. 270. The implementation is
`lean/AnalysisBase/Sobolev/BrezisCrosswalk.lean:145`; the matching contract is
`Challenges/AnalysisBase/Sobolev/BrezisSobolevCalculus.lean:24`.
The existential v states membership of the composition, and separately specifies
its value and gradient almost everywhere. It does not merely assume the composite
already belongs to W¹ᵖ. Scalar multiplication by deriv F is the componentwise
formula ∂ᵢ(G∘u)=G′(u)∂ᵢu, with the correct order and sign.

The ambient generalization is expressly authorized by `docs/SPEC_CHANGES.md:344`
(the 25 November owner ruling). Independently, choose an orthonormal isomorphism
E≃R^N. The pushforward of mu is c times Lebesgue measure with 0<c<∞.
Weak integration-by-parts identities are unchanged by the common factor c;
finite-p norms scale by c^(1/p), while essential-supremum norms do not change.
Isometries carry gradients correctly. This proves transport of the asserted
qualitative result and accounts for the measure-dependence of its constants.
In dimension zero E is a singleton; weak gradients vanish and composition and
representative statements reduce to scalar identities, rather than asserting
positive-dimensional differential geometry.

## Constants, vacuity and boundary cases

M is universally quantified as a bound on F before u; the hypotheses do not allow
it to encode an estimate depending on u. There is no further conclusion constant.
v depends on F,u and the fixed domain, measure and exponent. Its value class, hence
its weak gradient, is uniquely determined, despite the existential presentation.
The full p=1 and p=∞ endpoints are present.

Take a ball or all of R^N, F(t)=t and M=1, and any smooth compactly supported u.
All hypotheses hold and the conclusion gives v=u. Nonlinear examples include
F(t)=sin t. Empty domains are harmless but are not the only realizable case.
`ContDiff ℝ 1 F` ensures `deriv F` is the real derivative at every t; it cannot
vanish by the nondifferentiability convention. F(0)=0 is substantive: on R^N
with finite p, F≡1 would take u=0 outside Lp. The hypotheses are readable in
standard calculus language; this is the full Sobolev chain rule, not a smooth-only
or already-composed-Sobolev target.

## Definitions, representatives and known traps

The local `W1p` and `w1p0Submodule` abbreviations are in
`lean/AnalysisBase/Interface/Sobolev/WholeSpace.lean:72` and `:79`.
I unfolded their upstream meanings in
`.lake/packages/TauCeti/TauCeti/Analysis/Sobolev/W1p/Basic.lean:322`
and `W1p/Zero.lean:126`: the space is the closed weak-gradient graph in
Lp of the Euclidean value-gradient jet; the zero space is the closure of
actual test-function jets, not a predicate claiming a theorem.

- **Body: PASS.** The weak-gradient condition is the integration-by-parts identity
  for every direction and test. Its test products are integrable by local Lp/L¹
  control and compact support, including p=1 and p=∞; there is no junk integral.
- **Carrier/type: PASS.** Real scalar values and finite-dimensional vector gradients
  have the requisite completeness. The jet norm is equivalent to Brezis's displayed
  sum norm. No assumption of arbitrary Banach-valued Sobolev estimates is made.
- **Independence of representatives: PASS.** Value and gradient are Lp classes;
  norms and a.e. identities respect these classes. Uniqueness of distributional
  derivatives makes the value projection injective.
- **Characterization: PASS.** The graph identity is equivalent to weak
  differentiability, not just a sufficient condition for it. Test functions have
  `tsupport ⊆ Ω` as well as compact support, as checked in
  `.lake/packages/mathlib/Mathlib/Analysis/Distribution/TestFunction.lean:67`.
  Thus the restricted-measure compact-support trap is avoided. When used,
  the zero space is precisely the indicated Sobolev closure; for finite p this
  equals Brezis's C_c¹ closure by Remark 18, p. 287.
- **Choice: PASS.** Lp function coercions may choose representatives, but none of
  these choices changes the class-level assertions. No zero fallback is used to
  supply a missing gradient or integrability hypothesis.

No identification of the dual of L∞ with L¹ occurs. No weak sequential compactness
of an arbitrary L¹-bounded family is assumed. The finite-dimensional gradient
codomain is adequate for every vector-valued operation here.

## Mechanical checks and scope

`mfg.py coherence` returned `coherence: 1656 notes, 0 problems`. It reported no
argument-free Prop warning for these statements. Its sole notice was the global
backlog of 381 upstream declarations without notes; this is not an additional
hypothesis of the audited theorem. The local definition closures inspected above
contain no hidden fixed-claim assumption.

The implementation and challenge explicit signatures were compared after removing
whitespace; they agree. Inherited namespace/section variables were also read.
This is a fidelity audit by source and definition inspection, not a new kernel
replay. No audit record, approval, review command or git write was performed.
The comparison form is checked with `mfg.py audit-form`.
