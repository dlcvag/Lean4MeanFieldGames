# Fidelity comparison — Whole-space Sobolev inequality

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

Theorem 9.9, p. 278: for every dimension N and exponent 1≤p<N, let 1/p*=1/p−1/N. There exists a finite C=C(p,N), independent of u, such that every u∈W¹ᵖ(R^N) belongs to L^{p*}(R^N) and ||u||_{p*}≤C||∇u||_p. The range forces N≥2 and finite p, and includes p=1. There is no compact-support hypothesis and no value-norm term on the right.

Verdict: PASS — the exponent equation forces exactly the subcritical source range, and the finite explicit constant yields the full gradient-only bound.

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
| p : ENNReal | source | Source exponent. |
| pstar : ENNReal | source | Sobolev conjugate, determined by the equation. |
| [Fact (1 ≤ p)] | source | Lower endpoint p=1 is included. |
| hpstar : pstar ≠ ⊤ | source | Finite source Sobolev conjugate. |
| hexp : pstar⁻¹ + N⁻¹ = p⁻¹ | source | Exactly 1/p*=1/p−1/N in the admissible range. |
| u : W1p mu ⊤ p | source | Every whole-space Sobolev class; no zero-boundary assumption. |
| ⊤ : Opens E | standing | Whole-space domain, with its openness proof. |
| W1p carrier: Lp jet (value, gradient) | source | Both components are in Lp of the restricted measure, not arbitrary functions. |
| W1p membership: weak integration-by-parts identity | source | For every smooth compactly supported scalar test and every direction; this is the weak-gradient graph. |
| TestFunction.toFun | source | Arbitrary real scalar test function. |
| TestFunction.contDiff' | source | Smoothness of the test. |
| TestFunction.hasCompactSupport' | source | Compact topological support. |
| TestFunction.tsupport_subset' | source | Topological support contained in the open domain. |

## Source against note; note against Lean

Implementation: `lean/AnalysisBase/Sobolev/BrezisCrosswalk.lean:30`.
Contract: `Challenges/AnalysisBase/Sobolev/BrezisSobolevWholeSpace.lean:24`.
They state (17) with only the gradient norm on the right. The note states the
same inequality and explicitly distinguishes its consequence, continuous
inclusion, from a separately bundled inclusion operator.

Let N=finrank ℝ E. Since p≥1, p⁻¹≤1. If N=0 or pstar=0 the left side of hexp is
infinite, impossible. If p=∞ the right side is zero while N⁻¹>0, impossible.
Finiteness of pstar makes pstar⁻¹>0, so p⁻¹>N⁻¹ and p<N. Therefore N≥2 and
pstar=Np/(N−p)>p≥1. Conversely every source pair satisfies hexp. In particular
no p=∞, pstar=0, dimension-zero or truncated-subtraction artifact survives.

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

## Constant, inclusion and nonvacuity

`SNormLESNormFDerivOfEqConst ℝ mu p.toReal` is an NNReal, coerced into ENNReal;
it cannot be infinity. Its definition at
`.lake/packages/mathlib/Mathlib/Analysis/FunctionalSpaces/SobolevInequality.lean:589`
uses the inner-space Sobolev constant and the norms of a finite-dimensional
codomain equivalence and its inverse. It depends on the fixed ambient structures,
mu and p, never u. A choice of coordinate equivalence only fixes a valid constant;
it does not select a class or modify the inequality. Under mu=c dx a valid
constant scales by c^(1/pstar−1/p)=c^(−1/N), consistent with the note's stated
extra measure dependence. The explicit constant is an upstream quantitative
choice; Brezis does not print that formula or claim sharpness.

The gradient is genuinely Lp, so its extended norm is finite. The right side is
finite and forces the left side finite; the value is already a.e. strongly
measurable, so this really implies membership in L^{pstar}. The norm is of the
Euclidean length of the gradient, equivalent to source coordinate conventions.
For N=3,p=2,pstar=6 and a nonzero smooth bump all premises are realizable. N=2,p=1,
pstar=2 checks the lower endpoint. This is a whole-Sobolev-space theorem, not a
compact-support-only estimate: the interface proof uses whole-space density to
show membership in W₀¹ᵖ, rather than adding that as a hypothesis. Division by
N−p and p.toReal are legitimate in the forced range.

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
