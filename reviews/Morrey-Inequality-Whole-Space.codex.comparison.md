# Fidelity comparison — Whole-space Morrey inequality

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

Theorem 9.12 and Remark 11, p. 282: for each p>N, W¹ᵖ(R^N) continuously embeds into L∞. There exists C depending only on p,N such that |u(x)−u(y)|≤C||∇u||_p |x−y|^{1−N/p} almost everywhere for every u. Each class therefore has a unique continuous representative satisfying this globally. The L∞ estimate uses the full W¹ᵖ norm. The standing exponent convention includes p=∞, where 1/p=0, the Hölder exponent is 1, and the conclusion is Lipschitz continuity. Neither constant may be chosen separately for each u.

Verdict: PASS — the three targets together give both Morrey inequalities, including the separate infinity endpoint and continuous representatives.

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
| p : ℝ≥0 (finite Hölder and bound targets) | ruled (plan.md, section 14, Endpoints) | Finite branch; the third target supplies p=∞ with a different proof. |
| [Fact (1 ≤ (p : ENNReal))] | standing | Chapter 9 exponent convention, including Fact.out. |
| hp : N < p | source | Supercritical exponent in Theorem 9.12. |
| ⊤ : Opens E | source | Whole-space domain. |
| u : W1p mu ⊤ p (finite Hölder target) | source | Every Sobolev class. |
| g : E → ℝ (Hölder existential) | source | Continuous representative of Remark 11. |
| x,y quantified inside HolderWith | source | The inequality holds for all points of the representative. |
| C : ℝ (finite bound existential, before u) | source | Uniform embedding bound depending on fixed space, measure and p. |
| u : W1p mu ⊤ p (finite bound universal) | source | Every class, after choosing C. |
| g : E → ℝ (finite bound existential) | source | Representative may depend on u. |
| x in pointwise bound | source | Every point, not merely a single chosen point. |
| p=⊤ in Lipschitz target | standing | Source convention 1/∞=0. |
| C : ℝ (Lipschitz existential, before u) | source | Uniform constant for the fixed space and measure. |
| u : W1p mu ⊤ ⊤ | source | Every W¹∞ class. |
| g : E → ℝ (Lipschitz existential) | source | Representative of that class. |
| x,y in Lipschitz conclusion | source | Every pair of points. |
| W1p carrier: Lp jet (value, gradient) | source | Both components are in Lp of the restricted measure, not arbitrary functions. |
| W1p membership: weak integration-by-parts identity | source | For every smooth compactly supported scalar test and every direction; this is the weak-gradient graph. |
| TestFunction.toFun | source | Arbitrary real scalar test function. |
| TestFunction.contDiff' | source | Smoothness of the test. |
| TestFunction.hasCompactSupport' | source | Compact topological support. |
| TestFunction.tsupport_subset' | source | Topological support contained in the open domain. |

## Source against note; note against Lean

The three implementations occur at
`lean/AnalysisBase/Sobolev/BrezisCrosswalk.lean:44`, `:93`, and `:111`;
the corresponding challenge targets are at
`Challenges/AnalysisBase/Sobolev/BrezisSobolevWholeSpace.lean:38`, `:77`, and `:89`.
The Hölder target is (25) with the representative of Remark 11. The second
is (24), with a full Sobolev norm; a gradient-only supremum bound would be wrong.
The third supplies p=∞ with exponent one. At infinity the remaining supremum
bound is already supplied by L∞ membership: the continuous representative has
pointwise bound equal to the essential bound, since Haar measure has full support.

The two finite-p targets give possibly different witnesses g, but this loses
nothing. The Hölder g is continuous and a.e. equal to the bounded witness.
If its pointwise bound failed, continuity would give an open positive-measure
set of failure. Thus one representative has both properties. Two continuous
representatives agree everywhere by the same argument.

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

## Constants, choices, junk values and nonvacuity

The explicit Hölder coefficient depends only on N,p and mu(B₁); its product
with ||∇u||p is the Hölder constant. For positive N, mu(B₁) is positive and finite,
p>N≥1 makes p, p−N, and N mu(B₁) strictly positive, and 0<1−N/p<1.
Thus neither the NNReal subtraction nor Real.toNNReal erases an invalid negative
exponent or coefficient. Haar scaling changes the coefficient by c^(−1/p),
which cancels gradient-norm scaling. The formula is exactly the quantitative
upstream estimate used here; Brezis only requires some such coefficient.

There is a legitimate exceptional case worth spelling out: N=0 is allowed by
the owner's ambient ruling. Then the factor dividing by N is Lean's zero and
the displayed coefficient is zero. This does NOT invalidate the theorem: E is
a singleton, its gradient is zero, all distances and all value differences are
zero. The coefficient is an innocuous extension to that degenerate case, not
an unmentioned false numerical statement about positive dimension. The finite
supremum bound is still valid, with constant depending on the mass of the point.

The bound and endpoint targets have `∃ C, ∀ u, ∃ g`, so C cannot depend on u.
Their real constants are finite; replacing C by max(C,0) gives nonnegative
constants if desired. The finite bound proof takes an operator norm, and the
endpoint uses a positive constant from local Morrey. Choice in the upstream
continuous representative (`Classical.choose`) is harmless because it is unique;
the precise representative in the endpoint proof is only used after its a.e.
equality and pointwise estimates are established.

A smooth bump in R³ with p=4 is a nonzero admissible finite-p example. The same
bump with p=∞ checks the endpoint; u=0 also supplies a simple witness. No
nonintegrable mean or norm is converted to zero in these conclusions. The
estimates apply to arbitrary Sobolev classes, not only smooth functions, and
the quantifiers are the usual readable Morrey assertions.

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
