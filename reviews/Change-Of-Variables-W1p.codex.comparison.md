# Fidelity comparison — Change of variables in W¹ᵖ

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

Proposition 9.6, pp. 270–271: for every pair of open sets Ω, Ω′⊆R^N, every C¹ bijection H:Ω′→Ω with C¹ inverse, whose Jacobian matrices DH and D(H⁻¹) are essentially bounded on their respective domains, every 1≤p≤∞ and every u∈W¹ᵖ(Ω), u∘H belongs to W¹ᵖ(Ω′). For each j its weak derivative is Σᵢ (∂ᵢu∘H) ∂ⱼHᵢ. Footnote 6 explicitly defines Jac H as the whole matrix, not its determinant. The derivative bounds may depend on H but not u. No global extension of H as a diffeomorphism is assumed.

Verdict: PASS — the hypotheses unpack exactly a C¹ diffeomorphism with bounded derivative matrices, and the conclusion is the full pullback chain rule.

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
| U : Opens E | source | Source domain Ω′, including carrier and openness field. |
| V : Opens E | source | Target domain Ω, including carrier and openness field. |
| p : ENNReal | source | Extended exponent. |
| [Fact (1 ≤ p)] | source | Source range, with Fact.out. |
| Ψ : E → E | source | H on U; values outside U irrelevant. |
| g : E → E | source | H⁻¹ on V; values outside V irrelevant. |
| hΨ : ContDiffOn ℝ 1 Ψ U | source | H is C¹ on its open domain. |
| hg : ContDiffOn ℝ 1 g V | source | Inverse is C¹. |
| hgΨ : ∀ x∈U, g (Ψ x)=x | source | Left inverse, all source points. |
| hΨg : ∀ y∈V, Ψ (g y)=y | source | Right inverse, all target points. |
| hΨmaps : ∀ x∈U, Ψ x∈V | source | The domain and codomain of H. |
| hgmaps : ∀ y∈V, g y∈U | source | The domain and codomain of the inverse. |
| M : ℝ≥0 | source | Finite derivative-matrix norm bound for H. |
| K : ℝ≥0 | source | Finite derivative-matrix norm bound for H⁻¹. |
| hM : ∀ x∈U, norm (fderiv ℝ Ψ x) ≤ M | source | Equivalent pointwise version of bounded continuous derivative. |
| hK : ∀ y∈V, norm (fderiv ℝ g y) ≤ K | source | Same condition for inverse. |
| u : W1p mu V p | source | Every input Sobolev class on target V. |
| w : W1p mu U p (existential conclusion) | source | Pullback Sobolev class on U. |
| x in value and gradient a.e. identities | source | Both conclusions are a.e. for mu restricted to U. |
| W1p carrier: Lp jet (value, gradient) | source | Both components are in Lp of the restricted measure, not arbitrary functions. |
| W1p membership: weak integration-by-parts identity | source | For every smooth compactly supported scalar test and every direction; this is the weak-gradient graph. |
| TestFunction.toFun | source | Arbitrary real scalar test function. |
| TestFunction.contDiff' | source | Smoothness of the test. |
| TestFunction.hasCompactSupport' | source | Compact topological support. |
| TestFunction.tsupport_subset' | source | Topological support contained in the open domain. |

## Source against note; note against Lean

Implementation: `lean/AnalysisBase/Sobolev/BrezisCrosswalk.lean:183`.
Contract: `Challenges/AnalysisBase/Sobolev/BrezisSobolevCalculus.lean:40`.
The four map/inverse premises encode a bijection U→V and its inverse; no
extension outside the two domains is required to be differentiable or invertible.
The adjoint formula is DΨ(x)*∇u(Ψ(x)); its jth component is exactly the sum in
Proposition 9.6. Both membership and the value identity are concluded, so this
is not only a formal derivative identity for an assumed Sobolev pullback.

The source's footnote 6 on p. 270 explicitly says Jac is the matrix, not its
determinant. Finite-dimensional matrix and operator norms are equivalent.
C¹ regularity on an open set makes derivative bounds a.e. equivalent to pointwise
bounds: a strict violation persists on a nonempty open set of positive Haar
measure. Consequently hM and hK add no regularity or global Lipschitz condition
on a disconnected domain. The note correctly explains this equivalence.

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

## Constants, representatives, vacuity and junk values

M,K may depend on Ψ,g but not u. The conclusion introduces no new bound;
w may depend on the maps and u, as in Brezis. Pullback of an Lp representative
is legitimate: the C¹ inverse is locally Lipschitz and maps null subsets of V
to null subsets of U. A countable local cover proves this without assuming U
is convex or connected. Thus changing u on a null set cannot change w's class.

For example take U=V=E and Ψ=g=id, M=K=1, with a nonzero smooth bump u.
Translations and invertible dilations also satisfy the assumptions. The empty
case causes no contradiction. On the nonempty open sets, ContDiffOn gives actual
Fréchet differentiability, so fderiv is not a junk zero. No determinant inverse
appears in the statement. In a proof it is legitimate: Dg(Ψx)DΨx=I; when a
positive lower bound is needed one can replace K by max(1,K), obtaining
abs(det DΨ)≥max(1,K)^(−N). This also handles zero-dimensional and empty cases
without dividing by a possibly zero K. The scalar p=1 and p=∞ cases are retained.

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
