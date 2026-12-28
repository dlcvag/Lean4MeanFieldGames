# Fidelity comparison: BD-Kernel-Rigid-Displacements

Auditor: codex. Date: 2026-12-10.

## Source premises recorded before reading the note, challenge or Lean

Source: `literature/papers/TemamStrang1980/TemamStrang1980.pdf`, Temam and
Strang, *Functions of Bounded Deformation*, Archive for Rational Mechanics
and Analysis 75 (1980), 7–21, printed pp. 9 and 17. The worktree has no
literature directory; the main checkout's copy was read, including page images.

Section 1.1 works on bounded open Ω in real N-space, with C¹ boundary and
Ω locally on one side, and defines BD as L¹ vector functions with finite
distributional symmetric gradient. Section 2.2, equations (2.10)–(2.11),
identifies distributions with zero symmetric gradient with rigid motions
u(x)=a+bx, where a is a vector and b is skew-symmetric. The quantifiers are:
for each such u, there exist a and b, depending on u, with equality as
distributions (hence almost everywhere for L¹ representatives).

There is a necessary qualification to the printed assertion: a single a,b
requires connected Ω. Section 1.1 only explicitly says open bounded set.
On two disjoint balls, different constant translations have zero symmetric
gradient but are not one rigid motion. The correct local statement on an
arbitrary open set is one rigid motion on each connected component. On a
connected open set the kernel conclusion needs neither boundedness nor
boundary regularity. This distinction must be checked against any recorded
source correction and the note's scope, rather than silently accepted.


## Source against note; note against Lean

The note explicitly states the integrable-field version of the distributional
kernel fact. It does not claim to prove regularity of arbitrary distributions.
Its connectedness correction is authorized by `pending_decisions.md`, R21,
and logged in `docs/SPEC_CHANGES.md:778`. This is necessary, not an arbitrary
restriction. The earlier source-premises counterexample explains why. The
local PDF's formula (2.11) is accurately transcribed. The proposed Temam–Strang
citation matches the paper; the absent Temam book is not relied on.

`Challenges/AnalysisBase/BoundedVariation/DeformationStructure.lean:34` is the
current statement named by the note. Integrability is explicit, zero deformation
is the total distributional variation, and equality with a rigid field is
almost everywhere on restricted volume. There is no assertion of pointwise
rigidity for an arbitrary representative. Domain boundedness and boundary
regularity are dropped; the following proof verifies that generalization.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Source correspondence / explanation |
|---|---|---|
| `d : ℕ` | ruled (plan.md, section 14) | Euclidean dimension; d=0 is also admitted and checked below. |
| `Ω : Set (E d)` | ruled (plan.md, section 14) | Any connected open Euclidean set; no boundary regularity or boundedness needed. |
| `hΩ : IsOpen Ω` | standing | Source's open domain, needed for distributional localization. |
| `hc : IsConnected Ω` | ruled (pending_decisions.md, R21; docs/SPEC_CHANGES.md:778) | Corrects the source's missing connectedness. Lean also requires nonemptiness, consistent with a connected domain. |
| `u : E d → E d` | source | The note explicitly considers the source kernel fact on integrable fields. |
| `hu : Integrable u (volume.restrict Ω)` | source | Source Definition 1.1's L¹ class; stated openly in this note. |
| `h0 : deformationVariation Ω u = 0` | source | The vanishing distributional symmetric gradient in (2.10). |
| `u =ᵐ[volume.restrict Ω] r` | source | Distributional equality of integrable functions is almost-everywhere equality. |
| Rigid-motion witness `r : E d → E d` | source | A rigid displacement chosen after u. |
| Conclusion `IsRigidMotion r` | source | Formula (2.11). |
| `IsRigidMotion` parameter `d` | typing | The same dimension. |
| `IsRigidMotion` parameter `r` | typing | The same candidate field. |
| Translation witness `a : E d` | source | The translation vector in (2.11). |
| Linear witness `B : E d →L[ℝ] E d` | source | The matrix in (2.11); in finite dimension continuous linear maps and matrices agree. |
| Point `x` in the skew-adjoint identity | typing | Arbitrary Euclidean vector testing skew-symmetry. |
| Point `y` in the skew-adjoint identity | typing | Arbitrary Euclidean vector testing skew-symmetry. |
| Identity `∀ x y, ⟪B x,y⟫ = -⟪x,B y⟫` | source | Precisely the skew-symmetry in (2.11), in an orthonormal basis. |
| Point `x` and identity `r x = a + B x` | source | Global affine representative of the displacement on Ω. |
| `SymUnitTensorField` parameter `d` | typing | Ambient finite dimension; instantiated by the theorem. |
| `SymUnitTensorField` parameter `Ω` | typing | The same domain, not a second domain assumption. |
| Supremum binder `Φ : SymUnitTensorField d Ω` | standing | Dual characterization of the variation of a distribution. |
| `SymUnitTensorField.val` | typing | Real matrix component functions indexed by `Fin d`. |
| `SymUnitTensorField.smooth` | standing | Smooth distributional tests; every component is C∞. |
| `SymUnitTensorField.compact` | standing | Every component has compact support. |
| `SymUnitTensorField.inside` | standing | Each topological support is contained in Ω, hence genuinely compactly supported in Ω. |
| `SymUnitTensorField.symm` | source | Testing the symmetric gradient uses symmetric tensors. |
| `SymUnitTensorField.bound` | standing | Unit Frobenius ball in the dual norm; norm equivalence is checked below. |
| Component index `i` in test fields and finite sums | typing | The source's 1,…,N coordinates, indexed from zero. |
| Component index `j` in test fields and finite sums | typing | The source's 1,…,N coordinates, indexed from zero. |
| Points `x` in the test bounds and pairings | typing | All ambient points; integration is restricted to Ω. |
| `coordDeriv` parameter `d` | typing | Ambient dimension. |
| `coordDeriv` parameter `f` | typing | Smooth scalar component being differentiated. |
| `coordDeriv` parameter `i` | typing | Coordinate direction. |
| `coordDeriv` parameter `x` | typing | Integration point. |

## Proof sketch, scope and witness dependencies

For any compactly supported smooth symmetric tensor test, scale it into the
unit ball and also test its negative. The zero supremum then forces its strain
pairing to vanish. Taking diagonal and symmetric off-diagonal elementary tests
shows every distribution εᵢⱼ(u)=0. Distributional derivatives commute, and

    ∂ⱼ∂ₖuᵢ = ∂ⱼεᵢₖ(u) + ∂ₖεᵢⱼ(u) − ∂ᵢεⱼₖ(u) = 0.

On an interior ball mollification therefore makes u affine on smaller balls.
Passing to distributions shows u itself is affine there. Overlapping balls
have identical affine coefficients because two affine functions equal on a
nonempty open intersection are identical. Connectedness joins the balls and
yields global coefficients a,B; zero symmetric gradient forces B+Bᵀ=0.
Integrability identifies u with that affine field almost everywhere. This
argument uses neither boundedness nor boundary smoothness, so the Euclidean
setting generalization is justified under `plan.md`, section 14. For d=0 the
codomain is the zero vector space and the assertion is immediate.

The coefficients and r may depend on Ω and u, and no bound or uniform choice
is asserted. The source uses distributions; the Statement explicitly confines
this note to L¹ fields, exactly the BD use, without pretending to establish a
larger distributional regularity theorem. Zero fields on balls or on all of
Euclidean space witness nonvacuity. On unbounded sets integrability may exclude
some nonzero rigid motions; it does not exclude u=0 or invalidate the conclusion.
`IsConnected` excludes the empty set; R21 authorizes this precise predicate.

For the corrected source sentence, take two separated balls in Rᵈ, d≥1,
and set u=0 on one and u=a≠0 on the other. Interior strain is zero. A global
affine rigid r vanishing on the first ball must vanish everywhere, contradicting
its value on the other. This is a counterexample to the uncorrected source,
not to the reviewed statement. The correction is already recorded in the
ruling and SPEC log; no separate Temam–Strang misprint file was found, and none
was created because this task authorizes only the four comparisons.


## Definitions, junk values and representatives

The relevant bodies are in
`lean/AnalysisBase/Spec/BoundedVariation/Deformation.lean:38`–83,
`lean/AnalysisBase/Spec/BoundedVariation/Basic.lean:24`–29, and, when used,
`lean/AnalysisBase/Spec/Domains/LipschitzBoundary.lean:25`–65.

- **Bodies: PASS in the hypotheses of this target.** `coordDeriv` is the
  derivative in a Euclidean coordinate unit vector. In `deformationVariation`
  it is applied only to C∞ tests. Every derivative is bounded and compactly
  supported, so integrability of u makes every pairing a genuine integral.
  The test set is symmetric under Φ ↦ −Φ. Consequently the supremum of
  `ENNReal.ofReal` of the pairings equals the supremum of their absolute
  values: neither the sign nor clipping negative numbers loses information.
  The Frobenius bound controls both off-diagonal entries, as it should.
- **Carriers/types: PASS.** `E d` is real Euclidean d-space with its Euclidean
  norm, not a coordinate sup-norm replacement. The extended nonnegative
  variation accommodates infinity outside BD; the target excludes it wherever
  finiteness matters. Ambient functions and zero-extended measures represent
  functions and measures on Ω without imposing boundary conditions.
- **Independence of representatives: PASS.** All volume pairings and Lᵖ norms
  depend only on almost-everywhere classes on Ω. Values outside Ω play no
  role. No pointwise regularity of u is inferred from its arbitrary representative.
- **Characterization: PASS.** For integrable u the distributional strain acts
  on symmetric tests by minus the displayed pairing. Finiteness of this dual
  supremum gives a bounded functional on continuous symmetric tensor fields
  vanishing at the boundary; density and the finite-dimensional Riesz
  representation give exactly a finite symmetric matrix-valued Radon measure.
  Conversely that measure bounds all such pairings. Thus this is BD, not a
  smaller smooth class or a class defined by the conclusion. If V is its
  Frobenius variation and S is the sum of component variations used in (1.4),
  then V ≤ S ≤ d V by the pointwise inequalities between Frobenius and entrywise
  ℓ¹ norms of the polar matrix. This changes allowed domain/dimension constants,
  not the theorem. The test-space zero field exists even on the empty set.
- **Arbitrary choice: PASS.** These definitions contain no `Classical.choose`
  fallback. `noncomputable` supremum/integration is not selection of a convenient
  strain. Used outside its integrability hypotheses the totalized pairing could
  be junk; none of these targets makes that use. A fitting Lipschitz chart is
  only geometric data: its six fields do not assume a trace, compactness, or a
  Korn estimate. Exact local equality and positive radius prevent vacuous charts.

The rigid-motion definition, when used, also passes all five checks: its body
is an affine map with skew linear part, its continuous-linear carrier is the
finite-dimensional matrix carrier, existence does not choose coefficients,
and equality with u is asserted almost everywhere. On a nonempty open set in
positive dimension the coefficients are unique; in dimension zero the only
field and linear part are zero. A global representative of r imposes no
extension requirement on u outside Ω.

## Mechanical checks and audit boundary

`mfg.py coherence` reported 1097 notes, zero problems, and no warning about a
zero-argument Prop in any of these statement closures. It separately reported
426 upstream declarations without notes across the project; that inventory
warning is not a mathematical assumption. The target-specific upstream entries
are addressed below. The exported local closures were inspected as well as the
source files, so structure fields were not hidden by abbreviated signatures.

The target exists only in its challenge, with `sorry` as the target proof.
There is no production implementation of this declaration under `lean/`.
This is a fidelity verdict on the statement, not a claim of a checked proof.
No other auditor's comparison or seeded-test fixture was read. No audit record,
approval, or Git write was made. The only repository files changed are the four
requested comparisons. The completed comparison is checked with `mfg.py audit-form`.

The target-specific unnoted upstream entries are `MeasureTheory.ae`, `Real`,
`MeasureTheory.Measure`, `IsConnected`, `MeasureTheory.Integrable`,
`MeasureTheory.Measure.restrict`, `Filter.EventuallyEq`, `ENNReal`, `IsOpen`,
and `Set`. They express the ordinary measure-space, domain and L¹ hypotheses
and equality convention already examined above; none conceals a kernel theorem.
There is no scalar duality assertion, infinite-dimensional target, or use of
boundedness in L¹ to infer weak compactness.

Verdict: PASS

R21 accounts for the necessary connectedness correction. The note and Lean
agree on the integrable-field scope, and the distribution argument verifies
both rigidity and the removal of boundedness/boundary regularity assumptions.
