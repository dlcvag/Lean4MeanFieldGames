# Fidelity comparison: BD-Poincare-Korn

Auditor: codex. Date: 2026-12-15.

## Source premises reconstructed before opening the note or Lean

This section was written before reading the note, its solution, or its challenge.
No other system's comparison was consulted.

1. Strauss, *Variations of Korn's and Sobolev's Inequalities* (1973),
   `literature/papers/Strauss1973/Strauss1973.pdf`, printed p. 207
   (PDF page 4), Theorem 1: fix a bounded domain Ω in real n-dimensional
   Euclidean space. The exponent is p = n/(n−1), hence the finite-exponent
   theorem concerns n ≥ 2. For every real vector field u in H₀¹ᐧᵖ(Ω),
   ‖u‖_{Lᵖ(Ω)} ≤ C Σᵢⱼ ‖Dⱼuᵢ + Dᵢuⱼ‖_{L¹(Ω)}.
   The space is the completion of C₀¹(Ω) in the norm comprising the Lᵖ
   norms of the function and its gradient. The constant is independent of u;
   the source explicitly allows dependence on everything else. There is no
   assumption of an inequality for u among the premises. Convexity,
   piecewise C¹ boundary, and zero means belong to Theorem 2, not Theorem 1.
   The proof starts on p. 208 with C₀¹ functions, extended by zero to ℝⁿ.
   I visually checked the scanned theorem and the convention for p.
2. Van Schaftingen, *Endpoint Sobolev Inequalities for Vector Fields and
   Cancelling Operators*, `literature/papers/VanSchaftingen2023/2305.00840v1.pdf`,
   p. 3, equation (2.5): for every u ∈ C_c^∞(ℝⁿ,ℝⁿ),
   (∫ |u|^{n/(n−1)})^{1−1/n} ≤ C₆ ∫ |D_sym u|,
   where D_sym u = (Du + (Du)ᵀ)/2. Dimension exceeds one for this finite
   exponent. The constant is uniform over the vector fields, and the ambient
   norms are fixed. The surrounding setting has finite-dimensional real
   vector spaces and constant-coefficient operators. This is the compactly
   supported smooth whole-space Korn–Sobolev inequality, not a statement
   assuming its own estimate, nor the full measure-valued BD embedding.

The expected quantifier order is: for each admissible dimension (and domain,
when using Strauss's formulation), there exists a positive finite constant,
then for every admissible vector field the estimate holds. The constant may
not depend on that vector field or the size of its support in the whole-space
formulation.

### Primary source addendum and reading-order limitation

The initial source search located the supporting Korn–Sobolev references.
Opening the note then identified its actual primary source as Temam–Strang,
Proposition 2.4. The note and the challenge outline were therefore seen before
this primary-source reconstruction; the requested premises-first procedure was
not fully satisfied. This limitation is recorded rather than presenting the
initial reconstruction as a reconstruction of Proposition 2.4. The solution
and the definitions have not yet been opened at this point.

Temam–Strang, *Functions of Bounded Deformation* (1980),
`literature/papers/TemamStrang1980/TemamStrang1980.pdf`:

- Standing assumptions (p. 9, (1.1)): Ω is an open bounded subset of ℝᴺ,
  its boundary is a C¹ manifold, and Ω lies locally on one side of it.
- Definition 1.1 (p. 9): u ∈ L¹(Ω;ℝᴺ), with all distributional symmetric
  derivative components εᵢⱼ(u) = (∂ⱼuᵢ + ∂ᵢuⱼ)/2 finite signed measures.
  The equivalent directional formulation quantifies over every α ∈ ℝᴺ.
  All norms and derivatives use orthonormal coordinates and Lebesgue measure.
- The rigid-motion kernel (p. 17, (2.11)) consists of x ↦ a + bx, where
  a ∈ ℝᴺ and b is a real skew-symmetric N by N matrix.
- Proposition 2.4 (p. 18, (2.16), visually checked): for every u ∈ BD(Ω)
  there is a rigid motion r such that
  ‖u−r‖_{L^{N/(N−1)}(Ω)} ≤ c₂(Ω) Σᵢⱼ ‖εᵢⱼ(u)‖_{M₁(Ω)}.
  The following sentence explicitly makes c₂ depend only on Ω.
  Thus ∃c₂ precedes ∀u, while ∃r follows ∀u. No zero boundary value,
  compact support, smoothness of u, prescribed rigid motion, or assumed
  Poincaré inequality occurs among the premises.
- The printed kernel claim and Proposition 2.4 need connectedness: on two
  disjoint balls take unequal constant translations on the two components.
  This has zero strain but agrees with no single rigid motion. The project
  records the correction in `pending_decisions.md`, R21, and
  `docs/SPEC_CHANGES.md`, entry of 10 December 2026. R22 in those records
  specifies the critical exponent and its one-dimensional infinity endpoint.

## Verdict and scope

Verdict: PASS

The mathematical statement is faithful to Proposition 2.4 with the recorded
connectedness correction and critical-exponent endpoint, and the explicitly
disclosed Lipschitz-domain generalization justified below. No excess hypothesis,
weak replacement target, or junk-value escape was found. This verdict concerns
mathematical fidelity; the reading-order limitation above remains part of this
comparison. No other comparison was read, no audit was recorded, and no build
or kernel replay was performed.

## Source against note; note against Lean

The note states the full critical-exponent estimate modulo one rigid
displacement, for every BD field. Its Fidelity section correctly identifies
Proposition 2.4, the C¹ assumption in the paper, the change to Lipschitz boundary,
the missing connectedness assumption, the infinity endpoint, and the norm
conversion. The supporting Strauss and Van Schaftingen citations describe an
ingredient, not the primary theorem. Their copies and the proposed bibliography
entries have been checked. Temam's unavailable book is explicitly not relied on.
The empty `sources` front-matter list does not erase the concrete, checked
citations in Fidelity, though machine-readable citation metadata is incomplete.

The declaration is at
`lean/AnalysisBase/BoundedVariation/DeformationLipschitz.lean:47`; its challenge
is at `Challenges/AnalysisBase/BoundedVariation/DeformationLipschitz.lean:43`.
A text comparison of their complete signatures, normalizing whitespace only,
returned equality. The generated statement in the note also agrees.

Write N = n + 1. The exponent `(n + 1 : ℝ≥0∞) / n` is N/(N−1) for n > 0,
and is infinity for n = 0. This is extended-nonnegative division, not real
`1 / 0 = 0`. `C : ℝ≥0` is finite and nonnegative; its coercion into ℝ≥0∞
cannot supply infinity. It is chosen before u, and thus depends only on the
domain and its dimension. Proof arguments for domain properties introduce no
additional mathematical parameters. The witness r may depend on u and Ω;
there is no prescribed projection or uniform choice of r. These dependencies
match the source. Allowing C = 0 does not weaken an existence assertion about
a nonnegative estimate: any valid C can be increased to a positive constant.

The Frobenius norm in the dual definition of total deformation changes only
the constant. If ε is the symmetric matrix-valued measure, then
|ε|_F(Ω) ≤ Σᵢⱼ |εᵢⱼ|(Ω) ≤ N |ε|_F(Ω).
For example, dominate all components by their summed variation and apply the
finite-dimensional ℓ²/ℓ¹ inequalities to their densities, then integrate.
Thus the paper's constant can be multiplied by N. The conclusion remains
uniform in u, and is an actual L^{N/(N−1)} estimate, not merely an L¹ estimate.

## Binder and hypothesis classification

Rows below include the quantified witnesses and every field of the two
project structures in the statement's definition closure. Repeated parameters
of definitions are identified with the theorem's parameters; d means N = n+1.
The `HasBDDerivative`, `SmoothTest`, and `bdNorm` declarations are useful for
comparison/proof but do not occur in this target's definition closure.

| Binder or hypothesis | Classification | Meaning or justification |
|---|---|---|
| `n : ℕ`, with ambient dimension `n + 1` | ruled (pending_decisions.md, R22; docs/SPEC_CHANGES.md, 10 December 2026) | Positive dimension; includes the specified one-dimensional endpoint. |
| `Ω : Set (E (n + 1))` | standing | Source p. 9 fixes a Euclidean domain. |
| `hΩ : IsOpen Ω` | standing | Source p. 9. |
| `hb : Bornology.IsBounded Ω` | standing | Source p. 9. |
| `hc : IsConnected Ω` | ruled (pending_decisions.md, R21; docs/SPEC_CHANGES.md, 10 December 2026) | Corrects the disconnected-domain counterexample; includes nonemptiness. |
| `hL : HasLipschitzBoundary Ω` | ruled (plan.md, section 14, The setting) | Disclosed generalization within the concrete Euclidean setting; proof sketch below. |
| `C : ℝ≥0` | source | Finite domain-dependent estimate constant, chosen before u. |
| `u : E (n + 1) → E (n + 1)` | source | Arbitrary vector field, represented on the ambient space. |
| `MemBD Ω u` | source | Source Definition 1.1. |
| `MemBD`: `Integrable u (volume.restrict Ω)` | source | L¹ membership required in Definition 1.1. |
| `MemBD`: `deformationVariation Ω u < ⊤` | source | Equivalent finite-measure strain condition, justified below. |
| `r : E (n + 1) → E (n + 1)` | source | Rigid displacement chosen separately for each u. |
| `IsRigidMotion r` | source | Proposition 2.4 and (2.11). |
| `IsRigidMotion`: witness `a : E d` | source | Translation in (2.11). |
| `IsRigidMotion`: witness `B : E d →L[ℝ] E d` | source | Matrix b in (2.11); all finite-dimensional linear maps are continuous. |
| `IsRigidMotion`: universally quantified `x : E d` in skew-adjointness | typing | Expresses the matrix identity against vectors. |
| `IsRigidMotion`: universally quantified `y : E d` in skew-adjointness | typing | Expresses the matrix identity against vectors. |
| `IsRigidMotion`: `⟪B x,y⟫ = -⟪x,B y⟫` for every x,y | source | Exactly skew-symmetry in orthonormal coordinates. |
| `IsRigidMotion`: `x : E d` in the affine identity | source | The identity holds at every point. |
| `IsRigidMotion`: `r x = a + B x` for every x | source | Formula (2.11), extended to ambient space. |
| `HasLipschitzBoundary`: `x : Ambient (n+1)` | standing | Local boundary charts are considered at each boundary point. |
| `HasLipschitzBoundary`: `x ∈ frontier Ω` | standing | Boundary location of the local representation. |
| `HasLipschitzBoundary`: witness `c : LipschitzChart n` | ruled (plan.md, section 14, The setting) | Local graph chart for the generalized boundary class. |
| `HasLipschitzBoundary`: `c.Fits Ω x` | standing | One-sided local graph representation, corresponding to source (1.1). |
| `LipschitzChart.motion` | typing | Affine isometry implements orthonormal coordinates and translation. |
| `LipschitzChart.graph` | ruled (plan.md, section 14, The setting) | Lipschitz graph replacing a C¹ graph; local-to-global extension is harmless. |
| `LipschitzChart.lip : ℝ≥0` | typing | Finite Lipschitz constant of the graph. |
| `LipschitzChart.radius : ℝ` | typing | Radius of a coordinate neighborhood. |
| `LipschitzChart.lipschitz : LipschitzWith lip graph` | ruled (plan.md, section 14, The setting) | Regularity of the generalized graph; not an estimate on u. |
| `LipschitzChart.radius_pos : 0 < radius` | standing | A genuine neighborhood, not a zero-radius vacuity. |
| `Fits`: equality of the transformed domain in the ball with `graphRegion` in that ball | standing | Encodes the one-sided boundary convention. |
| `graphRegion`: arbitrary carrier type for the tangential coordinate | typing | Instantiated here with n-dimensional Euclidean space. |
| `graphRegion`: graph argument and point variable | typing | Set-builder notation for `graph x.snd < x.fst`. |
| `deformationVariation`: `Φ : SymUnitTensorField d Ω` under the supremum | standing | Dual description of the total variation of a symmetric tensor measure. |
| `SymUnitTensorField.val` | standing | Tensor components of the test field. |
| `SymUnitTensorField.smooth` | standing | Smooth distributional tests. |
| `SymUnitTensorField.compact` | standing | Compactly supported distributional tests. |
| `SymUnitTensorField.inside` | standing | Support contained in Ω, so no boundary trace is imposed on u. |
| `SymUnitTensorField.symm` | standing | Tests in the symmetric-tensor space dual to strain. |
| `SymUnitTensorField.bound` | standing | Unit Frobenius ball; equivalent to the source's component norm up to dimension factors. |
| `i : Fin d` in the tensor fields and their conditions | typing | First orthonormal coordinate index. |
| `j : Fin d` in the tensor fields and their conditions | typing | Second orthonormal coordinate index. |
| `x : E d` in the pointwise tensor bound and integral | typing | Spatial point; the bound is required everywhere. |
| `coordDeriv`: function argument `f : E d → ℝ` | typing | Instantiated only with smooth test components here. |
| `coordDeriv`: coordinate `i : Fin d` | typing | Direction of the coordinate partial derivative. |
| `coordDeriv`: evaluation point `x : E d` | typing | Point at which that derivative is evaluated. |

There is no parameter asserting compact embedding, a trace theorem, the
Korn inequality itself, or a fixed proposition in this table or these bodies.
The affine-isometry and continuous-linear-map fields are standard Mathlib
objects, with their ordinary laws, not project bundles concealing analytic
premises.

## Independent justification of the disclosed generalizations

For a bounded connected Lipschitz Ω, let R be the finite-dimensional space of
rigid displacements restricted to Ω, and choose a bounded projection
P : L¹(Ω;ℝᴺ) → R. Such a projection exists because R is finite dimensional;
its coordinate functionals extend continuously from R by Hahn–Banach.
If ‖u−Pu‖₁ ≤ A |εu|(Ω) failed, normalize a sequence vₖ with Pvₖ = 0,
‖vₖ‖₁ = 1, and |εvₖ|(Ω) → 0. BD compactness on bounded Lipschitz domains
provides an L¹-convergent subsequence. Lower semicontinuity gives zero strain
for its limit v. The distributional identity
∂ⱼ∂ₖvᵢ = ∂ⱼεᵢₖ(v) + ∂ₖεᵢⱼ(v) − ∂ᵢεⱼₖ(v)
then makes v affine with skew linear part on the connected domain. Thus
v ∈ R, but Pv = 0 and ‖v‖₁ = 1, a contradiction. Consequently
‖u−Pu‖_{BD} ≤ (A+1)|εu|(Ω).

Lipschitz graph charts give the L¹ trace estimate for BD: slicing the scalar
projections u·ξ along inward directions controls their boundary values by
interior L¹ mass and directional strain. Choose finitely many spanning inward
directions in each chart, integrate the slice bounds, and cover the compact
boundary by finitely many charts. This yields
‖trace w‖_{L¹(∂Ω)} ≤ B‖w‖_{BD(Ω)}. Extension by zero therefore has total
strain at most B'‖w‖_{BD(Ω)}, the extra strain being the boundary measure
from the symmetrized trace-normal product. Whole-space Strauss applied after
mollification, with Fatou on a subsequence converging almost everywhere, gives
‖w‖_{L^{N/(N−1)}(Ω)} ≤ S B'‖w‖_{BD(Ω)} for N ≥ 2.
Apply this to w = u−Pu. The constants depend only on the fixed domain and
N. This argument uses the usual BD compactness theorem (proved using interior
translation bounds and boundary-strip control), not the false assertion that
mere L¹ boundedness implies weak compactness.

This is a proof sketch of the Lipschitz generalization, not a claim that
Temam–Strang printed it with that boundary hypothesis. It stays in the explicit
Euclidean Sobolev/PDE setting allowed by `plan.md`, section 14, and serves the
Lipschitz-domain trace and plasticity applications identified by the note.
A locally defined Lipschitz graph can be extended to a global graph with the
same Lipschitz constant by the scalar Lipschitz extension formula; shrinking
the chart ball preserves the local representation. Thus the globally defined
graph field is not an extra geometric restriction.

For N = 1, every nonempty bounded connected open Ω is an interval. Strain is
just the scalar distributional derivative, so BD = BV. A BV representative
has essential oscillation at most its total variation. Subtracting a constant
between its essential lower and upper bounds gives the required L∞ estimate.
The only skew-adjoint linear map on ℝ is zero, so this constant is exactly an
allowed rigid displacement. This verifies the endpoint independently of the
singular finite-exponent formula in the paper.

## Definitions, representatives, and arbitrary choices

These are checks of the definitions used by the theorem, not separate audits
of unrelated declarations in the same files.

| Definition | Body | Carrier/type | Representatives | Characterization | Arbitrary choices |
|---|---|---|---|---|---|
| `E`, `Ambient`, `ChartSpace` | PASS: Euclidean spaces, with the chart product carrying its ℓ² norm. | PASS: ℝᴺ and ℝ × ℝⁿ. | PASS: actual vectors, no quotient representatives. | PASS: orthonormal coordinate model of the source. | PASS: no chosen junk value. |
| `coordDeriv` | PASS in this use: Fréchet derivative evaluated on a coordinate unit vector. | PASS: real derivative of scalar tests. | PASS: tests are actual smooth functions. | PASS: agrees with the source partial derivative on every test used. | PASS in this use: differentiability excludes the totalized zero fallback. |
| `SymUnitTensorField` | PASS: smooth, compact, interior-supported, symmetric unit fields. | PASS: real symmetric matrix test fields. | PASS: no quotient choice. | PASS: precisely the unit dual tests for Frobenius variation. | PASS: no chosen test; supremum ranges over all, including zero and both signs. |
| `deformationVariation` | PASS under `MemBD`: supremum of the distributional pairings. | PASS: extended nonnegative variation, forced finite here. | PASS: invariant under equality almost everywhere in Ω and arbitrary changes outside Ω. | PASS: total Frobenius variation of the symmetric distributional gradient. | PASS: supremum, not `Classical.choose`; no arbitrary representative. |
| `MemBD` | PASS: L¹ plus finite strain variation. | PASS: predicate on ambient representatives of vector fields on Ω. | PASS: unchanged by equality almost everywhere in Ω. | PASS: equivalent to the finite-measure strain definition. | PASS: no chosen derivative or default field. |
| `IsRigidMotion` | PASS: translation plus skew-adjoint linear map. | PASS: globally defined affine vector field. | PASS: the conclusion compares it to u only almost everywhere in Ω. | PASS: exactly infinitesimal rigid displacements, not finite rotations. | PASS: existential witnesses, not an arbitrary selected function. |
| `graphRegion`, `Fits`, `HasLipschitzBoundary` | PASS: strict epigraph locally identified with Ω at every boundary point. | PASS: Euclidean domain, affine-isometric chart, positive-radius neighborhood. | PASS: independent of chart choice; a geometric point-set property. | PASS: one-sided Lipschitz boundary; continuity forces the boundary point onto the graph. | PASS: existential charts, no fallback chart or assumed analytic estimate. |

For the variation characterization, smooth symmetric tests pair with εu by
integration by parts. The sign is harmless because −Φ is also an admissible
test; taking `ENNReal.ofReal` loses no part of the supremum. A finite supremum
bounds each scalar component distribution: diagonal tests isolate diagonal
components, and symmetric off-diagonal tests isolate off-diagonal components
with the appropriate fixed factor. Riesz representation gives finite signed
measures, and conversely a finite symmetric tensor measure bounds every test.
Smooth compact tests recover its full variation by approximation. The local
bridge `memBD_iff_exists_hasBDDerivative` at
`lean/AnalysisBase/BoundedVariation/DeformationStructure.lean:51` explicitly
states the equivalence with the measure formulation; I inspected its statement
and construction as supporting evidence, without rebuilding it.

## Vacuity, junk values, readability, and known traps

The hypotheses are satisfiable: take a Euclidean ball and the zero field.
The ball is open, bounded, connected, and has smooth, hence Lipschitz, boundary.
The zero field is integrable, every strain pairing is zero, and its total
variation is zero. Take r = 0 with a = 0 and B = 0. More substantively, smooth
nonrigid fields supported in the ball have finite positive strain and are
covered. The project has `memBD_of_contDiff` in
`lean/AnalysisBase/BoundedVariation/DeformationC1Field.lean:119` and
`memBD_rigid_of_isBounded` in
`lean/AnalysisBase/BoundedVariation/DeformationBasic.lean:414` as existing
witness-producing lemmas. No new Lean witness was compiled for this audit.

There is no nonintegrable-pairing loophole. `MemBD` explicitly requires
integrability of u. Every test derivative is continuous and compactly
supported, hence bounded; each uᵢ∂ⱼΦᵢⱼ is integrable on Ω, and so is the finite
sum. Thus the Bochner integrals in `deformationVariation` are genuine
integrals. This is also the purpose of `integrable_pairing_term` at
`lean/AnalysisBase/BoundedVariation/DeformationBasic.lean:75`.
`coordDeriv` differentiates the smooth test, not the possibly nonsmooth u.

The conclusion uses `eLpNorm`, which remains infinity when the norm diverges,
not a conversion to a real value that would turn infinity into zero. Since C
and the strain variation are finite, its right-hand side is finite. Moreover,
u−r is measurable almost everywhere: u is integrable and r is continuous.
Consequently the estimate really entails critical Lᵖ membership. The proof's
`toNNReal` conversion of intermediate constants is justified explicitly by
their finiteness, and does not change the public statement.

The support trap is avoided: `SymUnitTensorField.inside` requires
`tsupport (val i j) ⊆ Ω`, in addition to compact support. It restricts the
*test fields*, not u, so arbitrary boundary traces remain covered. The target
space is exactly finite-dimensional real Euclidean space; no vector-valued
Banach-space assumption is missing. No assertion about the dual of L∞ occurs.
No weak subsequence is inferred from mere L¹ boundedness. The zero-strain
case forces equality almost everywhere with a single rigid displacement, as
it should; connectedness is what makes that kernel description valid.
The empty domain is excluded by `IsConnected`; the same inequality there
would be trivial, so no analytic endpoint is lost.

Every hypothesis has the ordinary mathematical reading of an open bounded
connected Lipschitz domain or a field of bounded deformation. There is no
artificial regularity bundle or tautological assumed estimate. The statement
is the full estimate modulo rigid displacements, including its critical
exponent and one-dimensional endpoint, rather than a proof ingredient passed
off as Proposition 2.4.

## Mechanical checks

`mfg.py coherence` completed with `1592 notes, 0 problems`. It printed no
statement-specific warnings and no warning about a zero-argument Prop in this
statement's closure. It also printed the repository-wide informational backlog
of 371 upstream declarations without notes; that is not a hidden premise of
this theorem. Direct inspection of the project definitions above found no
fixed proposition masquerading as a hypothesis.

The comparison's form is checked with `mfg.py audit-form`. This check reads
the comparison only and does not certify the mathematical arguments or erase
the recorded reading-order limitation.
