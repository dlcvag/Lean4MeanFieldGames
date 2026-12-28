# Fidelity comparison — Continuous functions with zero trace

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

Theorem 9.17, p. 288: Ω is an open set of class C¹; for every 1≤p<∞ and u∈W¹ᵖ(Ω) having a continuous representative on closure Ω, u vanishes at every point of ∂Ω if and only if u∈W₀¹ᵖ(Ω). Boundedness is not assumed. Section 9.4, p. 287 defines the zero space as the W¹ᵖ closure of C_c¹(Ω), equivalently C_c∞ by Remark 18. The continuous extension to the closure, not arbitrary boundary values of an a.e. representative, is essential. The source excludes p=∞. The implication from boundary vanishing holds on more general open sets, but the reverse needs boundary regularity (punctured-domain examples obstruct it).

Verdict: PASS — the equivalence is correct for the explicitly stated bounded Lipschitz domains and finite exponents; the continuous representative fixes boundary values.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Meaning / justification |
|---|---|---|
| n : ℕ | standing | Positive source dimension N=n+1. |
| Ω : Opens (Ambient (n+1)) | standing | Carrier and openness field encode the source convention. |
| p : ENNReal | source | Source exponent. |
| [Fact (1 ≤ p)] | source | Lower bound, including Fact.out. |
| hb : IsBounded Ω | ruled (plan.md, section 7, restricted statements) | The bounded restriction is explicit in Statement and Fidelity. |
| hΩ : HasLipschitzBoundary Ω | ruled (plan.md, section 14, most-general setting; proof sketch below) | Local Lipschitz graph condition generalizes source C¹ boundary. |
| x in HasLipschitzBoundary | ruled (plan.md, section 14, most-general setting; proof sketch below) | Every frontier point, with the hypothesis x∈frontier Ω. |
| c : LipschitzChart n (existential at each x) | ruled (plan.md, section 14, most-general setting; proof sketch below) | A local chart may depend on its boundary point. |
| LipschitzChart.motion | ruled (plan.md, section 14, most-general setting; proof sketch below) | Affine isometric equivalence to R×R^n: a rigid coordinate change. |
| LipschitzChart.graph | ruled (plan.md, section 14, most-general setting; proof sketch below) | Real graph function on the tangential Euclidean space. |
| LipschitzChart.lip | ruled (plan.md, section 14, most-general setting; proof sketch below) | Finite nonnegative Lipschitz constant, allowed to vary with chart. |
| LipschitzChart.radius | ruled (plan.md, section 14, most-general setting; proof sketch below) | Real chart radius. |
| LipschitzChart.lipschitz | ruled (plan.md, section 14, most-general setting; proof sketch below) | LipschitzWith lip graph, with all pairs of tangential points quantified. |
| LipschitzChart.radius_pos | ruled (plan.md, section 14, most-general setting; proof sketch below) | Strictly positive radius: the chart condition cannot be made vacuous by radius zero. |
| LipschitzChart.Fits | ruled (plan.md, section 14, most-general setting; proof sketch below) | Exact equality of the local domain with the strict epigraph after motion; not merely one inclusion. |
| hp : p ≠ ⊤ | source | Theorem 9.17 requires finite p; this is genuinely necessary for the closure definition. |
| u : W1p volume Ω p | source | Every Sobolev class. |
| f : Ambient (n+1) → ℝ | source | A representative continuous on the closure, extended arbitrarily elsewhere. |
| hf : ContinuousOn f (closure Ω) | source | Continuity up to every boundary point, not just interior continuity. |
| huf : value u =ᵐ[volume.restrict Ω] f | source | The continuous function represents this Sobolev class. |
| z in ∀ z∈frontier Ω, f z=0 | source | Every boundary point, not merely surface-a.e. vanishing. |
| u∈w1p0Submodule | source | Membership on one side of the equivalence, not assumed in both directions. |
| w1p0Submodule closure-of-test-jets membership | source | Finite-p closure agrees with Brezis by Remark 18. |
| W1p carrier: Lp jet (value, gradient) | source | Both components are Lp classes for restricted Lebesgue measure. |
| W1p membership: weak integration-by-parts identity | source | All directions and smooth compactly supported scalar tests. |
| TestFunction.toFun | source | Arbitrary real scalar test. |
| TestFunction.contDiff' | source | Smoothness of the test. |
| TestFunction.hasCompactSupport' | source | Compact topological support. |
| TestFunction.tsupport_subset' | source | Support lies inside the open domain, not just in the restricted measure space. |

## Source against note; note against Lean

Implementation: `lean/AnalysisBase/Sobolev/BrezisZeroTrace.lean:180`.
Contract: `Challenges/AnalysisBase/Sobolev/BrezisZeroTrace.lean:29`.
The source is Theorem 9.17, p. 288, with the closure bar on Ω visually checked.
The note's Statement explicitly restricts to bounded Lipschitz domains and its
Fidelity section admits that unbounded C¹ sets are not covered. Section 7
permits that restriction; this comparison does not certify the complete
unbounded-domain source statement.

The arbitrary f is universally quantified subject to both continuity on the
closure and a.e. agreement in Ω. An a.e. representative is not assigned
arbitrary boundary values: if two continuous-on-closure functions agree a.e.
in Ω, full support of Lebesgue measure makes them agree on Ω, and continuity
then on its closure. Taking a function on all ambient space is harmless:
any continuous function on the closed set can be extended by arbitrary values
outside it, since the hypothesis is only ContinuousOn that closed set.
The Lean conclusion is an iff with pointwise vanishing at all frontier points,
not merely a zero distributional trace or one implication.

## Boundary definitions and justified generalization

I read all six fields of `LipschitzChart`, `LipschitzChart.Fits`, and
`HasLipschitzBoundary` in `lean/AnalysisBase/Spec/Domains/LipschitzBoundary.lean:25–58`.
`Ambient` is EuclideanSpace; `ChartSpace` is the Euclidean product R×R^n, and
`graphRegion` is the strict epigraph. The equality in Fits is within a genuine
positive-radius ball. At a frontier point the chart centre must lie on the graph,
by the equality and continuity; an extra centre-on-graph premise is unnecessary.
The definition has no hidden extension-operator, trace, compactness, or embedding
hypothesis.

**Body: PASS.** These predicates state exactly local graph geometry.
**Carrier/type: PASS.** The motion is a rigid affine isometric equivalence in
dimension n+1, and the graph is scalar-valued on dimension n.
**Representative independence: PASS.** Domains and graphs are pointwise geometric
objects, not a.e. classes. **Characterization: PASS.** A local Lipschitz graph
extends to a globally Lipschitz graph by the real Lipschitz extension construction,
after shrinking its neighbourhood. Requiring `graph` on all of R^n therefore
adds no local restriction. Conversely Fits supplies a standard Lipschitz graph
chart. **Choice: PASS.** Charts are existentially quantified separately at every
boundary point; no arbitrary choice defines the domain or a theorem's truth.

The source prints C¹ regularity; it is not silently relabelled Lipschitz.
The note explicitly announces the generalization. Brezis's Comments item 1,
p. 312 discusses these weakenings. For the `ruled` classification under
`plan.md`, section 14, here is an independent justification: in a graph chart,
flatten by (t,y)↦(t−φ(y),y), reflect in t=0, and unflatten. The maps are
bi-Lipschitz, their a.e. derivatives are bounded, and their measure distortion
is controlled. The weak chain rule, established by smooth approximation and
change of variables, bounds the reflected W¹ᵖ norm. Compactness of the boundary
of a bounded domain provides a finite collection of smaller chart balls; a
smooth partition of unity plus an interior cutoff assembles a bounded extension
with fixed compact support. This uses only the listed geometric fields, not
the conclusion as an assumption. A C¹ source chart can be rotated to a C¹
graph by the inverse function theorem and then shrunk to a Lipschitz graph.
The concrete Euclidean setting and its use for Sobolev domains meet section 14.

## Independent equivalence proof and endpoint obstruction

If f vanishes on the boundary, truncate near zero by G(kf)/k, where G is C¹,
zero near zero and equals the identity away from zero. For finite p these
truncations converge in W¹ᵖ. On bounded Ω, continuity on the compact closure
and boundary vanishing put their supports a positive distance inside Ω.
Mollification makes them limits of actual interior test functions. Thus
u∈W₀¹ᵖ, without using boundary regularity in this direction.

Conversely local Lipschitz graph charts give a bounded trace map, by the
one-dimensional estimate along normal segments and a finite partition of
unity. It sends smooth interior tests to zero, hence sends their W¹ᵖ closure
to zero. On continuous representatives it is the boundary restriction.
Every boundary-centred ball has positive surface measure, since the local
graph contains a graph over an open tangential ball (counting measure in
dimension one). Continuity promotes surface-a.e. zero to pointwise zero.
This proves the generalized implication with precisely the listed fields.

The exclusion of p=∞ is substantive, as the note's linked explanation says.
On Ω=(0,1), f(x)=x(1−x) is Lipschitz and continuous on the closure, with zero
endpoint values, but is not in the W¹∞ closure of C_c∞(0,1). For every interior
test φ, φ′=0 near 0 while f′=1−2x has essential supremum approaching 1 there;
||f′−φ′||∞≥1. Hence the converse at infinity fails. This is a counterexample
to extending the theorem, not a counterexample to the audited statement.
Boundary regularity is also meaningful: in N≥2 a smooth function equal to
one near 0 and supported in a ball gives, on the punctured ball, a continuous
representative with f(0)=1 but a W₀¹ᵖ class for 1≤p<N, since a point has zero
p-capacity. Such a puncture is excluded by the genuine graph condition.

## Nonvacuity, choices and readability

On a ball, an interior smooth bump satisfies both sides. The constant function
f=1 represents a Sobolev class but satisfies neither side. These examples
check both directions nontrivially; u=f=0 is an additional simple witness.
Empty Ω gives the correct vacuous boundary condition and zero space. There is
no conclusion constant whose dependence could be hidden, and no conclusion
witness is allowed to change f after checking boundary values. The local
extension and trace constants in the proof may depend only on the domain and
p. No junk derivative or nonintegrable integral appears in the statement.
The closure-space definition, rather than an informal “zero boundary” label,
is essential and was checked explicitly. The hypotheses are ordinary domain
regularity, Sobolev membership and continuity, and the target is the actual
boundary equivalence in its declared scope.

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
