# Fidelity comparison — Rellich–Kondrachov on a Lipschitz domain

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

Theorem 9.16, pp. 285–286: Ω is bounded, open and of class C¹. For each 1≤p≤∞ the injections are compact: into L^q for 1≤q<p* when p<N; into L^q for p≤q<∞ when p=N; into C(closure Ω) when p>N. Bounded-domain finite-measure inclusion also gives the smaller q. Compactness is a property of the inclusion map on the whole Sobolev space, not a choice of map per function. The critical p*=Np/(N−p) endpoint is excluded in the subcritical case. Comments on Chapter 9, item 1, p. 312 mentions Lipschitz and other domain regularity weakenings, without printing a complete replacement theorem. A Lipschitz-domain version therefore needs its own justified correspondence; an L^q-only version does not literally state compactness into C(closure Ω).

Verdict: PASS — the explicitly limited Lq theorem is faithful, with the stronger Lipschitz-domain setting justified and the omitted supercritical endpoints covered separately.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Meaning / justification |
|---|---|---|
| n : ℕ | standing | Positive source dimension N=n+1. |
| Ω : Opens (Ambient (n+1)) | standing | Carrier and openness field encode the source convention. |
| hb : IsBounded Ω | source | Boundedness in Theorem 9.16. |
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
| p : ENNReal | source | Input exponent. |
| q : ENNReal | source | Target exponent; bounded-domain lower exponents follow by finite measure. |
| [Fact (1 ≤ p)] | standing | Source Sobolev range; Fact.out adds only this inequality. |
| [Fact (1 ≤ q)] | source | Source target range; Fact.out adds only this inequality. |
| hp : p ≠ ⊤ | ruled (plan.md, section 7 and section 14, separate endpoint results) | The linked compact L∞ target includes p=∞; see the explicit endpoint check below. |
| hq : q ≠ ⊤ | ruled (plan.md, section 7, restricted statements; section 14, Endpoints) | Finite-q scope is explicit; supercritical q=∞ is a separate target. |
| hpq : p⁻¹ < q⁻¹ + N⁻¹ | source | Strict subcritical compactness range, with bounded-domain smaller q included. |
| T : W1p →L[ℝ] Lp q (existential conclusion) | source | One continuous linear inclusion operator for the fixed domain/exponents. |
| IsCompactOperator T | source | Conclusion of compactness, not a premise. |
| u in ∀ u, T u =ᵐ value u | source | Every Sobolev class, for the same operator T. |
| x under the a.e. identity | source | Equality for restricted Lebesgue measure. |
| W1p carrier: Lp jet (value, gradient) | source | Both components are Lp classes for restricted Lebesgue measure. |
| W1p membership: weak integration-by-parts identity | source | All directions and smooth compactly supported scalar tests. |
| TestFunction.toFun | source | Arbitrary real scalar test. |
| TestFunction.contDiff' | source | Smoothness of the test. |
| TestFunction.hasCompactSupport' | source | Compact topological support. |
| TestFunction.tsupport_subset' | source | Support lies inside the open domain, not just in the restricted measure space. |

## Source against note; note against Lean

Implementation: `lean/AnalysisBase/Sobolev/BrezisRellich.lean:39`.
Contract: `Challenges/AnalysisBase/Sobolev/BrezisRellich.lean:29`.
The title, Statement and Fidelity all identify finite p and q, the bounded
Lipschitz setting, and the missing C(closure Ω) conclusion. Thus this is an
explicitly scoped result under `plan.md`, section 7, not a claim that one target
literally states every clause of Theorem 9.16. The source's C¹ bounded-domain
finite-q cases are all retained.

For N≥1 and finite positive p,q, the reciprocal inequality is q<Np/(N−p)
when p<N. If p=N it allows every finite q≥1, with q<p obtained from finite
measure; if p>N it allows all finite q≥1. The strict sign correctly excludes
the concentration endpoint. For example on a ball in R^N, 1≤p<N,
u_ε(x)=ε^{1−N/p}φ(x/ε) for a fixed nonzero interior bump is bounded in W¹ᵖ,
converges a.e. to zero, but has constant nonzero L^{p*} norm. Compactness at p*
would therefore be false. No such false endpoint is smuggled into hpq.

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

## Compactness proof, endpoints and uniformity

The extension just described carries a bounded W¹ᵖ family to one supported
in a fixed ball. Translation estimates and Kolmogorov–Riesz give compactness
in Lp for finite p. For q≤p use finite-measure inclusion. For q>p choose a finite
r>q in the continuous-embedding range, which the strict hpq makes possible;
interpolate strong Lp convergence with the uniform Lr bound to obtain strong
Lq convergence. This works at p=1 without assuming weak compactness of arbitrary
L¹-bounded families. It is the same substantive compactness as the source,
not compactness of a chosen finite-dimensional image.

I checked the actual separate endpoint declaration cited by the note:
`lean/AnalysisBase/Sobolev/LipschitzMorreyCompact.lean:407` gives a compact
value operator into L∞ for N<p≤∞. Its p=∞ proof factors through W^{1,N+1}
on the bounded domain. Composing it with the continuous finite-measure
inclusion L∞→Lq gives the p=∞, finite-q cases omitted from this particular
signature. Thus the endpoint is not discarded as false or merely unfinished;
it has the separate proof permitted by section 14. This comparison does not
upgrade the present target to a formally stated compact operator into
C(closure Ω), which remains outside its disclosed scope.

The single operator T is chosen after Ω,n,p,q but before all u. The a.e. identity
forces it to be the inclusion of value classes; it cannot be an arbitrary compact
zero operator. Its continuity is in the continuous-linear-map type, compactness
is an explicit conclusion, and injectivity follows from uniqueness of weak
gradients. There is no hidden bound or map that may depend on u.

A ball with N=3,p=q=2 and a nonzero interior bump gives an admissible nontrivial
case. Empty Ω is harmless. No measure-zero domain or inconsistent class instance
is required. N=n+1 prevents inverse-dimension junk, and finite positive exponents
make all reciprocal comparisons ordinary arithmetic. These are standard,
readable geometric and exponent hypotheses.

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
