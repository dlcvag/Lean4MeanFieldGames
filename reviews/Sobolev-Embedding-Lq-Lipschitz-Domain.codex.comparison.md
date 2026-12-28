# Fidelity comparison — Sobolev embedding on a Lipschitz domain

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

Corollary 9.14, pp. 284–285: Ω is open of class C¹ with bounded boundary, or a half-space. For each 1≤p≤∞ there is a continuous injection into L^{p*} if p<N, into each L^q with p≤q<∞ if p=N, and into L∞ if p>N. The constants can depend on Ω,p,q,N but are uniform in u. For p>N it additionally asserts a Hölder representative with exponent 1−N/p and bound by the full Sobolev norm. Bounded Ω permits all smaller q≥1 by finite measure. Comments item 1, p. 312 discusses Lipschitz weakenings, but does not itself print this complete generalized statement. Bounded-domain and L^q-only coverage must be distinguished from the full printed corollary.

Verdict: PASS — the quantitative finite-q embedding matches its disclosed bounded-domain scope; the generalization and separately handled endpoints are justified.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Meaning / justification |
|---|---|---|
| n : ℕ | standing | Positive source dimension N=n+1. |
| Ω : Opens (Ambient (n+1)) | standing | Carrier and openness field encode the source convention. |
| hb : IsBounded Ω | ruled (plan.md, section 7, restricted statements) | Boundedness is explicitly stated; the source also covers exterior domains and a half-space. |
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
| q : ENNReal | source | Target exponent, including lower exponents on bounded domains. |
| [Fact (1 ≤ p)] | standing | Source Sobolev convention and its Fact.out field. |
| hp : p ≠ ⊤ | ruled (plan.md, section 7 and section 14, separate endpoint results) | Finite branch; source infinity case follows from the linked L∞ result and finite measure, checked below. |
| hq1 : 1 ≤ q | source | Banach Lq exponent. |
| hq : q ≠ ⊤ | ruled (plan.md, section 7, restricted statements; section 14, Endpoints) | Finite-q scope, with the L∞/Hölder case explicitly delegated to another theorem. |
| hpq : p⁻¹ ≤ q⁻¹ + N⁻¹ | source | Critical exponent allowed for continuity, with bounded-domain downward inclusions. |
| C : ENNReal (existential before all u) | source | Uniform nonnegative embedding constant. |
| C ≠ ⊤ (conclusion) | source | Finiteness of the constant, essential to the inclusion. |
| u : W1p volume Ω p (universal conclusion) | source | Every Sobolev class after choosing the constant. |
| W1p carrier: Lp jet (value, gradient) | source | Both components are Lp classes for restricted Lebesgue measure. |
| W1p membership: weak integration-by-parts identity | source | All directions and smooth compactly supported scalar tests. |
| TestFunction.toFun | source | Arbitrary real scalar test. |
| TestFunction.contDiff' | source | Smoothness of the test. |
| TestFunction.hasCompactSupport' | source | Compact topological support. |
| TestFunction.tsupport_subset' | source | Support lies inside the open domain, not just in the restricted measure space. |

## Source against note; note against Lean

Implementation: `lean/AnalysisBase/Sobolev/LipschitzPoincareEmbedding.lean:367`.
Contract: `Challenges/AnalysisBase/Sobolev/BrezisLipschitzEmbedding.lean:28`.
The note clearly states bounded Ω, finite p,q and the absence of the Hölder
conclusion; its Fidelity section also says that unbounded domains are not
covered. The summary's “all ... except” must be read with that explicit domain
and exponent scope, not as a claim about exterior domains or the half-space.
This is an allowed restricted statement under section 7, not full coverage of
Corollary 9.14. The note's p. 284 citation is where the corollary starts; its
formulas and conclusions continue on p. 285, which I checked.

For p<N, hpq is q≤p*; the equality endpoint is correctly included here, unlike
compactness. For p=N it permits all finite q≥1, and for p>N likewise. The
extra q<p cases use finite measure; they would not follow on arbitrary unbounded
domains. In dimension one the target remains meaningful for p=1 and any finite q.
The note describes the separate direct one-dimensional argument.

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

## Proof of the generalized range and endpoint accounting

For N≥2, apply the bounded extension and the whole-space critical inequality
when p<N. Lower q by Hölder on a set of finite measure. If p≥N and q is finite,
first lower the input exponent to some 1≤r<N sufficiently close to N so that
r*≥q, then apply the preceding case; the strict choice r<N is possible for
every finite q. For N=1, the fundamental theorem of calculus applied to a
compactly supported extension gives the supremum bound from the L¹ derivative;
finite measure and exponent lowering yield every finite q. Constants depend
on the extension geometry and exponents but not u. This supplies the independent
proof required for the domain/exponent generalization.

The finite-p premise does not mean the inequality fails at infinity. The note
says explicitly that L∞→Lq on bounded Ω is the reason that branch is separate.
I checked its linked `Lipschitz-Domain-Morrey` result in
`lean/AnalysisBase/Sobolev/LipschitzMorrey.lean:244`: the target has no p≠⊤
hypothesis and gives the L∞ estimate for p>N, and for every p when N=1.
In particular it covers p=∞. Combining it with
||u||q≤|Ω|^(1/q)||u||∞ recovers every missing finite-q infinity-input case.
The q=∞ supercritical and Hölder results are separately named in the note and
also include p=∞. This is justified separation under section 14, not a claim
that a valid endpoint is false. It does not turn the present target into the
full source corollary on unbounded domains.

## Constant, inclusion, witnesses and junk values

The signature has `∃ C, C≠⊤ ∧ ∀ u, ...`: C may depend on n,Ω,p,q and the
fixed geometric data, never on u. Dependence on q is necessary when p=N and
matches the source's assertion of a continuous injection for each q. An
existential nonnegative extended constant with C≠⊤ is equivalent to a finite
nonnegative real constant. The Sobolev extended norm is finite. Consequently
the inequality actually forces finite eLpNorm, and the already measurable value
class belongs to Lq. No infinite-right-side or nonmeasurable-function loophole
turns this into an empty assertion.

A ball in R³ with p=2,q=6 checks the critical continuous endpoint; p=q=2 is
another nontrivial case. Smooth bumps and constants on a bounded domain give
actual inputs. If Ω is empty, all norms vanish as they should. Reciprocal
exponents are positive and finite, and N=n+1 excludes a zero denominator.
The statement is an estimate on the entire Sobolev space, not a test-function
lemma, and all hypotheses have standard mathematical meanings.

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
