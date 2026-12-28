# Fidelity comparison: C2 domain surface measure

## Source premises reconstructed before reading Lean

Evans and Gariepy, `literature/books/foundations/EvansGariepy2015.pdf`,
section 3.3.2, Theorem 3.8 (printed p. 119): for every Lipschitz map
f : R^n → R^m with n ≤ m and every Lebesgue measurable A ⊆ R^n,
the integral of the Jacobian on A equals the integral of the multiplicity
of f on A against H^n. The measures are Euclidean Lebesgue and normalized
Hausdorff measures. Injective parametrizations therefore give geometric surface
area. This is an area formula, not itself a strip convergence theorem.

Gomes and Ricciardi, `literature/papers/GomesRicciardi2026/final_version.tex`,
lines 665–691: Ω is an open bounded Euclidean domain. The oriented distance is
positive inside Ω and negative outside, with magnitude dist(x, ∂Ω). For a
bounded C^k domain there exists a positive tubular radius δ, depending on Ω,
such that d is C^k there. For sufficiently small δ every point in the band
has a unique nearest boundary point; for k ≥ 1 its projection is
x − d(x)∇d(x), and ∇d = −ν. The paper's later MFG assumption adds convexity
and hypotheses on H; these are not premises of the preceding geometric fact.

The citation metadata in `bibliography/mfgv10_nn.bib` identifies both sources;
the key ending in 2024 denotes the 2026 published Gomes–Ricciardi article.
Neither source prints the proposed continuous-test-function strip formula.
The note's Fidelity paragraph explicitly identifies it as a project lemma.
The independent expected consequence is: for each bounded open C² domain in
positive Euclidean dimension, and each real continuous function on its closure,
inner-strip volume integrals divided by strip width tend, from positive widths,
to its boundary integral against geometric codimension-one Hausdorff measure.
No convexity, connectedness, or compact support of the function is needed.
The empty domain gives zero on both sides. Any tubular radius and convergence
modulus may depend on the domain and function; surface measure must not depend
on an arbitrary chosen collar measure.

## Binder and hypothesis table

The theorem is at `lean/AnalysisBase/Domains/C2CollarSurfaceMeasure.lean:67`;
the challenge is at `Challenges/AnalysisBase/Domains/C2CollarSurfaceMeasure.lean:30`.
Classification refers to the geometric source premises above, or to the explicit
project-lemma ruling where the sources do not state the new conclusion.

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `n : ℕ` | standing | Finite Euclidean dimension, expressed as ambient dimension n + 1; n = 0 is retained. |
| `Ω : Set (Ambient (n + 1))` | source | The bounded open Euclidean domain; allowing empty and disconnected sets is justified below under the project-lemma ruling. |
| `U : Set (Ambient (n + 1))` | source | A neighborhood on which the source's oriented distance is smooth. |
| `hΩ : IsOpen Ω` | source | Openness of the domain. |
| `hb : Bornology.IsBounded Ω` | source | Boundedness of the domain. |
| `hU : IsOpen U` | source | An open neighborhood for local C² regularity. |
| `hFU : frontier Ω ⊆ U` | source | The smooth neighborhood contains the entire boundary. |
| `hd : ContDiffOn ℝ 2 (signed boundary-distance expression) U` | ruled (plan.md section 7, Restricted statements and project lemmas) | Uses the distance regularity provided by the source as the explicit premise of this project lemma; the proof below shows it suffices without assuming a separate boundary atlas. |
| `φ : Ambient (n + 1) → ℝ` | ruled (plan.md section 7, Restricted statements and project lemmas) | Arbitrary real test function for the new strip-limit formula; real targets also follow section 14. |
| `hφ : Continuous φ` | ruled (plan.md section 7, Restricted statements and project lemmas) | The project lemma expressly concerns continuous tests. The proof below establishes this class. |
| `ε : ℝ` (bound inside the limit function) | typing | The real strip-width parameter; the filter restricts it to positive values approaching zero. |
| `x : Ambient (n + 1)` (bound in distance, set, and integral expressions) | typing | Euclidean point variables of the displayed functions and integrals. |

No project-defined structure or bundle is a hypothesis of this statement.
`Ambient` is an abbreviation, not a structure imposing hidden hypotheses:
`lean/AnalysisBase/Spec/Domains/LipschitzBoundary.lean:27` defines it as
`EuclideanSpace ℝ (Fin n)`. In particular, neither `C2Collar`,
`HasLipschitzBoundary`, nor `IsC2Domain` is assumed here. Their use in the proof
does not add binders to the theorem.

## Independent mathematical proof and dependence

Suppose Ω is nonempty. Boundedness, openness, and positive ambient dimension
imply its boundary is nonempty and compact. At interior points sufficiently
near the boundary, d is the ordinary distance to that nonempty closed set.
Where this distance is differentiable its gradient has norm one: Lipschitzness
gives the upper bound, and moving toward a nearest point gives directional
slope minus one and the reverse bound. Interior points approach every boundary
point. Continuity of the gradient on U therefore gives |∇d| = 1 on the boundary.
The zero set of d is exactly the boundary, and its sign identifies the two
sides. The implicit function theorem now supplies C² boundary charts.
Compactness supplies a finite cover and a common tubular radius ρ > 0.
No connectedness or convexity was used.

Write ν = −∇d on the boundary. The inner tubular parametrization is
F(p,t) = p − tν(p), with p ∈ ∂Ω and 0 < t < ρ. It is injective for a sufficiently
small uniform ρ and parametrizes the inner strip of width ρ; its distance
coordinate is t. Its volume Jacobian relative to dH^n(p) dt is J(p,t), with
J(p,0) = 1 and J(p,t) → 1 uniformly on the compact boundary. Apply the area
formula in charts and a finite partition of unity. For 0 < ε < ρ it gives

    ε⁻¹ ∫_{inner strip ε} φ dx
      = ∫_{∂Ω} [ε⁻¹ ∫_0^ε φ(F(p,t)) J(p,t) dt] dH^n(p).

The boundary has finite H^n measure, since its finite graph cover has bounded
Jacobians on compact chart pieces. Uniform continuity of φ on a compact collar
and uniform convergence of J show that the bracket tends uniformly to φ(p).
Integration proves exactly the asserted limit. This proof also permits tests
continuous only on the closure; the explicitly advertised global continuous
tests are sufficient here, and every such closure-continuous real test extends
to the ambient Euclidean space by the extension theorem for closed sets.
Thus the global domain of φ causes no loss of boundary or inner-strip data.

All auxiliary radii may depend on Ω and its available neighborhood U; bounds
and convergence moduli may depend additionally on φ and dimension. The conclusion
introduces no existential constant, rate, or arbitrary witness. Its limit is the
fixed Hausdorff integral, independent of U or any choice of charts, normal
coordinates, or collar measure. This matches the expected geometric formula.
The proof also justifies the project lemma's empty/disconnected extension of
the usual source terminology “domain,” under plan.md section 7.

## Source against note, and note against Lean

The note is tagged `project-lemma`, explicitly says no printed source states
this formula, and identifies the area formula as background. It does not claim
to prove the paper's full MFG theorem or silently drop its Hamiltonian hypotheses.
The signed-distance regularity premise is exactly the one printed in the note;
the sources supply that premise for classical bounded C² domains.

The challenge and implementation have identical signatures, including all
implicit binders. Both use the positive-side filter `𝓝[>] 0`, not a two-sided
limit, and divide the inner strip integral by ε, not by 2ε. The dimension is
n + 1 and surface dimension n. Both integrate φ itself on the boundary. The
strip in the note and Lean is exactly `{x ∈ Ω | dist(x, ∂Ω) < ε}`. For a nonempty
open bounded Ω this equals `{0 < d < ε}`, so the Fidelity paragraph agrees too.
No existence of a limit, identity of surface measures, integrability, or
Gauss–Green theorem has been smuggled into a hypothesis.

## Definitions, junk values, and boundary cases

Although the audited result is a theorem, the definitions in its signature
were checked separately:

- Body: PASS. The inline signed distance has precisely the source's interior
  positive and exterior negative sign. The strip and restricted integrals have
  their advertised meanings.
- Carrier/type: PASS. `Ambient` has the Euclidean inner-product metric and its
  usual Lebesgue volume, not a coordinate sup norm. The target is real.
- Independence of representatives: PASS. The objects are actual points, sets,
  and continuous functions; there are no quotient representatives to choose.
- Characterization: PASS. `μHE[n]` is the normalized Euclidean Hausdorff measure,
  not an unspecified measure satisfying a subset of its properties. Its definition
  and normalization theorems were checked in
  `.lake/packages/mathlib/Mathlib/Geometry/Euclidean/Volume/Measure.lean:68`
  and at line 187. The normalization agrees with volume in dimension n and is
  preserved by isometries, hence agrees on n-dimensional Euclidean subspaces.
- Arbitrary choices/fallbacks: PASS. The public formula contains no
  `Classical.choose`, `limUnder`, or chosen measure. Classical decidability of
  set membership only enables the piecewise definition and changes no values.

For every ε > 0 the strip is measurable, bounded, and contained in Ω.
Continuity makes φ bounded on the compact closure of Ω, giving genuine volume
integrability. Compact C² boundary and its finite surface measure likewise give
genuine surface integrability. Thus neither Bochner integral is using the
nonintegrable-zero convention. No `fderiv` occurs in the signature; derivatives
used in the proof sketch are in the open smooth neighborhood. ε = 0 is excluded
by the approach filter, which is nontrivial, so the inverse-at-zero convention
cannot establish the limit.

If Ω is empty, the frontier and all strips are empty, and both integrals really
are zero. Although `infDist` on an empty set is zero, it cannot admit points into
an empty strip, or create a spurious surface integral. A nonempty bounded open
set in positive dimension cannot have empty frontier.

Nonvacuity also has a concrete nonempty witness: the unit ball, with
U = {x : 1/2 < ‖x‖ < 3/2} and d(x) = 1 − ‖x‖ on U. This is smooth there in
every ambient dimension n + 1. For n = 0, the interval (−1,1) has two boundary
points, `μHE[0]` gives mass one to each, and φ = 1 gives strip average 2 for
small ε. This checks both the endpoint and the one-sided normalization. No new
Lean witness or build was created for this read-only statement audit.

## Mechanical warnings, readability, and known traps

`mfg.py coherence` was run without `--write`. It exited 1 because
`docs/ledger.csv` is out of date, and warned that this note is proved while task
`C2-COLLAR-SURFACE-MEASURE` is open. These are record synchronization issues,
not mathematical assumptions or evidence of a false statement. It also reported
364 upstream declarations without notes project-wide. It emitted no warning of
a zero-argument Prop in this statement's closure. Direct inspection confirms
that the public signature has no such proposition or project bundle. No record
was changed to resolve these warnings.

All hypotheses have ordinary mathematical readings. The concrete Euclidean
setting follows plan.md section 14 and serves the stated boundary-measure bridge.
The conclusion is the actual continuous-test strip formula, not merely a helper
estimate. On a compact boundary such tests characterize the finite boundary
measure, so this is an adequate public formulation of the measure identity.
The internal proof constructs a collar from the stated geometry and rewrites
the established strip limit using the surface measure identity; it does not
assume either of these as premises.

The known compact-support-on-restricted-measure trap is absent: no compact
support claim occurs. There is no scalar duality assertion, vector-valued
integral with missing completeness, or weak compactness conclusion from an L¹
bound. No source misprint affecting this statement was found.

Verdict: PASS

The note and challenge faithfully state this explicitly declared project lemma.
The independent tubular-coordinate argument proves it under exactly the stated
geometric and continuity assumptions, including the empty-domain and n = 0 cases.
There are no excess hypotheses, hidden theorem assumptions, or junk-value shortcuts.
