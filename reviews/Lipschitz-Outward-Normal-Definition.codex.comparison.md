# Fidelity comparison (codex, 6 December 2026)

## Source reconstruction, written before reading the note body or Lean

Source files checked in `literature/books/foundations/`: `Evans2010.pdf` and `EvansGariepy2015.pdf`. Bibliography keys and editions match. Only citation-bearing lines of the notes were extracted to locate these passages; the statements and Lean were not opened before this reconstruction. No other comparison was read.

Evans Appendix C.1 p. 710 defines the outward unit normal for a bounded open C¹ domain; its local epigraph convention fixes the sign. Evans–Gariepy §4.3 pp. 156–157 and §5.8 p. 236 use an almost-everywhere outer unit normal for Lipschitz domains. In epigraph coordinates (y,t), outward means (Dg(y),−1)/sqrt(1+|Dg(y)|²), orthogonal to every tangent (h,Dg(y)h). Rigid changes of coordinates transport it by the inverse linear orthogonal map; translation does not act on a vector. The normal is canonical only surface-almost everywhere. Thus a formal total function may assign values at nondifferentiability points and off the boundary, but these choices must not determine the claimed geometric normal. Agreement of charts must be proved, not assumed as a domain hypothesis.

## Source → note → Lean

Verdict: PASS

The note describes the three definition bodies in `lean/AnalysisBase/Spec/Domains/OutwardNormal.lean` exactly. The change from last coordinate to first coordinate for height changes the written vector from (∇γ,−1) to (−1,∇γ), without changing its geometry. `LipschitzChart.outwardNormal` applies `motion.linearIsometryEquiv.symm`, not the inverse affine map to a vector. `IsOutwardNormal` tests equality a.e. in every fitting chart and explicitly includes Borel measurability. No challenge is designated for this definition note.

## Binder and bundle inventory

| Binder or hypothesis | Classification | Reason / expanded content |
|---|---|---|
| Implicit `n : ℕ` in all three definitions | standing | Tangential dimension; ambient dimension n+1 is positive. |
| `γ` in `graphNormal` | typing | Arbitrary total scalar function for the displayed totalized formula; geometric application is to the Lipschitz graph in a chart. |
| `y` in `graphNormal` | source | Tangential point where the graph normal is evaluated. |
| `c` in `LipschitzChart.outwardNormal` | source | Lipschitz graph chart. |
| `x` in `LipschitzChart.outwardNormal` | typing | Ambient point; evaluating away from the graph extends the representative without a geometric assertion there. |
| `LipschitzChart.motion` | source | Rigid coordinate change; the inverse, affine and isometry laws encode that change. |
| `LipschitzChart.graph` | source | Real graph function on the tangential Euclidean space. |
| `LipschitzChart.lip` | source | A finite nonnegative Lipschitz constant; no bound uniform over all domains is imposed. |
| `LipschitzChart.radius` | source | Radius of the local coordinate neighborhood. |
| `LipschitzChart.lipschitz` | source | The graph satisfies the Lipschitz inequality with that constant. |
| `LipschitzChart.radius_pos` | source | The coordinate neighborhood has strictly positive radius. |
| `Fits`: chart `c`, set `Ω`, center `x₀` | source | Local equality of Ω with the strict epigraph inside the open chart ball, after the motion. |
| `graphRegion`: carrier `E` | typing | In these statements instantiated to Euclidean tangential space. |
| `graphRegion`: function `φ` and point `x` | source | Membership means φ(x.snd) < x.fst; the strict sign makes Ω lie above the graph. |
| `Ambient n`, `ChartSpace n`: dimension parameter | typing | EuclideanSpace with Fin coordinates and WithLp 2 give the Euclidean, not maximum, norm. |
| `IsOutwardNormal`: domain `Ω` | source | Domain whose boundary carries the normal. |
| `IsOutwardNormal`: field `ν` | source | A representative of the outer normal field. |
| `IsOutwardNormal`: `Measurable ν` | standing | Borel representative of an almost-everywhere geometric field; a Borel version can be chosen. |
| `IsOutwardNormal`: universal chart `c` | source | Normal is independent of every valid graph description. |
| `IsOutwardNormal`: universal center `x₀` | source | Center need not itself be on the boundary; only the boundary portion in the ball matters. |
| `IsOutwardNormal`: premise `c.Fits Ω x₀` | source | Only valid local epigraph descriptions constrain the field. |
| `IsOutwardNormal`: a.e. point `x` and premise `x ∈ ball x₀ c.radius` | source | Agreement with the rotated graph normal on this chart portion, using boundary measure. |
| `graphNormal`: graph `γ`, tangential point `y` | typing | Total formula for the geometric normal, with gradient zero where unavailable; geometrically used with Lipschitz graphs. |
| `LipschitzChart.outwardNormal`: chart `c`, ambient point `x` | source | Inverse linear isometry applied to the graph normal at the tangential coordinates. |
| `boundaryMeasure`: dimension `n`, set `Ω` | standing | Normalized H^n restricted to frontier Ω. |
| `surfaceHausdorff`: dimension `n` | standing | Coefficient volume(B_R^n(0,1))/2^n multiplying diameter-gauge Hausdorff measure. |

## Separate definition verdicts

**Body — PASS.** Pairing (-1,∇γ) with the tangent (Dγ h,h) gives −Dγ h+⟨∇γ,h⟩=0. Its length is sqrt(1+|∇γ|²), and its negative height component points out of the strict epigraph γ(y)<t. The inverse linear isometry sends it back to the original coordinates preserving norm, orthogonality and side. The global predicate uses precisely this field on each chart's boundary portion.

**Carrier/type — PASS.** `Ambient n` is Euclidean R^n and `ChartSpace n` is WithLp 2 of R×R^n; it is essential that this is the Euclidean norm. The normal is a real Euclidean vector, not a point in an affine space. γ need not be Lipschitz to evaluate the total formula, but every `LipschitzChart.graph` carries that proof. The source's geometric meaning is asserted only in that setting. The set argument of `IsOutwardNormal` is intentionally unrestricted; its use as a geometric characterization requires a domain covered by fitting charts.

**Independence of representatives — PASS.** γ is an actual function, not an a.e. class; for continuous Lipschitz functions a.e. equality would imply equality everywhere. The zero derivative fallback at nondifferentiability points is independent of a chosen derivative witness. For a Lipschitz graph the exceptional set is Lebesgue-null and its graph image is H^n-null. Different chart descriptions give the same normal a.e. on overlaps; the accompanying existence/uniqueness result proves this, rather than storing agreement in the chart bundle. Among Borel fields the predicate is invariant under boundary-a.e. replacement. An arbitrary non-Borel total representative must first be replaced by a Borel version, as disclosed in the note.

**Characterization — PASS on the stated Lipschitz-boundary application.** For a bounded open Lipschitz Ω, local chart agreement covers every boundary point and therefore fixes the ordinary outward normal a.e.; existence supplies a field satisfying every chart, and a finite cover proves uniqueness a.e. It is not merely a condition satisfied by some arbitrary unit vector field. For general sets with no fitting chart the predicate asserts only Borel measurability. The note's Behaviour paragraph explicitly states that limitation, so it does not misidentify this predicate with the measure-theoretic normal of arbitrary sets of finite perimeter. Likewise a total formula for a nondifferentiable arbitrary γ is not a claim that its graph has a tangent.

**Arbitrary choice / junk values — PASS.** The bodies contain no `Classical.choose` selecting a purported normal. `fderiv` and hence gradient are zero where differentiation fails, and the note explicitly names this convention. The resulting fallback is (-1,0), still a unit vector because the denominator is one there. In every case the denominator is at least one, never zero. The fallback has no effect on the surface-a.e. geometric normal for Lipschitz graphs. Outside the boundary the global normal is unconstrained apart from Borel measurability; choosing it there is legitimate and has no effect on any boundary integral. Noncomputability does not introduce dependence on an unproved geometric witness.

## Nonvacuity, readability and traps

For γ=0 the graph normal is the downward unit vector, and the identity rigid motion gives the normal of the epigraph half-space. For Ω=(0,1), endpoint charts force −1 at 0 and +1 at 1. These are nonempty, nonzero-boundary examples, not just empty-domain models. The companion theorem constructs a normal for every bounded Lipschitz domain. At n=0 the tangent space is zero-dimensional and the same formulas give the two possible endpoint signs.

The formulas and chart predicate have ordinary geometric meanings and are not hidden Gauss–Green assumptions. The local null set may depend on the chart; no unjustified uncountable union of null sets is needed because covering arguments use a finite (or countable) subcover. There is no integrability assertion in the definition that could exploit a zero integral. The compact-support/density, L∞ duality, L¹ weak compactness and missing vector-target hypotheses traps do not arise.

## Mechanical check and scope

Ran `python3 'tools/mfg.py' coherence` in this worktree: 1069 notes, 0 problems. It printed five unrelated proved-note/open-task warnings (FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, GPSM16-Lemma-Parameters), and an aggregate notice of 426 upstream declarations without notes. It printed no warning for this statement or its closure, in particular no argument-free Prop warning. Inspection of the relevant local definitions found no fixed unproved claim disguised as a hypothesis. This is a fidelity audit of source and statement text, not a new build or kernel replay. No other system's comparison or seeded-test fixture was read.
