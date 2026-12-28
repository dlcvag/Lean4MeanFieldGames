# Fidelity comparison (codex, 6 December 2026)

## Source reconstruction, written before reading the note body or Lean

Source files checked in `literature/books/foundations/`: `Evans2010.pdf` and `EvansGariepy2015.pdf`. Bibliography keys and editions match. Only citation-bearing lines of the notes were extracted to locate these passages; the statements and Lean were not opened before this reconstruction. No other comparison was read.

Evans Appendix C.1, p. 710, assumes bounded open U with C¹ boundary and defines its outward pointing unit normal on the boundary. Evans–Gariepy §4.3, pp. 156–157, assumes bounded open U with Lipschitz boundary: locally, after rigid coordinate changes, U is above a Lipschitz graph gamma. The normal is defined H^(d−1)-almost everywhere and points downward for this epigraph. At differentiability points it is (D gamma, −1)/sqrt(1+|D gamma|²). §5.8, Theorem 5.16, p. 236, asserts existence and almost-everywhere uniqueness for sets of locally finite perimeter on their measure-theoretic boundary, and its remark includes open Lipschitz sets. Quantification is over domains first, then a normal depending on the domain; representatives can differ on surface-null sets and outside the boundary. No global choice of coordinates may affect the almost-everywhere normal.

## Source → note → Lean

Verdict: PASS

The note states existence and a.e. uniqueness on bounded open Lipschitz domains, not on all finite-perimeter sets. This is the intended Lipschitz specialization of EG §5.8, consistent with the bounded-domain setting of §4.3. A globally Borel, everywhere unit-length representative strengthens the representative convention harmlessly: outside the boundary and on exceptional sets one can assign a fixed unit vector. The note separately and correctly says that an arbitrary outward normal is unit only surface-almost everywhere.

The three targets in `lean/AnalysisBase/Domains/LipschitzGaussGreen.lean` at lines 586, 620 and 637 match all three challenge signatures. Existence is ∃ν, IsOutwardNormal Ω ν ∧ ∀x, ‖ν x‖=1. The other results conclude a.e. unit norm and a.e. equality with respect to boundaryMeasure Ω, not pointwise uniqueness.

## Binder and bundle inventory

| Binder or hypothesis | Classification | Reason / expanded content |
|---|---|---|
| `n : ℕ` | standing | Ambient dimension d=n+1≥1; n=0 is the one-dimensional domain case. |
| `Ω : Opens (Ambient (n+1))`, carrier field | source | An arbitrary domain subset of the stated Euclidean space. |
| `Ω.isOpen` (Opens proof field) | standing | The source works on open sets. |
| `hb` | source | Ω is bounded. |
| `hΩ : HasLipschitzBoundary Ω` | source | Every boundary point admits a local Lipschitz epigraph chart. |
| `HasLipschitzBoundary`: point `x` | source | Universally quantified ambient point. |
| `HasLipschitzBoundary`: `x ∈ frontier Ω` | source | The local-chart requirement is on boundary points. |
| `HasLipschitzBoundary`: existential chart `c` and `c.Fits Ω x` | source | The chart may depend on the boundary point; it does not assert the conclusion of Gauss–Green. |
| Existential witness `ν` | source | A normal depending on Ω; a Borel representative is chosen. |
| Universal `x` in the everywhere-unit conclusion | typing | Total representative extension off the boundary; fixed unit values are always available since d=n+1≥1. |
| `ν` in `ae_norm_eq_one` | source | Every candidate outward normal. |
| `hν` in `ae_norm_eq_one` | source | Its outward-normal property. |
| `ν₁` in `ae_eq` | source | First arbitrary normal representative. |
| `ν₂` in `ae_eq` | source | Second arbitrary normal representative. |
| `h₁` in `ae_eq` | source | First representative satisfies the normal definition. |
| `h₂` in `ae_eq` | source | Second representative satisfies the normal definition. |
| A.e. point `x` in norm and equality conclusions | source | Quantification with respect to H^n on the boundary, permitting null-set differences. |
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

## Proof sketch, dependencies and choices

Locally the graph derivative gives a measurable unit normal. On overlapping chart balls the normals agree a.e.: testing their difference against smooth functions compactly supported in the overlap gives zero by the local Gauss–Green computation, and local integrability identifies them a.e. A finite chart cover of the compact boundary then defines a Borel field by using the first applicable chart, and a fixed unit vector elsewhere. Pairwise overlap agreement proves agreement a.e. with any further fitting chart. The inspected proof implements this by `listNormal` and `Fits.ae_outwardNormal_eq`, not by adding chart compatibility as a hypothesis. Unit length and uniqueness for arbitrary candidate normals follow on the finite cover. A countable cover could also prove the local assertions on unbounded domains, but this note explicitly covers the bounded case.

The witness may depend on the domain, cover, ordering and off-boundary choices. Its boundary equivalence class depends only on Ω. No source promises a unique total representative, and neither the note nor Lean claims one. This resolves the arbitrary-choice issue without weakening the geometric uniqueness claim.

## Definitions, nonvacuity and traps

`IsOutwardNormal` unfolds to Borel measurability and agreement with graph normals in every fitting chart. On a Lipschitz domain the chart condition covers the entire boundary, so it is not a vacuous no-chart condition. Ω=(0,1), with −1 and +1 at its two endpoints and a Borel unit extension elsewhere, is a concrete nonempty example. Balls provide higher-dimensional examples. Ω=∅ is allowed and a.e. uniqueness then means equality under the zero boundary measure; it does not imply all total representatives are equal.

The graph gradient's zero fallback occurs only on a Lebesgue-null set for Lipschitz graphs. Its graph image is H^n-null by the Lipschitz area/null-image property. The denominator is at least one. The relevant measure is positive on nonempty boundary patches and is correctly normalized. Measurable normal fields are real Euclidean vectors; unit norm supplies local integrability in the overlap argument. No Bochner integral is made true by nonintegrability. The result supplies the required normal, rather than assuming a field satisfying the desired global flux theorem. No L∞ duality, L¹ weak compactness, or unsupported vector-valued generalization occurs.

## Mechanical check and scope

Ran `python3 'tools/mfg.py' coherence` in this worktree: 1069 notes, 0 problems. It printed five unrelated proved-note/open-task warnings (FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, GPSM16-Lemma-Parameters), and an aggregate notice of 426 upstream declarations without notes. It printed no warning for this statement or its closure, in particular no argument-free Prop warning. Inspection of the relevant local definitions found no fixed unproved claim disguised as a hypothesis. This is a fidelity audit of source and statement text, not a new build or kernel replay. No other system's comparison or seeded-test fixture was read.
