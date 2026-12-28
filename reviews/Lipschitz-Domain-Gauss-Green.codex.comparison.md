# Fidelity comparison (codex, 6 December 2026)

## Source reconstruction, written before reading the note body or Lean

Source files checked in `literature/books/foundations/`: `Evans2010.pdf` and `EvansGariepy2015.pdf`. Bibliography keys and editions match. Only citation-bearing lines of the notes were extracted to locate these passages; the statements and Lean were not opened before this reconstruction. No other comparison was read.

Evans, Appendix C.1–C.2, printed pp. 710–712 (PDF pp. 719–721): throughout, U is a bounded open subset of R^d with C¹ boundary. For every scalar u in C¹(closure U) and each coordinate i, the integral of partial_i u over U equals the boundary integral of u times the outward unit normal component. Equivalently every C¹ vector field satisfies the divergence formula. There is no compact-support requirement in this bounded-domain formulation. Evans–Gariepy §5.8, Theorem 5.16, p. 236: every set E of locally finite perimeter has a unique measure-theoretic unit outer normal almost everywhere on its measure-theoretic boundary; for every compactly supported C¹ vector field the divergence integral equals its flux. The following remark includes open Lipschitz domains. §4.3, Theorem 4.6(ii), p. 156, explicitly uses arbitrary globally C¹ vector fields on bounded Lipschitz domains. Surface measure is normalized H^(d−1); the sign is outward. Derivatives and integrals are genuine, not totalized fallback values. Extending the bounded-domain formula to globally C¹ tests follows by a cutoff equal to one near closure U.

## Source → note → Lean

Verdict: PASS

The note accurately states the bounded Lipschitz-domain formula for global C¹ scalar tests. Its Fidelity section distinguishes Evans's C¹-boundary version from Evans–Gariepy's Lipschitz version, and explains why a compact-support condition is unnecessary. Taking vector tests φe_i gives the coordinate statement of the source; summing components recovers the divergence formula. It does not claim the full finite-perimeter theorem. Global C¹ regularity is explicit, and is exactly the class used in Theorem 4.6(ii).

Both named declarations in `lean/AnalysisBase/Domains/LipschitzGaussGreen.lean` (lines 681 and 775) have the same hypotheses and conclusions as their challenge declarations. The directional identity quantifies over every fixed vector v; the coordinate theorem additionally concludes integrability of both integrands, as the prose says. `EuclideanSpace.single i 1` is the unit coordinate vector, and `ν x i` is its scalar product with ν. The surface integral is over all ambient points against the measure already restricted to the frontier: there is no missing boundary restriction.

## Binder and bundle inventory

Rows shared by the two declarations apply to each occurrence. Inner quantifiers of project predicates and every field of the chart structure are included.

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
| `ν` | source | Arbitrary outward-normal representative. |
| `hν` | source | ν is the outward normal, expanded below. |
| `φ` | source | Arbitrary scalar real-valued test function. |
| `hφ : ContDiff ℝ 1 φ` | source | Global C¹ regularity, as in EG Theorem 4.6(ii). |
| `i : Fin (n+1)` | source | Every coordinate, with zero-based indexing only a typing convention. |
| `v : Ambient (n+1)` (directional declaration) | source | Every fixed direction; finite linear combination of coordinate formulas. |
| Integration variable `x` in each conclusion | typing | Bound variable in the volume or surface integral; not an additional premise. |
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

## Semantic checks

The normalization is the Euclidean H^n coefficient, not unnormalized diameter measure. The epigraph normal is (-1,∇γ)/sqrt(1+|∇γ|²), transported by the inverse linear part of the chart motion. Its sign can be checked on Ω=(0,1) in dimension one: the boundary normals are −1 at 0 and +1 at 1, so φ(x)=x gives 1=1. Balls in every positive ambient dimension also satisfy the hypotheses. Empty Ω is permitted and both sides vanish legitimately; the theorem is not confined to that case.

C¹ ensures `fderiv` is the genuine derivative everywhere. Its continuous directional evaluation is bounded on compact closure Ω and hence volume-integrable. The boundary has finite H^n measure; φ is bounded there, and the normal is measurable and has norm one almost everywhere, so the boundary integrand is integrable. This independently rules out junk Bochner integrals even for the directional theorem, which does not itself include integrability conjuncts. The coordinate theorem includes those conjuncts explicitly. The positive graph normalization denominator cannot be zero.

No existential constant or witness is selected by either conclusion: both identities hold for every φ, direction/index and admissible ν. The normal is determined by Ω a.e., not by φ or v. Chart radii and Lipschitz constants may depend on Ω and the local boundary point, as in the source.

The hypotheses are readable standard geometry. This is the actual integration formula, not merely an estimate or assumed flux identity. Local proof tests use `tsupport g ⊆ U` in the ambient topology, and no density assertion confuses compact support with zero boundary conditions. Scalars are real, tangent vectors are finite-dimensional Euclidean, and no L∞ duality or weak compactness of L¹ is used. No endpoint has been removed.

## Mechanical check and scope

Ran `python3 'tools/mfg.py' coherence` in this worktree: 1069 notes, 0 problems. It printed five unrelated proved-note/open-task warnings (FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, GPSM16-Lemma-Parameters), and an aggregate notice of 426 upstream declarations without notes. It printed no warning for this statement or its closure, in particular no argument-free Prop warning. Inspection of the relevant local definitions found no fixed unproved claim disguised as a hypothesis. This is a fidelity audit of source and statement text, not a new build or kernel replay. No other system's comparison or seeded-test fixture was read.
