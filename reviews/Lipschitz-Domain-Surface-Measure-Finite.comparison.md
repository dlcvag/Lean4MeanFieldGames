# Fidelity comparison: Lipschitz-Domain-Surface-Measure-Finite

Auditor: codex (OpenAI), 2026-12-03.

## Source premises recorded before reading the target note and Lean

Sources checked in the main checkout at `literature/books/foundations/` (this worktree has no literature directory). Evans2010.pdf, EvansGariepy2015.pdf and GilbargTrudinger2001.pdf are the local reading copies. Relevant Evans endpoint formulas and GT pp. 94 and 171 were also checked on rendered pages. No other auditor comparison or seeded-test fixture was read.

Evans–Gariepy §4.2 Definition 4.4, pp. 150–151 defines Lipschitz boundary by rotated local graphs; §4.3 uses H^{d-1} on that boundary. Theorem 5.16, p. 236 states local finiteness on the measure-theoretic boundary for sets of locally finite perimeter, and remarks that Lipschitz open sets are covered. It is not itself a theorem about arbitrary topological frontiers. The intended consequence is: every bounded open Lipschitz graph domain in R^d has finite H^{d-1}(∂U). Compactness of ∂U supplies finitely many bounded Lipschitz graph patches; each has finite measure by the Lipschitz Hausdorff estimate. No positive lower surface measure or connectedness assumption is needed. Normalization is the usual Euclidean Hausdorff normalization.

## Binder and hypothesis table

Shared rows apply to every target in this report; conditional rows explicitly name their target. Conclusion witnesses and nested definition binders are included.

| Binder or hypothesis | Classification | Meaning and evidence |
|---|---|---|
| n : ℕ | standing | Dimension d=n+1 is a positive Euclidean dimension; n=0 is the line. |
| Ω : Opens (Ambient (n+1)) | source | Open subset of Euclidean space; Opens carries carrier and isOpen proof. |
| Ω.carrier : Set (Ambient (n+1)) | source | The domain itself. |
| Ω.isOpen | source | Openness is not hidden regularity. |
| hb : IsBounded Ω | source | Bounded domain. |
| hΩ : HasLipschitzBoundary Ω | source | Locally rotated Lipschitz graph boundary, as in EG Definition 4.4; see source-specific qualification below. |
| HasLipschitzBoundary: x : Ambient (n+1) | source | Every boundary point, not one selected point. |
| HasLipschitzBoundary: x ∈ frontier Ω | source | Quantification restricted to the topological boundary. |
| HasLipschitzBoundary: ∃ c : LipschitzChart n | source | Existence of local graph coordinates at each point. |
| LipschitzChart.motion | source | Affine isometry onto R × R^n: rotation/translation, allowing orientation reversal. |
| LipschitzChart.graph : Ambient n → ℝ | source | Real graph height; local Lipschitz graphs extend globally without losing the local description. |
| LipschitzChart.lip : ℝ≥0 | source | Some finite nonnegative Lipschitz constant, not a fixed universal one. |
| LipschitzChart.radius : ℝ | source | Local chart radius. |
| LipschitzChart.lipschitz | source | LipschitzWith lip graph. |
| LipschitzChart.radius_pos | source | Strictly positive radius; prevents empty chart balls. |
| c.Fits Ω x | source | Exact equality of the transformed domain with the epigraph in the transformed ball; not merely a boundary inclusion. |
| Ambient and ChartSpace dimension arguments | typing | EuclideanSpace ℝ (Fin d), and WithLp 2 (ℝ × Ambient n). |
| graphRegion: parameter y | typing | Point of R × R^n; membership is graph(y.snd)<y.fst. |
| volume and canonical Euclidean/Borel instances | standing | Lebesgue measure, real scalars and the usual Euclidean topology/norm. |
| surfaceHausdorff dimension n | standing | Codimension-one Hausdorff measure normalized by ω_n/2^n. |
| unit-ball volume in Ambient n | standing | ω_n, the positive finite Euclidean unit-ball volume, including ω_0=1. |
| boundaryMeasure domain argument Ω | source | Restriction of H^n to frontier Ω. |
| IsFiniteMeasure.measure_univ_lt_top | source | Conclusion is finite total boundary measure; not an extra premise. |

## Definitions, including hidden fields

`Ambient d` really is Euclidean R^d. `HasLipschitzBoundary` expands to an existential chart at **every** frontier point. All six chart fields and `Fits` are included in the table. The positive radius and equality of open epigraph pieces exclude degenerate charts. A globally Lipschitz graph is no extra local restriction: extend a local real Lipschitz graph, then shrink the chart. Balls versus the source's cubes do not change the local condition. Conversely, a fitting chart at a frontier point places that point on the graph. Thus this is a characterization of the local graph condition, not an assumption that an extension/embedding/trace already exists. The empty set is admitted but does not make the theorem vacuous on nonempty sets.

Definition checks for `Ambient`, `ChartSpace`, `graphRegion`, `LipschitzChart`, `Fits`, and `HasLipschitzBoundary`: **body PASS; carrier/type PASS; representative independence PASS** (these are actual sets/maps); **characterization PASS** for the local graph definition, with the GT distinction below where relevant; **arbitrary-choice dependence PASS**. Charts are existential geometric witnesses, with no zero fallback or chosen theorem hidden in a Prop.
## Source against note; note against Lean

Checked `LipschitzTraceTheorems.lean:42` and the requested declaration in `LipschitzTrace.lean`. The conclusion is `IsFiniteMeasure (boundaryMeasure Ω)`, i.e. `(boundaryMeasure Ω) univ<∞`; by restriction this is exactly H^n(frontier Ω)<∞. It does not assume an IsFiniteMeasure instance in the premises. The only hypotheses are boundedness, openness and the explicit local graph condition.

The strongest direct source check is EG §4.3, Theorem 4.6 and its proof on pp. 156–158. The proof prints ∫_{∂U}|f| dH^{d-1}≤C∫_U(|Df|+|f|) for every C¹ function on closure U. Taking f=1 gives precisely H^{d-1}(∂U)≤C|U|<∞. Thus this is an immediate specialization of a printed estimate, not an unprinted conjectural lemma. The note discloses that finiteness is not separately numbered and does not claim to formalize the whole trace/Gauss–Green theorem. A `project-lemma` tag could improve discoverability but is not needed to establish the source match for this direct specialization. Theorem 5.16 is supporting context only: its boundary is measure theoretic, so it cannot by itself identify the topological frontier of an arbitrary open set. The Lipschitz chart argument below supplies the needed geometry.

Independent proof sketch: boundedness makes the frontier compact. Cover it by finitely many smaller chart balls. In each, graph parametrization y↦motion⁻¹(graph(y),y) is Lipschitz, and relevant parameter points lie in a bounded subset of R^n because motion is an isometry. The Hausdorff Lipschitz-image bound gives finite H^n for that patch. Finite subadditivity gives the theorem. For n=0 each patch contains one boundary point and compactness yields finitely many points, so the counting-measure endpoint is also valid. This uses no unproved trace existence, area formula, or surface-finiteness instance.

Separate definition checks for `surfaceHausdorff` and `boundaryMeasure`: **body PASS** (normalized μH[n], restricted to frontier); **carrier/type PASS** (a measure on Ambient(n+1), supported on the boundary); **representative independence PASS** (actual sets, no quotient representatives); **characterization PASS** (standard H^n surface measure, not a parameter pushforward missing a Jacobian); **arbitrary-choice dependence PASS** (no selected chart or fallback). The normalization was checked against EG §2.1, Definition 2.1, pp. 81–82: the covering cost is α(n)(diam/2)^n, with α(n) the Euclidean unit-ball volume. ω_n and 2^n are finite positive, so the normalization is neither zero nor infinity and division is genuine. The scalar equals 1 when n=0.

No numerical witness is quantified beyond the finite total measure. Nonempty balls (or an interval in dimension one) give positive finite boundary measure, so the assertion is not merely the empty-domain case. Ω=∅ is harmless. The theorem is exactly finiteness, not a local bound mislabeled as global. No integrals of nonintegrable functions, fderiv, vector-valued claims or L¹ compactness inference occur in this target.

## Mechanical checks and audit limits

`python3 tools/mfg.py coherence` was attempted read-only. It stopped at `memory_place()` with `PermissionError: Operation not permitted` on `~/WorkLocal/lean4mfg/memory.lock`, before printing any warning. Consequently this report does **not** claim a successful coherence run or a complete mechanically enumerated closure. I inspected the local definitions used in these signatures and the upstream Sobolev definitions directly; none is an argument-free Prop concealing an assumed theorem. In particular the geometry predicates carry their domain arguments and the weak-derivative constraints quantify actual tests. `tools/coherence.py:disguised_theorems` confirms the warning being checked is precisely the argument-free Prop case. The unavailable mechanical result remains a verification limitation, not evidence that there are no warnings elsewhere in the repository.

Production statement text was compared with the named challenge; the target signatures agree (including section variables). No Lean rebuild, audit recording, approval, review command, git write, or other-auditor comparison was used. The verdict concerns mathematical fidelity, not a new kernel-check certification.

Final format checks: the repository’s `comparison_table_problems` and `comparison_verdict` functions accept this report. Read-only `mfg.py preflight` passes. A direct comparison of all 22 requested production/challenge signatures found exact agreement after whitespace normalization; section variables were checked separately. These checks do not replace the blocked coherence run.

Verdict: PASS

The normalized Hausdorff restriction is genuine surface measure; bounded local graph charts imply its finiteness. This is the stated finite-measure specialization of the source trace estimate, not an assumption of a trace theorem or an identification of arbitrary topological and measure-theoretic boundaries.
