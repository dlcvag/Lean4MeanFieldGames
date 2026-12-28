# Fidelity comparison: Probability-Measures-Compact

Auditor: codex.

Source premises reconstructed before opening the Lean or challenge

Local source: literature/books/foundations/Bog07-Vol2.pdf and its text transcription; bibliography key Bog07 checked. Corollary 8.2.5 (p. 185) fixes a completely regular space and a weakly convergent net of Borel probability measures whose limit is tau-additive (e.g. Radon). For every bounded real lower semicontinuous function, its integral at the limit is at most the liminf of the integrals. Proposition 8.9.8 (pp. 215–216) treats bounded Baire/Borel functions and, for nonnegative lower semicontinuous functions on completely regular spaces, lower semicontinuity of integration against the positive and negative variations and total variation on tau-additive/tight measures. These printed results do not themselves assert an unbounded extended-real functional on all metric-space probability measures.

Theorem 8.9.3(i) (p. 213) says that on a compact space the probability-measure spaces P-sigma=P-tight and P-tau=P-Radon are weakly compact. The setting uses the source's topological measure conventions; on compact metric spaces every Borel probability measure is Radon, so there is no distinction among these classes. The proof uses Banach–Alaoglu and Riesz. Neither tightness on an arbitrary noncompact space nor mere L1 boundedness is the assertion.


## Binder and hypothesis classification

| Binder or hypothesis | Classification |
|---|---|
| X : Type* | typing |
| [MetricSpace X] | ruled (plan.md section 7, Restricted statements and project lemmas) |
| [CompactSpace X] | source |
| [MeasurableSpace X] | typing |
| [BorelSpace X] | standing |

Verdict: PASS

The note's title and Statement specify compact metric spaces, and Fidelity discloses the specialization of Bogachev Theorem 8.9.3(i). On compact metric spaces all finite Borel measures are Radon, so replacing the source's measure-class notation with ProbabilityMeasure X loses nothing in this setting. The actual theorem at `lean/AnalysisBase/Transport/NarrowConvergence.lean:42` and its challenge have the same binders and conclude topological CompactSpace, not merely sequential precompactness. The Lean proof uses inferInstance, consistent with the note's description of the upstream compactness result.

Independent proof sketch: identify probability measures on compact metric X with positive continuous linear functionals L on C(X) satisfying L(1)=1 by Riesz representation. They form a weak-star closed subset of the dual unit ball, which is compact by Banach–Alaoglu. Weak-star convergence here is exactly narrow convergence against continuous functions (all are bounded on compact X). Therefore P(X) is compact. This proves the declared restriction without treating a generic tightness assertion as compactness.

Definition body: PASS, Mathlib ProbabilityMeasure is the subtype of measures with IsProbabilityMeasure, i.e. total mass one. Carrier/type: PASS, BorelSpace identifies the measurable structure with the metric Borel sigma-algebra. Representative independence: PASS, measures are extensional objects, not arbitrary density representatives. Characterization: PASS, the topology is induced from the narrow topology on finite measures (checked in ProbabilityMeasure.lean), and CompactSpace is compactness of the entire space. Arbitrary choice: PASS, no constructed measure or noncanonical witness appears. There are no project-defined structures to expand, no integrals in the conclusion, and no derivative or division fallback.

Nonvacuity: a one-point compact metric space has exactly one probability measure; [0,1] is a nontrivial example. If X is empty, P(X) is empty and compact, legitimately without an existence assertion. No numerical constants or witnesses depend on hidden parameters. The metric restriction serves the explicitly named transport setting and is permitted by plan.md section 7. The result does not assert compactness on a noncompact space (Dirac masses escaping to infinity would defeat that), nor infer a weakly convergent subsequence merely from boundedness in L1. Compact support within a domain, scalar duality at infinity and vector-valued integration are not involved.

## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`. No closure or argument-free Prop warning was emitted for this statement. The command exited 1 for stale built book and status editions; five warnings concerned unrelated paper tasks, and 422 upstream declarations without notes were reported in aggregate. None is an extra hypothesis here. No generated output was rewritten. This is a fidelity review, not a new compilation or kernel replay. No other comparison or seeded expected verdict was read.
