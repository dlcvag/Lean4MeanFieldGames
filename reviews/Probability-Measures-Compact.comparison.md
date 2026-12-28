# Fidelity comparison: Probability-Measures-Compact

Auditor: codex. Date: 2026-11-28.

## Premises reconstructed before reading the note statement or Lean

Source verification blocked before Lean inspection: the cited Santambrogio book and Bogachev volumes are absent from literature/. Their cited pages therefore cannot be reconstructed from the source. Independent baseline only: for every compact metric X, the Borel probability measures on X form a compact space for narrow convergence (testing against bounded continuous functions). On X empty this is an empty compact space. General compact Hausdorff spaces require care with Radon versus arbitrary Borel measures; do not infer that broader claim from a citation alone.

This premises section was written before opening the target Lean or challenge. Only citation metadata and Fidelity text were consulted to locate sources. No other comparison was read.

Verdict: FAIL — Required comparison with the cited local books cannot be completed because those books are absent.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / provenance |
|---|---|---|
| X : Type* | typing | Carrier of the underlying space. |
| [MetricSpace X] | standing | Compact metric setting explicitly stated by the note; source verification unavailable. |
| [CompactSpace X] | standing | Compactness hypothesis, not the theorem conclusion on ProbabilityMeasure. |
| [MeasurableSpace X] | typing | Measurable carrier needed to define measures. |
| [BorelSpace X] | standing | The σ-algebra must be the Borel one. |
| μ : ProbabilityMeasure X, mass μ(univ)=1 | standing | Mass-one measure subtype, no extra project fields. |

## Source against note: verification failure

Neither Santambrogio (2015) nor Bogachev (2007) appears in literature/. Their bibliography entries do exist. Box 1.4 and Theorem 8.9.3(i), including the latter's standing regularity assumptions, cannot therefore be checked as requested. The note expressly attributes the result to those pages, so this is not an authorized source-free project lemma. No source premise has been invented to fill that gap. Table classifications describe the independent mathematical interpretation, not verified text of the unavailable books.

Counterexample status: there is no counterexample to the actual compact-metric theorem; the failure is absence of required source evidence. For contrast, without compactness of X the conclusion fails on X=ℝ: the sequence of Dirac masses δ_n has no narrowly convergent subsequence. This is only a hypothesis test, not a refutation of the audited statement.

## Note against Lean and independent check

The note's theorem is exactly the compact metric Borel statement implemented by `inferInstance`. The inspected Mathlib Prokhorov module constructs compactness through the bounded-mass finite-measure set and its closed mass-one slice. Independently, bounded mass on compact X gives weak-* compactness of positive normalized functionals on C(X); Riesz representation on compact metric X identifies these with Borel probabilities, and the weak-* topology is narrow convergence. This verifies the actual mathematical statement without pretending to verify the named books. There is no extra regularity hypothesis on individual measures in the target, and in the compact metric setting Borel finite measures have the needed regularity.

The conclusion has no chosen measure or numerical constant and does not assert nonemptiness. For a singleton X the probability space is a singleton; for X empty it is empty and compact. The metric restriction is disclosed in title and Fidelity; if the sources become available, its relation to the cited broader setting can be assessed under the §7 restricted-case rule. This is full compactness, not merely boundedness or existence of one convergent sequence.

## Actual definitions and mechanical agreement

The target and challenge in `lean/AnalysisBase/Transport/NarrowConvergence.lean` and `Challenges/AnalysisBase/Transport/NarrowConvergence.lean` agree. These two statements depend on no project-defined bundle. Inspected pinned Mathlib `Measure/ProbabilityMeasure.lean`, `Measure/Tight.lean` and `Measure/Prokhorov.lean`: ProbabilityMeasure is the subtype of measures with mass one; its topology is induced by finite-measure narrow convergence. `tendsto_iff_forall_integral_tendsto` tests bounded continuous real functions. Such functions are measurable and integrable against finite Borel measures, so the topology does not identify measures through junk zero integrals.

Definition checks: body PASS (mass-one measures and standard narrow topology); carrier PASS (Borel measurable space explicitly identified); representatives PASS (actual measures, not arbitrary density representatives); characterization PASS (bounded continuous tests, not only compactly supported tests/vague convergence); arbitrary-choice PASS (no choice-defined measure or integral). The BorelSpace condition cannot be replaced by an unrelated σ-algebra. No derivatives, inverse denominators, L∞ duality or vector-valued integration assumptions occur. Non-vacuity includes Dirac probability measures on nonempty spaces; the empty space gives the empty probability-measure type, correctly handled.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` (without `--write`) printed no warning specific to this statement and no nullary-Prop warning for these targets. It failed on an out-of-date built book, with unrelated task-status warnings for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; it also reported 388 upstream declarations without notes globally. No files were regenerated. No build or fresh kernel replay, audit registration, approve/review command, or git write was performed.
