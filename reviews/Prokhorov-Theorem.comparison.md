# Fidelity comparison: Prokhorov-Theorem

Auditor: codex. Date: 2026-11-28.

## Premises reconstructed before reading the note statement or Lean

Source verification blocked before Lean inspection: the cited Santambrogio, Ambrosio–Gigli–Savaré and Bogachev books are absent from literature/. Their cited premises cannot be verified locally. Independent baseline only: for every Polish space X and every family S of Borel probability measures, closure S is compact for narrow convergence iff for every ε>0 a single compact K⊆X has μ(X\K)≤ε for ALL μ∈S. K may depend on ε and S, not on μ. This is uniform tightness, not individual tightness. Polishness is substantive, and mere L¹ boundedness does not replace tightness.

This premises section was written before opening the target Lean or challenge. Only citation metadata and Fidelity text were consulted to locate sources. No other comparison was read.

Verdict: FAIL — The mathematical encoding passes inspection, but none of the three cited local sources is available to verify its attribution and standing premises.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / provenance |
|---|---|---|
| X : Type* | typing | Underlying carrier. |
| [TopologicalSpace X] | typing | Topology on X; substantive regularity follows in PolishSpace. |
| [PolishSpace X] | standing | Separable completely metrizable topology in the intended classical theorem; cited-page verification unavailable. |
| [MeasurableSpace X] | typing | Measurable carrier. |
| [BorelSpace X] | standing | Borel σ-algebra. |
| S : Set (ProbabilityMeasure X) | standing | Arbitrary family of probabilities, no closedness hypothesis. |
| μ : ProbabilityMeasure X and μ∈S in the coerced measure set | typing | All members of the family are mapped to their underlying measures. |
| ε>0; ∃ compact K; ∀ μ∈S, μ(Kᶜ)≤ε in IsTightMeasureSet | standing | Uniform tightness; K is chosen before μ. Standard baseline, not verified unavailable source text. |

## Source against note: verification failure

The bibliography has entries Santambrogiobook, Ambrosiogiglisav and Bog07, but their source files are absent from literature/. Consequently the claims concerning Box 1.4, AGS Theorem 5.1.3 and Bogachev Theorem 8.6.2 cannot be checked. The note does not claim a source-free project lemma. Describing the standard theorem from mathematical knowledge is not a substitute for the required premise-first inspection of the cited pages. The inventory's standing classifications describe that independent baseline, not a completed citation audit.

Counterexample status: no counterexample to the actual Polish-space equivalence was found; the failure is source evidence. A concrete trap test is S={δ_n:n∈ℕ} on ℝ. Each member individually is tight and all have mass one, but S is not uniformly tight and its closure is not compact. The actual definition correctly rejects this family, so it does not confuse individual tightness or bounded L¹ mass with compactness.

## Note against Lean and independent check

The statement takes an arbitrary family S and concludes compactness of its closure, not compactness of S itself. Its other side is the family of underlying measures of S, with the correct quantifier order. Mathlib's IsTightMeasureSet is defined via the cocompact filter and a supremum over the family; `isTightMeasureSet_iff_exists_isCompact_measure_compl_le` explicitly proves equivalence with the note's ε–K–μ formulation. Positive extended tolerances cause no difference: finite positive real tolerances suffice and infinite tolerance is automatic. Compact K is Borel in a Polish space.

The Lean proof chooses a compatible complete metric with `upgradeIsCompletelyMetrizable X` and applies the two inspected Mathlib directions. This does not assume the arbitrary presented metric is complete, or introduce an extra hypothesis. Independently, uniform tightness permits approximation on successively large compact sets and extraction using separability, yielding a mass-one narrow limit; closure preserves tightness by testing complements of compact sets via the open-set inequality. Conversely, compact subsets of probabilities on a Polish space are uniformly tight (finite subcover of neighborhoods controlling mass in finite unions of balls at each scale, then intersect closures to obtain a compact set). These are the full two directions, not a weak compactness surrogate.

K may depend on ε and S, never on the individual μ. There is no fixed compact set claimed for all ε. Empty S is tight and has empty compact closure; singleton Dirac families on nonempty X give nontrivial witnesses. There is no nonemptiness binder on X to hide an endpoint.

## Actual definitions and mechanical agreement

The target and challenge in `lean/AnalysisBase/Transport/NarrowConvergence.lean` and `Challenges/AnalysisBase/Transport/NarrowConvergence.lean` agree. These two statements depend on no project-defined bundle. Inspected pinned Mathlib `Measure/ProbabilityMeasure.lean`, `Measure/Tight.lean` and `Measure/Prokhorov.lean`: ProbabilityMeasure is the subtype of measures with mass one; its topology is induced by finite-measure narrow convergence. `tendsto_iff_forall_integral_tendsto` tests bounded continuous real functions. Such functions are measurable and integrable against finite Borel measures, so the topology does not identify measures through junk zero integrals.

Definition checks: body PASS (mass-one measures and standard narrow topology); carrier PASS (Borel measurable space explicitly identified); representatives PASS (actual measures, not arbitrary density representatives); characterization PASS (bounded continuous tests, not only compactly supported tests/vague convergence); arbitrary-choice PASS (no choice-defined measure or integral). The BorelSpace condition cannot be replaced by an unrelated σ-algebra. No derivatives, inverse denominators, L∞ duality or vector-valued integration assumptions occur. Non-vacuity includes Dirac probability measures on nonempty spaces; the empty space gives the empty probability-measure type, correctly handled.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` (without `--write`) printed no warning specific to this statement and no nullary-Prop warning for these targets. It failed on an out-of-date built book, with unrelated task-status warnings for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; it also reported 388 upstream declarations without notes globally. No files were regenerated. No build or fresh kernel replay, audit registration, approve/review command, or git write was performed.
