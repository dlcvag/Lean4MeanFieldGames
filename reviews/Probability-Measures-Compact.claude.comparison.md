# Claude audit of Probability-Measures-Compact

## Premises (source first)
Bogachev (2007), Vol. II, Theorem 8.9.3(i), printed p. 213 (checked in `literature/books/foundations/Bog07-Vol2.txt`). Assumed: X a compact space (Bogachev's compact spaces are Hausdorff). Conclusion: the spaces P_σ(X) = P_t(X) and P_τ(X) = P_r(X) of probability measures are compact in the weak topology, the topology given by integration against bounded continuous functions. No other quantified variables. Part (ii), the converse, is not claimed by the note.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| X : Type* | source | the space X |
| [MetricSpace X] | ruled (plan.md section 7, "Restricted statements and project lemmas") | a restriction from compact Hausdorff to compact metric; the title says "on a compact metric space", the Statement says so, and the Fidelity says Bogachev's theorem holds for any compact Hausdorff space and that the Lean specializes; the statement is true as written |
| [CompactSpace X] | source | X compact |
| [MeasurableSpace X] | typing | carrier of the σ-algebra |
| [BorelSpace X] | standing | Bogachev's measures here are Borel (Radon) probability measures on X |

## Source against note
On a compact metric space every Borel probability measure is Radon, so Mathlib's `ProbabilityMeasure X` (all probability measures on the Borel σ-algebra) is exactly Bogachev's P_r(X) = P_τ(X), and Mathlib's topology on it (induced by μ ↦ ∫ g dμ for bounded continuous g ≥ 0) is the weak topology. The note states the specialization of 8.9.3(i) to compact metric spaces and says so. Nothing else is restricted or lost; part (ii) is not claimed and is not needed.

## Note against Lean (and challenge)
Lean and challenge (`Challenges/AnalysisBase/Transport/NarrowConvergence.lean`) agree: `compactSpace_probabilityMeasure (X : Type*) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] : CompactSpace (ProbabilityMeasure X)`. This matches the note's Statement. The proof is `inferInstance`, from Mathlib's instance in `Mathlib/MeasureTheory/Measure/Prokhorov.lean`, which needs only `[T2Space E] [BorelSpace E] [CompactSpace E]`, confirming the Fidelity's remark that the general compact Hausdorff case holds.

## Constants and witnesses
None: the conclusion is a topological property.

## Junk values and vacuity
No integrals, derivatives or divisions appear in the statement. `CompactSpace (ProbabilityMeasure X)` is the genuine compactness of the narrow topology. Hypotheses are satisfiable (X = a point, [0,1], a torus). If X were empty, `ProbabilityMeasure X` is empty and compact trivially, consistent with the source.

## Mechanical warnings
`mfg.py coherence` not run (not quick here); the closure contains only Mathlib definitions and no argument-free `Prop`.

## Readability and weak targets
Standard. The restriction is disclosed and serves the metric setting of the transport chapter; under the stepping-stone ruling it does not count as Bogachev's full theorem.

Verdict: PASS
