# Fidelity comparison (codex, 6 December 2026)

## Source reconstruction, written before reading the note body or Lean

Source files checked in `literature/books/foundations/`: `Evans2010.pdf` and `EvansGariepy2015.pdf`. Bibliography keys and editions match. Only citation-bearing lines of the notes were extracted to locate these passages; the statements and Lean were not opened before this reconstruction. No other comparison was read.

Evans–Gariepy §2.1 defines H^s by diameter covers with coefficient alpha(s)/2^s, where alpha(s)=pi^(s/2)/Gamma(1+s/2). §2.2 proves H^n=L^n on R^n. §2.1 Theorem 2.2(i) includes H^0=counting measure. These conventions apply to every integer dimension, including zero, and affine isometries preserve the measure. Neither source names the project or Mathlib normalization constants: equality of two such definitions is a project identification, to be checked from their bodies. A legitimate proof can compare positive finite multiples on a unit ball of positive finite measure in R^n, then use the same scalar coefficient in R^(n+1). No geometric domain hypotheses or test functions are needed for equality of these measures.

## Source → note → Lean

Verdict: PASS

This is correctly tagged `project-lemma` and the Fidelity section says no source prints the identity of these two named definitions. EG Theorem 2.5 (printed p. 91) provides the normalization fact, not a theorem mentioning Mathlib. The note's mathematical statement, the declaration in `lean/AnalysisBase/Domains/LipschitzArea.lean` line 99, and its challenge all assert equality of the measures on R^(n+1), for every n≥0.

I read `surfaceHausdorff` in `Spec/Sobolev/LipschitzTrace.lean` and the pinned Mathlib definition in `.lake/packages/mathlib/Mathlib/Geometry/Euclidean/Volume/Measure.lean` lines 65–77. The former is (volume(B_R^n(0,1))/2^n) • μH[n]. The latter is the additive Haar scalar factor turning μH[n] into volume on R^n, multiplying μH[n] on the target space. The scalar is computed in dimension n, not n+1. Neither side is already restricted to a boundary.

## Binder and definition inventory

| Binder or hypothesis | Classification | Reason / expanded content |
|---|---|---|
| `n : ℕ` | standing | Every nonnegative integer Hausdorff dimension; the measure lives in R^(n+1). |
| `surfaceHausdorff`: parameter `n` | standing | The same dimension in the ball volume and diameter exponent. |
| `Ambient`: parameter `n` (and `n+1` at the target) | typing | Canonical Euclidean space on Fin coordinates. |
| `euclideanHausdorffMeasure`: dimension argument | standing | Normalized H^n convention, identified with the source normalization by the proof below. |
| Implicit ambient type and its Euclidean metric, measurable and Borel instances | typing | Instantiated on R^(n+1); no arbitrary metric or unproved hypothesis in the target. |
| Implicit scalar-measure structures in the two definitions | typing | ENNReal/NNReal scalar multiplication of measures; there is no project-defined bundle with additional fields. |

## Independent project-lemma proof sketch

Write a=ω_n/2^n and b for Mathlib's Haar scalar. EG normalization gives a μH^n=L^n on R^n, and the defining Haar property gives b μH^n=L^n there. The unit ball has strictly positive finite Lebesgue measure. Both coefficients are positive finite, so its μH^n measure is also positive finite; cancellation of its measure gives a=b. Multiplying μH^n on R^(n+1) by these equal coefficients proves the target. Thus no dimensional change is hidden in the comparison. The inspected local proof `surfaceConst_smul_hausdorffMeasure_eq` explicitly establishes nonzero/non-top hypotheses before ENNReal cancellation.

For n=0, R^0 is a singleton of volume one, 2^0=1, and μH[0] and μHE[0] are counting measure. Hence both sides are counting measure on R, not the zero measure. This also checks the endpoint directly without any positive-dimension ball-volume argument.

## Definition and semantic checks

The bodies, carriers and normalizations are correct. The measures are defined independently of representatives; there is no chosen graph, domain, normal or coordinate chart. The Haar scalar is canonical by uniqueness, even though its implementation is noncomputable. No arbitrary choice can affect its value because evaluation on the ball determines it uniquely. The equation characterizes the exact normalization, not just equivalence or proportionality of measures.

There are no hypotheses to make the target vacuous and no existential witnesses or constants whose dependence could be wrong. n=0 and n=1 give concrete nonzero examples (counting measure and usual length). The divisor 2^n is positive finite, the unit ball volume is positive finite, and the proof never uses 0/0 or ∞/∞. Ambient H^n on R^(n+1) need not be locally finite on all ambient open balls; the claim is equality of measures and does not assume such finiteness. Finiteness used for cancellation is in R^n only. No derivative or Bochner integral occurs. The statement is short, readable, and the required bridge to the area formula rather than a weak substitute for it. The known density, duality, compactness and vector-target traps do not apply.

## Mechanical check and scope

Ran `python3 'tools/mfg.py' coherence` in this worktree: 1069 notes, 0 problems. It printed five unrelated proved-note/open-task warnings (FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, GPSM16-Lemma-Parameters), and an aggregate notice of 426 upstream declarations without notes. It printed no warning for this statement or its closure, in particular no argument-free Prop warning. Inspection of the relevant local definitions found no fixed unproved claim disguised as a hypothesis. This is a fidelity audit of source and statement text, not a new build or kernel replay. No other system's comparison or seeded-test fixture was read.
