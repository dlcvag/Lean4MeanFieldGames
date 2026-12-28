# Fidelity comparison: Unit-Cube-Half-Open-Closed-Measure

Auditor: codex. Date: 2026-11-28.

## Premises reconstructed before opening Lean or challenges

No printed source is claimed in the supplied citation metadata (sources is empty). Independently reconstruct the project lemma: for every finite dimension d, Lebesgue measure on real coordinate d-space restricted to [0,1)^d equals its restriction to [0,1]^d. There are no hypotheses about functions or meshes. The difference is contained in the union of d coordinate faces x_i=1, each null. In dimension zero both sets are the same singleton, so the claim still holds.

Sources checked locally under `literature/books/foundations/`; bibliography keys were checked in `bibliography/mfgv10_nn.bib`. This section was written before reading the formal declarations. Other reviewers' comparisons were not read.

## Binder inventory

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ (plan.md §7, project lemmas) | ruled |
| coordinate index i : Fin d in the defining product | typing |

The ruling is plan.md §7, “Restricted statements and project lemmas”. This note has the required tag and expressly says no source prints it.

## Comparison and independent proof

The note, `lean/NumericsBase/FiniteElements/MeshGeometry.lean:238`, and the challenge match exactly. The right-hand `Set.Icc (0 : Fin d → ℝ) 1` uses pointwise order, hence is the product of closed unit intervals. The left-hand `Set.pi Set.univ` is the product of half-open intervals, not a lexicographic half-open interval in R^d. Coordinate Lebesgue volume is product Lebesgue measure. Each Ico(0,1) differs from Icc(0,1) by the null singleton {1}. Finite products are equal almost everywhere, so restrictions of volume are equal. At d=0 both products are the full singleton space and have equal mass one; the conclusion does not wrongly declare it null.

There are no project-defined bundles in the statement; all set and measure definitions are upstream. Their bodies and carriers have their ordinary meanings, no representative or arbitrary-choice issue occurs, and there is no integral or derivative default to exploit. There are no conclusion constants or existential witnesses. The theorem is a complete, readable measure bridge rather than a claim to establish a finite-element error estimate.

Verdict: PASS

This is the declared source-free project lemma, with the required disclosure and a valid proof sketch, and its Lean and challenge state precisely the equality in the note.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with exit 1 solely because the generated book edition is out of date. It printed no warning for this statement and no zero-argument Prop warning in this batch. The five task-status warnings concern FGU/GPSM notes outside this batch. No book was regenerated. This is a fidelity audit by source and code inspection, not a new compilation or kernel replay. No other comparison was read. The compact-support-on-restricted-measure, L-infinity-dual, missing vector-target hypotheses and weak compactness of L1 traps do not enter this claim.
