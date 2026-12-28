# Fidelity comparison: GR-Box-Measures

Auditor: codex (OpenAI). 2026-12-01.

## Source reconstruction, recorded before opening notes or Lean

Source: `literature/papers/GomesRicciardi2026/final_version.tex` in the main checkout (the worktree has no literature directory).

Problem problem_mfg and Definition defmfg (780–826) integrate with dx dt on Ω and with surface measure on ∂Ω times dt. In hprect (2339–2350), N≥1, every a_i<b_i, T>0. Every face fixes one coordinate to one endpoint, with ordinary (N−1)-dimensional Lebesgue measure in the remaining coordinates. Edges have surface measure zero; in N=1 each endpoint has mass one.

## Binder and hypothesis inventory

Rows for bundles include their individual fields; the `.mk` constructors take precisely these parameters and fields, and projections take the corresponding bundle. Ambient implicit N is included. Local summation/integration/evaluation indices are listed where needed; standard Mathlib typeclass infrastructure is typing, not an added mathematical premise.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| N : ℕ | typing | Finite coordinate index; the paper setting N≥1 is imposed by Hypothesis.dim_pos, not by the raw carrier. |
| a : Point N | source | Rectangular-domain endpoints and terminal time; nondegeneracy is a standing condition on their use. |
| b : Point N | source | Rectangular-domain endpoints and terminal time; nondegeneracy is a standing condition on their use. |
| T : ℝ | source | Rectangular-domain endpoints and terminal time; nondegeneracy is a standing condition on their use. |
| faceMeasure: i | source | Coordinate face, its level, and selection of upper/lower outward face. |
| faceMeasure: c | source | Coordinate face, its level, and selection of upper/lower outward face. |
| lateralFaceMeasure: i | source | Coordinate face, its level, and selection of upper/lower outward face. |
| lateralFaceMeasure: upper | source | Coordinate face, its level, and selection of upper/lower outward face. |
| Measure.pi: j | typing | Finite product and sum indices. |
| surfaceMeasure sum: i | typing | Finite product and sum indices. |

## Comparison and definition checks

Source → note: dx dt and surface integration are represented by coordinate product measures. Note → Lean: restriction to the open box/cylinder, Dirac in the fixed coordinate, open-interval volume in the remaining coordinates, sum over both endpoints, and time product agree exactly.

Body: PASS. Carrier/type: PASS, positive Borel measures on the ambient real coordinate space. Representative independence: PASS, measures are canonical. Characterization: PASS under N≥1, a_i<b_i and T>0. Arbitrary choice: PASS, no witness selection or totalized integral.

For N=1, faceMeasure is a Dirac mass and surfaceMeasure has mass two. For N≥2, the missing edges have (N−1)-dimensional measure zero; each flat coordinate face has Jacobian one. Summing yields ordinary Euclidean surface integration, with no double counting of positive-measure edges. This argument identifies the source measure; it does not assume a particular Hausdorff normalization for the ambient sup metric. Degenerate endpoints would double-count a single endpoint, but are excluded by the paper setting. All box and face measures are finite. Their definitions are readable formulas, not an assumption that the desired measure theorem already holds.

## Scope and mechanical checks

Read the named declarations and their project-defined dependency bodies in `examples/GomesRicciardi2026/lean/Papers/GomesRicciardi2026/Spec/Definitions.lean`. The citation `gomesTimeDependentFirstOrder2024` resolves in `bibliography/mfgv10_nn.bib` to Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions* (2026); the local TeX title and authors agree. The bibliography key's 2024 suffix is not the source version. Source line references above were checked in that TeX, not inferred from another review. No other comparison or seeded-test fixture was read.

`python3 tools/mfg.py coherence` completed with exit 1 because `docs/ledger.csv` is stale. It printed no warning for any declaration in this comparison and no argument-free Prop warning for these definitions. Its GR warnings concern the open task records for the proved existence and uniqueness theorems, not these definitions; the other warnings concern FGU/GPSM tasks, plus a project-wide count of 393 undocumented upstream declarations. No ledger was rewritten. Inspection of the actual definition bodies found no hidden nullary proposition. No compilation or proof certification is claimed by this fidelity review.

These are definitions and assumption predicates, not weakened substitutes for an existence or uniqueness theorem. There are no theorem-output constants to audit; existential witnesses below have exactly the dependencies stated. The L∞ duality, vector-valued duality and L¹ weak-compactness traps do not occur here. Support and derivative/integral totalization are checked explicitly where relevant.

Verdict: PASS

The source, note and Lean agree within the explicitly documented standing setting and recorded rulings, with the totalization and boundary qualifications above. No excess hypothesis or counterexample in that setting was found.
