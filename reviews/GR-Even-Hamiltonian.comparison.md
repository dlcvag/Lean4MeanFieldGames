# Fidelity comparison: GR-Even-Hamiltonian

Auditor: codex (OpenAI). 2026-12-01.

## Source reconstruction, recorded before opening notes or Lean

Source: `literature/papers/GomesRicciardi2026/final_version.tex` in the main checkout (the worktree has no literature directory).

Assumption hprect item11 (2343–2346): for every x∈Ω, every p∈ℝ^N and every coordinate i, replacing p_i by −p_i leaves H(x,p) unchanged. This is coordinatewise evenness, stronger than simultaneous p↦−p symmetry.

## Binder and hypothesis inventory

Rows for bundles include their individual fields; the `.mk` constructors take precisely these parameters and fields, and projections take the corresponding bundle. Ambient implicit N is included. Local summation/integration/evaluation indices are listed where needed; standard Mathlib typeclass infrastructure is typing, not an added mathematical premise.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| N : ℕ | typing | Finite coordinate index; the paper setting N≥1 is imposed by Hypothesis.dim_pos, not by the raw carrier. |
| a | source | hprect rectangle, Hamiltonian, arbitrary spatial point, coordinate and momentum. |
| b | source | hprect rectangle, Hamiltonian, arbitrary spatial point, coordinate and momentum. |
| H | source | hprect rectangle, Hamiltonian, arbitrary spatial point, coordinate and momentum. |
| x | source | hprect rectangle, Hamiltonian, arbitrary spatial point, coordinate and momentum. |
| x∈boxOpen | source | hprect rectangle, Hamiltonian, arbitrary spatial point, coordinate and momentum. |
| i : Fin N | source | hprect rectangle, Hamiltonian, arbitrary spatial point, coordinate and momentum. |
| p : Point N | source | hprect rectangle, Hamiltonian, arbitrary spatial point, coordinate and momentum. |

## Comparison and definition checks

Source → note → Lean: all three express invariance under changing one chosen momentum coordinate, for every spatial point of Ω. Function.update changes exactly coordinate i to −p i; it does not replace all coordinates at once.

Body: PASS. Carrier/type: PASS, parameterized predicate. Representative independence: PASS as a pointwise symmetry requirement; no quotient is used. Characterization: PASS exactly. Arbitrary choice: PASS, none.

H=∑p_i² is a witness. In dimension two, p₁p₂ is even under simultaneous negation but fails this condition, confirming the stronger source symmetry is retained. Empty boxes make any universal predicate vacuous, but the standing box_nondeg and dim_pos exclude that application. No integral, derivative fallback, division or hidden theorem premise occurs.

## Scope and mechanical checks

Read the named declarations and their project-defined dependency bodies in `examples/GomesRicciardi2026/lean/Papers/GomesRicciardi2026/Spec/Definitions.lean`. The citation `gomesTimeDependentFirstOrder2024` resolves in `bibliography/mfgv10_nn.bib` to Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions* (2026); the local TeX title and authors agree. The bibliography key's 2024 suffix is not the source version. Source line references above were checked in that TeX, not inferred from another review. No other comparison or seeded-test fixture was read.

`python3 tools/mfg.py coherence` completed with exit 1 because `docs/ledger.csv` is stale. It printed no warning for any declaration in this comparison and no argument-free Prop warning for these definitions. Its GR warnings concern the open task records for the proved existence and uniqueness theorems, not these definitions; the other warnings concern FGU/GPSM tasks, plus a project-wide count of 393 undocumented upstream declarations. No ledger was rewritten. Inspection of the actual definition bodies found no hidden nullary proposition. No compilation or proof certification is claimed by this fidelity review.

These are definitions and assumption predicates, not weakened substitutes for an existence or uniqueness theorem. There are no theorem-output constants to audit; existential witnesses below have exactly the dependencies stated. The L∞ duality, vector-valued duality and L¹ weak-compactness traps do not occur here. Support and derivative/integral totalization are checked explicitly where relevant.

Verdict: PASS

The source, note and Lean agree within the explicitly documented standing setting and recorded rulings, with the totalization and boundary qualifications above. No excess hypothesis or counterexample in that setting was found.
