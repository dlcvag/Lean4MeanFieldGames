# Fidelity comparison: GR-Uniqueness-Exponent

Auditor: codex (OpenAI). 2026-12-01.

## Source reconstruction, recorded before opening notes or Lean

Source: `literature/papers/GomesRicciardi2026/final_version.tex` in the main checkout (the worktree has no literature directory).

Assumption hp4 (759–764): r>Nq/(Nq+q−N). Under standing q>1,N≥1 denominator N(q−1)+q is strictly positive. This is an additional exponent restriction, not a conclusion or unspecified proposition.

## Binder and hypothesis inventory

Rows for bundles include their individual fields; the `.mk` constructors take precisely these parameters and fields, and projections take the corresponding bundle. Ambient implicit N is included. Local summation/integration/evaluation indices are listed where needed; standard Mathlib typeclass infrastructure is typing, not an added mathematical premise.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| N : ℕ | typing | Finite coordinate index; the paper setting N≥1 is imposed by Hypothesis.dim_pos, not by the raw carrier. |
| q : ℝ | source | Growth exponents of hp4. |
| r : ℝ | source | Growth exponents of hp4. |

## Comparison and definition checks

Source → note → Lean: exactly Nq/(Nq+q−N)<r, with natural N coerced to ℝ.

Body: PASS. Carrier/type: PASS. Representative independence: PASS, scalar data. Characterization: PASS in the standing q>1 regime. Arbitrary choice: PASS, no witness selection.

The denominator is N(q−1)+q>0 for every N≥0,q>1, so division cannot silently become zero in the paper use. For arbitrary raw parameters, e.g. N=1,q=1/2, the denominator vanishes; the definition is total but makes no claim to represent an admissible hp4 regime there. N=1,q=r=2 satisfies the condition since 2>2/3. This is a transparent numeric restriction, not a disguised fixed proposition or a weakened uniqueness theorem.

## Scope and mechanical checks

Read the named declarations and their project-defined dependency bodies in `examples/GomesRicciardi2026/lean/Papers/GomesRicciardi2026/Spec/Definitions.lean`. The citation `gomesTimeDependentFirstOrder2024` resolves in `bibliography/mfgv10_nn.bib` to Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions* (2026); the local TeX title and authors agree. The bibliography key's 2024 suffix is not the source version. Source line references above were checked in that TeX, not inferred from another review. No other comparison or seeded-test fixture was read.

`python3 tools/mfg.py coherence` completed with exit 1 because `docs/ledger.csv` is stale. It printed no warning for any declaration in this comparison and no argument-free Prop warning for these definitions. Its GR warnings concern the open task records for the proved existence and uniqueness theorems, not these definitions; the other warnings concern FGU/GPSM tasks, plus a project-wide count of 393 undocumented upstream declarations. No ledger was rewritten. Inspection of the actual definition bodies found no hidden nullary proposition. No compilation or proof certification is claimed by this fidelity review.

These are definitions and assumption predicates, not weakened substitutes for an existence or uniqueness theorem. There are no theorem-output constants to audit; existential witnesses below have exactly the dependencies stated. The L∞ duality, vector-valued duality and L¹ weak-compactness traps do not occur here. Support and derivative/integral totalization are checked explicitly where relevant.

Verdict: PASS

The source, note and Lean agree within the explicitly documented standing setting and recorded rulings, with the totalization and boundary qualifications above. No excess hypothesis or counterexample in that setting was found.
