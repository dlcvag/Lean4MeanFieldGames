# Fidelity comparison: GR-Positive-Data

Auditor: codex (OpenAI). 2026-12-01.

## Source reconstruction, recorded before opening notes or Lean

Source: `literature/papers/GomesRicciardi2026/final_version.tex` in the main checkout (the worktree has no literature directory).

Assumption hp3 (742–748): there exists C>0 bounding m₀ and j both above by C and below by 1/C; universally x∈Ω and (t,x)∈(0,T)×∂Ω respectively. Standing hp gives continuity, so the j bounds extend to temporal endpoints. No probability normalization is imposed.

## Binder and hypothesis inventory

Rows for bundles include their individual fields; the `.mk` constructors take precisely these parameters and fields, and projections take the corresponding bundle. Ambient implicit N is included. Local summation/integration/evaluation indices are listed where needed; standard Mathlib typeclass infrastructure is typing, not an added mathematical premise.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| N : ℕ | typing | Finite coordinate index; the paper setting N≥1 is imposed by Hypothesis.dim_pos, not by the raw carrier. |
| a : Point N | source | Rectangular-domain endpoints and terminal time; nondegeneracy is a standing condition on their use. |
| b : Point N | source | Rectangular-domain endpoints and terminal time; nondegeneracy is a standing condition on their use. |
| T : ℝ | source | Rectangular-domain endpoints and terminal time; nondegeneracy is a standing condition on their use. |
| m0 | source | hp3 uniform bounds, with the endpoint extension justified by standing continuity. |
| j | source | hp3 uniform bounds, with the endpoint extension justified by standing continuity. |
| Cd | source | hp3 uniform bounds, with the endpoint extension justified by standing continuity. |
| HypothesisPositive.C_pos | source | hp3 uniform bounds, with the endpoint extension justified by standing continuity. |
| HypothesisPositive.m0_bounds | source | hp3 uniform bounds, with the endpoint extension justified by standing continuity. |
| HypothesisPositive.j_bounds | source | hp3 uniform bounds, with the endpoint extension justified by standing continuity. |
| m0_bounds: x | source | hp3 uniform bounds, with the endpoint extension justified by standing continuity. |
| m0_bounds: x∈Ω | source | hp3 uniform bounds, with the endpoint extension justified by standing continuity. |
| j_bounds: z | source | hp3 uniform bounds, with the endpoint extension justified by standing continuity. |
| j_bounds: z∈lateralSet | source | hp3 uniform bounds, with the endpoint extension justified by standing continuity. |

## Comparison and definition checks

Source → note: upper and lower bounds for BOTH data are retained. Note → Lean: C_pos, m0_bounds and j_bounds express precisely Cd⁻¹≤datum≤Cd, and mk takes those same fields.

Body: PASS. Carrier/type: PASS, parameterized predicate. Representative independence: PASS as pointwise data conditions, not an assertion about arbitrary a.e. representatives. Characterization: PASS under standing hp. Arbitrary choice: PASS, Cd is an explicit input witness and never chosen secretly.

The source quantifies j on open time; continuity on the closed lateral set extends the bounds to t=0,T by limits with fixed boundary x. Conversely closed-time bounds imply open-time bounds. Separate Cd and C cause no loss: increasing a positive common constant weakens both upper and reciprocal lower bounds. Cd=1,m0=j=1 is a witness. Cd>0 prevents inversion by zero. Without standing continuity the endpoint equivalence would fail; it is not being asserted without that premise.

## Scope and mechanical checks

Read the named declarations and their project-defined dependency bodies in `examples/GomesRicciardi2026/lean/Papers/GomesRicciardi2026/Spec/Definitions.lean`. The citation `gomesTimeDependentFirstOrder2024` resolves in `bibliography/mfgv10_nn.bib` to Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions* (2026); the local TeX title and authors agree. The bibliography key's 2024 suffix is not the source version. Source line references above were checked in that TeX, not inferred from another review. No other comparison or seeded-test fixture was read.

`python3 tools/mfg.py coherence` completed with exit 1 because `docs/ledger.csv` is stale. It printed no warning for any declaration in this comparison and no argument-free Prop warning for these definitions. Its GR warnings concern the open task records for the proved existence and uniqueness theorems, not these definitions; the other warnings concern FGU/GPSM tasks, plus a project-wide count of 393 undocumented upstream declarations. No ledger was rewritten. Inspection of the actual definition bodies found no hidden nullary proposition. No compilation or proof certification is claimed by this fidelity review.

These are definitions and assumption predicates, not weakened substitutes for an existence or uniqueness theorem. There are no theorem-output constants to audit; existential witnesses below have exactly the dependencies stated. The L∞ duality, vector-valued duality and L¹ weak-compactness traps do not occur here. Support and derivative/integral totalization are checked explicitly where relevant.

Verdict: PASS

The source, note and Lean agree within the explicitly documented standing setting and recorded rulings, with the totalization and boundary qualifications above. No excess hypothesis or counterexample in that setting was found.
