# Fidelity comparison: GR-Anisotropic-BV

Auditor: codex (OpenAI). 2026-12-01.

## Source reconstruction, recorded before opening notes or Lean

Source: `literature/papers/GomesRicciardi2026/final_version.tex` in the main checkout (the worktree has no literature directory).

Definition defmfg (780–826), relaxed class K (1301–1313): u∈BV(Q_T), spatial weak gradient in L^r, r>1, temporal distributional derivative finite signed measure. Traces are the actual BV traces on initial, terminal and lateral boundaries. Integration by parts has upper-minus-lower spatial signs and terminal-minus-initial time signs, for every C¹ test. Derivative witnesses and traces are unique only almost everywhere.

## Binder and hypothesis inventory

Rows for bundles include their individual fields; the `.mk` constructors take precisely these parameters and fields, and projections take the corresponding bundle. Ambient implicit N is included. Local summation/integration/evaluation indices are listed where needed; standard Mathlib typeclass infrastructure is typing, not an added mathematical premise.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| N : ℕ | typing | Finite coordinate index; the paper setting N≥1 is imposed by Hypothesis.dim_pos, not by the raw carrier. |
| a : Point N | source | Rectangular-domain endpoints and terminal time; nondegeneracy is a standing condition on their use. |
| b : Point N | source | Rectangular-domain endpoints and terminal time; nondegeneracy is a standing condition on their use. |
| T : ℝ | source | Rectangular-domain endpoints and terminal time; nondegeneracy is a standing condition on their use. |
| u : SpaceTime N → ℝ | ruled | BV derivative/trace witness presentation: owner decision docs/GR_GU_QUESTIONS.md question 2, accepted 24 November 2026. |
| g : SpaceTime N → Point N | ruled | BV derivative/trace witness presentation: owner decision docs/GR_GU_QUESTIONS.md question 2, accepted 24 November 2026. |
| τ : SignedMeasure (SpaceTime N) | ruled | BV derivative/trace witness presentation: owner decision docs/GR_GU_QUESTIONS.md question 2, accepted 24 November 2026. |
| u0 : Point N → ℝ | ruled | BV derivative/trace witness presentation: owner decision docs/GR_GU_QUESTIONS.md question 2, accepted 24 November 2026. |
| uEnd : Point N → ℝ | ruled | BV derivative/trace witness presentation: owner decision docs/GR_GU_QUESTIONS.md question 2, accepted 24 November 2026. |
| uLat : SpaceTime N → ℝ | ruled | BV derivative/trace witness presentation: owner decision docs/GR_GU_QUESTIONS.md question 2, accepted 24 November 2026. |
| IsAnisoBV.integrable_u | source | BV with absolutely continuous spatial derivative, its finite interior time derivative and integrable traces; Green characterization. |
| IsAnisoBV.integrable_g | source | BV with absolutely continuous spatial derivative, its finite interior time derivative and integrable traces; Green characterization. |
| IsAnisoBV.carried | source | BV with absolutely continuous spatial derivative, its finite interior time derivative and integrable traces; Green characterization. |
| IsAnisoBV.integrable_u0 | source | BV with absolutely continuous spatial derivative, its finite interior time derivative and integrable traces; Green characterization. |
| IsAnisoBV.integrable_uEnd | source | BV with absolutely continuous spatial derivative, its finite interior time derivative and integrable traces; Green characterization. |
| IsAnisoBV.integrable_uLat | source | BV with absolutely continuous spatial derivative, its finite interior time derivative and integrable traces; Green characterization. |
| IsAnisoBV.green_time | source | BV with absolutely continuous spatial derivative, its finite interior time derivative and integrable traces; Green characterization. |
| IsAnisoBV.green_space | source | BV with absolutely continuous spatial derivative, its finite interior time derivative and integrable traces; Green characterization. |
| integrable_g: i | typing | Quantifiers spelling out componentwise integrability, measure support and every test/direction in the source distributional identities. |
| carried: A | typing | Quantifiers spelling out componentwise integrability, measure support and every test/direction in the source distributional identities. |
| carried: MeasurableSet A | typing | Quantifiers spelling out componentwise integrability, measure support and every test/direction in the source distributional identities. |
| carried: Disjoint A cylinder | typing | Quantifiers spelling out componentwise integrability, measure support and every test/direction in the source distributional identities. |
| green_time: φ | typing | Quantifiers spelling out componentwise integrability, measure support and every test/direction in the source distributional identities. |
| green_space: φ | typing | Quantifiers spelling out componentwise integrability, measure support and every test/direction in the source distributional identities. |
| green_space: i | typing | Quantifiers spelling out componentwise integrability, measure support and every test/direction in the source distributional identities. |
| TestC1.toFun | source | A C¹ test and its regularity certificate; restrictions to the compact cylinder are the source test class. |
| TestC1.smooth | source | A C¹ test and its regularity certificate; restrictions to the compact cylinder are the source test class. |

## Comparison and definition checks

Source → note: the anisotropic BV class records the spatially absolutely continuous derivative used in the paper, with the owner-accepted witnesses (question 2). Note → Lean: every integrability and Green field agrees, including upper-minus-lower faces and terminal-minus-initial times. The mk constructor adds no independent premise.

Body: PASS. Carrier/type: PASS as a Prop about actual functions and finite signed measures. Representative independence: PASS with u,g identified cylinder-a.e., traces identified for their respective boundary measures, and τ as a measure. Characterization: PASS, not merely consistency. Arbitrary choice: PASS, witnesses are constrained by all C¹ tests.

Proof sketch of characterization: compactly supported interior tests in green_time determine ∂_t u=τ and those in green_space determine ∂_i u=g_i dxdt. Integrability makes these finite measures, hence u is BV. The BV Green formula on a nondegenerate box then identifies all traces; arbitrary boundary tests on each face determine them a.e. Conversely that formula gives the displayed identities from the usual BV traces. carried tests EVERY measurable subset outside the cylinder, not just its complement as a whole, so positive/negative cancellation cannot hide an external measure. Jordan parts are consequently supported in the compact closure. This also proves integrability of unbounded-global C¹ tests against τ, and face integrability follows because every positive face measure is dominated by the lateral sum.

All-zero u,g,τ and traces give a witness. Smooth u with its ordinary derivatives and traces gives nontrivial witnesses. Spatial singular derivatives are deliberately excluded by this anisotropic class; its use for the paper's solutions is the recorded ruling, not a claim that all BV functions have L¹ spatial derivatives. In the energy-controlled solution class the spatial gradient has the required stronger integrability. Empty/degenerate boxes are not used to establish a PDE result.

## Scope and mechanical checks

Read the named declarations and their project-defined dependency bodies in `examples/GomesRicciardi2026/lean/Papers/GomesRicciardi2026/Spec/Definitions.lean`. The citation `gomesTimeDependentFirstOrder2024` resolves in `bibliography/mfgv10_nn.bib` to Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions* (2026); the local TeX title and authors agree. The bibliography key's 2024 suffix is not the source version. Source line references above were checked in that TeX, not inferred from another review. No other comparison or seeded-test fixture was read.

`python3 tools/mfg.py coherence` completed with exit 1 because `docs/ledger.csv` is stale. It printed no warning for any declaration in this comparison and no argument-free Prop warning for these definitions. Its GR warnings concern the open task records for the proved existence and uniqueness theorems, not these definitions; the other warnings concern FGU/GPSM tasks, plus a project-wide count of 393 undocumented upstream declarations. No ledger was rewritten. Inspection of the actual definition bodies found no hidden nullary proposition. No compilation or proof certification is claimed by this fidelity review.

These are definitions and assumption predicates, not weakened substitutes for an existence or uniqueness theorem. There are no theorem-output constants to audit; existential witnesses below have exactly the dependencies stated. The L∞ duality, vector-valued duality and L¹ weak-compactness traps do not occur here. Support and derivative/integral totalization are checked explicitly where relevant.

Verdict: PASS

The source, note and Lean agree within the explicitly documented standing setting and recorded rulings, with the totalization and boundary qualifications above. No excess hypothesis or counterexample in that setting was found.
