# Fidelity comparison: GR-Terminal-Pairing

Auditor: codex (OpenAI). 2026-12-01.

## Source reconstruction, recorded before opening notes or Lean

Source: `literature/papers/GomesRicciardi2026/final_version.tex` in the main checkout (the worktree has no literature directory).

Proposition pro33 and defmt/generalformula (974–1010): under hp and a distributional transport pair (m,w)∈L^θ, θ>1, the terminal action on a spatial C¹ test equals its initial pairing plus the time-space integral w·∇φ plus the inflow pairing. At arbitrary t the same holds truncated at t. Gradients are genuine derivatives. This does not assert a pointwise density at T.

## Binder and hypothesis inventory

Rows for bundles include their individual fields; the `.mk` constructors take precisely these parameters and fields, and projections take the corresponding bundle. Ambient implicit N is included. Local summation/integration/evaluation indices are listed where needed; standard Mathlib typeclass infrastructure is typing, not an added mathematical premise.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| N : ℕ | typing | Finite coordinate index; the paper setting N≥1 is imposed by Hypothesis.dim_pos, not by the raw carrier. |
| a : Point N | source | Rectangular-domain endpoints and terminal time; nondegeneracy is a standing condition on their use. |
| b : Point N | source | Rectangular-domain endpoints and terminal time; nondegeneracy is a standing condition on their use. |
| T : ℝ | source | Rectangular-domain endpoints and terminal time; nondegeneracy is a standing condition on their use. |
| m0 | source | Data and transport flux in the source endpoint action. |
| j | source | Data and transport flux in the source endpoint action. |
| uT | source | Data and transport flux in the source endpoint action. |
| w | source | Data and transport flux in the source endpoint action. |
| gradField: uT | typing | Derivative and integration variables of the displayed formula. |
| gradField: x | typing | Derivative and integration variables of the displayed formula. |
| gradField: i | typing | Derivative and integration variables of the displayed formula. |
| terminalPairing integrands: z | typing | Derivative and integration variables of the displayed formula. |
| terminalPairing spatial integral: x | typing | Derivative and integration variables of the displayed formula. |

## Comparison and definition checks

Source → note: the accepted direct formula for the endpoint action replaces its construction from normal traces (docs/GR_GU_QUESTIONS.md question 4). Note → Lean: all three terms have plus signs, w is the flux, and gradField evaluates DuT at each coordinate basis vector.

Body: PASS as the specified pairing formula. Carrier/type: PASS on source-admissible transport data; it is not a terminal pointwise density. Representative independence: PASS for w,m0,j in their integration measures and for the continuous C¹ representative of uT. Characterization: PASS with the accepted scope of question 4. Arbitrary choice: PASS in that scope.

Derivation: apply the transport Green formula to the time-independent test uT. Its time derivative vanishes, leaving terminal action = ∫w·∇uT+∫m0 uT+∫j uT. This verifies the crucial sign without relying on a docstring. Under hp and hp3, uT and its spatial gradient are bounded on the closed box, m0 and j are bounded on finite measures, and admissible w is integrable. All three integrals therefore exist. gradField uses ambient fderiv only at points of the open box, where ContDiffOn on the closed box implies actual differentiability. Arbitrary exterior values do not affect that derivative.

For unrestricted inputs the Lean formula has Bochner-zero fallbacks and is not by itself a theorem asserting existence of a transport trace. For instance nonintegrable w can make its first term default to zero. The paper use explicitly supplies admissibility; the owner accepted the formula's narrower functional interpretation. With w=0,j=0 it reduces to the expected unchanged initial action. No arbitrary value m(T,x) is sampled.

## Scope and mechanical checks

Read the named declarations and their project-defined dependency bodies in `examples/GomesRicciardi2026/lean/Papers/GomesRicciardi2026/Spec/Definitions.lean`. The citation `gomesTimeDependentFirstOrder2024` resolves in `bibliography/mfgv10_nn.bib` to Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions* (2026); the local TeX title and authors agree. The bibliography key's 2024 suffix is not the source version. Source line references above were checked in that TeX, not inferred from another review. No other comparison or seeded-test fixture was read.

`python3 tools/mfg.py coherence` completed with exit 1 because `docs/ledger.csv` is stale. It printed no warning for any declaration in this comparison and no argument-free Prop warning for these definitions. Its GR warnings concern the open task records for the proved existence and uniqueness theorems, not these definitions; the other warnings concern FGU/GPSM tasks, plus a project-wide count of 393 undocumented upstream declarations. No ledger was rewritten. Inspection of the actual definition bodies found no hidden nullary proposition. No compilation or proof certification is claimed by this fidelity review.

These are definitions and assumption predicates, not weakened substitutes for an existence or uniqueness theorem. There are no theorem-output constants to audit; existential witnesses below have exactly the dependencies stated. The L∞ duality, vector-valued duality and L¹ weak-compactness traps do not occur here. Support and derivative/integral totalization are checked explicitly where relevant.

Verdict: PASS

The source, note and Lean agree within the explicitly documented standing setting and recorded rulings, with the totalization and boundary qualifications above. No excess hypothesis or counterexample in that setting was found.
