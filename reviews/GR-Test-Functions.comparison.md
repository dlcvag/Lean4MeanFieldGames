# Fidelity comparison: GR-Test-Functions

Auditor: codex (OpenAI). 2026-12-01.

## Source reconstruction, recorded before opening notes or Lean

Source: `literature/papers/GomesRicciardi2026/final_version.tex` in the main checkout (the worktree has no literature directory).

Definition defmfg (780–810) quantifies over nonnegative C_c^{1,0} tests on (0,T]×closure Ω for HJ. The distributional transport identity and generalformula (997–1010) use W^{1,∞} tests; terminal-zero tests recover the initial and inflow conditions. Smooth Green formulas use C¹ tests on the closed cylinder. Derivatives must be actual derivatives, not freely chosen labels. Compact support must be away from the excluded temporal/spatial boundaries when required.

## Binder and hypothesis inventory

Rows for bundles include their individual fields; the `.mk` constructors take precisely these parameters and fields, and projections take the corresponding bundle. Ambient implicit N is included. Local summation/integration/evaluation indices are listed where needed; standard Mathlib typeclass infrastructure is typing, not an added mathematical premise.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| N : ℕ | typing | Finite coordinate index; the paper setting N≥1 is imposed by Hypothesis.dim_pos, not by the raw carrier. |
| TestC1.toFun | source | A C¹ test and its regularity certificate; restrictions to the compact cylinder are the source test class. |
| TestC1.smooth | source | A C¹ test and its regularity certificate; restrictions to the compact cylinder are the source test class. |
| TestTimeC1.toFun | source | C_c^{1,0} test: genuine continuous time derivative and vanishing near the excluded initial face. |
| TestTimeC1.dt | source | C_c^{1,0} test: genuine continuous time derivative and vanishing near the excluded initial face. |
| TestTimeC1.continuous | source | C_c^{1,0} test: genuine continuous time derivative and vanishing near the excluded initial face. |
| TestTimeC1.continuous_dt | source | C_c^{1,0} test: genuine continuous time derivative and vanishing near the excluded initial face. |
| TestTimeC1.hasDerivAt | source | C_c^{1,0} test: genuine continuous time derivative and vanishing near the excluded initial face. |
| TestTimeC1.vanishes_near_zero | source | C_c^{1,0} test: genuine continuous time derivative and vanishing near the excluded initial face. |
| a : Point N | source | Rectangular-domain endpoints and terminal time; nondegeneracy is a standing condition on their use. |
| b : Point N | source | Rectangular-domain endpoints and terminal time; nondegeneracy is a standing condition on their use. |
| T : ℝ | source | Rectangular-domain endpoints and terminal time; nondegeneracy is a standing condition on their use. |
| TestLip.toFun | source | W^{1,∞} representative on the closed convex cylinder, with zero terminal trace. |
| TestLip.lipschitz | source | W^{1,∞} representative on the closed convex cylinder, with zero terminal trace. |
| TestLip.zero_top | source | W^{1,∞} representative on the closed convex cylinder, with zero terminal trace. |
| TestC1.timeDeriv: φ | typing | Evaluation of a test or its partial derivative in the selected coordinate. |
| TestC1.timeDeriv: z | typing | Evaluation of a test or its partial derivative in the selected coordinate. |
| TestC1.spaceDeriv: φ | typing | Evaluation of a test or its partial derivative in the selected coordinate. |
| TestC1.spaceDeriv: i | typing | Evaluation of a test or its partial derivative in the selected coordinate. |
| TestC1.spaceDeriv: z | typing | Evaluation of a test or its partial derivative in the selected coordinate. |
| TestLip.timeDeriv: ξ | typing | Evaluation of a test or its partial derivative in the selected coordinate. |
| TestLip.timeDeriv: z | typing | Evaluation of a test or its partial derivative in the selected coordinate. |
| TestLip.spaceGrad: ξ | typing | Evaluation of a test or its partial derivative in the selected coordinate. |
| TestLip.spaceGrad: z | typing | Evaluation of a test or its partial derivative in the selected coordinate. |
| TestLip.spaceGrad: i | typing | Evaluation of a test or its partial derivative in the selected coordinate. |
| hasDerivAt: t | source | Quantified derivative, support, Lipschitz constant, and terminal trace requirements. |
| hasDerivAt: x | source | Quantified derivative, support, Lipschitz constant, and terminal trace requirements. |
| vanishes_near_zero: δ | source | Quantified derivative, support, Lipschitz constant, and terminal trace requirements. |
| vanishes_near_zero: δ>0 | source | Quantified derivative, support, Lipschitz constant, and terminal trace requirements. |
| vanishes_near_zero: t | source | Quantified derivative, support, Lipschitz constant, and terminal trace requirements. |
| vanishes_near_zero: t≤δ | source | Quantified derivative, support, Lipschitz constant, and terminal trace requirements. |
| vanishes_near_zero: x | source | Quantified derivative, support, Lipschitz constant, and terminal trace requirements. |
| lipschitz: K : ℝ≥0 | source | Quantified derivative, support, Lipschitz constant, and terminal trace requirements. |
| zero_top: x | source | Quantified derivative, support, Lipschitz constant, and terminal trace requirements. |
| zero_top: x∈boxClosed | source | Quantified derivative, support, Lipschitz constant, and terminal trace requirements. |

| TestC1.toFun: self : TestC1 N | typing | Bundle whose underlying function is projected; both fields are inventoried above. |
| TestTimeC1.toFun: self : TestTimeC1 N | typing | Bundle whose function is projected; all six fields are inventoried above. |
| TestTimeC1.dt: self : TestTimeC1 N | typing | Same bundle, projecting its certified derivative. |
| TestLip.toFun: self : TestLip N a b T | typing | Bundle whose function is projected; all three fields are inventoried above. |

## Comparison and definition checks

Source → note: the C¹, C_c^{1,0}, and terminal-zero W^{1,∞} roles are correctly separated. Note → Lean: smooth certifies the full derivative; hasDerivAt ties dt to toFun for every t,x; lipschitz and zero_top specify the precise cylinder and terminal face. Constructors and projections do not add hypotheses beyond the listed fields.

Body: PASS for all three bundles and derivative definitions. Carrier/type: PASS. Representative independence: PASS on the cylinder, in the appropriate sense: changing the ambient extension does not change interior derivatives; Sobolev Lipschitz representatives have fixed continuous boundary values. Characterization: PASS as test classes in the source identities. Arbitrary choice: PASS in these uses, although fderiv is totalized outside differentiability points.

C¹ tests extend across a compact box by the standard C¹ extension construction. For C^{1,0} tests, coordinate clamping extends the spatial variable continuously, preserving time differentiability; extend time at T using its value and derivative, and use the zero neighborhood at 0. Nonnegative source tests need not themselves have a globally nonnegative C¹ extension at T (e.g. T−t near T). Nevertheless add ε times a nonnegative time cutoff equal to one on the support, extend across T while positive, and pass ε→0 in the integral inequality. This establishes the same tested inequality, without silently assuming exact positivity-preserving extension at a zero terminal value.

For TestLip, the open cylinder is genuinely open in the ambient space. Locally the given function equals a Lipschitz extension, so Rademacher applies to its ambient fderiv almost everywhere inside. Arbitrary behavior outside the closed cylinder cannot make its interior derivative zero. Convexity of the cylinder identifies W^{1,∞} representatives with Lipschitz functions there. No compact-support trap: vanishes_near_zero supplies the actual distance from t=0, rather than HasCompactSupport against a restricted measure. Zero functions inhabit every bundle; nonzero smooth cutoffs show they are not merely zero-test bundles.

## Scope and mechanical checks

Read the named declarations and their project-defined dependency bodies in `examples/GomesRicciardi2026/lean/Papers/GomesRicciardi2026/Spec/Definitions.lean`. The citation `gomesTimeDependentFirstOrder2024` resolves in `bibliography/mfgv10_nn.bib` to Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions* (2026); the local TeX title and authors agree. The bibliography key's 2024 suffix is not the source version. Source line references above were checked in that TeX, not inferred from another review. No other comparison or seeded-test fixture was read.

`python3 tools/mfg.py coherence` completed with exit 1 because `docs/ledger.csv` is stale. It printed no warning for any declaration in this comparison and no argument-free Prop warning for these definitions. Its GR warnings concern the open task records for the proved existence and uniqueness theorems, not these definitions; the other warnings concern FGU/GPSM tasks, plus a project-wide count of 393 undocumented upstream declarations. No ledger was rewritten. Inspection of the actual definition bodies found no hidden nullary proposition. No compilation or proof certification is claimed by this fidelity review.

These are definitions and assumption predicates, not weakened substitutes for an existence or uniqueness theorem. There are no theorem-output constants to audit; existential witnesses below have exactly the dependencies stated. The L∞ duality, vector-valued duality and L¹ weak-compactness traps do not occur here. Support and derivative/integral totalization are checked explicitly where relevant.

Verdict: PASS

The source, note and Lean agree within the explicitly documented standing setting and recorded rulings, with the totalization and boundary qualifications above. No excess hypothesis or counterexample in that setting was found.
