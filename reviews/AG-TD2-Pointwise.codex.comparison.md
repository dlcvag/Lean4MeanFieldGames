# Fidelity comparison: AG-TD2-Pointwise

## Source premises (recorded before reading notes or Lean)

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Ashrafyan–Gomes, Quantifying and minimizing collision intensity in stationary crowd flow. Equation TD2_definition_dense, lines 638–709: for C2 scalar psi, TD2=(2psi_xy,psi_xx-psi_yy), norm the Euclidean sqrt(a²+b²).

Standing convention: Omega is a bounded simply connected planar domain with Lipschitz boundary unless explicitly weakened in the source; volume is planar Lebesgue measure; vector norms are Euclidean and matrix norms Frobenius. Sobolev and distributional objects are identified a.e. Boundary conditions are traces. Parameters above are arbitrary within the stated ranges; test quantifiers are universal, gradient/density witnesses existential. No theorem conclusion is assumed.

## Source → note → Lean

Verdict: PASS

The Lean pair is (2 dx(dy ψ), dx(dx ψ)−dy(dy ψ)); the note explicitly fixes that mixed-derivative order and restricts the mathematical formula to twice differentiable ψ. The source C2 setting is contained in this and equality of mixed partials holds there. The Euclidean norm uses sqrt(v₁²+v₂²), not the product norm. For ψ=xy the value is (2,0); for ψ=(x²+y²)/2 it is zero; for ψ=x²/2 it is (0,1). These distinguish the factor, subtraction and rotation kernel. The pointwise operator is not advertised as a definition of the weak TD2 on arbitrary Sobolev representatives. Outside differentiability its fderiv fallbacks are disclosed in Fidelity and no weak-derivative identity is claimed there. No integral or variable division occurs.

## Binder and hypothesis inventory

Rows include the named definitions and their project-defined dependency predicates, expanded once each. A binder classified source does not supply a missing regularity hypothesis; omissions are evaluated above. No extra hypothesis is hidden by grouping a structure.

| Binder or hypothesis | Classification |
|---|---|
| TD2: ψ | source |
| TD2: p | source |
| dx: f | source |
| dx: p | source |
| dy: f | source |
| dy: p | source |
| euclNorm: v | source |

## Separate definition checks

Body: PASS on the source carrier; the displayed coordinate formula and signs agree. Carrier/type: PASS with the mathematical domain stated in the note and the paper's standing open-domain convention. Representative independence: PASS; pointwise geometric objects use ordinary coordinates, while the integrals and weak predicates in scope are invariant under a.e. equality. Characterization: PASS for the reasons above, including the equivalence argument where representations differ. Arbitrary choice: PASS; any explicit total extension is outside the claimed source domain, and any relevant density choice is a.e.-unique.

## Mechanical checks, scope and readability

Ran `python3 tools/mfg.py coherence` read-only: 1116 notes, 0 problems. It printed no warning for this note or its definitions, and no nullary-Prop warning. The five task-status warnings concerned FGU and GPSM notes, not these declarations; the aggregate upstream-note notice did not identify a defect here. The local definition closure above was also inspected directly; no proposition with no parameters or hidden theorem assumption occurs. No challenge was assigned, and no solution theorem was substituted for one. These are definition audits, not proofs of existence, compactness or minimality. No L∞-dual identification, L1 weak-subsequence extraction, or infinite-dimensional target is used. The test-support trap is handled by `tsupport φ ⊆ Ω` wherever tests are required. The formulas use concrete planar variables and standard mathematical conditions and are readable.

Citation checked: `ashrafyanQuantifyingMinimizingCollision2026` in `bibliography/mfgv10_nn.bib` names the authors and title of the supplied TeX source. Source equation labels control where old note line numbers/section numbers drift. Only the supplied source, conventions, notes, Lean and tooling output were used; no other system's comparison or seeded-test expectations were read. No audit record or source file was changed.
