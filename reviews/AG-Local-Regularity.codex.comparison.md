# Fidelity comparison: AG-Local-Regularity

## Source premises (recorded before reading notes or Lean)

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Ashrafyan–Gomes, Quantifying and minimizing collision intensity in stationary crowd flow. Assumption local_regularity, lines 424–433: there exists alpha in (0,1] such that v is locally C1,alpha on Omega, m locally Lipschitz on Omega, and m>=0 there.

Standing convention: Omega is a bounded simply connected planar domain with Lipschitz boundary unless explicitly weakened in the source; volume is planar Lebesgue measure; vector norms are Euclidean and matrix norms Frobenius. Sobolev and distributional objects are identified a.e. Boundary conditions are traces. Parameters above are arbitrary within the stated ranges; test quantifiers are universal, gradient/density witnesses existential. No theorem conclusion is assumed.

## Source → note → Lean

Verdict: PASS

All six structure fields were inspected individually. α>0 and α≤1 match the source, NNReal only encodes nonnegativity. ContDiffOn of order 1 is the C1 condition; on open Ω its derivative agrees with fderiv. Hölder and Lipschitz constants are existential after each compact K, so may depend on K, m, v and α; no single global constant is demanded. Nonnegativity is pointwise on Ω. The source says “some α”; this structure names that witness rather than universally demanding every exponent.

Equivalence of local regularity and the compact-set form: cover each compact K by finitely many local neighborhoods and use a Lebesgue number for nearby pairs; for pairs separated by at least that number use boundedness on K. Norm equivalence between Euclidean and product norms changes constants, not the class or exponent. No geometric boundary premise is hidden in the bundle; openness is explicit in the note and standing in the source. Constants may be zero. m=0,v=0,α=1 satisfies all fields on a nonempty domain, so the hypothesis is inhabited. No conclusion is assumed in a field.

## Binder and hypothesis inventory

Rows include the named definitions and their project-defined dependency predicates, expanded once each. A binder classified source does not supply a missing regularity hypothesis; omissions are evaluated above. No extra hypothesis is hidden by grouping a structure.

| Binder or hypothesis | Classification |
|---|---|
| LocalRegularity: Ω | source |
| LocalRegularity: m | source |
| LocalRegularity: v | source |
| LocalRegularity: α : ℝ≥0 | typing |
| LocalRegularity: alpha_pos : 0 < α | source |
| LocalRegularity: alpha_le_one : α ≤ 1 | source |
| LocalRegularity: contDiffOn : ContDiffOn ℝ 1 v Ω | source |
| LocalRegularity: holder : ∀K ⊆ Ω, IsCompact K → ∃C, HolderOnWith C α (fderiv ℝ v) K | source |
| LocalRegularity: lipschitz : ∀K ⊆ Ω, IsCompact K → ∃C, LipschitzOnWith C m K | source |
| LocalRegularity: nonneg : ∀x ∈ Ω, 0 ≤ m x | source |
| LocalRegularity: holder.K | source |
| LocalRegularity: holder.K ⊆ Ω | source |
| LocalRegularity: holder.IsCompact K | source |
| LocalRegularity: holder.∃C (depends on K) | source |
| LocalRegularity: lipschitz.K | source |
| LocalRegularity: lipschitz.K ⊆ Ω | source |
| LocalRegularity: lipschitz.IsCompact K | source |
| LocalRegularity: lipschitz.∃C (depends on K) | source |
| LocalRegularity: nonneg.x | source |
| LocalRegularity: nonneg.x ∈ Ω | source |

## Separate definition checks

Body: PASS on the source carrier; the displayed coordinate formula and signs agree. Carrier/type: PASS with the mathematical domain stated in the note and the paper's standing open-domain convention. Representative independence: PASS; pointwise geometric objects use ordinary coordinates, while the integrals and weak predicates in scope are invariant under a.e. equality. Characterization: PASS for the reasons above, including the equivalence argument where representations differ. Arbitrary choice: PASS; any explicit total extension is outside the claimed source domain, and any relevant density choice is a.e.-unique. This Prop-valued structure is parameterized; its six fields are source regularity assumptions, not theorem conclusions.

## Mechanical checks, scope and readability

Ran `python3 tools/mfg.py coherence` read-only: 1116 notes, 0 problems. It printed no warning for this note or its definitions, and no nullary-Prop warning. The five task-status warnings concerned FGU and GPSM notes, not these declarations; the aggregate upstream-note notice did not identify a defect here. The local definition closure above was also inspected directly; no proposition with no parameters or hidden theorem assumption occurs. No challenge was assigned, and no solution theorem was substituted for one. These are definition audits, not proofs of existence, compactness or minimality. No L∞-dual identification, L1 weak-subsequence extraction, or infinite-dimensional target is used. The test-support trap is handled by `tsupport φ ⊆ Ω` wherever tests are required. The formulas use concrete planar variables and standard mathematical conditions and are readable.

Citation checked: `ashrafyanQuantifyingMinimizingCollision2026` in `bibliography/mfgv10_nn.bib` names the authors and title of the supplied TeX source. Source equation labels control where old note line numbers/section numbers drift. Only the supplied source, conventions, notes, Lean and tooling output were used; no other system's comparison or seeded-test expectations were read. No audit record or source file was changed.
