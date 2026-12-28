# Fidelity comparison: AG-W11

## Source premises (recorded before reading notes or Lean)

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Ashrafyan–Gomes, Quantifying and minimizing collision intensity in stationary crowd flow. Notation, lines 394–395: standard W11(Omega) consists of L1 scalar functions with L1 distributional first derivatives, understood modulo a.e. equality.

Standing convention: Omega is a bounded simply connected planar domain with Lipschitz boundary unless explicitly weakened in the source; volume is planar Lebesgue measure; vector norms are Euclidean and matrix norms Frobenius. Sobolev and distributional objects are identified a.e. Boundary conditions are traces. Parameters above are arbitrary within the stated ranges; test quantifiers are universal, gradient/density witnesses existential. No theorem conclusion is assumed.

## Source → note → Lean

Verdict: PASS

The conjunction exactly requires u∈L1 and existential L1 coordinate derivatives satisfying both distributional integration-by-parts identities. Unlike HasWeakGrad alone, these explicit integrability guards make every test product integrable. L1 coordinate gradients are equivalent to Euclidean vector L1 because |g|≤|g₁|+|g₂|≤sqrt(2)|g|. On open Ω the standard fundamental lemma gives uniqueness a.e.; changing representatives does not change any integral. Functions on the whole plane are merely representatives of restrictions to Ω; outside values do not enter, and test derivatives are smooth.

The source's standard W11 condition is therefore characterized in both directions without any extra regularity or full-Hessian condition. u=0 and g₁=g₂=0 witness nonvacuity; affine functions give nonzero examples on bounded Ω. No compactness assertion is included.

## Binder and hypothesis inventory

Rows include the named definitions and their project-defined dependency predicates, expanded once each. A binder classified source does not supply a missing regularity hypothesis; omissions are evaluated above. No extra hypothesis is hidden by grouping a structure.

| Binder or hypothesis | Classification |
|---|---|
| MemW11: Ω | source |
| MemW11: u | source |
| MemW11: ∃g₁ | source |
| MemW11: ∃g₂ | source |
| MemW11: IntegrableOn u Ω | source |
| MemW11: IntegrableOn g₁ Ω | source |
| MemW11: IntegrableOn g₂ Ω | source |
| MemW11: HasWeakGrad Ω u g₁ g₂ | source |
| HasWeakGrad: Ω | source |
| HasWeakGrad: u | source |
| HasWeakGrad: g₁ | source |
| HasWeakGrad: g₂ | source |
| HasWeakGrad: ∀φ | source |
| HasWeakGrad: IsTestFn Ω φ → | source |
| HasWeakGrad: x integration-by-parts identity | source |
| HasWeakGrad: y integration-by-parts identity | source |
| IsTestFn: Ω | source |
| IsTestFn: φ | source |
| IsTestFn: ContDiff ℝ ∞ φ | source |
| IsTestFn: HasCompactSupport φ | source |
| IsTestFn: tsupport φ ⊆ Ω | source |
| dx: f | source |
| dx: p | source |
| dy: f | source |
| dy: p | source |
| p : planar integration variable in the displayed integrals | typing |

## Separate definition checks

Body: PASS on the source carrier; the displayed coordinate formula and signs agree. Carrier/type: PASS with the mathematical domain stated in the note and the paper's standing open-domain convention. Representative independence: PASS; pointwise geometric objects use ordinary coordinates, while the integrals and weak predicates in scope are invariant under a.e. equality. Characterization: PASS for the reasons above, including the equivalence argument where representations differ. Arbitrary choice: PASS; any explicit total extension is outside the claimed source domain, and any relevant density choice is a.e.-unique.

## Mechanical checks, scope and readability

Ran `python3 tools/mfg.py coherence` read-only: 1116 notes, 0 problems. It printed no warning for this note or its definitions, and no nullary-Prop warning. The five task-status warnings concerned FGU and GPSM notes, not these declarations; the aggregate upstream-note notice did not identify a defect here. The local definition closure above was also inspected directly; no proposition with no parameters or hidden theorem assumption occurs. No challenge was assigned, and no solution theorem was substituted for one. These are definition audits, not proofs of existence, compactness or minimality. No L∞-dual identification, L1 weak-subsequence extraction, or infinite-dimensional target is used. The test-support trap is handled by `tsupport φ ⊆ Ω` wherever tests are required. The formulas use concrete planar variables and standard mathematical conditions and are readable.

Citation checked: `ashrafyanQuantifyingMinimizingCollision2026` in `bibliography/mfgv10_nn.bib` names the authors and title of the supplied TeX source. Source equation labels control where old note line numbers/section numbers drift. Only the supplied source, conventions, notes, Lean and tooling output were used; no other system's comparison or seeded-test expectations were read. No audit record or source file was changed.
