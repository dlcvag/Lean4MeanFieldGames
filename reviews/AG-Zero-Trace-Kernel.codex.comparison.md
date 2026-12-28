# Fidelity comparison: AG-Zero-Trace-Kernel

## Source premises (recorded before reading notes or Lean)

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Ashrafyan–Gomes, Quantifying and minimizing collision intensity in stationary crowd flow. Equation dense_zero_trace_kernel, lines 836–842: K0 consists of every q in W110(Omega) with TD2q=0 distributionally.

Standing convention: Omega is a bounded simply connected planar domain with Lipschitz boundary unless explicitly weakened in the source; volume is planar Lebesgue measure; vector norms are Euclidean and matrix norms Frobenius. Sobolev and distributional objects are identified a.e. Boundary conditions are traces. Parameters above are arbitrary within the stated ranges; test quantifiers are universal, gradient/density witnesses existential. No theorem conclusion is assumed.

## Source → note → Lean

Verdict: PASS

The source set is precisely MemW110 Ω q ∧ TD2VanishesOn Ω q. MemW110 includes L1 integrability and L1-gradient approximation; passing to the limit in test identities proves the missing explicit weak-gradient predicate, so it really supplies W11 and zero trace. Consequently all second-derivative test integrals here are integrable and the unguarded TD2VanishesOn helper has no junk interpretation on this set. Dropping the mixed-component factor 2 is equivalent when asserting zero. No pointwise Hessian condition is substituted for a distributional condition.

Membership is a.e.-invariant and no representative is selected. On a disk, diskGenerator is a nonzero member; on every domain zero is a member. The definition does not assert the geometric classification of the kernel or identify functions pointwise with polynomials. Source equality of equivalence classes is correctly represented by membership predicates and later a.e. equality.

## Binder and hypothesis inventory

Rows include the named definitions and their project-defined dependency predicates, expanded once each. A binder classified source does not supply a missing regularity hypothesis; omissions are evaluated above. No extra hypothesis is hidden by grouping a structure.

| Binder or hypothesis | Classification |
|---|---|
| zeroTraceKernel: Ω | source |
| zeroTraceKernel: membership variable q | source |
| zeroTraceKernel: MemW110 Ω q | source |
| zeroTraceKernel: TD2VanishesOn Ω q | source |
| MemW110: Ω | source |
| MemW110: u | source |
| MemW110: ∃g₁ | source |
| MemW110: ∃g₂ | source |
| MemW110: IntegrableOn u Ω | source |
| MemW110: IntegrableOn g₁ Ω | source |
| MemW110: IntegrableOn g₂ Ω | source |
| MemW110: ∃φ : ℕ → plane → ℝ | ruled (examples/AshrafyanGomes2026/CONVENTIONS.md, recorded owner decision under Owner’s rulings, 29 November 2026) |
| MemW110: ∀n : ℕ | typing |
| MemW110: IsTestFn Ω (φ n) | source |
| MemW110: W11 approximation integral tends to zero | ruled (examples/AshrafyanGomes2026/CONVENTIONS.md, recorded owner decision under Owner’s rulings, 29 November 2026) |
| IsTestFn: Ω | source |
| IsTestFn: φ | source |
| IsTestFn: ContDiff ℝ ∞ φ | source |
| IsTestFn: HasCompactSupport φ | source |
| IsTestFn: tsupport φ ⊆ Ω | source |
| dx: f | source |
| dx: p | source |
| dy: f | source |
| dy: p | source |
| TD2VanishesOn: Ω | source |
| TD2VanishesOn: u | source |
| TD2VanishesOn: ∀φ | source |
| TD2VanishesOn: IsTestFn Ω φ → | source |
| TD2VanishesOn: mixed derivative pairing = 0 | source |
| TD2VanishesOn: difference of pure derivative pairings = 0 | source |
| p : planar integration variable in the displayed integrals | typing |

## Separate definition checks

Body: PASS on the source carrier; the displayed coordinate formula and signs agree. Carrier/type: PASS with the mathematical domain stated in the note and the paper's standing open-domain convention. Representative independence: PASS; pointwise geometric objects use ordinary coordinates, while the integrals and weak predicates in scope are invariant under a.e. equality. Characterization: PASS for the reasons above, including the equivalence argument where representations differ. Arbitrary choice: PASS; any explicit total extension is outside the claimed source domain, and any relevant density choice is a.e.-unique.

## Mechanical checks, scope and readability

Ran `python3 tools/mfg.py coherence` read-only: 1116 notes, 0 problems. It printed no warning for this note or its definitions, and no nullary-Prop warning. The five task-status warnings concerned FGU and GPSM notes, not these declarations; the aggregate upstream-note notice did not identify a defect here. The local definition closure above was also inspected directly; no proposition with no parameters or hidden theorem assumption occurs. No challenge was assigned, and no solution theorem was substituted for one. These are definition audits, not proofs of existence, compactness or minimality. No L∞-dual identification, L1 weak-subsequence extraction, or infinite-dimensional target is used. The test-support trap is handled by `tsupport φ ⊆ Ω` wherever tests are required. The formulas use concrete planar variables and standard mathematical conditions and are readable.

Citation checked: `ashrafyanQuantifyingMinimizingCollision2026` in `bibliography/mfgv10_nn.bib` names the authors and title of the supplied TeX source. Source equation labels control where old note line numbers/section numbers drift. Only the supplied source, conventions, notes, Lean and tooling output were used; no other system's comparison or seeded-test expectations were read. No audit record or source file was changed.
