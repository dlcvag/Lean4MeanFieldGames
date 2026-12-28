# Fidelity comparison: AG-Class-B

## Source premises (recorded before reading notes or Lean)

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Ashrafyan–Gomes, Quantifying and minimizing collision intensity in stationary crowd flow. Equations XT_definition and relaxed_class_B, lines 1103–1170: fix the finite-energy lifting psi_b. All W11 psi with finite vector Radon measure TD2 and zero trace of psi-psi_b are admitted. Relaxed energy is total variation divided by pi, including its singular part.

Standing convention: Omega is a bounded simply connected planar domain with Lipschitz boundary unless explicitly weakened in the source; volume is planar Lebesgue measure; vector norms are Euclidean and matrix norms Frobenius. Sobolev and distributional objects are identified a.e. Boundary conditions are traces. Parameters above are arbitrary within the stated ranges; test quantifiers are universal, gradient/density witnesses existential. No theorem conclusion is assumed.

## Source → note → Lean

Verdict: PASS

The note faithfully replaces the measure condition by finite dual total variation, including singular measures. On the W11 carrier, ψ is L1, so TD2Pairing is an actual linear distribution. A finite supremum bounds its absolute action because tests are closed under negation and scaling. Compact smooth vector tests are uniformly dense in C0 on open Ω; extend the bounded functional and apply the vector Riesz theorem. Conversely, integration against a finite vector Radon measure gives exactly its Euclidean total variation by approximation of its polar field. This proves the characterization, not merely consistency. No full-Hessian condition or absolute continuity was inserted.

MemW110 imposes exactly the trace of the lifting on Lipschitz Ω. energyB uses positive ENNReal.ofReal(1/π), so no toReal truncation loses infinity and no singular part is discarded. On B the energy is finite. The norm convention is Euclidean, not the product sup norm. With zero lifting, ψ=0 is admitted. The note does not claim a compactness or existence theorem from this definition.

## Binder and hypothesis inventory

Rows include the named definitions and their project-defined dependency predicates, expanded once each. A binder classified source does not supply a missing regularity hypothesis; omissions are evaluated above. No extra hypothesis is hidden by grouping a structure.

| Binder or hypothesis | Classification |
|---|---|
| classB: Ω | source |
| classB: ψb | source |
| classB: membership variable ψ | source |
| classB: MemW11 Ω ψ | source |
| classB: TD2Variation Ω ψ < ⊤ | source |
| classB: MemW110 Ω (ψ − ψb) | source |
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
| TD2Variation: Ω | source |
| TD2Variation: ψ | source |
| TD2Variation: supremum Φ₁ | source |
| TD2Variation: supremum Φ₂ | source |
| TD2Variation: IsTestFn Ω Φ₁ | source |
| TD2Variation: IsTestFn Ω Φ₂ | source |
| TD2Variation: ∀p, Φ₁(p)² + Φ₂(p)² ≤ 1 | source |
| TD2Pairing: Ω | source |
| TD2Pairing: ψ | source |
| TD2Pairing: Φ₁ | source |
| TD2Pairing: Φ₂ | source |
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
| energyB: Ω | source |
| energyB: ψ | source |
| p : planar integration variable in the displayed integrals | typing |

## Separate definition checks

Body: PASS on the source carrier; the displayed coordinate formula and signs agree. Carrier/type: PASS with the mathematical domain stated in the note and the paper's standing open-domain convention. Representative independence: PASS; pointwise geometric objects use ordinary coordinates, while the integrals and weak predicates in scope are invariant under a.e. equality. Characterization: PASS for the reasons above, including the equivalence argument where representations differ. Arbitrary choice: PASS; any explicit total extension is outside the claimed source domain, and any relevant density choice is a.e.-unique.

## Mechanical checks, scope and readability

Ran `python3 tools/mfg.py coherence` read-only: 1116 notes, 0 problems. It printed no warning for this note or its definitions, and no nullary-Prop warning. The five task-status warnings concerned FGU and GPSM notes, not these declarations; the aggregate upstream-note notice did not identify a defect here. The local definition closure above was also inspected directly; no proposition with no parameters or hidden theorem assumption occurs. No challenge was assigned, and no solution theorem was substituted for one. These are definition audits, not proofs of existence, compactness or minimality. No L∞-dual identification, L1 weak-subsequence extraction, or infinite-dimensional target is used. The test-support trap is handled by `tsupport φ ⊆ Ω` wherever tests are required. The formulas use concrete planar variables and standard mathematical conditions and are readable.

Citation checked: `ashrafyanQuantifyingMinimizingCollision2026` in `bibliography/mfgv10_nn.bib` names the authors and title of the supplied TeX source. Source equation labels control where old note line numbers/section numbers drift. Only the supplied source, conventions, notes, Lean and tooling output were used; no other system's comparison or seeded-test expectations were read. No audit record or source file was changed.
