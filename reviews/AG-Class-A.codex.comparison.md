# Fidelity comparison: AG-Class-A

## Source premises (recorded before reading notes or Lean)

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Ashrafyan–Gomes, Quantifying and minimizing collision intensity in stationary crowd flow. Equation unrelaxed_class_A, lines 726–757: fix a W11 lifting psi_b with integrable distributional TD2 and prescribed boundary primitive. All psi in W11 with integrable distributional TD2 and psi-psi_b in W110 are admitted. J is 1/pi times the L1 Euclidean norm of that density.

Standing convention: Omega is a bounded simply connected planar domain with Lipschitz boundary unless explicitly weakened in the source; volume is planar Lebesgue measure; vector norms are Euclidean and matrix norms Frobenius. Sobolev and distributional objects are identified a.e. Boundary conditions are traces. Parameters above are arbitrary within the stated ranges; test quantifiers are universal, gradient/density witnesses existential. No theorem conclusion is assumed.

## Source → note → Lean

Verdict: PASS

The note matches the source class with the fixed lifting as datum: W11, an integrable distributional TD2 density, and W110 of the difference. Expanding MemW11 supplies integrability of ψ before the density pairing is used. Expanding HasTD2Density supplies integrability of both density components. Tests have compact support inside Ω. Products are integrable because smooth tests and their derivatives are bounded on compact support. Thus the weak helper predicates cannot admit junk on this class.

For density uniqueness, subtract the two test identities, take one test component zero, and use the fundamental lemma for L1 functions on open Ω; both differences vanish a.e. The Euclidean norm is integrable, bounded by |g₁|+|g₂|. Consequently Classical.choose changes no energy value. The else-zero branch is outside the stated domain ψ∈A and is explicitly disclosed. The paper's nonempty-class assumption is the finite-energy lifting; then ψb belongs to A. Zero lifting and ψ=0 give a concrete witness. No full-Hessian L1 assumption has been inserted. No trace theorem or minimization result is smuggled into this definition.

## Binder and hypothesis inventory

Rows include the named definitions and their project-defined dependency predicates, expanded once each. A binder classified source does not supply a missing regularity hypothesis; omissions are evaluated above. No extra hypothesis is hidden by grouping a structure.

| Binder or hypothesis | Classification |
|---|---|
| classA: Ω | source |
| classA: ψb | source |
| classA: membership variable ψ | source |
| classA: MemW11 Ω ψ | source |
| classA: ∃g₁ | source |
| classA: ∃g₂ | source |
| classA: HasTD2Density Ω ψ g₁ g₂ | source |
| classA: MemW110 Ω (ψ − ψb) | source |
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
| HasTD2Density: Ω | source |
| HasTD2Density: ψ | source |
| HasTD2Density: g₁ | source |
| HasTD2Density: g₂ | source |
| HasTD2Density: IntegrableOn g₁ Ω | source |
| HasTD2Density: IntegrableOn g₂ Ω | source |
| HasTD2Density: ∀Φ₁ | source |
| HasTD2Density: ∀Φ₂ | source |
| HasTD2Density: IsTestFn Ω Φ₁ → | source |
| HasTD2Density: IsTestFn Ω Φ₂ → | source |
| HasTD2Density: pairing equals density integral | source |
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
| energyA: Ω | source |
| energyA: ψ | source |
| energyA: ∃g : pair of scalar fields | source |
| energyA: HasTD2Density Ω ψ g.1 g.2 | source |
| energyA: h : proof of existence in if branch | typing |
| p : planar integration variable in the displayed integrals | typing |

## Separate definition checks

Body: PASS on the source carrier; the displayed coordinate formula and signs agree. Carrier/type: PASS with the mathematical domain stated in the note and the paper's standing open-domain convention. Representative independence: PASS; pointwise geometric objects use ordinary coordinates, while the integrals and weak predicates in scope are invariant under a.e. equality. Characterization: PASS for the reasons above, including the equivalence argument where representations differ. Arbitrary choice: PASS; any explicit total extension is outside the claimed source domain, and any relevant density choice is a.e.-unique. For energyA specifically, Classical.choose is harmless on A by the density-uniqueness proof above; outside A the disclosed zero branch has no source-energy interpretation.

## Mechanical checks, scope and readability

Ran `python3 tools/mfg.py coherence` read-only: 1116 notes, 0 problems. It printed no warning for this note or its definitions, and no nullary-Prop warning. The five task-status warnings concerned FGU and GPSM notes, not these declarations; the aggregate upstream-note notice did not identify a defect here. The local definition closure above was also inspected directly; no proposition with no parameters or hidden theorem assumption occurs. No challenge was assigned, and no solution theorem was substituted for one. These are definition audits, not proofs of existence, compactness or minimality. No L∞-dual identification, L1 weak-subsequence extraction, or infinite-dimensional target is used. The test-support trap is handled by `tsupport φ ⊆ Ω` wherever tests are required. The formulas use concrete planar variables and standard mathematical conditions and are readable.

Citation checked: `ashrafyanQuantifyingMinimizingCollision2026` in `bibliography/mfgv10_nn.bib` names the authors and title of the supplied TeX source. Source equation labels control where old note line numbers/section numbers drift. Only the supplied source, conventions, notes, Lean and tooling output were used; no other system's comparison or seeded-test expectations were read. No audit record or source file was changed.
