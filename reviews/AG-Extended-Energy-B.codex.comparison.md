# Fidelity comparison: AG-Extended-Energy-B

Auditor: codex (OpenAI).

## Source premises recorded before reading the note or Lean

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, the authors’ version identified by `paper_registry/AshrafyanGomes2026.toml`; citation key `ashrafyanQuantifyingMinimizingCollision2026` verified in `bibliography/mfgv10_nn.bib:16356`.

Lines 1682–1690 extend the relaxed energy by J̄[u]=π⁻¹|TD²u|(Ω) when u belongs to B, and +∞ otherwise. Here B (lines 1128–1143) consists of W¹,¹ functions with finite measure TD² and u−ψ_b in W¹,¹₀; the definition is used on W¹,¹(Ω). The extension must preserve singular measure energy and cannot silently replace it by an integral of the density.

Verdict: PASS

The literal conditional at `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:362` agrees with the source display and note: energyB for membership in classB, top otherwise. The dependent definitions are classB (`:179`), energyB (`:183`) and TD2Variation (`:173`).

**Body: PASS.** The branch test is classB with the same Ω and ψb. EnergyB uses π⁻¹ times the full distributional variation supremum, not only the absolutely continuous density. In particular singular derivative mass is not thrown away.

**Carrier/type: PASS.** ENNReal includes +∞. Within classB the variation is finite and the coefficient ENNReal.ofReal π⁻¹ is strictly positive and finite. The domain is extended from Sobolev functions to all functions exactly as the note explains: functions outside MemW11 automatically lie outside classB and receive top. The mathematical interpretation is on the source’s open domains.

**Representative independence: PASS.** On open Ω, changing ψ or ψb almost everywhere preserves the tested distribution, Sobolev membership, and closure condition. Changing a representation of TD² does not affect the supremum.

**Characterization: PASS.** A distribution with finite supremum over Euclidean-unit smooth compact tests extends by continuity to C₀ and is represented by a finite Radon vector measure. Smooth approximation of compact continuous tests identifies the supremum with its total variation. Thus this definition gives exactly π⁻¹ times total variation on B. Taking ENNReal.ofReal of pairings is harmless: the test class contains 0 and is closed under negation. The bound outside Ω adds no restriction because test functions vanish there. This is the mathematical Riesz justification, not a claim that the project’s separate `representsTD2_iff` target has been proved.

**Arbitrary choice: PASS.** Classical decidability selects a truth branch, not a density or an arbitrary measure. The supremum is intrinsic. There is no integral of a nonintegrable Sobolev function times a test derivative: ψ is L¹ and each test derivative is bounded. No division by zero or fderiv fallback is used.

For Ω a disk and ψb=ψ=0, classB holds and the energy is zero. For a nonintegrable ψ, classB fails and the extension is top. The branch condition is substantive, and this definition makes no assertion of minimizer existence or equality with relaxation.

## Binders and hypotheses

The rows expand project-defined predicates used in the statement; repeated occurrences use the same expansion with the indicated arguments. The standard Mathlib structures are not additional project-defined hypotheses.

| Binder or hypothesis | Classification |
|---|---|
| Ω : Set (ℝ × ℝ) | source |
| ψb : lifting | source |
| ψ : argument | source |
| conditional hypothesis ψ ∈ classB Ω ψb | source |
| classB: candidate function u | source |
| classB: MemW11 Ω u | source |
| classB: TD2Variation Ω u < ⊤ | source |
| classB: MemW110 Ω (u−ψb) | ruled (examples/AshrafyanGomes2026/CONVENTIONS.md, owner’s recorded decision of 29 November 2026) |
| TD2Variation: ∀/supremum Φ₁ | source |
| TD2Variation: ∀/supremum Φ₂ | source |
| TD2Variation: IsTestFn Ω Φ₁ | source |
| TD2Variation: IsTestFn Ω Φ₂ | source |
| TD2Variation: ∀ point p in Euclidean unit bound | typing |
| TD2Variation: Φ₁(p)²+Φ₂(p)² ≤ 1 | source |
| energyB: ψ and Ω passed unchanged to TD2Variation | typing |
| TD2Pairing: integration point p | typing |
| MemW11: IntegrableOn u Ω | source |
| MemW11: ∃ g₁ | source |
| MemW11: ∃ g₂ | source |
| MemW11: IntegrableOn g₁ Ω | source |
| MemW11: IntegrableOn g₂ Ω | source |
| MemW11: HasWeakGrad Ω u g₁ g₂ (expanded below) | source |
| HasWeakGrad: scalar function u | source |
| HasWeakGrad: first gradient component g₁ | source |
| HasWeakGrad: second gradient component g₂ | source |
| HasWeakGrad: ∀ φ and IsTestFn Ω φ | source |
| HasWeakGrad: x integration-by-parts identity | source |
| HasWeakGrad: y integration-by-parts identity | source |
| MemW110: IntegrableOn u Ω | source |
| MemW110: ∃ g₁ | source |
| MemW110: ∃ g₂ | source |
| MemW110: IntegrableOn g₁ Ω | source |
| MemW110: IntegrableOn g₂ Ω | source |
| MemW110: ∃ approximating sequence φ : ℕ → (ℝ² → ℝ) | ruled (examples/AshrafyanGomes2026/CONVENTIONS.md, owner’s recorded decision of 29 November 2026) |
| MemW110: ∀ n : ℕ | typing |
| MemW110: IsTestFn Ω (φ n) | ruled (examples/AshrafyanGomes2026/CONVENTIONS.md, owner’s recorded decision of 29 November 2026) |
| MemW110: integral of absolute function and gradient differences tends to zero | ruled (examples/AshrafyanGomes2026/CONVENTIONS.md, owner’s recorded decision of 29 November 2026) |
| IsTestFn: scalar test function φ | source |
| IsTestFn: ContDiff ℝ ∞ φ | source |
| IsTestFn: HasCompactSupport φ | source |
| IsTestFn: tsupport φ ⊆ Ω | source |

## Mechanical and scope checks

`mfg.py coherence` reported 1162 notes and 0 problems. Its only informational message was that 447 upstream declarations lack notes; it emitted no statement-specific warning and no nullary `Prop` warning for this audit. This is a text/source audit, not a claim of a new build or kernel replay. No challenge was assigned. No other system’s comparison was read.

These are definitions, not replacement targets for the paper’s existence, compactness, recovery or duality theorems. There are no theorem constants to certify. Bound variables and witnesses are accounted for below; none smuggles in a compactness or coercivity theorem. The finite-dimensional real target is appropriate. No assertion about the dual of L∞ or about weak sequential compactness of bounded L¹ sets is used.

Form verification: checked with `mfg.py audit-form`; no audit or approval record was written.
