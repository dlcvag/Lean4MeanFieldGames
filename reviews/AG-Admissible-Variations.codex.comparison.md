# Fidelity comparison: AG-Admissible-Variations

Auditor: codex (OpenAI).

## Source premises recorded before reading the note or Lean

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, the authors’ version identified by `paper_registry/AshrafyanGomes2026.toml`; citation key `ashrafyanQuantifyingMinimizingCollision2026` verified in `bibliography/mfgv10_nn.bib:16356`.

Lines 1803–1810 define V₀={h in W¹,¹₀(Ω): TD²h in L¹(Ω;R²)}, with TD² understood distributionally. These are all zero-trace finite-energy variations, not just smooth or compactly supported variations. A=ψ_b+V₀. The standing Lipschitz domain makes zero trace equivalent to W¹,¹ closure of smooth compactly supported functions.

Verdict: PASS

`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:366` is the exact conjunction of MemW110 and existence of an integrable TD² density. Source lines 1803–1810 and the note agree, with the explicitly recorded closure reading of W¹,¹₀.

**Body: PASS.** All zero-trace finite-energy variations are included. Neither C∞ regularity of h nor a compact support for h is required. Smooth compact functions occur only in the approximating sequence and distributional tests.

**Carrier/type: PASS.** This is a set of scalar representatives. On the source’s Lipschitz domains the zero-trace space equals the specified closure. On other sets the formula remains a total set-valued definition, with no need to select a gradient or density. The source-domain characterization is not an assertion of a trace theorem on arbitrary sets.

**Representative independence: PASS.** Membership depends only on equality almost everywhere on Ω. Although MemW110 does not explicitly include HasWeakGrad, passing to the limit in integration by parts for its approximants establishes the weak derivative on open Ω. Each approximant and each derivative is integrable because its support is compact inside Ω. The L¹ limits of both the functions and gradients justify that passage.

**Characterization: PASS.** The closure condition gives W¹,¹ membership and zero trace; HasTD2Density supplies precisely the two controlled distributional components, without requiring the whole Hessian in L¹. Conversely an element of the source’s V₀ has those witnesses. For a finite-energy lifting, linearity of distributions and the Sobolev subspace proves A=ψb+V₀: subtract ψb in one direction and add it in the other. This explains the note’s affine identity without mistaking it for a theorem already checked by Lean.

**Arbitrary choice: PASS.** Density and closure witnesses are existential. No chosen witness enters a value. The candidate h is forced to be integrable by MemW110, so a junk distributional integral cannot create a variation through a nonintegrable h. The scalar test-product integrals are legitimate, and the full controlled Hessian density has integrable Euclidean norm.

The zero function, zero gradient, zero density and zero approximating sequence witness nonemptiness. Every smooth compactly supported h also gives the expected variation. There is no bounded-L¹ compactness inference or L∞ duality claim.

## Binders and hypotheses

The rows expand project-defined predicates used in the statement; repeated occurrences use the same expansion with the indicated arguments. The standard Mathlib structures are not additional project-defined hypotheses.

| Binder or hypothesis | Classification |
|---|---|
| Ω : Set (ℝ × ℝ) | source |
| h : candidate scalar function | source |
| MemW110 Ω h | ruled (examples/AshrafyanGomes2026/CONVENTIONS.md, owner’s recorded decision of 29 November 2026) |
| ∃ g₁, first TD² density component | source |
| ∃ g₂, second TD² density component | source |
| HasTD2Density Ω h g₁ g₂ | source |
| MemW110: IntegrableOn u Ω | source |
| MemW110: ∃ g₁ | source |
| MemW110: ∃ g₂ | source |
| MemW110: IntegrableOn g₁ Ω | source |
| MemW110: IntegrableOn g₂ Ω | source |
| MemW110: ∃ approximating sequence φ : ℕ → (ℝ² → ℝ) | ruled (examples/AshrafyanGomes2026/CONVENTIONS.md, owner’s recorded decision of 29 November 2026) |
| MemW110: ∀ n : ℕ | typing |
| MemW110: IsTestFn Ω (φ n) | ruled (examples/AshrafyanGomes2026/CONVENTIONS.md, owner’s recorded decision of 29 November 2026) |
| MemW110: integral of absolute function and gradient differences tends to zero | ruled (examples/AshrafyanGomes2026/CONVENTIONS.md, owner’s recorded decision of 29 November 2026) |
| HasTD2Density: function u | source |
| HasTD2Density: component g₁ | source |
| HasTD2Density: component g₂ | source |
| HasTD2Density: IntegrableOn g₁ Ω | source |
| HasTD2Density: IntegrableOn g₂ Ω | source |
| HasTD2Density: ∀ Φ₁ | source |
| HasTD2Density: ∀ Φ₂ | source |
| HasTD2Density: IsTestFn Ω Φ₁ | source |
| HasTD2Density: IsTestFn Ω Φ₂ | source |
| HasTD2Density: TD2Pairing equals the density integral | source |
| TD2Pairing: evaluation point p under restricted Lebesgue integration | typing |
| dx and dy: function f | typing |
| dx and dy: evaluation point p | typing |
| dx and dy: fixed coordinate directions (1,0), (0,1) | typing |
| IsTestFn: scalar test function φ | source |
| IsTestFn: ContDiff ℝ ∞ φ | source |
| IsTestFn: HasCompactSupport φ | source |
| IsTestFn: tsupport φ ⊆ Ω | source |

## Mechanical and scope checks

`mfg.py coherence` reported 1162 notes and 0 problems. Its only informational message was that 447 upstream declarations lack notes; it emitted no statement-specific warning and no nullary `Prop` warning for this audit. This is a text/source audit, not a claim of a new build or kernel replay. No challenge was assigned. No other system’s comparison was read.

These are definitions, not replacement targets for the paper’s existence, compactness, recovery or duality theorems. There are no theorem constants to certify. Bound variables and witnesses are accounted for below; none smuggles in a compactness or coercivity theorem. The finite-dimensional real target is appropriate. No assertion about the dual of L∞ or about weak sequential compactness of bounded L¹ sets is used.

Form verification: checked with `mfg.py audit-form`; no audit or approval record was written.
