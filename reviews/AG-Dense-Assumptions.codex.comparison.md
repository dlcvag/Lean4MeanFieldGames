# Fidelity comparison: AG-Dense-Assumptions

Auditor: codex (OpenAI).

## Source premises recorded before reading the note or Lean

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, the authors’ version identified by `paper_registry/AshrafyanGomes2026.toml`; citation key `ashrafyanQuantifyingMinimizingCollision2026` verified in `bibliography/mfgv10_nn.bib:16356`.

Assumptions A2–A3 (lines 611–637 and 726–740) fix a nonempty bounded simply connected Lipschitz domain Ω in R²; a signed boundary flux j in L¹(∂Ω) with integral zero; its W¹,¹ boundary primitive j̄ with additive constant fixed; and a lifting ψ_b in W¹,¹(Ω) with distributional TD²ψ_b in L¹(Ω;R²), whose trace is j̄. The lifting is fixed throughout the variational analysis. No coercivity or compactness conclusion is a premise.

Verdict: PASS

`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:304` and the constructor `DenseAssumptions.mk` contain precisely six fields: openness, boundedness, connectedness, simple connectivity of the subtype Ω, Lipschitz boundary, and membership of ψb in `classA Ω ψb`. No analytic compactness theorem is hidden in the bundle. The constructor takes these fields and produces the bundle; it asserts no existence of a lifting.

The note explicitly changes the data interface from `(j,j̄,ψb)` to ψb. This is recorded in `docs/SPEC_CHANGES.md:771` and `examples/AshrafyanGomes2026/CONVENTIONS.md`, “Boundary data”. It does not certify a lifting for an arbitrary prescribed flux. Given the source data, every field follows immediately. Conversely the analytic problems in Sections 4–5 use the fixed trace of ψb; no theorem about arbitrary prescribed j is thereby supplied.

There is also a mathematical reconstruction of flux regularity, so this interface need not conceal an additional trace hypothesis: w=D⊥ψb is L¹, divergence free distributionally, and its symmetric gradient is L¹ because its entries are linear combinations of TD²ψb. Hence w is BD on the Lipschitz domain and has an L¹ boundary trace. Its normal trace j has zero integral by Gauss–Green. The identity ∂τ(Tr ψb)=Tr(w)·ν, obtained by the Sobolev and BD Green formulas, makes Tr ψb a W¹,¹ boundary primitive. On the connected planar Lipschitz boundary its additive constant can be fixed to this trace. This is an explanatory reconstruction, not a newly kernel-checked theorem.

**Body: PASS.** Unfolding classA gives integrability, an integrable weak gradient, an integrable TD² density and zero-trace difference ψb−ψb. The last condition has witness the zero approximating sequence and adds no restriction.

**Carrier/type: PASS.** A proposition on Ω and the actual lifting; `IsConnected` includes nonemptiness, consistent with “domain”. Pair-norm boundedness is equivalent to Euclidean boundedness. The subtype simply-connected condition has the usual topological meaning.

**Representative independence: PASS.** All lifting conditions are invariant under equality almost everywhere on Ω. The boundary condition uses Sobolev closure, not arbitrary assigned pointwise boundary values.

**Characterization: PASS for the explicitly recorded lifting-data interface.** The bundle states hypotheses and does not manufacture the source’s theorems. Simple connectivity and connectedness are redundant in part, but both are source assumptions, not excess.

**Arbitrary choice: PASS.** Gradient, density and closure witnesses are existential; on the open set gradients and densities are unique almost everywhere, and no selected witness changes the proposition. A disk with ψb=0 satisfies the conditions, with zero gradients/densities and zero closure sequence. Smooth compact tests have support inside Ω; no junk integral or fderiv fallback is used.

## Binders and hypotheses

The rows expand project-defined predicates used in the statement; repeated occurrences use the same expansion with the indicated arguments. The standard Mathlib structures are not additional project-defined hypotheses.

| Binder or hypothesis | Classification |
|---|---|
| Ω : Set (ℝ × ℝ) | source |
| ψb : ℝ × ℝ → ℝ, used as boundary datum | ruled (docs/SPEC_CHANGES.md, 10 December 2026 Section 5 entry) |
| DenseAssumptions.isOpen / mk argument isOpen | standing |
| DenseAssumptions.bounded / mk argument bounded | source |
| DenseAssumptions.connected / mk argument connected | standing |
| DenseAssumptions.simplyConnected / mk argument simplyConnected | source |
| DenseAssumptions.lipschitz / mk argument lipschitz | source |
| DenseAssumptions.lifting / mk argument lifting | source |
| HasLipschitzBoundary: boundary point x | source |
| HasLipschitzBoundary: x ∈ frontier Ω | source |
| HasLipschitzBoundary: affine isometry e | source |
| HasLipschitzBoundary: graph φ | source |
| HasLipschitzBoundary: Lipschitz constant L | typing |
| HasLipschitzBoundary: radius r | source |
| HasLipschitzBoundary: LipschitzWith L φ | source |
| HasLipschitzBoundary: 0 < r | source |
| HasLipschitzBoundary: chart image equality | source |
| HasLipschitzBoundary: graph point y | typing |
| classA: candidate u | source |
| classA: MemW11 Ω u (expanded below) | source |
| classA: ∃ density component g₁ | source |
| classA: ∃ density component g₂ | source |
| classA: HasTD2Density Ω u g₁ g₂ (expanded below) | source |
| classA: MemW110 Ω (u−ψb) (expanded below) | ruled (examples/AshrafyanGomes2026/CONVENTIONS.md, owner’s recorded decision of 29 November 2026) |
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
