# Fidelity comparison: AG-Relaxation-Energy

Auditor: codex (OpenAI).

## Source premises recorded before reading the note or Lean

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, the authors’ version identified by `paper_registry/AshrafyanGomes2026.toml`; citation key `ashrafyanQuantifyingMinimizingCollision2026` verified in `bibliography/mfgv10_nn.bib:16356`.

Lines 1665–1681 define J_rel[u] for u in W¹,¹(Ω) as the infimum over all sequences u_k in A converging strongly in W¹,¹ to u of liminf J[u_k]. The value is nonnegative extended real, and an empty family has infimum +∞. A consists of Sobolev functions with integrable distributional TD² and u_k−ψ_b in W¹,¹₀. The datum ψ_b is fixed; sequences may depend on u, Ω and ψ_b.

Verdict: PASS

`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:356` takes the infimum over exactly the sequences in A converging to ψ via TendstoW11, followed by the ENNReal liminf of energyA. This matches source lines 1665–1681 and the note on the source’s open domains.

**Body: PASS.** The two proof-indexed infima impose membership for every k and convergence, not eventual membership or convergence of a subsequence. An empty proof index contributes top; if no admissible sequence exists the overall infimum is top. Natural-number indexing includes every sequential recovery family.

**Carrier/type: PASS.** Nonnegative extended reals encode both finite costs and +∞, with the correct empty-infimum convention. ψ may be any function; TendstoW11 explicitly forces W¹,¹ membership when a competitor exists. An open Ω is the setting in which the Sobolev and distributional terms are interpreted; this comparison makes no claim of canonical Sobolev energy on arbitrary nonopen sets.

**Representative independence: PASS in that setting.** Gradients and TD² densities are unique almost everywhere on open Ω, so changing representatives of ψ, ψb or a sequence does not change admissibility or the energy. Norm equivalence makes the componentwise convergence test exactly the paper’s topology. The all-set wording problem in AG-W11-Convergence does not change this open-domain formula.

**Characterization: PASS.** This is the sequential relaxation by definition, not a claim that it already equals the B-extension or attains a minimum. Those are separate theorem targets.

**Arbitrary choice: PASS in that setting.** `energyA` at `:167` chooses a density, but distributional uniqueness makes its Euclidean L¹ norm independent of the choice. Every sequence term lies in classA, so the density exists, is integrable, and energyA’s zero fallback is unreachable. Since √(g₁²+g₂²)≤|g₁|+|g₂|, its integral exists, is nonnegative and finite. ENNReal.ofReal therefore clips no negative value. There is no zero-division issue because π>0.

On a disk with ψb=ψ=0, the zero sequence is admissible and gives cost 0. A function outside MemW11 has no admissible sequence and receives +∞ as disclosed. All derivatives in weak tests act on smooth compactly supported functions, and W¹,¹₀ uses actual supports inside Ω. The norm change is equivalent topology, not a lost endpoint or a reduced recovery class.

## Binders and hypotheses

The rows expand project-defined predicates used in the statement; repeated occurrences use the same expansion with the indicated arguments. The standard Mathlib structures are not additional project-defined hypotheses.

| Binder or hypothesis | Classification |
|---|---|
| Ω : Set (ℝ × ℝ), interpreted on source open domains | source |
| ψb : lifting | source |
| ψ : candidate limit function | source |
| ψs : ℕ → ℝ × ℝ → ℝ | source |
| ∀ k : ℕ | typing |
| ∀ k, ψs k ∈ classA Ω ψb | source |
| TendstoW11 Ω ψs ψ | source |
| liminf index k : ℕ | typing |
| energyA: existence branch h for a pair of TD² densities | source |
| energyA: selected pair g and its two components | typing |
| energyA: integral point p | typing |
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
| TendstoW11: ∃ gradient sequence g₁ | source |
| TendstoW11: ∃ gradient sequence g₂ | source |
| TendstoW11: ∃ limit gradient h₁ | source |
| TendstoW11: ∃ limit gradient h₂ | source |
| TendstoW11: IntegrableOn ψ Ω | source |
| TendstoW11: IntegrableOn h₁ Ω | source |
| TendstoW11: IntegrableOn h₂ Ω | source |
| TendstoW11: HasWeakGrad Ω ψ h₁ h₂ | source |
| TendstoW11: ∀ n : ℕ | typing |
| TendstoW11: IntegrableOn (ψs n) Ω | source |
| TendstoW11: IntegrableOn (g₁ n) Ω | source |
| TendstoW11: IntegrableOn (g₂ n) Ω | source |
| TendstoW11: HasWeakGrad Ω (ψs n) (g₁ n) (g₂ n) | source |
| TendstoW11: sum of the three L¹ differences tends to zero | source |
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
