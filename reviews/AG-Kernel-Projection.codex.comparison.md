# Fidelity comparison: AG-Kernel-Projection

Auditor: codex (OpenAI).

## Source premises recorded before reading the note or Lean

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, the authors’ version identified by `paper_registry/AshrafyanGomes2026.toml`; citation key `ashrafyanQuantifyingMinimizingCollision2026` verified in `bibliography/mfgv10_nn.bib:16356`.

Proposition 4.4 (lines 944–960) defines P₀ on a bounded connected Lipschitz domain. If Ω is the open disk B_R(c), R>0, q₀(x)=(|x−c|²−R²)/2 (lines 849–861) and P₀u=(∫Ω u q₀)/(∫Ω q₀²) q₀. Otherwise P₀u=0. Its intended arguments are Sobolev, hence integrable, functions. Disk centre and positive radius are determined by Ω; the denominator is positive.

Verdict: PASS

The two branches of the source formula and note are exactly `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:315`, using `diskProj` at `:189`, `euclDisk` at `:140` and `diskGenerator` at `:145`. The note clearly separates the formula from the paper’s further theorem that it is a continuous linear projection.

**Body: PASS.** The positive-radius disk branch evaluates the correct scalar coefficient times q₀; the other branch is the zero function. There is no restriction to centred disks or erroneous sup-norm disk.

**Carrier/type: PASS.** The formula is total on sets and pointwise scalar functions, with mathematical projection meaning on integrable inputs. The note explicitly states the nonintegrable-numerator fallback instead of silently giving it a mathematical interpretation.

**Representative independence: PASS.** Changing u almost everywhere on Ω preserves the integral and the entire output polynomial. Outside values of u are irrelevant.

**Characterization: PASS.** For R>0, q₀ is bounded on the disk and q₀² is integrable and positive on an open neighbourhood of c, so the denominator is strictly positive. Thus u in W¹,¹ gives a genuine numerator and no division by zero. Substituting u=q₀ yields q₀, and substituting u=0 yields 0. Off disks zero is exactly the paper’s formula, even though identifying its range with the kernel is a separate theorem.

**Arbitrary choice: PASS.** `Classical.choose` selects c and R, but they are unique: the supremum and infimum of each coordinate on the open disk are cᵢ+R and cᵢ−R; these determine both coordinates of c and the positive R. Thus the selected disk and generator cannot change the value. Radius zero is excluded; negative radii cannot exploit the square in `euclDisk`.

The formula is readable, and missing continuity/linearity proofs are disclosed rather than counted as proved source claims.

## Binders and hypotheses

The rows expand project-defined predicates used in the statement; repeated occurrences use the same expansion with the indicated arguments. The standard Mathlib structures are not additional project-defined hypotheses.

| Binder or hypothesis | Classification |
|---|---|
| Ω : Set (ℝ × ℝ) | source |
| u : ℝ × ℝ → ℝ | source |
| p : ℝ × ℝ (output evaluation) | typing |
| h : existence of disk parameters, a branch condition rather than a hypothesis | source |
| cR : (ℝ × ℝ) × ℝ | typing |
| cR.1 : disk centre c | source |
| cR.2 : radius R | source |
| 0 < R | source |
| Ω = euclDisk c R | source |
| diskProj: integration point x | typing |
| euclDisk: membership point p | typing |
| diskGenerator: evaluation point p | typing |

## Mechanical and scope checks

`mfg.py coherence` reported 1162 notes and 0 problems. Its only informational message was that 447 upstream declarations lack notes; it emitted no statement-specific warning and no nullary `Prop` warning for this audit. This is a text/source audit, not a claim of a new build or kernel replay. No challenge was assigned. No other system’s comparison was read.

These are definitions, not replacement targets for the paper’s existence, compactness, recovery or duality theorems. There are no theorem constants to certify. Bound variables and witnesses are accounted for below; none smuggles in a compactness or coercivity theorem. The finite-dimensional real target is appropriate. No assertion about the dual of L∞ or about weak sequential compactness of bounded L¹ sets is used.

Form verification: checked with `mfg.py audit-form`; no audit or approval record was written.
