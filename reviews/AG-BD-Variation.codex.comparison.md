# Fidelity comparison

## Source reconstruction (written before reading the note or Lean)

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`. Notation, lines 362–415: the default domain is a bounded simply connected open subset of R² with Lipschitz boundary; volume means planar Lebesgue measure. Vectors have Euclidean norm and symmetric matrices have Frobenius norm. Sobolev and L¹ functions are understood up to almost-everywhere equality.

Lines 406–415: w is L¹, Ew a finite symmetric-matrix Radon measure for w in BD. Its variation uses the Frobenius norm, equivalently the supremum of pairings over smooth compactly supported symmetric matrix tests with Frobenius norm at most one. Infinite variation outside BD must be representable.

The bibliography key `ashrafyanQuantifyingMinimizingCollision2026` resolves in
`bibliography/mfgv10_nn.bib:16356` to the authors and title of this source. Its SHA256
matches `paper_registry/AshrafyanGomes2026.toml`; this is the registered revised TeX,
not an unchecked substitution of the earlier arXiv version. No other auditor's
comparison was read. No challenge is attached to these definitions.


## Binders and hypotheses

| Binder or hypothesis | Classification | Meaning and scope |
|---|---|---|
| `Ω : Set (ℝ × ℝ)` | standing | Planar domain; the formula is total on sets, while the mathematical interpretation uses the source open-domain convention. |
| `w₁ : ℝ × ℝ → ℝ` | source | As reconstructed above. |
| `w₂ : ℝ × ℝ → ℝ` | source | As reconstructed above. |
| Supremum index `σ₁₁ : ℝ × ℝ → ℝ` | source | As reconstructed above. |
| Supremum index `σ₁₂ : ℝ × ℝ → ℝ` | source | As reconstructed above. |
| Supremum index `σ₂₂ : ℝ × ℝ → ℝ` | source | As reconstructed above. |
| `IsTestFn Ω σ₁₁` | source | Smooth compactly supported test on Ω. |
| `ContDiff ℝ ∞ σ₁₁` | source | First conjunct of IsTestFn: global smooth zero extension. |
| `HasCompactSupport σ₁₁` | source | Second conjunct: compact support in the ambient plane. |
| `tsupport σ₁₁ ⊆ Ω` | source | Third conjunct: support is inside Ω, not merely compact for a restricted measure. |
| `IsTestFn Ω σ₁₂` | source | Smooth compactly supported test on Ω. |
| `ContDiff ℝ ∞ σ₁₂` | source | First conjunct of IsTestFn: global smooth zero extension. |
| `HasCompactSupport σ₁₂` | source | Second conjunct: compact support in the ambient plane. |
| `tsupport σ₁₂ ⊆ Ω` | source | Third conjunct: support is inside Ω, not merely compact for a restricted measure. |
| `IsTestFn Ω σ₂₂` | source | Smooth compactly supported test on Ω. |
| `ContDiff ℝ ∞ σ₂₂` | source | First conjunct of IsTestFn: global smooth zero extension. |
| `HasCompactSupport σ₂₂` | source | Second conjunct: compact support in the ambient plane. |
| `tsupport σ₂₂ ⊆ Ω` | source | Third conjunct: support is inside Ω, not merely compact for a restricted measure. |
| Bound proof `∀ p, σ₁₁ p ^ 2 + 2 * σ₁₂ p ^ 2 + σ₂₂ p ^ 2 ≤ 1` | source | Squared Frobenius unit bound, counting both off-diagonal entries. |
| Point `p` in the bound | source | Universal point; all tests vanish off Ω. |
| Integration point `p : ℝ × ℝ` | typing | Dummy variable integrated with volume restricted to Ω. |
| Helper `dx`/`dy`: `f : ℝ × ℝ → ℝ` | typing | Scalar function to differentiate. |
| Helper `dx`/`dy`: `p : ℝ × ℝ` | typing | Evaluation point; directions are fixed coordinate vectors. |
| Note domain: w₁ locally integrable | ruled (plan.md section 14) | Extension beyond globally L¹, proved below. |
| Note domain: w₂ locally integrable | ruled (plan.md section 14) | Extension beyond globally L¹, proved below. |

## Source against note; note against Lean

`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:202` takes the ENNReal supremum of the correct symmetric-gradient pairing
over all three test entries and the bound σ₁₁²+2σ₁₂²+σ₂₂²≤1. This matches
`vault/Papers/AshrafyanGomes2026/AG-BD-Variation.md` and the Frobenius convention in the source's Notation section.
The factor 2 is essential and is present. There is no accidental entrywise sup norm.

The extension from W¹,¹ to locally integrable inputs is legitimate under
`plan.md` section 14: the test multiplier is smooth, bounded and compactly supported
inside the open domain. A finite compact cover by integrability neighborhoods
makes the product integrable. It defines a distribution, without requiring a weak
first derivative. This is a proof of the extension, not reliance on a proposed
reading in `CONVENTIONS.md` as an owner ruling.

For finite supremum M, sign reversal and scaling bound the absolute pairing by
M times the uniform Frobenius norm. Extend by density from smooth compactly
supported symmetric tests to C₀ with values in the finite-dimensional symmetric
matrix space. Riesz representation yields a unique symmetric-matrix Radon
measure, with total variation M. Conversely that measure has exactly this test
supremum. This proves the characterization and the allowed section 14 extension;
the note does not claim this representation result has been proved in Lean.

## Definition verdicts and traps

- Body: PASS. Correct test family, contraction, and Frobenius bound.
- Carrier/type: PASS. ENNReal preserves +∞; restriction to locally integrable w
  governs the meaning, not the totalized Lean signature.
- Representatives: PASS. Almost-everywhere changes of w leave every pairing unchanged.
- Characterization: PASS. The preceding density/representation argument recovers
  exactly Ew and its variation, rather than an arbitrary measure compatible with it.
- Arbitrary choice: PASS. No `Classical.choose`; truncation of negative pairings
  is harmless because −Σ is admissible and zero tests are included. Junk integrals
  for non-locally-integrable w are explicitly disclaimed in the Statement.

For w=0 the value is zero; for w=(x,0) on bounded Ω it is area(Ω), and for w=(y,0)
it is area(Ω)/√2. These checks distinguish the Frobenius norm from coordinate
norms. Compact support is enforced by `tsupport`, so boundary contributions do
not enter the variation. This definition does not assume BD compactness.

Verdict: PASS
The supremum characterizes the source's symmetric-gradient variation on the stated domain.

## Mechanical checks and scope

`mfg.py coherence` ran against a current export: 1116 notes, zero problems. It
printed no warning for this note or declaration. Its five open-task warnings concern
FGU/GPSM theorems, not this audit; the aggregate 446 upstream declarations without
notes is a documentation warning, not an extra hypothesis here. The inspected
project dependency definitions introduce no argument-free `Prop` and no hidden
structure fields. These are definitions, not claims of existence, compactness,
duality, or the paper's minimization theorems. No theorem constant or existential
witness with an uncontrolled dependence occurs. The L-infinity dual, weak L¹
compactness, and infinite-dimensional vector-target traps therefore do not arise.
The plane is represented by pairs of reals; all geometry-dependent norms used here
were checked explicitly rather than inferred from the product's sup norm.

Form verification: `mfg.py audit-form` (all eleven requested comparisons).
