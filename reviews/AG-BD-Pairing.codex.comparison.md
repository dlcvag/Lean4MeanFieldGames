# Fidelity comparison

## Source reconstruction (written before reading the note or Lean)

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`. Notation, lines 362–415: the default domain is a bounded simply connected open subset of R² with Lipschitz boundary; volume means planar Lebesgue measure. Vectors have Euclidean norm and symmetric matrices have Frobenius norm. Sobolev and L¹ functions are understood up to almost-everywhere equality.

Lines 406–415: for w in L¹(Ω;R²), Ew=(Dw+Dwᵀ)/2 distributionally, valued in symmetric 2×2 matrices. Against a smooth compactly supported symmetric matrix field S, its pairing is −∫Ω w·div S, with row divergence. There is no factor 1/2 left against a symmetric test.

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
| `σ₁₁ : ℝ × ℝ → ℝ` | source | As reconstructed above. |
| `σ₁₂ : ℝ × ℝ → ℝ` | source | As reconstructed above. |
| `σ₂₂ : ℝ × ℝ → ℝ` | source | As reconstructed above. |
| Integration point `p : ℝ × ℝ` | typing | Dummy variable integrated with volume restricted to Ω. |
| Helper `dx`/`dy`: `f : ℝ × ℝ → ℝ` | typing | Scalar function to differentiate. |
| Helper `dx`/`dy`: `p : ℝ × ℝ` | typing | Evaluation point; directions are fixed coordinate vectors. |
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
| Note domain: w₁ locally integrable | ruled (plan.md section 14) | Distributional extension beyond L¹. |
| Note domain: w₂ locally integrable | ruled (plan.md section 14) | Distributional extension beyond L¹. |

## Source against note; note against Lean

`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:197` equals the negative of the integral of
w₁(∂xσ₁₁+∂yσ₁₂)+w₂(∂xσ₁₂+∂yσ₂₂), exactly the formula in
`vault/Papers/AshrafyanGomes2026/AG-BD-Pairing.md`. Symmetry is encoded by one shared σ₁₂, not assumed of an arbitrary
four-entry matrix. Expanding Ew:Σ gives
(∂xw₁)σ₁₁+(∂yw₁+∂xw₂)σ₁₂+(∂yw₂)σ₂₂; integration by parts proves the formula.
Thus there is neither a missing factor 2 nor an extra factor 1/2.

The extension from W¹,¹ to locally integrable inputs is legitimate under
`plan.md` section 14: the test multiplier is smooth, bounded and compactly supported
inside the open domain. A finite compact cover by integrability neighborhoods
makes the product integrable. It defines a distribution, without requiring a weak
first derivative. This is a proof of the extension, not reliance on a proposed
reading in `CONVENTIONS.md` as an owner ruling.

## Definition verdicts and traps

- Body: PASS. Correct sign, row divergence, and symmetric contraction.
- Carrier/type: PASS. Three scalar test entries encode every symmetric planar
  matrix field. The real pairing is interpreted only on the stated semantic domain.
- Representatives: PASS. Null-set changes of either w component preserve the result.
- Characterization: PASS. The expansion above identifies the symmetric-gradient
  distribution; every symmetric test can be supplied by its three entries.
- Arbitrary choice: PASS. No choices. The tests are smooth and compactly supported
  inside Ω, so derivatives are genuine and products with locally integrable w are
  integrable. The note accurately disclaims a distributional action for arbitrary
  non-test inputs, where boundary terms or junk integrals can appear.

Zero fields give zero. For w=(x,0), Ew=diag(1,0), and the result is ∫Ωσ₁₁;
for w=(y,0) it is ∫Ωσ₁₂, confirming the off-diagonal factor. For constant w the
pairing is zero on genuine tests. The note's non-test example σ₁₁=x instead
produces −area(Ω), correctly illustrating why compact support matters.

Verdict: PASS
The pairing is precisely the distributional symmetric gradient on its stated domain.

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
