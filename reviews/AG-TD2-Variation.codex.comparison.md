# Fidelity comparison

## Source reconstruction (written before reading the note or Lean)

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`. Notation, lines 362–415: the default domain is a bounded simply connected open subset of R² with Lipschitz boundary; volume means planar Lebesgue measure. Vectors have Euclidean norm and symmetric matrices have Frobenius norm. Sobolev and L¹ functions are understood up to almost-everywhere equality.

Lines 396–404 and 1099–1123, 1139–1156, 1212–1224: TD²ψ is a finite vector Radon measure for ψ in X_T. Its total variation mass is the supremum of its action on compactly supported vector tests of pointwise Euclidean norm at most one. This characterization can also give +∞ for a distribution which is not a finite measure; it must never turn an unbounded supremum into zero.

The bibliography key `ashrafyanQuantifyingMinimizingCollision2026` resolves in
`bibliography/mfgv10_nn.bib:16356` to the authors and title of this source. Its SHA256
matches `paper_registry/AshrafyanGomes2026.toml`; this is the registered revised TeX,
not an unchecked substitution of the earlier arXiv version. No other auditor's
comparison was read. No challenge is attached to these definitions.


## Binders and hypotheses

| Binder or hypothesis | Classification | Meaning and scope |
|---|---|---|
| `Ω : Set (ℝ × ℝ)` | standing | Planar domain; the formula is total on sets, while the mathematical interpretation uses the source open-domain convention. |
| `ψ : ℝ × ℝ → ℝ` | source | As reconstructed above. |
| Supremum index `Φ₁ : ℝ × ℝ → ℝ` | source | As reconstructed above. |
| Supremum index `Φ₂ : ℝ × ℝ → ℝ` | source | As reconstructed above. |
| `IsTestFn Ω Φ₁` | source | Smooth compactly supported test on Ω. |
| `ContDiff ℝ ∞ Φ₁` | source | First conjunct of IsTestFn: global smooth zero extension. |
| `HasCompactSupport Φ₁` | source | Second conjunct: compact support in the ambient plane. |
| `tsupport Φ₁ ⊆ Ω` | source | Third conjunct: support is inside Ω, not merely compact for a restricted measure. |
| `IsTestFn Ω Φ₂` | source | Smooth compactly supported test on Ω. |
| `ContDiff ℝ ∞ Φ₂` | source | First conjunct of IsTestFn: global smooth zero extension. |
| `HasCompactSupport Φ₂` | source | Second conjunct: compact support in the ambient plane. |
| `tsupport Φ₂ ⊆ Ω` | source | Third conjunct: support is inside Ω, not merely compact for a restricted measure. |
| Bound proof `∀ p, Φ₁ p ^ 2 + Φ₂ p ^ 2 ≤ 1` | source | Euclidean unit bound, not the product sup norm. |
| Point `p` in that bound | source | Every point of the ambient plane; outside Ω the tests are zero. |
| Integration point `p : ℝ × ℝ` | typing | Dummy variable integrated with volume restricted to Ω. |
| Helper `dx`/`dy`: `f : ℝ × ℝ → ℝ` | typing | Scalar function to differentiate. |
| Helper `dx`/`dy`: `p : ℝ × ℝ` | typing | Evaluation point; directions are fixed coordinate vectors. |
| Note domain: ψ locally integrable | ruled (plan.md section 14) | Distributional extension, with proof below. |

## Source against note; note against Lean

`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:173` takes the indexed supremum in ENNReal over both tests, their test-function
proofs and the pointwise squared Euclidean bound, of `ENNReal.ofReal` of the
pairing. This is exactly `vault/Papers/AshrafyanGomes2026/AG-TD2-Variation.md`. Unlike a real supremum it can be +∞.
The source defines measure variation; the note explains the equivalent dual
formulation and explicitly says the measure identification is not stated in Lean.

The extension from W¹,¹ to locally integrable inputs is legitimate under
`plan.md` section 14: the test multiplier is smooth, bounded and compactly supported
inside the open domain. A finite compact cover by integrability neighborhoods
makes the product integrable. It defines a distribution, without requiring a weak
first derivative. This is a proof of the extension, not reliance on a proposed
reading in `CONVENTIONS.md` as an owner ruling.

The equivalence is not just consistency: finite supremum M bounds the absolute
pairing by M times the uniform Euclidean norm, by scaling and replacing Φ with
−Φ. Smooth compactly supported fields are uniformly dense in C₀(Ω;R²), using
cutoffs and mollification on the open domain. Thus the pairing extends uniquely
to C₀, whose finite-dimensional vector Riesz representation gives a finite Radon
measure. Its norm is M. Conversely every such measure satisfies the bound and
has this supremum as its variation. This also justifies the local-integrability
extension under `plan.md` section 14 without assuming a representation theorem
as a hidden field.

## Definition verdicts and traps

- Body: PASS. All tests and the correct vector norm are included.
- Carrier/type: PASS. ENNReal retains infinite variation and no conversion to ℝ loses it.
- Representatives: PASS. Pairings and hence their supremum are unchanged by a.e. changes of ψ.
- Characterization: PASS. The preceding extension/representation argument gives
  exactly the source measure and mass when finite.
- Arbitrary choice: PASS. `ofReal` truncates negative pairings, but the admissible
  set contains zero and is closed under negation, so this does not change the supremum.
  No `Classical.choose` is involved. Outside locally integrable ψ the note explicitly
  disclaims a measure interpretation of the totalized integrals.

Nonvacuity: zero tests always exist; ψ=0 has variation 0. On a bounded nonempty
open Ω, ψ=xy has variation 2 times its area, not zero. Compact support is inside Ω,
so no boundary term or restricted-measure support shortcut appears. The expression
is the full variation, not a single lower bound used in place of it.

Verdict: PASS
The dual ENNReal definition characterizes the source variation on the stated domain.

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
