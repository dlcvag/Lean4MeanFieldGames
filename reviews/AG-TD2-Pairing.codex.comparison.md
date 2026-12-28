# Fidelity comparison

## Source reconstruction (written before reading the note or Lean)

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`. Notation, lines 362–415: the default domain is a bounded simply connected open subset of R² with Lipschitz boundary; volume means planar Lebesgue measure. Vectors have Euclidean norm and symmetric matrices have Frobenius norm. Sobolev and L¹ functions are understood up to almost-everywhere equality.

Lines 1099–1123: for each ψ in W¹,¹(Ω), and every vector test Φ in C_c^∞(Ω;R²), the distributional pairing is ∫Ω ψ(2∂xyΦ₁ + ∂xxΦ₂ − ∂yyΦ₂). The sign is positive because derivatives are taken twice. The ambient relaxed class additionally requires this distribution to be a finite vector Radon measure; defining the pairing itself does not require that condition.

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
| `Φ₁ : ℝ × ℝ → ℝ` | source | As reconstructed above. |
| `Φ₂ : ℝ × ℝ → ℝ` | source | As reconstructed above. |
| Integration point `p : ℝ × ℝ` | typing | Dummy variable integrated with volume restricted to Ω. |
| Helper `dx`/`dy`: `f : ℝ × ℝ → ℝ` | typing | Scalar function to differentiate. |
| Helper `dx`/`dy`: `p : ℝ × ℝ` | typing | Evaluation point; directions are fixed coordinate vectors. |
| `IsTestFn Ω Φ₁` | source | Smooth compactly supported test on Ω. |
| `ContDiff ℝ ∞ Φ₁` | source | First conjunct of IsTestFn: global smooth zero extension. |
| `HasCompactSupport Φ₁` | source | Second conjunct: compact support in the ambient plane. |
| `tsupport Φ₁ ⊆ Ω` | source | Third conjunct: support is inside Ω, not merely compact for a restricted measure. |
| `IsTestFn Ω Φ₂` | source | Smooth compactly supported test on Ω. |
| `ContDiff ℝ ∞ Φ₂` | source | First conjunct of IsTestFn: global smooth zero extension. |
| `HasCompactSupport Φ₂` | source | Second conjunct: compact support in the ambient plane. |
| `tsupport Φ₂ ⊆ Ω` | source | Third conjunct: support is inside Ω, not merely compact for a restricted measure. |
| Note domain: ψ locally integrable | ruled (plan.md section 14) | Weaker than W¹,¹; proof below. These semantic domain conditions are not Lean arguments. |

## Source against note; note against Lean

`vault/Papers/AshrafyanGomes2026/AG-TD2-Pairing.md` gives the source differential expression and explicitly limits its
distributional interpretation to locally integrable ψ and genuine test functions.
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:151` has exactly the same expression: twice the x derivative of the y
derivative of Φ₁, plus the difference of the pure second derivatives of Φ₂,
all multiplied by ψ inside the integral. There is no lost minus sign or factor.
The table's test conditions belong to the note's semantic domain, not to the raw
function's signature; this distinction is explicitly documented by the note.

The extension from W¹,¹ to locally integrable inputs is legitimate under
`plan.md` section 14: the test multiplier is smooth, bounded and compactly supported
inside the open domain. A finite compact cover by integrability neighborhoods
makes the product integrable. It defines a distribution, without requiring a weak
first derivative. This is a proof of the extension, not reliance on a proposed
reading in `CONVENTIONS.md` as an owner ruling.

## Definition verdicts and traps

- Body: PASS. Two integrations by parts give the source expression for C² ψ.
- Carrier/type: PASS. Real-valued on the intended domain; the wider total function
  is disclosed as a formula, not as a distribution for every input.
- Representatives: PASS. Almost-everywhere equal ψ give equal integrands and
  integrals. Values outside Ω do not contribute; derivatives of tests are local.
- Characterization: PASS. This is precisely the distributional second derivative
  acting on all vector tests, not merely a property satisfied by it.
- Arbitrary choice: PASS. No `Classical.choose`. Nonintegrable inputs and nonsmooth
  test derivatives can yield junk, but the Statement explicitly excludes that
  interpretation. On the stated domain neither integral nor fderiv fallback is used.

The zero function with zero test fields witnesses nonvacuity. A nonzero check is
ψ(x,y)=xy: the pairing becomes ∫Ω 2Φ₁, agreeing with TD²ψ=(2,0).
The support trap is avoided by the third conjunct of `IsTestFn`. The formula and
its semantic restrictions are readable in standard distribution terminology.

Verdict: PASS
The documented total extension agrees with the source pairing on its stated domain.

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
