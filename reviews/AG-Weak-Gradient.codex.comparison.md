# Fidelity comparison

## Source reconstruction (written before reading the note or Lean)

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`. Notation, lines 362–415: the default domain is a bounded simply connected open subset of R² with Lipschitz boundary; volume means planar Lebesgue measure. Vectors have Euclidean norm and symmetric matrices have Frobenius norm. Sobolev and L¹ functions are understood up to almost-everywhere equality.

Lines 394–395, 730–757, 1099–1110: W¹,¹(Ω) has u and its weak gradient g in L¹. For each scalar smooth compactly supported test φ and each coordinate i, ∫Ω g_i φ = −∫Ω u ∂iφ. The derivative is distributional and is unchanged by changing u or g on null sets.

The bibliography key `ashrafyanQuantifyingMinimizingCollision2026` resolves in
`bibliography/mfgv10_nn.bib:16356` to the authors and title of this source. Its SHA256
matches `paper_registry/AshrafyanGomes2026.toml`; this is the registered revised TeX,
not an unchecked substitution of the earlier arXiv version. No other auditor's
comparison was read. No challenge is attached to these definitions.


## Binders and hypotheses

| Binder or hypothesis | Classification | Meaning and scope |
|---|---|---|
| `Ω : Set (ℝ × ℝ)` | standing | Planar domain; the formula is total on sets, while the mathematical interpretation uses the source open-domain convention. |
| `u : ℝ × ℝ → ℝ` | source | As reconstructed above. |
| `g₁ : ℝ × ℝ → ℝ` | source | As reconstructed above. |
| `g₂ : ℝ × ℝ → ℝ` | source | As reconstructed above. |
| Universal test `φ : ℝ × ℝ → ℝ` | source | As reconstructed above. |
| `IsTestFn Ω φ` | source | Smooth compactly supported test on Ω. |
| `ContDiff ℝ ∞ φ` | source | First conjunct of IsTestFn: global smooth zero extension. |
| `HasCompactSupport φ` | source | Second conjunct: compact support in the ambient plane. |
| `tsupport φ ⊆ Ω` | source | Third conjunct: support is inside Ω, not merely compact for a restricted measure. |
| Integration point `p : ℝ × ℝ` | typing | Dummy variable integrated with volume restricted to Ω. |
| Helper `dx`/`dy`: `f : ℝ × ℝ → ℝ` | typing | Scalar function to differentiate. |
| Helper `dx`/`dy`: `p : ℝ × ℝ` | typing | Evaluation point; directions are fixed coordinate vectors. |
| Note domain: u locally integrable | ruled (plan.md section 14) | Sufficient for distributional derivative. |
| Note domain: g₁ locally integrable | ruled (plan.md section 14) | Sufficient to represent the first derivative. |
| Note domain: g₂ locally integrable | ruled (plan.md section 14) | Sufficient to represent the second derivative. |

## Source against note; note against Lean

The source invokes standard Sobolev spaces rather than printing a special weak
first-derivative definition. `vault/Papers/AshrafyanGomes2026/AG-Weak-Gradient.md` identifies this as standard.
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:105` is exactly its integration-by-parts definition, with a minus sign on
each right-hand side and with both coordinate equations for every smooth compactly
supported scalar test. `MemW11` at line 111 separately supplies global integrability;
that is not a hidden field of `HasWeakGrad` itself.

The extension from W¹,¹ to locally integrable inputs is legitimate under
`plan.md` section 14: the test multiplier is smooth, bounded and compactly supported
inside the open domain. A finite compact cover by integrability neighborhoods
makes the product integrable. It defines a distribution, without requiring a weak
first derivative. This is a proof of the extension, not reliance on a proposed
reading in `CONVENTIONS.md` as an owner ruling.

The same compact-support argument applies separately to g₁φ and g₂φ. By the
definition of distributional differentiation, these two identities are necessary
and sufficient for g to be the weak gradient. Global L¹ is needed for W¹,¹, not
for this local relation. This supplies the proof sketch for the note's broader
domain under `plan.md` section 14.

## Definition verdicts and traps

- Body: PASS. Both integration-by-parts identities and all tests are present.
- Carrier/type: PASS. Predicate on representatives, with the semantic domain
  explicitly restricted in the Statement; the raw predicate does not imply integrability.
- Representatives: PASS. Null-set changes of u or g preserve every integral.
- Characterization: PASS. It is distributional differentiation, not a selected
  classical derivative. Testing the difference also proves uniqueness of g a.e.
- Arbitrary choice: PASS. No chosen gradient. fderiv acts only on smooth tests,
  so its zero fallback cannot affect the asserted weak relation on this domain.
  The note explicitly warns against interpreting junk integrals outside it.

u=0, g=(0,0) is a witness; u=x, g=(1,0) on a bounded domain verifies the sign and
coordinate orientation. `tsupport φ ⊆ Ω` rules out unwanted boundary tests.
The carrier is the concrete plane with scalar components, and the definition
makes no Sobolev embedding or weak L¹ compactness claim.

Verdict: PASS
The predicate is the standard weak gradient on the domain the note now states.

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
