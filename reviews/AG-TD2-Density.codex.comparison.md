# Fidelity comparison

## Source reconstruction (written before reading the note or Lean)

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`. Notation, lines 362–415: the default domain is a bounded simply connected open subset of R² with Lipschitz boundary; volume means planar Lebesgue measure. Vectors have Euclidean norm and symmetric matrices have Frobenius norm. Sobolev and L¹ functions are understood up to almost-everywhere equality.

Lines 730–757 and 1099–1123, with the identification of integrable fields and measures at lines 402–404: ψ is W¹,¹ and a proposed vector density g is L¹. To say TD²ψ=g means equality against every smooth compactly supported vector test, with pairing ∫Ω g·Φ. This is distributional equality, not a pointwise second derivative assertion.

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
| `g₁ : ℝ × ℝ → ℝ` | source | As reconstructed above. |
| `g₂ : ℝ × ℝ → ℝ` | source | As reconstructed above. |
| `IntegrableOn g₁ Ω` | source | As reconstructed above. |
| `IntegrableOn g₂ Ω` | source | As reconstructed above. |
| Universal test `Φ₁ : ℝ × ℝ → ℝ` | source | As reconstructed above. |
| Universal test `Φ₂ : ℝ × ℝ → ℝ` | source | As reconstructed above. |
| `IsTestFn Ω Φ₁` | source | Smooth compactly supported test on Ω. |
| `ContDiff ℝ ∞ Φ₁` | source | First conjunct of IsTestFn: global smooth zero extension. |
| `HasCompactSupport Φ₁` | source | Second conjunct: compact support in the ambient plane. |
| `tsupport Φ₁ ⊆ Ω` | source | Third conjunct: support is inside Ω, not merely compact for a restricted measure. |
| `IsTestFn Ω Φ₂` | source | Smooth compactly supported test on Ω. |
| `ContDiff ℝ ∞ Φ₂` | source | First conjunct of IsTestFn: global smooth zero extension. |
| `HasCompactSupport Φ₂` | source | Second conjunct: compact support in the ambient plane. |
| `tsupport Φ₂ ⊆ Ω` | source | Third conjunct: support is inside Ω, not merely compact for a restricted measure. |
| Integration point `p : ℝ × ℝ` | typing | Dummy variable integrated with volume restricted to Ω. |
| Helper `dx`/`dy`: `f : ℝ × ℝ → ℝ` | typing | Scalar function to differentiate. |
| Helper `dx`/`dy`: `p : ℝ × ℝ` | typing | Evaluation point; directions are fixed coordinate vectors. |
| Note domain: ψ locally integrable | ruled (plan.md section 14) | Distributional extension justified below. |

## Source against note; note against Lean

`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:155` requires both components of g to be integrable, then universally
quantifies independently over both test components and equates `TD2Pairing` with
∫Ω(g₁Φ₁+g₂Φ₂). This matches `vault/Papers/AshrafyanGomes2026/AG-TD2-Density.md` and the source's representation by an
L¹ vector density. Separate scalar integrability is equivalent to Euclidean vector
integrability in dimension two. In particular, the condition is not satisfied
merely by choosing g to have the correct integral against a single test.

The extension from W¹,¹ to locally integrable inputs is legitimate under
`plan.md` section 14: the test multiplier is smooth, bounded and compactly supported
inside the open domain. A finite compact cover by integrability neighborhoods
makes the product integrable. It defines a distribution, without requiring a weak
first derivative. This is a proof of the extension, not reliance on a proposed
reading in `CONVENTIONS.md` as an owner ruling.

## Definition verdicts and traps

- Body: PASS. The order of quantification and the two integrability conjuncts are correct.
- Carrier/type: PASS. A predicate on explicit representatives, with ψ's local
  integrability stated as the domain of its distributional meaning in the note.
- Representatives: PASS. Null-set changes of ψ or either g component preserve
  both integrability and all pairings. No quotient-dependent choice occurs.
- Characterization: PASS. Taking (φ,0) and (0,φ) identifies the two distribution
  components; conversely those two identities imply the vector identity by linearity.
  If two densities satisfy the predicate, testing their difference componentwise
  gives zero against every scalar test, hence equality a.e. by the fundamental lemma.
  This proves the note's uniqueness claim mathematically, without claiming it is a
  separately checked Lean theorem.
- Arbitrary choice: PASS. There is no density selection in this definition. All
  integrals are genuine on the stated domain. The note correctly says that the
  raw predicate alone does not establish local integrability of ψ.

ψ=0 and g=(0,0) witness nonvacuity. On a bounded domain ψ=xy has g=(2,0), so the
condition also captures a nonzero density. Tests have `tsupport` inside Ω, and the
compact test multipliers make all relevant products integrable. No weak target or
measure-representation theorem is being silently asserted by the Lean predicate.

Verdict: PASS
It characterizes the source's L¹ density on the explicitly stated semantic domain.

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
