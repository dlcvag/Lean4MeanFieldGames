# Fidelity comparison

## Source reconstruction (written before reading the note or Lean)

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`. Notation, lines 362–415: the default domain is a bounded simply connected open subset of R² with Lipschitz boundary; volume means planar Lebesgue measure. Vectors have Euclidean norm and symmetric matrices have Frobenius norm. Sobolev and L¹ functions are understood up to almost-everywhere equality.

Lines 773–785: u is W¹,¹(Ω), Ω is connected, and TD²u=0 is distributional vanishing. It means the pairing is zero for every compactly supported smooth vector test. Connectedness is needed for the ensuing kernel theorem, not for defining vanishing.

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
| Universal test `φ : ℝ × ℝ → ℝ` | source | As reconstructed above. |
| `IsTestFn Ω φ` | source | Smooth compactly supported test on Ω. |
| `ContDiff ℝ ∞ φ` | source | First conjunct of IsTestFn: global smooth zero extension. |
| `HasCompactSupport φ` | source | Second conjunct: compact support in the ambient plane. |
| `tsupport φ ⊆ Ω` | source | Third conjunct: support is inside Ω, not merely compact for a restricted measure. |
| Integration point `p : ℝ × ℝ` | typing | Dummy variable integrated with volume restricted to Ω. |
| Helper `dx`/`dy`: `f : ℝ × ℝ → ℝ` | typing | Scalar function to differentiate. |
| Helper `dx`/`dy`: `p : ℝ × ℝ` | typing | Evaluation point; directions are fixed coordinate vectors. |
| Note domain: u locally integrable | ruled (plan.md section 14) | Distributional extension, not a generalized kernel theorem. |

## Source against note; note against Lean

`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:125` imposes both zero identities for every `IsTestFn Ω φ`, exactly as in
`vault/Papers/AshrafyanGomes2026/AG-TD2-Vanishes.md`. The missing factor 2 in the first identity is harmless over ℝ:
2a=0 iff a=0. Although one scalar φ appears in the conjunction, universal
quantification makes the two tests independent when needed. Connectedness is a
premise of the source's kernel conclusion, not of this definition of zero.

The extension from W¹,¹ to locally integrable inputs is legitimate under
`plan.md` section 14: the test multiplier is smooth, bounded and compactly supported
inside the open domain. A finite compact cover by integrability neighborhoods
makes the product integrable. It defines a distribution, without requiring a weak
first derivative. This is a proof of the extension, not reliance on a proposed
reading in `CONVENTIONS.md` as an owner ruling.

## Definition verdicts and traps

- Body: PASS. Correct pure/mixed derivatives and zero right-hand sides.
- Carrier/type: PASS. The raw predicate has no local-integrability guard, and the
  note expressly distinguishes it from distributional vanishing outside that domain.
- Representatives: PASS. Both integrals depend only on u a.e. on Ω.
- Characterization: PASS. Vanishing on tests (φ,0) and (0,φ) is necessary and
  sufficient for the vector distribution to vanish; linearity is justified by
  integrability of the compactly supported products.
- Arbitrary choice: PASS. No chosen derivatives or witnesses. Smooth tests avoid
  fderiv junk; local integrability avoids junk integrals. The note's disclosed
  false positives outside that domain do not assert distributional conclusions.

u=0 witnesses consistency. More substantively, u=α(x²+y²)/2+βx+γy+δ vanishes
under TD², whereas u=xy does not on any nonempty open domain. Thus this is not a
predicate that merely checks total integral zero. The source's kernel theorem is
not claimed here, and the support requirement is exactly C_c^∞(Ω).

Verdict: PASS
The two scalar tests are equivalent to the source's distributional zero condition.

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
