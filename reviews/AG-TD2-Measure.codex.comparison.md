# Fidelity audit: AG-TD2-Measure

## Source premises, reconstructed before reading the note or Lean

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`,
Section 2, lines 362–364 and 394–404; Section 5, lines 1099–1123.
The source is the authors' version named by the paper registry.

The standing domain is a bounded simply connected open subset Ω of R² with
Lipschitz boundary. The notation M(Ω; R²) means finite vector-valued Radon
measures, with Euclidean total variation. A stream function ψ belongs to
W^{1,1}(Ω); membership in X_T additionally requires that its distribution
TD²ψ = (2∂xyψ, ∂xxψ − ∂yyψ) be such a measure. For every smooth compactly
supported vector test Φ = (Φ₁, Φ₂) in Ω, this distribution acts by
∫Ω ψ[2∂xyΦ₁ + (∂xx − ∂yy)Φ₂]. A measure represents it precisely when its
pairing ∫Ω Φ·dμ equals this expression for every such Φ. This determines μ
on Ω uniquely; exterior or boundary masses are not part of a measure on Ω.
All components of μ are finite signed Radon measures. The pairing is an
actual integral for continuous compactly supported tests.

The flux and lifting assumptions enter the admissible class B, not the
identity defining the distribution. They are not extra prerequisites for
the pairing or for representation. The source's choice of W^{1,1} ensures
local integrability; the distributional formula itself only needs local
integrability. No measure is selected by an arbitrary choice.

## Verdict and evidence

Verdict: PASS

The two definitions correctly implement the pairing and representation on
an open domain for locally integrable ψ. The note accurately describes the
total Lean definitions outside that semantic domain, including the separate
zero fallbacks of the two vector integrals. It does not assert that every
function defines a distribution.

The source hash matches `paper_registry/AshrafyanGomes2026.toml`:
`c493b0e2e0f7fea4b3a20808b763f4057cdd44aeb08636cffef443bddb5fecf2`.
The citation in `bibliography/mfgv10_nn.bib:16356` has the correct authors
and title. The distribution formula is at source lines 1111–1123; the
note's approximate surrounding line range and equation label identify the
correct passage. The premises above were written before opening the note
or Lean. No other system's comparison was read. There is no separate
challenge for this note.

Reviewed bodies:
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:333`
and
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:339`.
Their local dependencies in that file are `dx` (79), `dy` (82), `IsTestFn`
(101), `TD2Pairing` (151), and `Plane` (285).

## Binder and hypothesis table

Repeated dependency arguments are identified below. There is no hidden
project-defined structure: `Plane` is an abbreviation; `IsTestFn` is a
predicate whose three conjuncts are expanded. `VectorMeasure` is Mathlib's
countably additive vector measure, with no project-added fields.

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `measurePairing.μ` | source | Vector measure in the pairing. |
| `measurePairing.Φ₁` | source | First scalar component, with the documented total extension. |
| `measurePairing.Φ₂` | source | Second scalar component, with its own integrability behavior. |
| `p` in its first integral | typing | Bound integration variable. |
| `p` in its second integral | typing | Bound integration variable. |
| `RepresentsTD2.Ω` | standing | The source domain, represented by an ambient set. |
| `RepresentsTD2.ψ` | ruled (plan.md, section 14) | Locally integrable extension of W^{1,1}; proof sketch below. The Lean function type itself is total. |
| `RepresentsTD2.μ` | source | Candidate measure, extended by zero. |
| `μ.variation Set.univ < ⊤` | source | Finite total variation. |
| `μ.variation Ωᶜ = 0` | typing | Realizes a measure on Ω as an ambient measure. |
| Universal `Φ₁` in representation | source | First smooth distribution test. |
| Universal `Φ₂` in representation | source | Second smooth distribution test. |
| `IsTestFn Ω Φ₁` | source | First component in C_c^∞(Ω). |
| `IsTestFn Ω Φ₂` | source | Second component in C_c^∞(Ω). |
| `IsTestFn.Ω` on each occurrence | standing | Same domain. |
| `IsTestFn.φ` on each occurrence | source | Corresponding scalar test. |
| `ContDiff ℝ ∞ Φ₁` | source | Smoothness of first test. |
| `HasCompactSupport Φ₁` | source | Compact support of first test. |
| `tsupport Φ₁ ⊆ Ω` | source | First closed support lies inside Ω. |
| `ContDiff ℝ ∞ Φ₂` | source | Smoothness of second test. |
| `HasCompactSupport Φ₂` | source | Compact support of second test. |
| `tsupport Φ₂ ⊆ Ω` | source | Second closed support lies inside Ω. |
| `TD2Pairing.Ω` | standing | Same domain. |
| `TD2Pairing.ψ` | ruled (plan.md, section 14) | Same locally integrable extension. |
| `TD2Pairing.Φ₁` | source | First test component. |
| `TD2Pairing.Φ₂` | source | Second test component. |
| `p` in `TD2Pairing` | typing | Lebesgue integration variable. |
| `dx.f` on each occurrence | typing | Smooth function being differentiated. |
| `dy.f` on each occurrence | typing | Smooth function being differentiated. |
| `dx.p` on each occurrence | typing | Point of evaluation. |
| `dy.p` on each occurrence | typing | Point of evaluation. |
| `Plane = EuclideanSpace ℝ (Fin 2)` | source | Euclidean target R²; no structure fields. |

The pairing equality is the defining condition, not an assumed theorem.
There is no bound, choice, or unproved claim concealed in a bundle.

## Source against note and note against Lean

The locally integrable extension is justified under plan.md section 14:
it serves the paper's distribution/measure interface and remains in an
explicit Euclidean setting. On the compact union of the test supports,
second test derivatives are bounded and ψ is integrable. Thus the full
product is integrable and gives the usual second distributional
derivatives, without any need for first derivatives of ψ. Neither the
identity nor uniqueness of a representing measure uses boundedness,
simple connectivity or Lipschitz boundary. This supplies an independent
proof sketch for the extension; it is not an inference that the Lean
predicate itself entails local integrability. The note explicitly says it
does not.

The coefficients and signs match: two integrations by parts give a positive
sign, the first component has coefficient 2, and the second is xx minus yy.
On open Ω, zero extension and restriction identify measures on Ω with
ambient measures whose variation gives Ωᶜ zero mass. Finite Borel measures
on the Euclidean plane are Radon. `Plane` gives Euclidean variation even
though the ambient coordinate pair has the sup norm.

For integrable fields, coordinate projections commute with vector
integration, so coordinate 0 of ∫Φ₁ dμ plus coordinate 1 of ∫Φ₂ dμ is the
stated dot-product pairing. Integrability against the whole variation can
be stronger than integrability against the matching signed component
alone; the note correctly restricts that identification to the former
regime. Bounded continuous tests against finite variation always qualify.

## Separate definition verdicts

- **Body: PASS for both.** The coordinate pairing and universal equality
  of distribution and measure are precisely the stated formulas.
- **Carrier/type: PASS in the explicitly stated semantic regime.** The
  definitions are total on ambient functions and sets. Interpretation as
  the source's distribution requires open Ω and locally integrable ψ.
  This pass does not assert source equivalence on non-open sets or that
  `RepresentsTD2` certifies local integrability.
- **Independence of representatives: PASS.** Lebesgue-a.e. changes to ψ
  preserve the distribution pairing; variation-a.e. changes to a test
  preserve its measure integral. On open Ω, smooth compactly supported
  tests determine each signed component by uniform approximation and
  Radon uniqueness. Zero exterior mass fixes the ambient extension.
  The theorem `represents_unique` explicitly assumes openness at
  `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/RelaxedRepresent.lean:244`.
- **Characterization: PASS on the source's domain.** Equality for every
  smooth test is exactly representation of TD²ψ, not merely a bound
  consistent with it. No existence assertion for every ψ is hidden here.
- **Arbitrary choice and junk: PASS with the note's qualifications.**
  Neither definition uses `Classical.choose`. The vector integrals have
  separate zero fallbacks when their scalar components are not integrable
  against variation. The Bochner integral in `TD2Pairing` is zero when
  the entire product is non-integrable, not merely when ψ is globally
  non-integrable. The note explains this correctly. Local integrability
  and admissible supports eliminate those fallbacks here. `fderiv` is
  applied to smooth tests and their smooth derivatives, never to ψ.
  No division occurs in either audited body.

## Nonvacuity, warnings, readability and known traps

On Ω = (0,1)², ψ = 0 and μ = 0 satisfy the definition. A nonzero witness is
ψ(x,y) = xy, with μ = (2,0) times Lebesgue measure restricted to Ω; two
integrations by parts verify the identity and its total variation is 2.
Thus the conditions neither contradict one another nor force zero.

`mfg.py coherence` ran against a current export: 1231 notes, 0 problems,
no statement-specific warnings and no argument-free Prop warning. Its
only global advisory was 459 upstream declarations without notes.

`tsupport ⊆ Ω` correctly enforces interior support rather than support
relative to restricted volume. The vector target is complete and finite
dimensional. There is no assertion about the dual of L∞ or weak
compactness of bounded L¹ sets, and no weaker theorem substituted for a
paper result. These are definitions with no hidden conclusion constants;
μ is an input, not an arbitrarily selected witness. Their hypotheses have
ordinary mathematical meanings. No source misprint was found.

Validation: checked with `mfg.py audit-form`.
