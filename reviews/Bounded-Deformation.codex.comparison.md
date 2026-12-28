# Fidelity audit: Bounded-Deformation

## Source premises recorded before reading Lean

Source: Temam and Strang, *Functions of Bounded Deformation*, Arch. Rational
Mech. Anal. 75 (1980), 7–21. Read the PDF in the main checkout at
`literature/papers/TemamStrang1980/TemamStrang1980.pdf`;
this worktree has no literature directory. Visually checked journal p. 9.

Journal p. 9, §1.1: Ω is an open bounded subset of real Euclidean N-space,
with C¹ boundary, locally on one side of its boundary (1.1). N is a finite
spatial dimension, coordinates are orthonormal and measure is Lebesgue.
Definition 1.1 quantifies over u in L¹(Ω;ℝᴺ) and EVERY α in ℝᴺ:
α·grad(α·u) must be a bounded measure. Equivalently every distributional
εᵢⱼ(u)=(∂ⱼuᵢ+∂ᵢuⱼ)/2 is a bounded measure. Formula (1.4) uses the L¹ norm
plus the SUM of the variations of all entries, not the Frobenius variation.
Distributional tests have compact support inside the open domain. L¹
functions and their distributional derivatives ignore null-set changes.

Journal p. 17, (2.10)–(2.11): rigid motions have u(x)=a+Bx, with a any
vector and B any skew-symmetric N by N matrix. Identifying the entire
zero-strain kernel is stronger than defining these fields or proving their
strain vanishes; connectedness matters for that converse. No converse is
inferred here. Page 8 discusses W¹,¹ and BV vector fields and the larger BD
space. The paper does not print the eight named basic estimates in this batch
as numbered results. They require independent proof sketches and must not
be attributed to the paper as verbatim statements. The weak-gradient
calculation uses ∂ⱼuᵢ=Gᵢⱼ, tested against EVERY smooth compactly supported
scalar test, and the symmetric matrix (Gᵢⱼ+Gⱼᵢ)/2. No boundary trace
condition enters this calculation.

Process disclosure: this note was initially opened to locate its source citation before reading the source. No Lean implementation or challenge was opened then. These source premises were written before opening either.

## Source against note; note against Lean

The note accurately locates Definition 1.1 and (1.2)–(1.4) on journal p. 9,
records the paper's bounded C¹-domain assumptions, and explicitly distinguishes
the Frobenius norm from the printed sum-of-entry norm. Its Statement concerns
open domains; its Fidelity section discloses that the definitions themselves
accept arbitrary sets. This is a transparent extension, not an omitted
boundary hypothesis for an asserted trace or compactness theorem.

The body of `deformationVariation` is exactly the supremum of `ofReal` of
the displayed integral; `ofReal t` is max(t,0) in extended nonnegative reals.
`MemBD` is exactly integrability and finiteness of that supremum. `bdNorm`
uses `eLpNorm u 1` plus the supremum. The note explicitly states that a
nonintegrable pairing has value zero; it does not infer integrability from it.
The generated machinery was checked in the cached production export as well
as the structure source. It adds no mathematical premise to the six fields.
The source file's additional SmoothTest and HasBDDerivative definitions are
not part of this definition's dependency closure or this requested verdict.

## Binder table

Repeated occurrences of a parameter or structure field in the generated
constructor, projection, and eliminators use the corresponding row below;
second-copy fields and eliminator-only parameters are listed separately.

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ, allowing the degenerate dimension zero | ruled (plan.md section 14, The setting; proof below) |
| Ω : Set (E d), with no openness field | ruled (plan.md section 14, The setting; proof below) |
| u : E d → E d, an ambient representative | ruled (plan.md section 14, The setting; proof below) |
| Φ : SymUnitTensorField d Ω, universally tested in the supremum | standing |
| SymUnitTensorField.val : Fin d → Fin d → E d → ℝ | typing |
| SymUnitTensorField.smooth : every component is globally C∞ | standing |
| SymUnitTensorField.compact : every component has compact topological support | standing |
| SymUnitTensorField.inside : every component topological support is contained in Ω | standing |
| SymUnitTensorField.symm : Φᵢⱼ = Φⱼᵢ as functions | source |
| SymUnitTensorField.bound : at every x, sum of all component squares ≤ 1 | ruled (plan.md section 14, The setting; proof below) |
| i : Fin d in tensor components and sums | typing |
| j : Fin d in tensor components and sums | typing |
| x : E d in the bound, pairing, and coordinate derivative | typing |
| MemBD: Integrable u (volume.restrict Ω) | source |
| MemBD: deformationVariation Ω u < ⊤ | source |
| bdNorm: exponent 1 and restricted Lebesgue measure | standing |
| self : SymUnitTensorField d Ω, argument of val | typing |
| t : SymUnitTensorField d Ω, argument of ctorIdx, casesOn, rec, noConfusionType | typing |
| d′ : ℕ, second parameter of noConfusionType | typing |
| Ω′ : Set (E d′), second parameter of noConfusionType | typing |
| t′ : SymUnitTensorField d′ Ω′, second argument of noConfusionType | typing |
| P : Sort u, result parameter of noConfusionType | typing |
| universe level u in the generated eliminators | typing |
| motive : SymUnitTensorField d Ω → Sort u in casesOn and rec | typing |
| mk branch of casesOn and rec, universally taking all six structure fields | typing |
| val′ in the second constructor of mk.inj and mk.injEq | typing |
| smooth′ in the second constructor of mk.inj and mk.injEq | typing |
| compact′ in the second constructor of mk.inj and mk.injEq | typing |
| inside′ in the second constructor of mk.inj and mk.injEq | typing |
| symm′ in the second constructor of mk.inj and mk.injEq | typing |
| bound′ in the second constructor of mk.inj and mk.injEq | typing |
| constructor equality premise of mk.inj | typing |

## Separate definition verdicts

- **Body: PASS.** All six test fields have the advertised meaning, including
  the sum over ALL ordered pairs and equality of transposed components.
  The positive-part supremum equals the absolute-pairing supremum because
  tests include zero and are closed under negation.
- **Carrier/type: PASS.** The field is a finite real Euclidean vector field.
  Variation and bdNorm are extended nonnegative quantities on representatives;
  MemBD imposes the required L¹ membership. This is not an assertion that a
  norm on raw functions separates representatives differing on null sets.
- **Independence of representatives: PASS.** Replacing u almost everywhere on
  Ω changes no integrand except on a null set, hence no integral, supremum,
  integrability assertion, or L¹ seminorm. Altering u outside Ω has no effect.
  Proof fields in a tensor carry no numerical data; proof irrelevance makes
  their alternative witnesses immaterial. Tests themselves are smooth actual
  functions, not ambiguous representatives of derivative classes.
- **Characterization: PASS.** On any open Ω, a finite supremum bounds the
  distribution acting on smooth symmetric tensor tests in the uniform
  Frobenius norm. Scaling extends the bound to every test. Smooth compactly
  supported tests are dense in C₀(Ω;Sym_d), and the bounded functional extends
  uniquely. Finite-dimensional Riesz representation gives a finite symmetric
  matrix measure. Its coordinate actions are exactly εᵢⱼ(u), by testing
  diagonal entries and symmetrized off-diagonal entries. Conversely such a
  measure bounds every pairing by its Frobenius total variation; the dual
  norm and smooth density recover equality. Thus this characterizes the
  source's BD space, not just a class consistent with it. No boundary
  regularity or boundedness is used. The arbitrary-set extension is a test
  functional, not a claim of that representation theorem on nonopen sets.
- **Arbitrary choice/junk: PASS.** No `Classical.choose` selects a gradient or
  representative. `noncomputable` permits canonical integrals and suprema.
  For L¹ u each smooth test derivative is bounded, so every pairing is
  integrable and the zero fallback is inactive. Outside L¹ the note explicitly
  supplies that fallback. At the pinned Mathlib version `eLpNorm` is ∞ for
  functions that are not almost everywhere strongly measurable; for L¹ u
  it is the actual integral of the Euclidean norm. Finiteness of bdNorm
  therefore cannot manufacture a nonmeasurable BD field.

The zero tensor witnesses nonemptiness. For d≥1, a nonzero constant on a
bounded nonempty open ball has finite nonzero BD norm and zero deformation;
the implementation supplies `isRigidMotion_const` and
`memBD_rigid_of_isBounded`. Smooth compactly supported nonconstant fields
supply examples with positive deformation. The prose about strict inclusion
is motivation in the usual dimensions d≥2, not a theorem of strict BV⊂BD
for d=0 or d=1 (where it would be false). Readability is good, and these are
actual definitions rather than a weakened substitute for a trace theorem.

## Definitions, traps, and scope of verification

`E d` unfolds to EuclideanSpace ℝ (Fin d), with the Euclidean norm, not
the sup norm on an unbundled function space. `coordDeriv` is the Fréchet
derivative applied to the coordinate unit vector. Every differentiated test
is C∞ (C¹ for scalar BV vector tests), so its zero-at-nondifferentiability
fallback is inactive. Compact support is accompanied by the explicit
`tsupport ⊆ Ω` field; it is not merely support relative to a restricted measure.
There is no identification of (L∞)* with L¹, no extraction of a weakly
convergent subsequence from L¹ boundedness, and no infinite-dimensional
vector target. Division by 2 is division by a fixed nonzero real number.
Empty domains and d=0 give the expected zero pairings and empty sums.

For open Ω the definitions have their ordinary distributional meaning.
For an arbitrary Ω the named functionals use `volume.restrict Ω` and ambient
tests supported inside Ω; the extension does not assert a new trace theorem
or the usual Sobolev-space characterization on nonopen sets. Removing
boundedness or boundary regularity in these basic formulas is justified by
the proof below, in the explicit Euclidean setting allowed by section 14.
The Frobenius normalization is explicit, and the source's sum-of-entry
variation is an equivalent, generally unequal, norm. If μ is the symmetric
matrix measure, then |μ|_F ≤ Σᵢⱼ|μᵢⱼ| ≤ d |μ|_F for d≥1, by the polar
decomposition and finite-dimensional Cauchy–Schwarz. Dimension zero is
trivial. This justifies the normalization of the tensor bound in the table.

This is a fidelity audit of source, note, challenge, implementation, and
statement dependencies, not a new kernel replay. All eight theorem
signatures were also compared mechanically, ignoring whitespace: each
implementation signature matches its challenge. No other system's
comparison or seeded-test answers were read. No audit was recorded and no
source, note, challenge, book, ledger, or task was edited.

## Mechanical warnings

Ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 with
42 project problems; it did not report a zero-argument Prop in this statement's
closure. Inspection of the definitions likewise found no hidden fixed-claim
hypothesis. The findings relevant to this note are:

- book/AnalysisBase/BoundedVariation/Bounded-Deformation.tex does not match its note.

The command also reports a stale global ledger, other stale book outputs,
and 426 upstream declarations without notes. These are bookkeeping and
coverage findings, not counterexamples to this statement. They remain
unmodified under the audit's read-only scope; this PASS is not a claim that
the project coherence gate passes.

Verdict: PASS
The definitions match the disclosed representative convention and Frobenius
normalization and characterize the source's BD space on its open domains.
The coherence/bookkeeping issues above do not change that mathematical verdict.
