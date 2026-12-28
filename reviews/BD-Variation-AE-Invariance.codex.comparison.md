# Fidelity comparison: BD-Variation-AE-Invariance

## Source premises reconstructed before reading Lean

Source inspected: `literature/papers/TemamStrang1980/TemamStrang1980.pdf`,
Temam and Strang, *Functions of Bounded Deformation*, journal pp. 7–21 (1980).
The local worktree has no literature folder; the repository's main checkout copy
was read. Printed pp. 9 and 17 were also visually checked to resolve OCR.
This section was written before opening the target Lean or challenge; only the
notes' citation metadata and Fidelity paragraphs had been located at this stage.

Standing setting (p. 9, §1.1, (1.1)): Ω is an open bounded subset of real N-space,
with C¹ boundary, locally on one side of that boundary. N is arbitrary (the
motivating cases are 2 and 3). Coordinates are orthonormal; all component indices
range from 1 to N. Functions in L¹ are equivalence classes for Lebesgue measure.
The strain is εᵢⱼ(u) = (∂ⱼuᵢ + ∂ᵢuⱼ)/2, with derivatives interpreted as
distributions, hence tested against arbitrary compactly supported smooth scalar
functions in Ω. M₁(Ω) denotes finite bounded measures. Definition 1.1 and its
following paragraph require u ∈ L¹(Ω;ℝᴺ) and equivalently all εᵢⱼ(u) ∈ M₁(Ω).
The norm printed in (1.4) is the sum of component measure norms plus the L¹ norm;
it must not silently be identified with a Frobenius total variation norm.

Definition 1.1, p. 9, starts with L¹ equivalence classes. Consequently replacing u by a Lebesgue almost everywhere equal representative must leave its distribution and strain unchanged. This is not printed as a separate theorem about arbitrary ambient functions or arbitrary sets. That generality needs a direct project-lemma argument; it does not follow merely by citing the L¹ definition.

No other system's comparison has been read.


## Binders and hypotheses

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ; E d = EuclideanSpace ℝ (Fin d), including d = 0 | ruled (plan.md, section 14) |
| Ω : Set (E d), arbitrary rather than bounded with C¹ boundary | ruled (plan.md, section 14) |
| u : E d → E d, arbitrary ambient field | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| v : E d → E d, arbitrary ambient field | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| h : u =ᵐ[volume.restrict Ω] v | source |
| Φ : SymUnitTensorField d Ω in the defining supremum | ruled (plan.md, section 14) |
| SymUnitTensorField.val : Fin d → Fin d → E d → ℝ | ruled (plan.md, section 14) |
| SymUnitTensorField.smooth : ∀ i j, ContDiff ℝ ∞ (val i j) | source |
| SymUnitTensorField.compact : ∀ i j, HasCompactSupport (val i j) | source |
| SymUnitTensorField.inside : ∀ i j, tsupport (val i j) ⊆ Ω | source |
| SymUnitTensorField.symm : ∀ i j, val i j = val j i | ruled (plan.md, section 14) |
| SymUnitTensorField.bound : ∀ x, ∑ i, ∑ j, val i j x ^ 2 ≤ 1 | ruled (plan.md, section 14) |
| i : Fin d in tensor fields and sums | typing |
| j : Fin d in tensor fields and sums | typing |
| x : E d in the tensor bound and integrals | typing |

## Source → note → Lean and independent proof

Target: `lean/AnalysisBase/BoundedVariation/DeformationBasic.lean:95`.
Definition 1.1 uses L¹ classes but does not print this standalone assertion; the
note correctly calls it a project lemma. The note and challenge both match the
unconditional-on-integrability equality of variational suprema in Lean.

For any fixed Φ, equality of u and v outside a restricted-volume null set gives
equality almost everywhere of their scalar pairing integrands. Lebesgue integrals
are invariant under this relation: if one is integrable so is the other, and their
integrals coincide; if neither is integrable both have the defined zero value.
Apply ofReal and take the same supremum. This proves the general statement, under
the project-lemma ruling of plan.md section 7 and the concrete setting of section 14.

The linked Bounded-Deformation Statement expressly defines the zero convention
for nonintegrable pairings. Thus the all-functions extension is stated mathematics,
not a hidden Lean convention. It implies invariance on L¹ classes where no fallback
is ever used, and it does not infer L¹ membership or finiteness from an integral value.
The conclusion has no constants or witnesses. u = v is immediate nonvacuity; in
d > 0 changing an integrable field at a single point gives a nonidentical example.

## Shared definition and trap checks

The inspected definitions are in `lean/AnalysisBase/Spec/BoundedVariation/Deformation.lean`
and `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`. E is genuinely finite-dimensional
Euclidean real space, not a sup-norm function space. `coordDeriv` is the Fréchet derivative
in a unit coordinate direction. Every differentiated test is C∞, so its derivative is
not Lean's nondifferentiability fallback. Its derivative is continuous, bounded and has
compact support within the support of the test. The `inside` fields constrain the
ambient topological support, not merely compact support on a restricted measure.

The tensor norm is Frobenius: both indices are summed, including both off-diagonal
entries. Restricting tests to symmetric tensors gives exactly the dual norm of the
symmetric gradient on open sets. The sum of entrywise measure norms in the source's
(1.4) is only equivalent to this norm, not equal to it; the linked definition explicitly
records that distinction. Negation preserves the test class, so taking the supremum
of `ENNReal.ofReal` of the signed pairings gives the absolute dual supremum. Zero is
an admissible test. No `Classical.choose`, normalized-by-zero quantity, inverse
operator, or hidden theorem-valued assumption occurs in these definitions.

On a nonopen set these predicates are the explicitly specified test-based extensions,
not a claim that distributions on an arbitrary set have a unique measure representation.
Tests see its interior. On Ω = ∅ or in d = 0 the empty sums give zero; this is a valid
boundary case, not evidence used to establish the positive-dimensional theorem.
Generality keeps the concrete Euclidean setting of plan.md section 14 and permits the
same restricted-Lebesgue-measure API; the independent argument above justifies removing
boundary regularity and boundedness where they are absent.

There is no scalar dual identification of (L∞)* with L¹, no missing Banach or
finite-dimensional target assumption, and no use of weak compactness of an arbitrary
L¹-bounded sequence. All tests and hypotheses have the usual mathematical reading.

## Mechanical checks and scope

`mfg.py coherence` completed with 1088 notes and 0 problems. It printed no
argument-free Prop warning for this statement. It also reported a global backlog
of 426 upstream declarations without notes; that documentation count is not an
extra mathematical premise. No other system's comparison or audit fixture was read.
This is a fidelity audit of the source, note, definitions and signatures; no new build
or audit record was made. The six requested theorem signatures were checked directly
against `Challenges/AnalysisBase/BoundedVariation/DeformationBasic.lean` and agree.

Verdict: PASS
Almost-everywhere congruence proves the precise stated test-functional equality,
including the explicitly documented nonintegrable-pairing convention.
