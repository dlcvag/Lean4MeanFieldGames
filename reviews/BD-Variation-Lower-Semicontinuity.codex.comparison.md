# Fidelity comparison: BD-Variation-Lower-Semicontinuity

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

Remark 2.4, p. 19, discusses bounded sequences in BD, subsequences converging strongly in L¹, and strains converging weak-* as bounded measures. It does not print the proposed lower-semicontinuity inequality. A direct consequence to check is: for every sequence uₙ converging in L¹ to u, variation(u) ≤ liminf variation(uₙ). No compactness of arbitrary L¹-bounded sequences may be assumed, and no uniform BD bound should be smuggled into this consequence.

No other system's comparison has been read.


## Binders and hypotheses

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ; E d = EuclideanSpace ℝ (Fin d), including d = 0 | ruled (plan.md, section 14) |
| Ω : Set (E d), not necessarily bounded or regular | ruled (plan.md, section 14) |
| hΩ : IsOpen Ω | standing |
| u : ℕ → E d → E d, sequence of representatives | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| v : E d → E d, limit representative | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| hu : ∀ n, Integrable (u n) (volume.restrict Ω) | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| n : ℕ in hu and the sequence / liminf | typing |
| hv : Integrable v (volume.restrict Ω) | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| hconv : eLpNorm (u n − v) 1 (volume.restrict Ω) → 0 | ruled (plan.md, section 7, Restricted statements and project lemmas) |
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

Target: `lean/AnalysisBase/BoundedVariation/DeformationBasic.lean:131`.
The statement and challenge agree: L¹ convergence, individual L¹ membership,
open Ω, and an ENNReal liminf inequality. The tag and Fidelity paragraph correctly
identify a project lemma rather than a theorem printed in the paper. Remark 2.4
on p. 19 provides related compactness context, not this exact inequality. The
additional sentence “Temam states lower semicontinuity for weaker convergence”
is not established by that cited passage or by the unavailable book; it should
be read as contextual commentary, not verified source attribution. The explicit
no-printed-source disclaimer and the independent proof below are the basis of
this verdict, not that sentence.

Fix a tensor test Φ. Its divergence is bounded and smooth, so
abs(PΦ(uₙ) − PΦ(v)) ≤ CΦ ∫Ω norm(uₙ − v), which tends to zero. Here CΦ depends
only on this fixed test and d, and is used only inside the proof. Continuity of
ofReal implies ofReal(PΦ(uₙ)) → ofReal(PΦ(v)). Since every term is at most
variation(uₙ), the limit is at most liminf variation(uₙ). Taking the supremum in
Φ yields the asserted inequality. This also explains why neither boundedness of
Ω nor regularity of its boundary is needed under plan.md section 14.

There is no conclusion constant or witness. The proof's CΦ is allowed to vary
with Φ because the limit is taken before the supremum; no unjustified uniform
bound on all test derivatives is required. ENNReal is order complete, atTop on ℕ
is nontrivial, and ∞ is retained. If the liminf is infinite the conclusion is
legitimately trivial; otherwise the same argument supplies the finite bound.

The hypotheses ensure every pairing and every L¹ difference is integrable.
`eLpNorm` has exponent exactly 1, so its convergence here is genuine L¹ convergence,
not a seminorm assigned to a nonmeasurable or nonintegrable function. Constant
sequences of smooth compactly supported nonzero fields give nonvacuity. The proof
uses the supplied convergence, never compactness from mere L¹ boundedness. The
note discloses that local L¹ convergence would suffice and states the global form
used elsewhere; it does not pretend to formalize a stronger source theorem.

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

The one statement-specific warning was: `BD-Variation-Lower-Semicontinuity is
proved, but task BD-ELEMENTARY is lease lapsed`. This is work-tracking metadata,
not a premise, proof gap or fidelity defect. It was not changed during this audit.

Verdict: PASS
The explicitly identified project lemma has the correct L¹ hypotheses and genuine
extended-valued lower semicontinuity conclusion. The contextual attribution issue
above is not used to justify the mathematical statement.
