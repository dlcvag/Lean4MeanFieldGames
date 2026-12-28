# Fidelity comparison: BD-Sobolev-Inclusion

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

Page 12, after (1.15), explicitly states that BD(Ω) contains W^{1,1}(Ω)^N. Equation (1.16) means every component uᵢ and every weak derivative ∂ⱼuᵢ is integrable, with the distributional identity for every compactly supported smooth test. There is no extra smallness, bound on derivatives, or pre-existing BD assumption. The cited sentence asserts inclusion; this audit does not demand a proof of strict inclusion.

No other system's comparison has been read.


## Binders and hypotheses

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ; E d = EuclideanSpace ℝ (Fin d), including d = 0 | ruled (plan.md, section 14) |
| Ω : Set (E d), arbitrary rather than bounded with C¹ boundary | ruled (plan.md, section 14) |
| u : E d → E d, ambient representative | ruled (plan.md, section 14) |
| G : Fin d → Fin d → E d → ℝ, weak gradient | source |
| hu : Integrable u (volume.restrict Ω) | source |
| hG : ∀ i j, Integrable (G i j) (volume.restrict Ω) | source |
| hweak : ∀ φ i j, ∫Ω uᵢ ∂ⱼφ = −∫Ω Gᵢⱼ φ | source |
| φ : SmoothTest d Ω, universally quantified in hweak | source |
| i : Fin d in hG and hweak | source |
| j : Fin d in hG and hweak | source |
| SmoothTest.val : E d → ℝ | source |
| SmoothTest.smooth : ContDiff ℝ ∞ val | source |
| SmoothTest.compact : HasCompactSupport val | source |
| SmoothTest.inside : tsupport val ⊆ Ω | source |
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
| MemBD body: Integrable u (volume.restrict Ω), conclusion conjunct | source |
| MemBD body: deformationVariation Ω u < ⊤, conclusion conjunct | ruled (plan.md, section 14) |

## Source → note → Lean and independent proof

Target: `lean/AnalysisBase/BoundedVariation/DeformationBasic.lean:246`.

The cited sentence on p. 12 really asserts W^{1,1}(Ω)^N ⊆ BD(Ω), with (1.16)
providing the scalar Sobolev definition. Vector integrability in finite-dimensional
Euclidean space is equivalent to componentwise integrability. The universally
quantified G and weak identities give exactly that hypothesis on open Ω, not an
extra condition that already assumes BD. The note uses the explicit weak identities
for arbitrary Ω, and the Lean and challenge conclude MemBD with no lost conjunct.

Independently, weak integration by parts and Cauchy–Schwarz give
variation(u) ≤ ∫ norm(G). Since norm(G) ≤ ∑ᵢⱼ abs(Gᵢⱼ), that integral is finite.
Together with hu this is precisely MemBD, including its L¹ conjunct. This proof
also establishes the advertised arbitrary-set extension under plan.md section 14;
no boundary extension theorem or geometric regularity is needed.

There is no quantitative constant or existential witness in the conclusion.
The theorem does not assert strict inclusion, consistently with Fidelity.
The explanatory reference to strictness and Ornstein is not used as a premise
or claimed as a formal result of this target.

Nonvacuity: u = 0 and G = 0 satisfy the hypotheses on every set. On a unit ball,
u(x) = x and Gᵢⱼ = δᵢⱼ give a nonconstant example with nonzero symmetric gradient.
The weak identities are not circular assumptions of the bound. Integrability of
uᵢ∂ⱼφ and Gᵢⱼφ follows from bounded smooth compactly supported factors, so
neither side of hweak can be manufactured by a nonintegrable integral's zero value.
The square root is applied to a sum of squares, and the only division is by 2.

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
The source inclusion or explicitly identified project consequence is represented
with all its weak-gradient premises and the correct Euclidean/Frobenius convention.
