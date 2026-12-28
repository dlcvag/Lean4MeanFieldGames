# Fidelity comparison: BD-Sobolev-Symmetric-Bound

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

Page 12, after (1.15), states W^{1,1}(Ω)^N ⊆ BD(Ω), and (1.16) defines scalar W^{1,1} by integrability of the function and all weak first derivatives. Thus u and every component Gᵢⱼ = ∂ⱼuᵢ are integrable, and the weak identity holds for every test φ. The cited page does not print a sharp Frobenius variation estimate. Such an estimate must be assessed as a project consequence with unit constant, not attributed to (1.4).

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

## Source → note → Lean and independent proof

Target: `lean/AnalysisBase/BoundedVariation/DeformationBasic.lean:186`.

The note labels this a project lemma and accurately says that p. 12 prints the
Sobolev inclusion, not the displayed estimate. With the linked Frobenius convention,
its formula, indices and hypotheses match the Lean and challenge exactly.

For each Φ, componentwise weak integration by parts gives
PΦ(u) = −∫ G:Φ = −∫ sym(G):Φ. All these integrals exist: u and G are L¹,
and Φ and its derivatives are bounded. Frobenius Cauchy–Schwarz and the unit
bound give PΦ(u) ≤ ∫ norm(sym G). The right-hand side is nonnegative, so the
same bound holds for ofReal(PΦ(u)); take the supremum. Moreover
norm(sym G) ≤ norm(G) ≤ ∑ᵢⱼ abs(Gᵢⱼ), so this extended integral is finite.
This proves the arbitrary-set extension directly, without a boundary or openness
hypothesis; “weak gradient” on nonopen sets means the explicitly given identity,
not an assertion of a classical Sobolev-space theory on such sets.

The constant is exactly 1, independent of d, Ω, u and the supplied G. There is
no selected gradient witness in the conclusion. The estimate holds for every G
satisfying the weak identity. The reverse inequality is explicitly not claimed;
this is an approved kind of project consequence under plan.md section 7.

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
