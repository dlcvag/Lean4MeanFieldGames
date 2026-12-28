# Fidelity comparison: BD-Rigid-Zero-Deformation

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

At (2.10)–(2.11), p. 17, every affine field a + bx with b skew symmetric has zero symmetric distributional derivative. The parameters a and b are arbitrary; the conclusion is exactly zero, with no constant or dependence to choose. This is the forward inclusion of the displayed kernel characterization, not its converse.

No other system's comparison has been read.


## Binders and hypotheses

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ; E d = EuclideanSpace ℝ (Fin d), including d = 0 | ruled (plan.md, section 14) |
| Ω : Set (E d), arbitrary rather than bounded with C¹ boundary | ruled (plan.md, section 14) |
| r : E d → E d | source |
| hr : IsRigidMotion r | source |
| a : E d, existential translation | source |
| B : E d →L[ℝ] E d, existential linear part | source |
| x : E d in skew-adjointness, universally quantified | source |
| y : E d in skew-adjointness, universally quantified | source |
| ∀ x y, inner (B x) y = −inner x (B y) | source |
| x : E d in the representation, universally quantified | source |
| ∀ x, r x = a + B x | source |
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

`lean/AnalysisBase/BoundedVariation/DeformationBasic.lean:335` and its challenge
have the same signature: every rigid r has deformationVariation Ω r = 0.
The note explicitly calls this the easy inclusion of the source's kernel identity;
it does not claim the converse. This disclosed part is allowed by plan.md section 7.

For any a and skew B and any admissible Φ, the integrands rᵢ∂ⱼΦᵢⱼ are continuous
and compactly supported. Their full-space integrals equal their Ω integrals:
the functions vanish off Ω, even when Ω is not open. Integrating by parts gives
PΦ(r) = −∫∑ᵢⱼ BᵢⱼΦᵢⱼ = 0, since interchanging i and j negates the sum.
Taking the supremum proves exactly zero. This independently justifies the arbitrary-set
extension under plan.md section 14, including unbounded Ω where r need not be L¹.
No bounded-domain assumption is being used tacitly.

There is no conclusion witness or constant that could depend on Ω, r or Φ; zero
is absolute. Constant fields and a nonzero planar skew rotation give nonvacuity.
The actual proof establishes term integrability before integration by parts. Hence
absence of a global L¹ assumption is legitimate, not reliance on the junk integral.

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
The disclosed forward kernel implication is correct on every set with the stated
test-based variation, and no integrability or skewness premise is missing.
