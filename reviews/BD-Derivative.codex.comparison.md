# Fidelity comparison: BD-Derivative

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

At (1.2), Definition 1.1 and its following equivalence, p. 9, each component of the symmetric distributional derivative is a finite measure on Ω. For every i,j and every φ ∈ C_c^∞(Ω), its pairing is −1/2 times the integral of uᵢ∂ⱼφ + uⱼ∂ᵢφ. There is no free normalization, representative selection, or prescribed density; singular measures are allowed. Representing measures on ambient space requires zero total variation off Ω and must retain the L¹ hypothesis for the intended BD interpretation.

No other system's comparison has been read.


## Binders and hypotheses

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ; E d = EuclideanSpace ℝ (Fin d), including d = 0 | ruled (plan.md, section 14) |
| Ω : Set (E d), arbitrary rather than bounded with C¹ boundary | ruled (plan.md, section 14) |
| u : E d → E d, ambient representative | ruled (plan.md, section 14) |
| ε : Fin d → Fin d → SignedMeasure (E d) | ruled (plan.md, section 14) |
| Integrable u (volume.restrict Ω) | source |
| ∀ i j, ε i j = ε j i | source |
| ∀ i j, (ε i j).variation univ < ⊤ | source |
| ∀ i j, (ε i j).variation Ωᶜ = 0 | ruled (plan.md, section 14) |
| φ : SmoothTest d Ω, universally quantified | source |
| i : Fin d, universally quantified in measure clauses | source |
| j : Fin d, universally quantified in measure clauses | source |
| (ε i j).Integrable φ.val for every φ,i,j | source |
| ∫Ω (uᵢ ∂ⱼφ + uⱼ ∂ᵢφ)/2 = −∫ φ dεᵢⱼ | source |
| x : E d under the integrals | typing |
| SmoothTest.val : E d → ℝ | source |
| SmoothTest.smooth : ContDiff ℝ ∞ val | source |
| SmoothTest.compact : HasCompactSupport val | source |
| SmoothTest.inside : tsupport val ⊆ Ω | source |
| SmoothTest.mk / rec / casesOn: d and Ω parameters | typing |
| SmoothTest.val: self : SmoothTest d Ω | typing |
| SmoothTest.ctorIdx: test argument : SmoothTest d Ω | typing |
| SmoothTest.rec / casesOn: universe u | typing |
| SmoothTest.rec / casesOn: motive : SmoothTest d Ω → Sort u | typing |
| SmoothTest.rec / casesOn: t : SmoothTest d Ω | typing |
| SmoothTest.rec / casesOn: mk branch, universally over val, smooth, compact, inside (the four rows above) | typing |
| SmoothTest.noConfusionType: universe u | typing |
| SmoothTest.noConfusionType: P : Sort u | typing |
| SmoothTest.noConfusionType: d : ℕ | typing |
| SmoothTest.noConfusionType: Ω : Set (E d) | typing |
| SmoothTest.noConfusionType: t : SmoothTest d Ω | typing |
| SmoothTest.noConfusionType: d′ : ℕ | typing |
| SmoothTest.noConfusionType: Ω′ : Set (E d′) | typing |
| SmoothTest.noConfusionType: t′ : SmoothTest d′ Ω′ | typing |
| SmoothTest.mk.inj / injEq: val′ : E d → ℝ | typing |
| SmoothTest.mk.inj / injEq: smooth′ : ContDiff ℝ ∞ val′ | typing |
| SmoothTest.mk.inj / injEq: compact′ : HasCompactSupport val′ | typing |
| SmoothTest.mk.inj / injEq: inside′ : tsupport val′ ⊆ Ω | typing |
| SmoothTest.mk.inj: equality of the two constructed tests | typing |
| SmoothTest.mk.sizeOf_spec: d, Ω, val, smooth, compact, inside (same binders as mk above) | typing |

## Source → note → Lean

`HasBDDerivative`, `lean/AnalysisBase/Spec/BoundedVariation/Deformation.lean:82`,
contains exactly the displayed L¹ condition, symmetry, finite total variations,
zero variation outside Ω, test integrability and signed pairing identity. The
minus sign and division by 2 match (1.2). `SmoothTest` at line 72 contains exactly
its four listed fields. The cached exported signatures of all eleven requested
names were inspected, including the recursor, constructor injectivity, size and
no-confusion machinery. Their additional arguments are dependent-type plumbing,
not analytic hypotheses. Proof fields introduce no selected test or hidden axiom.

On open Ω, finite signed measures on Ω extend by zero to ambient space and give
exactly these measures. Conversely restrict such an ε to Ω. Smooth tests determine
finite signed Radon measures there; Euclidean finite Borel measures have the
required regularity. For integrable u, the distributional identity determines
ε uniquely on Ω, and the complement clause determines it outside. Thus the
encoding characterizes the intended symmetric gradient, not just a sufficient
condition. Neither boundedness nor C¹ boundary is needed for this argument, as
allowed by the Euclidean setting in plan.md section 14. The predicate can also be
formed on arbitrary sets, but the note makes no existence/uniqueness assertion
there. For example Ω = {0} in dimension one admits u = 0 with ε₁₁ = δ₀:
every smooth test supported there is zero. This is a boundary of the general
predicate's interpretation, not a uniqueness theorem disguised in the target.

The L¹ assumption implies integrability of both terms on the left: coordinate
projections preserve L¹, and smooth compactly supported test derivatives are
bounded. Right-hand integrability is explicitly required (and follows from bounded
tests and finite variation). There is therefore no junk-integral loophole. No
representative of a signed density is selected, so singular strain measures remain
admissible. For instance a scalar step on (−1,1) has derivative δ₀, as required.

## Definition verdicts

- Body: PASS. Correct symmetric distributional pairing, sign, normalization and
  support convention; SmoothTest has all and only the smooth-test data.
- Carrier/type: PASS. Ambient vector representatives and finite signed component
  measures encode the source's objects on open Ω by restriction and extension.
- Representatives: PASS. Replacing u almost everywhere on Ω preserves integrability
  and every left pairing. Test functions are actual smooth functions; equality
  of such functions also identifies their proof fields by proof irrelevance.
- Characterization: PASS on the source's open setting, by the distributional identity
  and determination of measures; arbitrary-set usage has exactly the weaker
  test-based meaning stated above. Existence is not asserted or assumed here.
- Arbitrary choice: PASS. No choice operator, derivative at a nonsmooth test, zero
  denominator, or nonintegrable signed integral supplies the definition.

Nonvacuity: u = 0 and ε = 0 work on every Ω; the source file proves
`AnalysisBase.BoundedVariation.hasBDDerivative_zero`. The Behaviour paragraph
incorrectly inserts `DeformationBasic` into that declaration's namespace (it is the
module name). This locator typo does not alter the definition or its witness.
The definition is readable and contains no scalar-duality or weak-compactness claim.

## Mechanical checks and scope

`mfg.py coherence` completed with 1088 notes and 0 problems. It printed no
argument-free Prop warning for this statement. It also reported a global backlog
of 426 upstream declarations without notes; that documentation count is not an
extra mathematical premise. No other system's comparison or audit fixture was read.
This is a fidelity audit of the source, note, definitions and signatures; no new build
or audit record was made. The six requested theorem signatures were checked directly
against `Challenges/AnalysisBase/BoundedVariation/DeformationBasic.lean` and agree.

Verdict: PASS
The L¹ and support clauses, symmetric signed-measure pairing and full smooth-test
bundle faithfully encode the source definition on its intended open domains.
