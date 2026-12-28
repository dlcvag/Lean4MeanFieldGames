# Fidelity audit: BD-Derivative-Representation

## Source reconstruction (written before reading the Lean)

I first inspected the source PDF, using the note metadata/citation locators only to
find it. No other auditor's comparison was consulted. Temam and Strang,
*Functions of bounded deformation*, `literature/papers/TemamStrang1980/TemamStrang1980.pdf`,
printed p. 9, fixes an open bounded set Ω in R^N, with C¹ boundary a manifold
and Ω locally on one side. N is arbitrary (applications N = 2, 3).
Fields are R^N-valued, identified almost everywhere; BD means L¹ fields whose
symmetrized distributional derivatives εᵢⱼ = (∂ⱼuᵢ + ∂ᵢuⱼ)/2 are finite measures.
The paper uses the sum of component measure norms.

The remark after Definition 1.1, p. 9, quantifies over every u in L¹(Ω;R^N):
all directional strains are finite measures if and only if every εᵢⱼ is a finite
measure. Each measure is determined distributionally on Ω, for all compactly
supported smooth scalar tests; no derivative bound is a premise. The dual-supremum
characterization is a derived formulation, not a separately printed theorem.
The local distribution/Riesz argument does not need the paper's boundary regularity.

Verdict: PASS

The equivalence is the correct Riesz-representation formulation of BD. The note
and `Challenges/AnalysisBase/BoundedVariation/DeformationStructure.lean:28`
agree, including global integrability on Ω, symmetric finite measures and no
mass outside Ω. Removing boundedness and C¹ regularity is a legitimate open-set
generalization under plan.md section 14, justified below; it does not add premises.
The cited p. 9 passage and proposed bibliography entry were checked. The challenge
module's reference to Temam's unavailable book is not independently verified.


## Binder and hypothesis table

The rows include the conclusion witnesses and the fields of every project-defined
bundle in the statement closure. Local evaluation variables are listed explicitly.

| Binder or hypothesis | Classification |
|---|---|
| Dimension `d : ℕ` (or `d = n+1`), Euclidean coordinates `Fin d` | standing |
| Domain `Ω : Set (E d)` | source |
| `hΩ : IsOpen Ω` | standing |
| Field `u : E d → E d` | source |
| Left-hand predicate `MemBD Ω u` | source |
| `MemBD` integrability conjunct | source |
| `MemBD` finite-deformation conjunct | source |
| `Φ : SymUnitTensorField d Ω` in the variational supremum | ruled (plan.md, section 14) |
| `SymUnitTensorField.val` | typing |
| `SymUnitTensorField.smooth` | source |
| `SymUnitTensorField.compact` | source |
| `SymUnitTensorField.inside : tsupport (val i j) ⊆ Ω` | source |
| `SymUnitTensorField.symm` | source |
| `SymUnitTensorField.bound` (Frobenius unit ball) | ruled (plan.md, section 14) |
| Tensor row index `i : Fin d` | typing |
| Tensor column index `j : Fin d` | typing |
| Evaluation point `x : E d` in the tensor bound and pairings | typing |
| `coordDeriv` scalar function `f : E d → ℝ` | typing |
| `coordDeriv` direction `i : Fin d` | typing |
| `coordDeriv` evaluation point `x : E d` | typing |
| `coordDeriv` evaluation variable `y` inside `fderiv` | typing |
| Derivative family `ε : Fin d → Fin d → SignedMeasure (E d)` | source |
| `HasBDDerivative` integrability of `u` | source |
| `HasBDDerivative` symmetry of `ε` | source |
| `HasBDDerivative` finite total variation of each component | source |
| `HasBDDerivative` zero variation on `Ωᶜ` | typing |
| `φ : SmoothTest d Ω` universally quantified in `HasBDDerivative` | source |
| `SmoothTest.val` | typing |
| `SmoothTest.smooth` | source |
| `SmoothTest.compact` | source |
| `SmoothTest.inside : tsupport val ⊆ Ω` | source |
| Derivative component index `i : Fin d` | typing |
| Derivative component index `j : Fin d` | typing |
| `HasBDDerivative` integrability of each scalar test against `ε i j` | source |
| `HasBDDerivative` distributional identity, with sign minus and factor 1/2 | source |
| Evaluation point `x` in both integrals of the derivative identity | typing |

## Source against note; proof of the allowed generalization

For integrable u, let L(Φ)=∫Ω Σᵢⱼ uᵢ ∂ⱼΦᵢⱼ. Finite supremum, admissibility of
-Φ and scaling imply |L(Φ)| ≤ V ||Φ||∞ for every smooth compactly supported
symmetric tensor Φ. Such fields are dense in C₀(Ω;Sym_d). Extend L continuously,
then apply Riesz representation in this finite-dimensional real target and
change sign to obtain M=Eu. Coordinate measures are finite Radon signed
measures, symmetric, and extend by zero to the ambient Euclidean space.
Testing on diagonal tensors and the symmetric (i,j) pair gives exactly
∫Ω (uᵢ∂ⱼφ+uⱼ∂ᵢφ)/2 = -∫φ dMᵢⱼ. This uses no boundary regularity or
boundedness. Conversely, the component identities sum to the tensor identity,
and each |Φᵢⱼ|≤1 yields V≤Σᵢⱼ|Mᵢⱼ|(Ω)<∞. For d=0 all tensor components
are absent, the target vector space is zero, and the equivalence remains true.

This also justifies the table's ruled variational formulation and Frobenius norm.
It is a real equivalence, not just one implication or a theorem assuming the
representation it seeks. Its measure witnesses depend on Ω and u and are
unique after extension by zero. There is no hidden uniform constant.

## Note against Lean and derivative-definition checks

`HasBDDerivative` explicitly includes integrability of u; its omission from the
outer theorem binders is therefore correct. `SignedMeasure` is already finite,
and the additional variation bound is redundant rather than a restriction.
All Borel finite measures on Euclidean space are Radon. For the right side,
`SmoothTest` has the correct compact interior support; the signed/vector
integral is explicitly required to be integrable. Its completeness fallback
cannot occur because the integral is real-valued. The support condition is
on variation on Ωᶜ, so it excludes cancelling positive and negative exterior
mass. The factor 1/2 and the sign correctly encode the symmetric gradient.

The subsidiary definitions pass on body, carrier, a.e.-representative invariance,
characterization (by the preceding proof), and absence of arbitrary choices.
On Ω=∅, u is zero as an L¹ class and ε=0 works. On nonempty open Ω, u=0 and
εᵢⱼ=0 are explicit mathematical witnesses. General ambient representatives
serve the library's distributional interface and do not weaken the conclusion.

## Definitions, junk values, and known traps

`E d` is genuinely Euclidean space, not a function space with the supremum norm.
In `lean/AnalysisBase/Spec/BoundedVariation/Deformation.lean`, the tests are
symmetric smooth tensors with compact support AND `tsupport ⊆ Ω`. Thus they
are genuine interior test fields. Negating a test is admissible; consequently
`ENNReal.ofReal` in the supremum does not discard the negative half of a
distributional bound. There is no assumption of the desired theorem inside a
bundle. The Frobenius convention gives the usual symmetric-tensor variation:
for a symmetric matrix measure M, its Frobenius variation and the sum of
component variations satisfy |M|F ≤ Σᵢⱼ|Mᵢⱼ| ≤ d |M|F. This follows pointwise
from the Euclidean and entrywise ℓ¹ norms, then by a dominating positive measure.
It preserves finiteness, zero sets and bounded families; it is not a claim that
equivalent norms automatically preserve strict convergence.

Every use of `coordDeriv` here differentiates a smooth scalar test; the zero
fallback of `fderiv` is never used as a derivative of the BD field itself.
Integrability of u and bounded test derivatives give genuine Lebesgue integrals.
The definitions are invariant under Lebesgue-a.e. changes of u on Ω; values
outside Ω are immaterial. No `Classical.choose` occurs in these specification
bodies. The test class contains zero and the zero field satisfies the substantive
BD premises, so the assertions are not driven by inconsistent hypotheses.
The targets are finite-dimensional real vector statements, use neither a false
identification of the dual of L∞ with L¹ nor weak compactness from L¹ boundedness.
There is no variable denominator or inverse that can silently become zero.

## Mechanical checks and audit scope

`mfg.py coherence` completed with 1088 notes and zero problems. It printed no
warning for this statement and no argument-free Prop warning in its closure.
The only BD-related warning concerned the separate proved lower-semicontinuity
note's lapsed task; that is a task-status issue, not a hypothesis of this target.
The exported declaration closure was also inspected for additional local
predicates and bundles. The theorem remains a challenge with `sorry`; this
comparison audits its meaning, not a completed proof or a kernel replay.
No other auditor's comparison was read and no audit record was written.

Form validation: `mfg.py audit-form` accepted this comparison, including its
verdict line and binder table.
