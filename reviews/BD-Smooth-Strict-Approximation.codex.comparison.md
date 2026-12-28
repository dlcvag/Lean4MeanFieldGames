# Fidelity audit: BD-Smooth-Strict-Approximation

## Source reconstruction (written before reading the Lean)

I first inspected the source PDF, using the note metadata/citation locators only to
find it. No other auditor's comparison was consulted. Temam and Strang,
*Functions of bounded deformation*, `literature/papers/TemamStrang1980/TemamStrang1980.pdf`,
printed p. 9, fixes an open bounded set Ω in R^N, with C¹ boundary a manifold
and Ω locally on one side. N is arbitrary (applications N = 2, 3).
Fields are R^N-valued, identified almost everywhere; BD means L¹ fields whose
symmetrized distributional derivatives εᵢⱼ = (∂ⱼuᵢ + ∂ᵢuⱼ)/2 are finite measures.
The paper uses the sum of component measure norms.

On p. 14 the paper regularizes a compactly supported v in BD(R^N) by smooth
compactly supported functions, with L¹ convergence and convergence of each
component's total strain. On p. 17 it regularizes locally and passes on subdomains
whose boundary has zero strain measure. Neither passage prints a global strict
approximation theorem on an arbitrary open Ω. Such a theorem would quantify over
each u in BD(Ω) and produce smooth fields on Ω converging in L¹ with convergence
of the chosen tensor total variation; no compact support inside Ω is generally
possible if u has nonzero boundary trace. The cited Anzellotti-Giaquinta paper
is absent from the supplied literature, so this is a source gap to examine,
not evidence that the general theorem is false.

Verdict: PASS

The note and `Challenges/AnalysisBase/BoundedVariation/DeformationStructure.lean:42`
state genuine strict smooth density on every open set. The claim extends beyond
the passages in the local Temam-Strang PDF, as the note acknowledges; the
partition argument below verifies it under plan.md section 14. Evans-Gariepy,
revised edition, Theorem 5.3, printed pp. 199-200, is correctly cited as the BV
analogue, not as a BD theorem.

Supplementary source check, after the initial reconstruction: Babadjian,
[Traces of functions of bounded deformation](https://arxiv.org/pdf/1308.5497),
section 2.4, p. 5, states this open-set strict density and attributes it to
Anzellotti-Giaquinta, Theorem 1.3. This confirms the attribution without claiming
the absent original paper was inspected.


## Binder and hypothesis table

The rows include the conclusion witnesses and the fields of every project-defined
bundle in the statement closure. Local evaluation variables are listed explicitly.

| Binder or hypothesis | Classification |
|---|---|
| Dimension `d : ℕ` (or `d = n+1`), Euclidean coordinates `Fin d` | standing |
| Domain `Ω : Set (E d)` | source |
| `hΩ : IsOpen Ω` | standing |
| Field `u : E d → E d` | source |
| `hu : MemBD Ω u` | source |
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
| Approximation sequence `v : ℕ → E d → E d` | source |
| Sequence index `n : ℕ` | typing |
| Each `MemBD Ω (v n)` | source |
| Each `ContDiffOn ℝ ∞ (v n) Ω` | ruled (plan.md, section 14) |
| L¹ convergence to u | source |
| Convergence of Frobenius total deformations | ruled (plan.md, section 14) |

## Source against note; proof of the allowed generalization

Fix δ>0. Choose a locally finite smooth partition ζⱼ of Ω with relatively
compact supports, and choose mollifier scales εⱼ so that the enlarged supports
remain locally finite and inside Ω. Put v=Σⱼ ρ_{εⱼ}*(ζⱼu), extending each
piece by zero before convolution. Make the L¹ approximation error and each
commutator error less than δ2^{-j}. The product rule is
E(ζⱼu)=ζⱼEu+u⊙∇ζⱼ. Since Σⱼ∇ζⱼ=0, the latter terms cancel before
mollification, and their mollified sum has L¹ norm at most δ after this choice
of scales. The first terms have total Frobenius norm at most
Σⱼ∫ζⱼ d|Eu|=|Eu|(Ω). Hence ||v-u||₁<δ and |Ev|(Ω)≤|Eu|(Ω)+δ.
The locally finite sum is smooth on Ω, integrable, and has finite deformation.
With δ→0, lower semicontinuity yields convergence of the total variation.
This argument uses the actual Frobenius norm, not an invalid inference from
componentwise norm equivalence. It works on unbounded or disconnected open sets.
The zero-dimensional and empty-domain cases admit v=u (or the zero restriction).

## Note against Lean; witnesses and strength

The sequence may depend on Ω and u and on the chosen cover and mollifier scales;
no uniform approximation rate is promised by source or target. `ContDiffOn`
means smooth on Ω. Arbitrary values outside Ω are permitted, which realizes
functions intrinsically defined on Ω without imposing boundary smoothness.
The sequence is not required to have compact support inside Ω: on (0,1),
a nonzero constant cannot have strictly converging interior-compact approximants,
since those would have a nonvanishing boundary-layer variation. The Lean target
avoids precisely that trap. It also does not ask for convergence of the
variation of vₙ-u, which is much stronger and generally false.

ENNReal convergence is to the finite value guaranteed by `hu`; eLpNorm is
finite on all differences because both functions are integrable. No escape to
infinity or junk real coercion is possible. All key conclusions, including
membership of every approximant in BD, are present. Definition checks on body,
carrier, representative independence and absence of arbitrary choice pass;
the distributional characterization follows by extending the bounded
symmetric-test functional to C₀ and applying finite-dimensional Riesz
representation. Scalar component tests then identify its measure with Eu.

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
