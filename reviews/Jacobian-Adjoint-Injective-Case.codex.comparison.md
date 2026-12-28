# Fidelity comparison: Jacobian-Adjoint-Injective-Case

Auditor: codex. Date: 2026-11-23.

## Source premises recorded before Lean

Source checked: Evans--Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), sections 3.2.1, Definition 3.3, Theorem 3.5, Definition 3.4 and Theorem 3.6(i), printed pp. 108--111, in `literature/books/foundations/EvansGariepy2015.pdf`; bibliography key `evansgariepy2015` agrees with this edition. Before reading the note body, challenge, or implementation, I reconstruct: for every linear map L : R^n -> R^m with n <= m, polar decomposition supplies a symmetric endomorphism S of R^n and an orthogonal embedding O : R^n -> R^m with L = O S. Orthogonal means preservation of all inner products and hence O* O = I; S* = S. The Jacobian is |det S|, independent of the permitted polar choices. The conclusion is J(L)^2 = det(L* L). Neither injectivity of L nor positivity/invertibility of S is assumed. For every admitted factorization the elementary identity is det(S)^2 = det(L* L). Real finite-dimensional Euclidean spaces and the Euclidean adjoint are standing conventions. The source's printed claim O O* = I on the larger codomain in Theorem 3.4(vi) is a typo: only O* O = I is used here. No analytic constants occur.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| Universe level `u_1` | typing | Domain universe; no mathematical constraint. |
| Universe level `u_2` | typing | Codomain universe; no mathematical constraint. |
| `E : Type*` | ruled | Abstract real finite-dimensional inner-product domain: plan.md section 14, functional-analysis setting; proof below. |
| `F : Type*` | ruled | Abstract real finite-dimensional inner-product codomain: plan.md section 14; proof below. |
| `[NormedAddCommGroup E]` | standing | Additive/norm structure of the source Euclidean domain. |
| `[InnerProductSpace ℝ E]` | standing | Source real inner product, transported without changing the argument. |
| `[FiniteDimensional ℝ E]` | standing | The domain has finite dimension in the source. |
| `[NormedAddCommGroup F]` | standing | Additive/norm structure of the source Euclidean codomain. |
| `[InnerProductSpace ℝ F]` | standing | Source real inner product. |
| `[FiniteDimensional ℝ F]` | standing | The codomain has finite dimension in the source. |
| `L : E →ₗ[ℝ] F` | source | Arbitrary linear map. |
| `O : E →ₗ[ℝ] F` | ruled | Supplied factorization rather than existence: the owner’s decision in plan.md section 7, “Restricted statements and project lemmas”; the title and Fidelity explicitly delimit the factorization identity. |
| `S : E →ₗ[ℝ] E` | ruled | Supplied symmetric factor: the same section 7 decision. |
| `hO : adjoint O ∘ₗ O = id` | source | Definition 3.3(i) gives orthogonality; this identity is equivalent by the adjoint characterization. |
| `hS : S.IsSymmetric` | source | Symmetry of the polar factor, quantified over every pair of vectors. |
| `hL : L = O ∘ₗ S` | ruled | The supplied-factorization restriction, explicitly disclosed, under the decision in plan.md section 7. |

There are no project-defined structures or bundles in the statement; `LinearMap`, `IsSymmetric`, determinant and adjoint are upstream definitions. The quantified vectors in symmetry and adjoint identities are universally quantified, as in Definition 3.3.

## Source, note, and Lean

The note's current title and Statement accurately state a conditional algebraic identity for a supplied factorization. Its Fidelity distinguishes this from the source's Jacobian for an arbitrary linear map and explicitly says polar-decomposition existence is not formalized here. Thus it qualifies as the transparent restricted/stepping-stone result allowed by plan.md section 7; it must not itself count as the complete polar-existence/Jacobian package. The legacy identifier is not a claim of injectivity or surjectivity of L: the displayed title and statement make no such assumption. The source's dimension ordering follows from injectivity of O, which follows from O*O=I. It is not a missing hypothesis.

The actual challenge and production theorem have the same binders and conclusion as the note. In particular, the order of L and L* is correct for this case, the square is outside the absolute determinant, and S need not be positive definite or invertible.

Independent proof of the permitted abstract statement: Since S is symmetric, S*=S. From L=OS one gets L*L=S O*O S=S². Multiplicativity of the finite-dimensional determinant gives det(L*L)=det(S)²=|det(S)|². This calculation uses no coordinates, so it proves the general finite-dimensional inner-product-space statement admitted by section 14. It also proves independence of |det S| from the supplied polar factors: any two nonnegative absolute determinants with the same square are equal.

## Definitions, nonvacuity, and strength

The determinant is the determinant of a finite-dimensional endomorphism, so no infinite-dimensional default enters. `LinearMap.adjoint` is defined in the inspected upstream file using continuity and completeness supplied by finite dimension; it is characterized by the inner-product identity and is unique. `IsSymmetric` means the stated identity for all vector pairs. These definitions have the correct carriers, are invariant under changing bases, and are independent of arbitrary computational choices. No project quotient or `Classical.choose` witness determines the assertion.

For nonvacuity take E=F=R, O=id and any real scalar multiplication S=L, including S=L=0. Thus rank-deficient maps are included; no purported “injective” or “surjective” assumption excludes them. Zero-dimensional spaces also satisfy the identity with the usual empty determinant 1. There are no integrals, derivatives, divisions or variable numerical constants. The result is universal over every admissible O,S, not an existential choice whose value could hide dependence on L. Its notation is standard, and the known support, scalar-duality, vector-target and L¹ weak-compactness traps are inapplicable.

## Mechanical warnings and scope of check

The parent auditor ran `python3 tools/mfg.py coherence` read-only on this checkout. It emitted no warning for this declaration and no nullary-`Prop` warning for its statement closure. The command's nonzero result was an unrelated stale generated book; unrelated open-task/upstream-coverage warnings do not supply hypotheses here. I inspected the cited source, note, challenge, implementation signature and relevant upstream definitions. This is a fidelity audit, not a fresh kernel replay. I did not read another comparison, run an audit-recording command, or change the statement.

Verdict: PASS

The current note honestly states the supplied-factorization identity; its finite-dimensional generalization is justified by the displayed proof, and its challenge and Lean theorem express it faithfully.
