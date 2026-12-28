# Fidelity comparison: Yosida-Approximation

Auditor: codex. Date: 2026-11-29.

## Source premises and quantifiers — recorded before reading Lean

Brezis, literature/books/foundations/Brezis2011.pdf, §7.1, printed pp. 181–182 (PDF 196–197). H is a real Hilbert space; A:D(A)⊂H→H is a linear, potentially unbounded operator on a linear domain. Monotonicity means (Av,v)≥0 for every v∈D(A); maximality means for every f∈H there exists u∈D(A) with u+Au=f. Proposition 7.1 gives unique resolvents for each λ>0. The definition is J_λ=(I+λA)^{-1} and A_λ=λ^{-1}(I−J_λ), a bounded linear operator H→H. It is defined for positive λ and maximal monotone A, with no arbitrary fallback. Neither boundedness of A nor D(A)=H is a source premise.

Verdict: PASS

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| H : Type* | typing | Carrier and universe. |
| [NormedAddCommGroup H] | standing | Additive normed structure of the source Hilbert space. |
| [InnerProductSpace ℝ H] | standing | Real inner product, as in Brezis §7.1. |
| A : H →ₗ.[ℝ] H | source | Unbounded linear operator on a subspace, not a bounded everywhere-defined map. |
| A.domain : Submodule ℝ H | source | D(A) is a linear subspace, with no boundedness/closedness premise. |
| A.toFun : A.domain →ₗ[ℝ] H | source | Linearity on the domain; continuity of A is not assumed. |
| Absence of CompleteSpace in the definition | ruled | plan.md section 14: algebraic construction from an existing bounded inverse needs only an inner product space; proof below. |
| lam : ℝ | typing | Total parameter for the operator-valued function; source meaning restricted to lam>0, with totalization explained below. |
| J in monotoneResolvent’s existence test | source | Candidate bounded linear inverse, as in Brezis Proposition 7.1. |
| 0<lam in that test | source | Positive resolvent parameter. |
| u : A.domain in its left-inverse clause | source | Every domain vector. |
| J(u+lam*A(u))=u | source | Left inverse identity. |
| f : H in its right-inverse clause | source | Every target vector. |
| u : A.domain in its right-inverse clause | source | Existence of a domain preimage for that target. |
| J(f)=u | source | Inverse value equals the preimage. |
| u+lam*A(u)=f | source | Right inverse identity. |

## Source against note; note against Lean

Read `lean/AnalysisBase/Spec/Monotone/Linear.lean`, including the whole `monotoneResolvent` body, and the linked definition note `vault/AnalysisBase/Monotone/Monotone-Resolvent.md`. The source concerns unbounded partially defined operators. Lean really uses Mathlib `LinearPMap`, whose fields are `domain : Submodule` and `toFun : domain →ₗ H`; it does not silently assume A bounded or defined everywhere. The table expands these fields even though that bundle is upstream rather than project-defined.

The body of yosidaApprox is exactly lam⁻¹ • (id−monotoneResolvent A lam). The Statement explicitly allows any real lam and mentions the zero-inversion value at lam=0. Crucially, its linked definition of “resolvent” explicitly states the entire fallback: J=0 unless lam>0 and a bounded two-sided inverse exists. Thus the unrestricted expression is a disclosed totalization, not an unconditional assertion that every A has a true inverse. It agrees with Brezis for maximal monotone A on a Hilbert space and lam>0, where Proposition 7.1 supplies the inverse. The Fidelity sentence “This is Brezis” is concise and would be clearer with this distinction repeated locally, but the actual Statement, read with its explicitly linked definition, specifies the convention. No challenge is attached.

## Separate definition judgments

- Body: PASS. Scalar multiple of identity minus resolvent, with the correct inverse scalar and order.
- Carrier/type: PASS. `H →L[ℝ] H` is the appropriate bounded linear output even when A is unbounded. On an incomplete inner product space, whenever a continuous inverse J is present, subtraction and scalar multiplication still give a continuous linear map. In the other branch J=0 and the formula is also a continuous linear map. This independent algebraic check justifies the weaker ambient setting under plan.md section 14; it does not assert inverse existence without completeness.
- Independence of representatives: PASS. A is a partial map with explicit subspace domain, not an equivalence class. Distinct proofs of domain membership give the same subtype element and A-value.
- Characterization: PASS on the source domain, and precisely specified as a totalized extension elsewhere. Given the unique inverse J, the formula uniquely determines A_λ; λA_λv=v−Jv, hence A_λv=A(Jv) when the inverse exists. This is characterization, not mere consistency.
- Arbitrary choice/junk: PASS with disclosed convention. `Classical.choose` selects J only when it exists, and its value is independent of the choice: if J₁,J₂ are inverses and u=J₂f is in D(A), then J₁f=J₁(u+λAu)=u=J₂f. Outside that branch J=0 by the linked Statement, so A_λ=λ⁻¹I (and A_0=0). Those fallback values are arbitrary mathematical conventions, but are specified rather than mistaken for inverses.

## Concrete checks and limits of the claim

On H=ℝ, A=0 with full domain and λ>0 gives J=I and A_λ=0. A=I gives J=(1+λ)⁻¹I and A_λ=(1+λ)⁻¹I, confirming the scalar factor. With A=−I and λ=1 no inverse exists: the totalization gives J=0 and A_1=I, not a genuine Yosida regularization of a maximal monotone operator. This is an explicitly allowed fallback example, not a counterexample to the Statement once its linked resolvent definition is expanded. Positivity of λ alone would not exclude it; maximal monotonicity and completeness are required for the source interpretation and are present in the properties theorem.

No unproved zero-argument proposition is a premise; the inverse existence test is an argument-dependent proposition inside a definition. No integrals or derivatives appear. There are no constants or existential witnesses in the definition’s contract other than the unique inverse implementation witness already addressed. Classical functional-analysis language is adequate, and none of the compact-support, scalar-duality, vector-target or weak-L¹ subsequence traps applies.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` reported no warning for this statement, including no argument-free `Prop` warning. Its exit 1 came from the unrelated missing notes `Box-C1-Poincare-Wirtinger-Top` and `Interval-C1-Poincare-Top`; it also printed five unrelated paper/task status warnings and an aggregate notice of 388 upstream declarations without notes. No other comparison or seeded fixture was read, no build was claimed, and no audit or git write command was run.
