# Fidelity comparison: Hilbert-Schmidt-Expansion

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

Source metadata is empty. Independently reconstruct the mathematical expansion to test: a compact self-adjoint operator on a real or complex Hilbert space admits a spectral expansion in an orthonormal eigenbasis, with zero eigenvectors included if the whole space is expanded. For a general compact non-self-adjoint operator one instead needs a singular-value decomposition. No theorem about arbitrary operators follows just from the name Hilbert–Schmidt.

The note citation (read before its Lean) identifies Friedman, Foundations of Modern Analysis, §6.9, Theorem 6.9.1. I inspected the local scan, PDF page 123, containing printed pp. 238–239. Source premises: Ω is a bounded open subset of R^n; K is measurable, square integrable and Hermitian, with sup_x ∫|K(x,y)|²dy < ∞. The compact self-adjoint integral operator has an orthonormal system indexed by its nonzero eigenvalues, ordered by decreasing modulus (finite or infinite). For every g in L2, f=Ag has coefficients c_m=(f,φ_m), and the series converges absolutely and uniformly to f. The proof bounds tails by a uniform row bound times the l2 tail of coefficients of g. This is stronger and more specific than the initial source-free reconstruction. The printed everywhere identity must be tested separately at exceptional rows, since changing K on a product-null set preserves A but may change a pointwise row integral.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| X | ruled | General measure setting, plan.md section 14; proof sketch below. |
| 𝕜 | typing | Scalar carrier. |
| MeasurableSpace X | ruled | Plan.md section 14 general measure setting. |
| RCLike 𝕜 | source | Real/complex Hilbert-space scalars. |
| μ | ruled | Plan.md section 14; sigma-finite measure-space extension. |
| SigmaFinite μ | ruled | Plan.md section 14; permits product Fubini and kernel construction. |
| K | source | Measurable kernel. |
| hK | source | Square integrability. |
| hK_symm | ruled | Plan.md section 14: AE symmetry suffices for self-adjointness; proof below. |
| hK_sec | source | Every row has genuine finite L2 integral in (6.9.2). |
| hK_bdd | source | Uniform bound (6.9.2). |
| C in hK_bdd | source | One bound for all rows, depends only on K and μ. |
| x in hK_sec and hK_bdd | source | Every point, not merely almost every point. |
| A (let) | source | The integral operator of K. |
| S | source | Finite initial segment or all naturals enumerating nonzero spectrum. |
| lam | source | Nonzero real eigenvalues, ordered by modulus. |
| φ | source | Eigenfunction representatives. |
| hφ | source | Each representative belongs to L2. |
| N | source | Possible finite length. |
| m | source | Arbitrary eigenfunction index. |
| x in eigenvalue equation | source | Every point of X. |
| g | source | Every L2 input, chosen after the spectral family. |
| f (let) | source | Ag. |
| c (let) | source | Inner-product coefficients of f. |
| s : Finset S | source | Unconditional finite partial sums. |
| x in convergence conclusions | source | Uniform convergence over the whole X. |

## Comparison and checks

Verdict: PASS

Source-to-note: the note explicitly discloses both the general-measure extension and the correction from everywhere equality with the integral to AE equality. Its single-row/column counterexample is valid: K=1 when exactly one coordinate is 1/2 on (0,1), otherwise 0, defines the zero operator but gives row integral 1 at x=1/2 for g=1. This is recorded in paper_registry/misprints/Friedman1982.md row 1. That record itself says the source-error finding remains unrecorded; this audit changes no registry file. The mathematical corrected reading is justified below.

Note-to-Lean: all four convergence conclusions, the pointwise eigenvalue equation and its Integrable guard, ordering and nonzero eigenvalues are present. φ is a bare function with MemLp, not an arbitrary quotient representative. The family is chosen before g, so it works for every range element. No challenge is attached, and no build receipt is asserted here.

Independent proof of the section 14 extension: product L2 kernels are limits of finite-rank rectangle kernels, hence give compact operators on arbitrary sigma-finite L2 spaces; symmetry gives self-adjointness. The nonzero eigenvectors are countable even if L2 itself is nonseparable. Choose their representatives φ_m(x)=λ_m⁻¹∫K(x,y)e_m(y)dμ(y). The explicit row L2 premise and λ_m≠0 make this legitimate at every x, and replacing e_m by its AE-equal φ_m gives the pointwise eigenvalue equation. Bessel on the conjugate row gives ∑|λ_mφ_m(x)|²≤C. Cauchy–Schwarz bounds each absolute tail by √max(C,0) times the l2 tail of ⟨e_m,g⟩, uniformly in x. Spectral convergence on the range gives the L2 and AE identities. No separability of the ambient L2 space is needed.

Definition checks for hilbertSchmidtOperator: body PASS (the integral output class), carrier PASS (continuous linear L2→L2 operator), representative independence PASS by Fubini and integral_congr_ae, characterization PASS by the explicit AE formula and the Cauchy–Schwarz bound, arbitrary-choice check PASS (chosen Lp representatives do not affect the operator). Its supporting linear-map fields toFun, map_add and map_smul, and the continuity bound, are proved construction fields, not assumed restrictions. No project-defined hypothesis bundle appears. hK_sec prevents the row bound from being satisfied by junk integrals; Summable and uniform convergence prevent a junk tsum. K=0 yields the empty spectral family legitimately; K=1 on a probability space yields a nonzero rank-one example. Coherence printed no warning or failure for this note.
