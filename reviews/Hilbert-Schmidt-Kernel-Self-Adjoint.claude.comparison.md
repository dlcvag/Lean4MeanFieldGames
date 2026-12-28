# Hilbert-Schmidt-Kernel-Self-Adjoint: Claude's comparison

Verdict: PASS. Friedman (1982), §6.9, printed p. 238, says that `A` is self-adjoint exactly when `K(x, y) = conj K(y, x)`. The note and the Lean state this for an `L²` kernel on a σ-finite measure space, with the symmetry read `(μ × μ)`-almost everywhere. That is the only meaningful reading for an `L²` kernel, since kernels equal almost everywhere give the same operator. The statement is true (sketch below), the generalization is one section 14 allows, and the note says what the source covers. There is no challenge, so the note is compared with the Lean alone.

## Premises from the source, written before reading the Lean

**Friedman (1982), §6.9, printed p. 238.** I read it from the page image of PDF page 123.
- `Ω ⊂ Rⁿ` is bounded and open. `K(x, y)` is measurable on `Ω × Ω` with `∫∫|K|² < ∞`, and `A g(x) = ∫_Ω K(x, y) g(y) dy` on `L²(Ω)`. Chapter 6 works in complex Hilbert space.
- "It is easily verified that A is self-adjoint if and only if the kernel K(x, y) is symmetric — that is, K(x, y) = conj K(y, x)."
- `K` is an element of `L²(Ω × Ω)`, and the operator depends only on its class, so "symmetric" must be read almost everywhere.

## Comparison

**The definition used.** It is `hilbertSchmidtOperator`, which I checked in the comparison for Hilbert-Schmidt-Kernel-Compact. It is the `L²` class of `x ↦ ∫ K(x, y) f(y) dμ(y)`, with junk integrals only on a null set, and it is well defined on classes.

**Source against note.** The note says that for σ-finite `(X, μ)`, `𝕂 ∈ {ℝ, ℂ}` and `K ∈ L²(μ × μ)`, `T` is self-adjoint exactly when `K(x, y) = conj K(y, x)` for `(μ × μ)`-almost every `(x, y)`. The note says plainly that the statement is modulo null sets. It generalizes from bounded `Ω` with Lebesgue measure.

**Note against Lean.**
- The Lean is `IsSelfAdjoint (hilbertSchmidtOperator μ μ K hK) ↔ K =ᵐ[μ.prod μ] fun p => conj (K p.swap)`.
- `IsSelfAdjoint` on `Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ` means `star T = T`. Here `star` is the Hilbert-space adjoint (`ContinuousLinearMap.star_eq_adjoint`), which exists because `Lp 𝕜 2 μ` is a complete inner product space.
- `fun p => conj (K p.swap)` evaluated at `(x, y)` is `conj K(y, x)`.

This matches the note, and over `ℝ` the conjugation is the identity.

**Proof sketch of the generalization (for the `ruled` rows).**
1. By Fubini on `μ × μ`, which needs σ-finiteness, `⟨T f, g⟩ = ∫∫ K(x, y) f(y) conj g(x) = ⟨f, T_{K*} g⟩` with `K*(x, y) = conj K(y, x)`, and `K* ∈ L²`. So `T* = T_{K*}`.
2. The map `K ↦ T_K` is injective on `L²(μ × μ)` classes. If `T_K = 0`, then `∫∫ K 1_A(x) 1_B(y) = 0` for all finite-measure `A` and `B`. Products of such sets generate the product σ-algebra and are closed under intersection, so `K = 0` almost everywhere, using σ-finiteness again.
3. Hence `T = T*` exactly when `K = K*` almost everywhere.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `X`, `[MeasurableSpace X]`, `μ`, `[SigmaFinite μ]` | ruled | plan.md section 14 (measure theory with general measures and the hypotheses actually needed). It generalizes Friedman's bounded open `Ω ⊂ Rⁿ` with Lebesgue measure. σ-finiteness is used for Fubini and for uniqueness of the kernel, by the sketch above. |
| `𝕜`, `[RCLike 𝕜]` | ruled | plan.md section 14 (scalars only as used). Friedman's scalars are complex, the real case is identical, and in it `conj` is the identity. |
| `K : X × X → 𝕜` | source | The kernel. |
| `hK : MemLp K 2 (μ.prod μ)` | source | "measurable … ∫∫ K² (squared modulus) < ∞". |
| the symmetry, read a.e. (the right side of the iff) | source | "K(x, y) = conj K(y, x)", read on `L²` classes, the only reading under which the equivalence is true. |

**Vacuity.** Both sides are satisfiable: `K = 0`, or `K(x, y) = a(x) conj a(y)` with `a ∈ L²`, makes both true, and an asymmetric indicator `1_{A×B}` with `A ≠ B` makes both false. Junk integrals occur only on a null set.

**Constants and witnesses.** None.

**Readability.** Every hypothesis can be stated in standard mathematical language.

**Weak target.** No: both directions of the source's equivalence are stated.
