# Fredholm-Equal-Nullity: Claude audit

Verdict: PASS. The Lean states Friedman's Theorem 5.2.9 in Friedman's setting: X a Banach space over R or C, T compact, λ ≠ 0. Mathlib's `T.precomp 𝕜` (f ↦ f ∘ T) is Friedman's adjoint T*. The conclusion asserts finite dimensionality of both kernels explicitly, so the `finrank` equality cannot hold vacuously through `finrank = 0` on an infinite-dimensional space.

## Premises from the source (read before the Lean)

Source: Friedman, *Foundations of Modern Analysis* (1982), `literature/books/foundations/Friedman1982.pdf`, Section 5.2, printed pp. 189–193 (PDF pp. 98–100).

- Standing convention: scalars F = R or C (Sec. 4.1, p. 123).
- Section 5.2 standing assumption (p. 189): T is a completely continuous linear operator in a Banach space X, and λ is a nonzero scalar. N_λ = {x : λx − Tx = 0} and N*_λ = {y* : λy* − T*y* = 0}, where T* is the adjoint (T*y*)(x) = y*(Tx) of Section 4.13.
- Lemma 5.2.2: N_λ and N*_λ are finite-dimensional.
- Theorem 5.2.9 (p. 192): N_λ and N*_λ have the same finite dimension. This is restated in Theorem 5.2.10, (5.2.3): dim N_{λI−T} = dim N_{λI−T*} < ∞.

## Note against source

The Statement has 𝕂 ∈ {R, C}, X Banach, T compact, μ ≠ 0. It concludes that both kernels are finite-dimensional with equal dimension. This is Theorem 5.2.9 together with the finiteness of Lemma 5.2.2, writing μ for λ. Nothing is lost.

## Note against Lean

- `(μ • id − T).ker` is N_μ. `(μ • id_{X*} − T.precomp 𝕜).ker` is N*_μ. Mathlib's `ContinuousLinearMap.precomp` is `toFun f := f.comp L` (Mathlib `Topology/Algebra/Module/Spaces/ContinuousLinearMap.lean`), so it is the Banach adjoint, not a Hilbert adjoint.
- The conclusion is `FiniteDimensional ∧ FiniteDimensional ∧ finrank = finrank`, which is "same finite dimension".
- The challenge `CompactComplements.lean` has the identical statement.

## Binders and hypotheses

| Binder or hypothesis | Classification | Where / reason |
|---|---|---|
| `𝕜`, `[RCLike 𝕜]` | standing | F = R or C (Sec. 4.1) |
| `X`, `[NormedAddCommGroup X]`, `[NormedSpace 𝕜 X]` | source | X a normed linear space |
| `[CompleteSpace X]` | source | "Banach space X" (Sec. 5.2 standing assumption) |
| `T : X →L[𝕜] X` | source | bounded linear operator in X |
| `hT : IsCompactOperator ⇑T` | source | completely continuous |
| `μ`, `hμ : μ ≠ 0` | source | λ a nonzero scalar |

## Vacuity, junk values, readability

- Satisfiable: T = 0 and μ = 1 on any Banach space.
- Junk: `Module.finrank` is 0 on infinite-dimensional spaces, but the explicit `FiniteDimensional` conjuncts rule out that reading.
- Readable.

## Constants and witnesses

There are none. It is a pure equality of dimensions.
