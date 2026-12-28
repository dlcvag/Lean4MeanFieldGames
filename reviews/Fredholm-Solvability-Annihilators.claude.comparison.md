# Fredholm-Solvability-Annihilators: Claude audit

Verdict: PASS. The Lean states both parts of Friedman's Theorem 5.2.4 in Friedman's setting: X Banach over R or C, T compact, λ ≠ 0. The annihilators are Mathlib's `Submodule.orthogonalBilin` for the evaluation pairing and its flip. Unfolded, they are exactly {x : f(x) = 0 ∀ f ∈ N*} ⊆ X and {g : g(x) = 0 ∀ x ∈ N} ⊆ X*.

## Premises from the source (read before the Lean)

Source: Friedman, *Foundations of Modern Analysis* (1982), `literature/books/foundations/Friedman1982.pdf`, printed pp. 189–190 (PDF pp. 98–99), with the summary Theorem 5.2.10 on p. 193.

- Standing convention: scalars R or C (Sec. 4.1, p. 123).
- Section 5.2 standing assumption: X Banach, T completely continuous, λ ≠ 0. R_λ = range(λI − T) ⊆ X, R*_λ = range(λI − T*) ⊆ X*, and N_λ and N*_λ are the kernels.
- Theorem 5.2.4 (p. 190): (a) R_λ = N*_λ^⊥, so λx − Tx = y has a solution iff y lies in the orthogonal complement of N*_λ. (b) R*_λ = N_λ^⊥, so λy* − T*y* = x* has a solution iff x* lies in the orthogonal complement of N_λ. The orthogonal complements are the annihilators of Section 4.13: in X for a subset of X*, and in X* for a subset of X.

## Note against source

The Statement gives both identities, with annihilators written out explicitly as sets, and μ for λ. This matches the source.

## Note against Lean

- `orthogonalBilin N B = {y | ∀ x ∈ N, B x y = 0}` (Mathlib `SesquilinearForm/Orthogonal.lean`, line 48).
- First conjunct: B = `topDualPairing 𝕜 X : X* →ₗ X →ₗ 𝕜`, B f x = f x, and N = ker(μ − T*) ⊆ X*. This gives {x ∈ X : f x = 0 ∀ f ∈ N*}, which is part (a).
- Second conjunct: B = `(topDualPairing 𝕜 X).flip`, B x g = g x, and N = ker(μ − T) ⊆ X. This gives {g ∈ X* : g x = 0 ∀ x ∈ N}, which is part (b).
- `T.precomp 𝕜` is f ↦ f ∘ T, the Banach adjoint.
- The ranges are `LinearMap.range` of the coerced operators, which are the algebraic ranges, as Friedman means.
- The challenge has the identical statement.

## Binders and hypotheses

| Binder or hypothesis | Classification | Where / reason |
|---|---|---|
| `𝕜`, `[RCLike 𝕜]` | standing | F = R or C |
| `X`, `[NormedAddCommGroup X]`, `[NormedSpace 𝕜 X]` | source | normed linear space |
| `[CompleteSpace X]` | source | Banach (Sec. 5.2 standing assumption) |
| `T : X →L[𝕜] X` | source | bounded operator |
| `hT : IsCompactOperator ⇑T` | source | completely continuous |
| `μ`, `hμ : μ ≠ 0` | source | λ ≠ 0 |

## Vacuity, junk values, readability

- Satisfiable: T = 0 and μ = 1, where both sides are X and X* respectively.
- No junk values.
- Readable once `orthogonalBilin` is unfolded, and the note does this.

## Constants and witnesses

There are none. These are set equalities.
