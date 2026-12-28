# Claude audit of Torus-Sobolev-Periodic-Cube-Representatives

Auditor: claude (Anthropic family), 4 December 2026. Note authored by antigravity. Audited on `main` at 46e0035d.

## Premises (source first)

No printed source: tagged `project-lemma`, and the Fidelity section says plainly that no source prints it and that it is the converse of Cube-To-Torus-Sobolev-Element. Premises are the note's: d ∈ N, 1 ≤ p ≤ ∞, U ∈ W^{1,p}(T^d). Claim: there are measurable, Z^d-periodic u : R^d → R and Du : R^d → R^d with u, (Du)_i ∈ L^p of the half-open unit cube, (Du)_i ∈ L^1 there, the periodic weak-derivative identity on the cube, and value and gradient of U equal a.e. to the transfers of u and (Du)_i.

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ`, `p : ENNReal`, `Fact (1 ≤ p)` | source (the note's 1 ≤ p ≤ ∞) |
| `U : W1p d p` | source |
| conclusion: `Measurable u`, `Measurable Du` | source |
| conclusion: periodicity of u and Du under Z^d | source |
| conclusion: `MemLp u p`, `MemLp (Du · i) p`, `MemLp (Du · i) 1` on the cube | source |
| conclusion: the cube weak-derivative identity for every smooth periodic φ | source |
| conclusion: `value U` and `gradient i U` equal a.e. the transfers of u and (Du)_i | source |

## Proof sketch (project lemma)

Choose measurable representatives v of `value U` and w_i of `gradient i U` on T^d (every L^p class has one). Put u = v ∘ q and (Du)_i = w_i ∘ q, with q : R^d → T^d the quotient map: measurable and Z^d-periodic because q is. The transfer reads u at the cell section s, and q ∘ s = id, so the transfer of u is v, equal a.e. to `value U`; likewise for Du. The transfer is measure-preserving from the cell, so u and (Du)_i are in L^p of the cube, and in L^1 since p ≥ 1 on a cube of measure 1. Membership of U in the weak-gradient graph is the torus weak-derivative identity, which by the companion equivalence is the cube identity. True, for p = ∞ too.

## Definitions

As in the companion notes: `W1p`, `value`, `gradient`, `torusMeasure`, `cubeToTorus` read as their docstrings say.

## Vacuity, junk values, traps

Not vacuous: `W1p d p` is non-trivial (constants are in it), and the conclusion is existential with genuine content (measurability and periodicity everywhere, not a.e.). Integrals are of integrable functions. No zero-argument `Prop` in the closure.

Verdict: PASS
