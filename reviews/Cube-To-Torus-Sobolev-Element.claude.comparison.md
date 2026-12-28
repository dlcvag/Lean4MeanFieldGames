# Claude audit of Cube-To-Torus-Sobolev-Element

Auditor: claude (Anthropic family), 4 December 2026. Note authored by antigravity. Audited on `main` at 46e0035d.

## Premises (source first)

No printed source: tagged `project-lemma`, and the Fidelity section says plainly that no source prints it. Premises are the note's: d ∈ N, 1 ≤ p ≤ ∞; u : R^d → R and Du : R^d → R^d with u and each (Du)_i in L^p of the half-open unit cube, (Du)_i also in L^1 there, and the periodic weak-derivative identity on the cube for every smooth Z^d-periodic test φ. Claim: some U ∈ W^{1,p}(T^d) has value equal a.e. to the transfer of u and i-th gradient equal a.e. to the transfer of (Du)_i.

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ`, `p : ENNReal`, `Fact (1 ≤ p)` | source (the note's 1 ≤ p ≤ ∞) |
| `u`, `Du` | source |
| `hu : MemLp u p` on the cube | source |
| `hDu : ∀ i, MemLp (Du · i) p` on the cube | source |
| `hweak`: for each i, `MemLp (Du · i) 1` on the cube and the cube identity for every smooth periodic φ | source (the L^1 clause is implied by `hDu` on a cube of measure 1, and the note states it; it is not excess, since it adds nothing) |
| conclusion: ∃ U ∈ `W1p d p` with `value U` = transfer of u and `gradient i U` = transfer of (Du)_i, a.e. for `torusMeasure d` | source |

## Proof sketch (project lemma)

The transfer is measure-preserving from the cell with Lebesgue measure to T^d with normalized Haar measure (up to the null set where (0, 1]^d and [0, 1)^d differ), so the transfers of u and of each (Du)_i lie in L^p(T^d). Since p ≥ 1 and the cube has measure 1, u ∈ L^1 of the cube; by the equivalence of the companion note Cube-Torus-Weak-Derivative-Equivalence, the transfer of (Du)_i is the i-th torus weak derivative of the transfer of u. `W1p d p` is the subspace of L^p × (L^p)^d cut out by exactly these weak-derivative identities (the kernels of the test pairings in `Spec/Sobolev/Torus.lean`), so the pair of transfers lies in it and is the required U. Valid for p = ∞ too. True.

## Definitions

`W1p d p`, `value`, `gradient` (`Spec/Sobolev/Torus.lean`): the graph of the weak gradient in L^p × (L^p)^d, its first and i-th components. `torusMeasure` is normalized product Haar measure. They mean what the docstrings say.

## Vacuity, junk values, traps

Satisfiable: u = 0, Du = 0, U = 0. Integrals in `hweak` are of integrable functions. No zero-argument `Prop` in the closure.

Verdict: PASS
