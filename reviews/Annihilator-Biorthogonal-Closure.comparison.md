# Fidelity comparison: Annihilator-Biorthogonal-Closure

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note's Statement or the Lean

Source: Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Proposition 1.9 and Remark 6, printed pp. 9-10 (PDF pp. 24-25; offset PDF = printed + 15, confirmed at printed 6/PDF 21, 46/PDF 61, 86/PDF 101). Text layer plus a page image of PDF p. 24 (to see the overlines that the text layer drops). Standing: Section 1.3 begins "Let E be an n.v.s." with E' its dual with the dual norm; real scalars by the Preface convention. Notation: for a subspace M of E, M^perp = {f in E' : <f,x> = 0 for all x in M}, a subset of E'; for a subspace N of E', N^perp = {x in E : <f,x> = 0 for all f in N}, a subset of E.

Prop. 1.9 (the displayed formulas have overlines): (M^perp)^perp = closure of M, where M is any linear subspace of E, and closure is the norm closure; and for a linear subspace N of E', (N^perp)^perp contains the (norm) closure of N. Remark 6 only says that the inclusion can be strict (Exercise 1.16) and, informally, "one can show" that (N^perp)^perp is the weak-star closure of N for sigma(E',E) (see Chapter 3); no proof is given there. M and N are arbitrary subspaces, not assumed closed.

## Statement of the note against the source

Three bullets: (M^perp)^perp = norm closure of M; norm closure of N contained in (N^perp)^perp; (N^perp)^perp = the weak-star closure of N. The first two are Prop. 1.9 word for word. The third is Remark 6's informal assertion made into a theorem. The Statement is self-contained (defines both perps and the weak-star closure via the canonical map).

The third bullet is not proved in the cited pages, so I give my own proof, since a source remark is not a theorem. (N^perp)^perp is weak-star closed (it is an intersection over x in N^perp of the kernels of the weak-star continuous evaluation f -> f(x)) and contains N, hence contains the weak-star closure cl(N). Conversely, if f0 is not in cl(N), then cl(N) is a weak-star closed subspace of the locally convex Hausdorff space (E', sigma(E',E)), so Hahn-Banach strictly separates f0 from it by a sigma(E',E)-continuous linear functional; by Brezis Proposition 3.14 (printed p. 64, read) every such functional is evaluation at some x in E; the functional vanishes on the subspace cl(N), so x lies in N^perp, and f0(x) != 0, so f0 is not in (N^perp)^perp. Hence equality. The statement is true.

## Lean (`annihilator_biorthogonal_closure`)

`Submodule.orthogonalBilin` is `{y | ∀ x ∈ S, B x y = 0}` (Mathlib). `M.orthogonalBilin (topDualPairing ℝ E).flip` is {f in E' : f x = 0 for all x in M} = M^perp. `N.orthogonalBilin (topDualPairing ℝ E)` is {x in E : f x = 0 for all f in N} = N^perp. `M.topologicalClosure` is closure in E's norm topology; `N.topologicalClosure` is in the norm topology of `StrongDual ℝ E`; `StrongDual.toWeakDual` is the linear equivalence onto `WeakDual ℝ E` carrying the weak-star topology, so `(N.map toWeakDual).topologicalClosure.comap toWeakDual` is the weak-star closure of N, viewed as a subset of E'. The three conjuncts match the three bullets.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E, [NormedAddCommGroup E] | typing | the n.v.s. E |
| [NormedSpace ℝ E] | standing | real scalars; Section 1.3 "n.v.s." |
| M : Submodule ℝ E | source | any linear subspace, no closedness assumed |
| N : Submodule ℝ (StrongDual ℝ E) | source | any linear subspace of E' |
| conclusion 1: (M^perp)^perp = norm closure of M | source | Prop. 1.9 |
| conclusion 2: closure N le (N^perp)^perp | source | Prop. 1.9 (second part) |
| conclusion 3: (N^perp)^perp = weak-star closure of N | source | Remark 6 (informal, proved above) |

No CompleteSpace is assumed, matching the source (n.v.s.).

## Constants and witnesses

None.

## Traps

- Topology: the main trap. Conjunct 1 uses the norm topology on E, conjunct 2 the norm topology on E', conjunct 3 the weak-star topology on E' (via `WeakDual`). All three agree with the source, and the Lean text uses the right instance in each place (checked by the types: the third involves `Submodule.map` along `toWeakDual`, so `topologicalClosure` is taken in `WeakDual ℝ E`).
- Both directions of the equalities and the one-way inclusion in conjunct 2 are as in the source; not weakened (the inclusion is strict in general, Exercise 1.16, so no equality is claimed).
- No junk values (no finrank/sSup/integral/division). Vacuity: none; M = 0, N = 0 give 0^perp = E' etc.
- Mathlib restatement: no; the proof uses project lemmas for the three conjuncts (not one or two Mathlib lemmas).
- Standalone: yes. LaTeX only: yes.

Verdict: PASS. The first two conjuncts are Prop. 1.9, the third is Remark 6's weak-star closure fact, which the source leaves as an informal remark but which I proved above; topologies and quantification match.
