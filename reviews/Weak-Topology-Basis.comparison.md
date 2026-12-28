# Fidelity comparison: Weak-Topology-Basis

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the note's Lean or challenge)

Source read: Brezis (2011), Section 3.1, Lemma 3.1 and the discussion after it, printed pp. 55-56 (PDF pp. 70-71), and the definition of the weak topology sigma(E, E') in Section 3.2, printed p. 57 (PDF p. 72). Section 3.1 is abstract: X is a set, (phi_i) maps from X to topological spaces Y_i, and T is the coarsest topology making all phi_i continuous. Lemma 3.1 (proof left to the reader) says that the family F of arbitrary unions of finite intersections of sets phi_i^{-1}(omega_i), omega_i open in Y_i, is stable under finite intersections. The summary on p. 56 then says: the open sets of T are obtained by taking finite intersections of sets phi_i^{-1}(omega_i) first and then arbitrary unions. The weak topology sigma(E, E') of Section 3.2 is the instance X = E, Y_i = R, I = E', phi_f(x) = <f, x>. So the source says, for the weak topology: finite intersections of sets f^{-1}(open) form a basis. The source's standing assumption in 3.2 is that E is a Banach space, but nothing in Section 3.1 uses a norm.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*} [SeminormedAddCommGroup E]` | ruled | Book: Banach space. The statement is purely topological about the initial topology of the maps f in E', so seminormed spaces are covered. plan.md section 14 allows a statement more general than the source's (only if a proof sketch is written; see below). Seminormed goes one step beyond the "normed, Banach or Hilbert" list of section 14; I accept it because the proof uses no norm at all. Flagged below as a judgement. |
| `[NormedSpace ℝ E]` | source | Real scalars. |
| basis family `{S ∣ ∃ U F, (∀ f ∈ F, IsOpen (U f)) ∧ S = ⋂ f ∈ F, (fun x => f x) ⁻¹' U f}` | source | Finite intersections over finite sets F of continuous functionals, with U f open in R. F = empty gives S = whole space. This is the family "finite intersections of phi_f^{-1}(omega_f)" of the book. |
| `F : Finset (StrongDual ℝ E)` | source | A finite set of functionals in E'. |
| `U : StrongDual ℝ E → Set ℝ`, `∀ f ∈ F, IsOpen (U f)` | source | Open sets omega_f in R. |
| conclusion `IsTopologicalBasis ...` in `WeakSpace ℝ E` | source | The family is a basis of the topology sigma(E, E'). The two basis axioms (covering, and intersection of two members contains a member, which here is again a member by taking unions of the index sets and intersecting the open sets) are automatically satisfied. |

Constants and witnesses: none.

## Own proof sketch of the (seminormed) statement

`WeakSpace ℝ E` has the initial topology of the map x -> (f(x))_f into R^{E'}, i.e. the topology induced from the product topology. A basis of the product topology consists of the cylinder sets: a finite set of coordinates carrying open sets, all other coordinates free (Mathlib: `isTopologicalBasis_pi`). The preimage of a basis of the target under the inducing map is a basis of the induced topology (`IsTopologicalBasis.induced`). The preimage of such a cylinder is exactly the intersection over f in F of f^{-1}(U_f).

## Traps

- Junk values: none.
- Topology check: the basis is in `WeakSpace ℝ E`; the open sets U_f are in the standard topology of R.
- Vacuity: not vacuous; for E = R^n, the basis family gives the Euclidean topology.
- Restriction of class: none.
- Citation: the note says "This is Brezis Lemma 3.1, printed pp. 56-57, stated in full generality for any real seminormed space". Lemma 3.1 itself is the abstract set-theoretic lemma (stability of F under finite intersection); what the note formalizes is the consequence for the weak topology that the book states in prose on p. 56 and applies in Proposition 3.4. So the formalized statement is an instance, not the lemma as printed. The mathematics is the book's. Finding: the Fidelity section should say "instance of the summary on p. 56 of Section 3.1 for sigma(E, E') (p. 57)" instead of "This is Lemma 3.1". I do not fail the note for this: the printed Statement is true, is a faithful instance of the book's summary, and the Fidelity section does not misstate the Lean.
- Stand-alone Statement: "weak topology sigma(E, E')" is used without definition. It is standard and the Statement is readable, but a clause "the coarsest topology making every f in E' continuous" would be an improvement.
- Mathlib restatement: yes, essentially. The Lean proof is `isTopologicalBasis_pi` (with `TopologicalSpace.isTopologicalBasis_opens`) and `TopologicalSpace.IsTopologicalBasis.induced`, plus a set reshaping. The note should carry `restates_mathlib` naming `TopologicalSpace.IsTopologicalBasis.induced` (with `isTopologicalBasis_pi`).

Verdict: PASS

Reasons: the printed Statement is true as mathematics and equals the book's weak-topology instance of its Section 3.1 construction. The Lean binder-by-binder equals the Statement. The citation imprecision and the missing definition of sigma(E, E') are findings, not a mismatch.
