# Fidelity comparison: Closed-Sum-Iff-Annihilator-Sum-Closed

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Statement or any Lean

Source: Brezis, *Functional Analysis, Sobolev Spaces and PDE* (2011), Theorem 2.16, printed p. 41 (PDF p. 56; printed number 41 appears on the page, so printed = PDF − 15 here), with its proof continued on printed p. 42 (PDF 57). Standing setting: E is a real Banach space; G and L are closed subspaces of E. Orthogonality notation (Section 1.3): for M in E, M⊥ is the set of functionals in E' vanishing on M; for N in E', N⊥ is the set of x in E that every f in N kills. Four properties are claimed equivalent: (a) G + L is closed in E; (b) G⊥ + L⊥ is closed in E' (norm-closed: the proof of (b) ⇒ (a) applies Corollary 2.11 in the Banach space E' and uses the dual norm); (c) G + L = (G⊥ ∩ L⊥)⊥; (d) G⊥ + L⊥ = (G ∩ L)⊥. The book's proof: (a) ⇔ (c) from (19), (d) ⇒ (b) obvious, (a) ⇒ (d) via Theorem 2.10 and Hahn–Banach, (b) ⇒ (a) via Corollary 2.11 in E'. No closure bars appear on the (d) equality (otherwise (d) ⇒ (b) would not be obvious); I checked this against the logic of the proof, since the text layer drops overlines.

## Binder and hypothesis table

Declaration: `AnalysisBase.FunctionalAnalysis.closed_sum_iff_annihilator_sum_closed` (challenge `Challenges.AnalysisBase.FunctionalAnalysis.Annihilators`; challenge text compared with the note's signature: identical). `Submodule.orthogonalBilin B S = {y | ∀ n ∈ S, B n y = 0}` (Mathlib, `LinearAlgebra/SesquilinearForm/Orthogonal.lean`, line 48). `topDualPairing ℝ E f x = f x`. Hence `orthogonalBilin (topDualPairing ℝ E).flip G = {f ∈ E' | ∀ x ∈ G, f x = 0}` = G⊥, and `orthogonalBilin (topDualPairing ℝ E) S = {x ∈ E | ∀ f ∈ S, f x = 0}` = S⊥ for S in E'. These are exactly Brezis's two meanings of ⊥.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*}` | typing | Carrier. |
| `[NormedAddCommGroup E]` | standing | Banach space E. |
| `[NormedSpace ℝ E]` | standing | Real scalars, as in the book. |
| `[CompleteSpace E]` | source | Banach assumption of Theorem 2.16; needed (open mapping). |
| `G L : Submodule ℝ E` | typing | The two subspaces. |
| `hG : IsClosed (G : Set E)` | source | "two closed subspaces". |
| `hL : IsClosed (L : Set E)` | source | Same. |
| conjunct 1: `IsClosed ↑(G ⊔ L) ↔ IsClosed ↑(G⊥ ⊔ L⊥)` (in `StrongDual ℝ E`, norm topology) | source | (a) ⇔ (b). |
| conjunct 2: `IsClosed ↑(G ⊔ L) ↔ G ⊔ L = (G⊥ ⊓ L⊥)⊥` | source | (a) ⇔ (c). |
| conjunct 3: `IsClosed ↑(G ⊔ L) ↔ G⊥ ⊔ L⊥ = (G ⊓ L)⊥` | source | (a) ⇔ (d). |

The three biconditionals all anchored at (a) are logically equivalent to the pairwise equivalence of the four properties (a)–(d), so nothing of the source's list of equivalences is lost and nothing is added.

## Constants and witnesses

No constants or witnesses occur in the conclusion (it is a conjunction of equivalences).

## Traps

- Topology: `IsClosed` on `StrongDual ℝ E` is for the norm topology of E', which matches (b) in the source (proof by Corollary 2.11 in E'). A weak-star reading of "closed" would be a different statement; Lean uses the norm topology, as the book does. Not a mismatch.
- Preannihilator versus annihilator: the Lean uses the correct side for each ⊥ (checked in Mathlib, above). The preannihilator of a subset of E' lives in E, as required to compare with G + L in E. No `E''` appears.
- Junk values: none (no division, integrals, suprema, finrank, spectrum).
- Vacuity: hypotheses are satisfiable (G = L = ⊥; any closed pair). Conclusion nontrivial: in an incomplete space or for non-closed sums the equivalence can fail (the sum is closed iff ...), and the Lean uses the same hypotheses as the book.
- Restriction of the source's class: none. All four properties are covered, in both directions, for arbitrary closed G, L in an arbitrary real Banach space.
- Standalone Statement: the Statement uses G^⊥ (annihilator in the dual) and (G^⊥ ∩ L^⊥)^⊥ (preannihilator in E) without defining either; there is no link to a definition note. A reader can recover both meanings from the typing (G^⊥ + L^⊥ is said to be closed "in the continuous dual E'", and (G^⊥ ∩ L^⊥)^⊥ must be a subspace of E to equal G + L), so the statement is readable, but the overloaded ⊥ is a finding: the Statement should say "G^⊥ = {f ∈ E' : f|_G = 0}" and "N^⊥ = {x ∈ E : f(x) = 0 for all f ∈ N}". Not a FAIL, because the typing determines both uses uniquely.
- `restates_mathlib`: no. The proof is long and uses the project's open-mapping decomposition and Hahn–Banach; Mathlib has no theorem for this.

Verdict: PASS

All rows are source, standing or typing; the Lean three-biconditional form is equivalent to the book's four-way equivalence; norm topology and both senses of ⊥ were checked against Mathlib's definitions. Recommend adding the two definitions of ⊥ to the Statement.
