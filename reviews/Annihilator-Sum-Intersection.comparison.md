# Fidelity comparison: Annihilator-Sum-Intersection

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note's Statement or the Lean

Source: Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Proposition 2.14 and Corollary 2.15, printed p. 40 (PDF p. 55; offset PDF = printed + 15, confirmed at printed 6/PDF 21, 46/PDF 61, 86/PDF 101). Text layer plus a page image of PDF p. 55 to see the overlines. Real scalars (Preface). E is the ambient space of Chapter 2 (a Banach space there); Prop. 1.9, used in the proof, holds in any normed space. The perps are as in Section 1.3: G^perp in E' and (subspace of E')^perp in E.

Prop. 2.14: for closed subspaces G, L of E: (16) G ∩ L = (G^perp + L^perp)^perp; (17) G^perp ∩ L^perp = (G + L)^perp. Cor. 2.15: for closed subspaces G, L: (18) (G ∩ L)^perp contains the CLOSURE of G^perp + L^perp (overline in the printed formula); (19) (G^perp ∩ L^perp)^perp = the CLOSURE of G + L (overline in the printed formula). Closedness of G and L is assumed in both.

## Statement of the note against the source

The note's four bullets: (G^perp + L^perp)^perp = G ∩ L [(16)]; (G + L)^perp = G^perp ∩ L^perp [(17)]; G^perp + L^perp contained in (G ∩ L)^perp [(18) without the closure]; (G^perp ∩ L^perp)^perp = norm closure of G + L [(19)]. Difference from the book at (18): the book writes the containment with the closure of G^perp + L^perp. The two are equivalent, because (G ∩ L)^perp is an annihilator, hence norm closed in E' (intersection of kernels of the continuous evaluations); a closed set contains a set iff it contains its closure. So the note's (18) is the same statement. The note's Statement is standalone and uses only LaTeX.

Proof sketch for the normed-space generalisation (book's chapter says Banach; the Lean and note say normed): (17) holds for any subspaces: f vanishes on G + L iff it vanishes on G and on L. (16): the inclusion G ∩ L in (G^perp + L^perp)^perp is trivial; and (G^perp + L^perp)^perp is contained in (G^perp)^perp = G and in (L^perp)^perp = L by Prop. 1.9 for closed G, L (normed spaces suffice there). (19): (G^perp ∩ L^perp)^perp = ((G+L)^perp)^perp = closure(G + L) by (17) and Prop. 1.9 (valid for any subspace in a normed space). No completeness is used. (18): trivial. So the statements are true for real normed spaces.

## Lean (`annihilator_sum_intersection`)

Using `orthogonalBilin` with `(topDualPairing ℝ E).flip` for the annihilator of a subspace of E in E' and with `topDualPairing ℝ E` for the pre-annihilator of a subspace of E' (definitions opened in Mathlib; `{y | ∀ x ∈ S, B x y = 0}`), `⊔` as the sum of subspaces and `⊓` as the intersection. The four conjuncts are exactly the four bullets, with (19) using `(G ⊔ L).topologicalClosure`, the norm closure in E.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E, [NormedAddCommGroup E] [NormedSpace ℝ E] | ruled | normed instead of Banach: plan.md section 14 (functional analysis: normed or Banach as the argument requires), with my proof sketch above that completeness is not used |
| G L : Submodule ℝ E | source | subspaces G, L |
| hG : IsClosed G | source | G closed |
| hL : IsClosed L | source | L closed |
| conjunct (16) | source | Prop. 2.14 |
| conjunct (17) | source | Prop. 2.14 |
| conjunct (18), without closure | source | Cor. 2.15, equivalent as shown above |
| conjunct (19) with closure of G + L | source | Cor. 2.15 |

## Constants and witnesses

None.

## Traps

- Closure topology: (19) uses the norm closure of G + L in E (source: overline in the norm). Correct. Using the weak or weak-star closure would not matter in E for a subspace (Mazur), but is not what is written.
- (18): the book's overline is absent in the note and Lean; shown equivalent. Not a weaker conclusion. Note that the strict inclusion in (18) can occur without further hypotheses (that is why only an inclusion is claimed).
- Junk values: none. Vacuity: G = L = E gives (E')^perp-type identities, all fine.
- Mathlib restatement: partly; `Submodule.orthogonalBilin_sup` and `..._le_orthogonalBilin_inf` are Mathlib/project lemmas for two conjuncts but (16), (19) use Hahn-Banach based project lemmas, so more than one or two lemmas. Not a restates_mathlib case.
- Standalone: yes.

Verdict: PASS. The four formulas match Prop. 2.14 and Cor. 2.15 (with (18) equivalent to the book's closure form), and the normed-space setting is justified by the sketch above.
