# Fidelity comparison: Bishop-Phelps-Conical-Maximal

Auditor: codex. Date: 2026-11-23.

Source reconstruction (recorded before opening the Lean or challenge; citation-location extraction preceded it): Ekeland–Temam (1999), Chapter I §6.1, pp.28–29 (PDF pp.43–44), Proposition 6.1. V is a real Banach space; fix any m>0. Define the cone C(m)={(u,a):a+m‖u‖≤0} and order (u,a)≼(v,b) iff (v−u,b−a)∈C(m). For any closed subset S⊂V×ℝ whose heights are bounded below, the text asserts that S has a maximal element. Nonemptiness is necessary but not explicit in the printed proposition: S=∅ has inf heights +∞>−∞ and no maximal element. For nonempty S, the maximal p may depend on S and m; no uniform location or uniqueness is claimed. The conclusion means every q∈S with q₂−p₂+m‖q₁−p₁‖≤0 equals p. The source uses Zorn and completeness of chains; it does not assume convexity or boundedness of S in the horizontal variable.

Verdict: PASS

The theorem states precisely the conical maximality conclusion, with the necessary nonemptiness made explicit and correctly disclosed in the note. The source's Zorn argument tacitly needs an upper bound in S even for the empty chain. This is not a hidden finite-dimensional or convex-set restriction.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| universe `u_1` | typing | Universe level only. |
| `E : Type u_1` | source | Space V of the source. |
| `[NormedAddCommGroup E]` | source | Normed structure. |
| `[NormedSpace ℝ E]` | standing | Real-space convention of Chapter I. |
| `[CompleteSpace E]` | source | Explicit Banach assumption at §6. |
| `S : Set (E × ℝ)` | source | Arbitrary subset in Proposition 6.1. |
| `hS_closed : IsClosed S` | source | Explicit closedness. |
| `hS_ne : S.Nonempty` | standing | Tacitly necessary in the source's Zorn proof (upper bound for the empty chain); the note explicitly diagnoses the printed omission. |
| `hbdd : BddBelow (Prod.snd '' S)` | source | Exactly the lower bound on all heights in (6.3). |
| existential lower bound `b : ℝ` inside `BddBelow` | source | One uniform lower bound, not a separate bound for each point. |
| universal height `a : ℝ` inside `BddBelow` | source | Every height. |
| `a ∈ Prod.snd '' S` inside `BddBelow` | source | Every height actually attained in S. |
| `b ≤ a` inside `BddBelow` | source | The uniform lower-bound inequality. |
| `m : ℝ` | source | Arbitrary cone slope. |
| `hm : 0 < m` | source | Strictly positive slope at §6.1. |
| existential `p : E × ℝ` | source | The maximal element promised by the proposition. |
| `p ∈ S` | source | The maximal element belongs to S. |
| universal `q : E × ℝ` | source | Arbitrary comparison point. |
| `q ∈ S` | source | Maximality is against every point of S. |
| `q.2 - p.2 + m * ‖q.1 - p.1‖ ≤ 0` | source | Exactly p≼q in (6.1)–(6.2). |

Source against note: the note gives the original cone orientation (increasing in the order means decreasing height), the same arbitrary closed S, and the same positive m. It explicitly states and explains nonemptiness. The empty-set counterexample confirms this correction: for S=∅ every real number is a lower bound of the height set, but no p∈S exists. No unacknowledged hypothesis of convexity, horizontal boundedness, attained minimum height, or finite dimension has appeared.

Note against Lean: the theorem and challenge agree binder for binder. The image `Prod.snd '' S` contains exactly the second coordinates and `BddBelow` requires one lower bound uniform on that image. The conclusion is maximality (any comparable successor equals p), not existence of a maximum above every point. The inline inequality is genuinely the source relation; it is antisymmetric because m>0 forces equal horizontal coordinates when both directions hold, and transitive by the triangle inequality. No project-defined bundle or predicate occurs.

Independent proof and witnesses: S is complete in the induced product metric. Apply Ekeland's variational principle to its continuous bounded-below height function with δ=min(m,1/2)>0. It supplies p∈S such that p₂<q₂+δ dist(p,q) for q≠p. A successor q satisfies d=p₂−q₂≥m‖q₁−p₁‖ and d≥0. Because the product metric is max(‖q₁−p₁‖,d), δ dist(p,q)≤d, contradicting strict minimality. The witness p may depend on the entire S and m and is not claimed unique. A bound used in the proof may depend on the chosen initial point of S and its lower height bound; no such bound is claimed in the conclusion.

Vacuity and junk: S={(0,0)} works for every m>0, and unbounded horizontal examples such as S=E×{0} are also covered. This is a nontrivial geometric result on general Banach spaces. There are no integrals, derivatives, divisions, representative choices or zero fallbacks. Norm and product carriers have their standard meanings. Readability is direct. The known compact-support, L∞ duality, vector-target, and L¹ subsequence traps do not arise.

Mechanical warnings and verification: `python3 tools/mfg.py coherence` was run read-only by the coordinating auditor and exited 0 (686 notes, 0 problems). It printed no warning for this statement, and no zero-argument `Prop` warning. Its three unrelated open-task warnings concern GPSM notes; the global missing-upstream-note count is not a statement-specific warning. I inspected the named declaration, its independent challenge, relevant definitions, and the local source; I did not compile, record an audit, or inspect another comparison. No new axiom or formal proof certification is claimed by this review.
