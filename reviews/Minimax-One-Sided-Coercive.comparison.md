# Fidelity comparison: Minimax-One-Sided-Coercive

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the Lean)

Source read: Ekeland and Témam, *Convex Analysis and Variational Problems*, Chapter VI, §2.2, Proposition 2.3 with Remark 2.2, printed pp. 175-176 (PDF pp. 190-191), and the standing hypotheses (1.13)-(1.16) on printed p. 168 (PDF p. 183), plus (2.10) and Proposition 2.2 on pp. 173-174, which Proposition 2.3's proof invokes. I opened the page images of printed pp. 168-176.

Premises: V and Z reflexive Banach spaces; 𝒜 ⊂ V and ℬ ⊂ Z convex, closed, non-empty; L : 𝒜×ℬ → ℝ concave and u.s.c. in p for each u, convex and l.s.c. in u for each p. In addition (2.26): 𝒜 is bounded, or else (2.10) holds, i.e. some p₀ ∈ ℬ has L(u,p₀) → +∞ as ‖u‖ → ∞ in 𝒜. No assumption on ℬ in the dual variable (no boundedness, no coercivity in p). Conclusion (2.27): Min Sup = Sup Inf, and by Remark 2.2 the "Min" means the infimum over u of u ↦ sup_p L(u,p) is attained at some ū ∈ 𝒜 (this gives the first component of a saddle point once one exists). The value may be +∞ (the proof treats γ = +∞ separately, p. 176), so the equality is an extended-real one.

## Binder table (`AnalysisBase.Convex.minimax_min_sup_of_coercive_left`)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `V Z`, instances `NormedAddCommGroup`, `NormedSpace ℝ` | typing | Real normed spaces. Where the book says reflexive Banach, completeness is automatic (see hV, hZ). |
| `hV : Surjective (inclusionInDoubleDual ℝ V)`, `hZ` likewise | standing | Reflexivity of V and Z, the standing hypothesis at the head of the hypotheses (1.13)-(1.16), p. 168. The canonical map into the bidual is a linear isometry onto a Banach space, so a reflexive normed space is complete: the class is exactly the book's reflexive Banach spaces, not larger. |
| `A : Set V`, `B : Set Z` | source | The sets 𝒜, ℬ of (1.13)-(1.14). |
| `hA_ne`, `hA_closed`, `hA_conv` | standing | (1.13): 𝒜 convex, closed, non-empty (p. 168). |
| `hB_ne`, `hB_closed`, `hB_conv` | standing | (1.14): ℬ convex, closed, non-empty (p. 168). |
| `L : V → Z → ℝ` | source | Real-valued L on 𝒜×ℬ; values off A×B are never constrained (every hypothesis below is relative to A or B). |
| `hL_conv : ∀ p ∈ B, ConvexOn ℝ A (L · p)` | standing | (1.16): convex in u. |
| `hL_lsc : ∀ p ∈ B, LowerSemicontinuousOn (L · p) A` | standing | (1.16): l.s.c. in u, norm topology as in the book (on a closed convex set it is the same as weak l.s.c.). |
| `hL_conc : ∀ u ∈ A, ConcaveOn ℝ B (L u ·)` | standing | (1.15): concave in p. |
| `hL_usc : ∀ u ∈ A, UpperSemicontinuousOn (L u ·) B` | standing | (1.15): u.s.c. in p. |
| `hcoer_u : IsBounded A ∨ ∃ p₀ ∈ B, ∀ M, ∃ R, ∀ u ∈ A, R < ‖u‖ → M < L u p₀` | source | Exactly (2.26) with (2.10): the unrestricted-limit form 'L(u,p₀) → +∞ as ‖u‖ → ∞ in 𝒜' written with ε-style quantifiers. No coercivity in p is assumed, as in the book. |

## Constants and witnesses

The conclusion is an existence statement for `u_bar ∈ A` (the attained minimiser of u ↦ sup_p L(u,p)), together with two equalities of extended-real numbers. It depends on nothing else. This is exactly Proposition 2.3 plus the attainment in Remark 2.2.

## Traps

- Junk suprema: avoided. Both `⨆ p ∈ B` and `⨅ u ∈ A` are taken in `EReal` over non-empty sets, with the real values coerced; a +∞ or -∞ value is a genuine extended value, not a default 0. The printed Statement says 'in the extended reals', so it reads correctly as mathematics. (A and B are non-empty, so no empty-set junk value ⊥ or ⊤ arises.)
- Closure and topologies: l.s.c. and u.s.c. are for the norm topology, as in the book, and imply weak semicontinuity for convex (concave) functions on closed convex sets.
- Vacuity: hypotheses are satisfiable (for example A bounded, L(u,p) = ‖u‖² - ‖p‖² on Hilbert spaces). Not vacuous.
- Restriction of class: none. Reflexive normed = reflexive Banach (see hV). Nothing in the book's list is dropped: both hypotheses of (2.26) alternatives are present, and the conclusion has both equalities and attainment.
- Truth of the printed Statement: I checked it independently. If A is bounded then A is weakly compact, u ↦ sup_p L(u,p) is weakly l.s.c., so its infimum is attained, and Sion's theorem gives inf sup = sup inf. In the coercive case, if γ = inf sup < ∞ the set {u : sup_p L(u,p) ≤ γ+1} lies in the bounded sublevel set {L(·,p₀) ≤ γ+1} (bounded by (2.10)), so one reduces to a bounded closed convex A' ⊂ A; if γ = +∞ every ū works since sup inf = inf sup = +∞ forces sup_p L(u,p) = +∞ for all u. Hence the statement is true as printed.
- Self-containedness of the Statement: every symbol is defined; the Statement says 'reflexive' without the parenthetical used in a sibling note, which is standard. All mathematics is in LaTeX.
- Fidelity section: it says the book's proof uses a linear regularisation -ε‖p‖ that does not dominate linear growth of L(u₀,·); I agree that the printed argument at (2.29)-(2.32) is not obviously valid for concave u.s.c. L(u₀, ·) with linear growth, which is a possible gap in the printed proof (not in the statement). The Lean statement does not depend on it.
- Mathlib restatement: no; the Lean proof is 917 lines in `AnalysisBase/Convex/MinimaxCoercive.lean`.

Verdict: PASS

Reasons: every hypothesis and the full conclusion (attainment and both equalities, in the extended reals) match Proposition VI.2.3 and Remark 2.2, p. 175, with no restriction of class and no extra hypothesis.
