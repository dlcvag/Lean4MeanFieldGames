# Fidelity comparison: Saddle-Point-Coercive-Reflexive

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the Lean)

Source read: Ekeland and Témam, Chapter VI, §2.1, Proposition 2.2, printed pp. 173-174 (PDF pp. 188-189), with the standing hypotheses (1.13)-(1.16) on printed p. 168 and Definition of saddle point (p. 167). I opened the page images of printed pp. 168-176.

Premises: V, Z reflexive Banach; 𝒜, ℬ convex closed non-empty; L concave u.s.c. in p, convex l.s.c. in u. (2.10): there is p₀ ∈ ℬ with L(u,p₀) → +∞ as ‖u‖ → ∞, u ∈ 𝒜. (2.11): there is u₀ ∈ 𝒜 with L(u₀,p) → -∞ as ‖p‖ → ∞, p ∈ ℬ. Conclusion: L has at least one saddle point (ū,p̄) on 𝒜×ℬ, and (2.12) L(ū,p̄) = Min_u Sup_p L = Max_p Inf_u L.

## Binder table (`AnalysisBase.Convex.exists_isSaddlePointOn_of_coercive`)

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
| `hcoer_u : ∃ p₀ ∈ B, ∀ M, ∃ R, ∀ u ∈ A, R < ‖u‖ → M < L u p₀` | source | (2.10), written with ε-style quantifiers. |
| `hcoer_p : ∃ u₀ ∈ A, ∀ M, ∃ R, ∀ p ∈ B, R < ‖p‖ → L u₀ p < M` | source | (2.11), likewise. |

## Constants and witnesses

The conclusion provides `u_bar ∈ A`, `p_bar ∈ B` with `IsSaddlePointOn A B L u_bar p_bar` and the value equalities in `EReal`. `IsSaddlePointOn` (Mathlib, `Mathlib/Order/SaddlePoint.lean`) says `L u_bar p ≤ L x p_bar` for all x ∈ A, p ∈ B; with u_bar ∈ A and p_bar ∈ B this is equivalent, by transitivity through L(ū,p̄), to the book's two-sided inequalities L(ū,p) ≤ L(ū,p̄) ≤ L(u,p̄). The witnesses depend on nothing else. Matches (2.12): the common value is L(ū,p̄) (a real number), equal to inf sup and sup inf.

## Traps

- Junk suprema: avoided by working in `EReal` over non-empty sets; the Statement says 'in the extended reals'. The saddle value L(ū,p̄) is a real number.
- Vacuity: satisfiable, e.g. L(u,p) = ‖u‖² - ‖p‖² on Hilbert spaces with A = V, B = Z. The two coercivity hypotheses are both needed and non-vacuous when A or B is unbounded; if A is bounded then hcoer_u is true trivially (that case is the book's Remark 2.1 combination, not a restriction).
- Restriction of class: none (reflexive normed = reflexive Banach).
- Extra hypotheses: none beyond the printed ones.
- Statement standing alone: the Statement defines saddle point explicitly and the extended-real equalities; the parenthetical explains reflexive. Complete.
- Mathlib restatement: no (a long proof via truncation, Sion and weak compactness).

Verdict: PASS

Reasons: the Lean hypotheses are exactly (1.13)-(1.16), (2.10) and (2.11); the conclusion is the existence of a saddle point together with (2.12) in the extended reals.
