# Fidelity comparison: Saddle-Point-Components-Convex

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the Lean)

Source read: Ekeland and Témam, Chapter VI, §1, Proposition 1.5 and its proof, printed p. 169 (PDF p. 184), with Proposition 1.4 on p. 168 and the standing hypotheses (1.13)-(1.16). I opened the page images of printed pp. 168-171.

Premises: under (1.13)-(1.16) (reflexive Banach V, Z; 𝒜, ℬ convex closed non-empty; L concave u.s.c. in p, convex l.s.c. in u) the set 𝒜₀×ℬ₀ of saddle points is convex. The proof assumes 𝒜₀×ℬ₀ non-empty, takes u₁,u₂ ∈ 𝒜₀, λ ∈ ]0,1[, and uses Proposition 1.3 to see that (λu₁+(1-λ)u₂, p₁) is a saddle point; only convexity of 𝒜 and ℬ, and convexity in u, concavity in p are used. The proposition has three sentences: convexity of 𝒜₀×ℬ₀, uniqueness of ℬ₀ under strict concavity, uniqueness of 𝒜₀ under strict convexity. This note covers the first; the other two are separate notes in the same batch (Saddle-Point-First-Unique-Of-Strict-Convex, Saddle-Point-Second-Unique-Of-Strict-Concave), so no sentence of the proposition is left uncovered.

## Binder table (`AnalysisBase.Convex.convex_saddlePointComponents`)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `V Z`, instances `AddCommGroup`, `Module ℝ` | ruled | Real vector spaces instead of reflexive Banach spaces. plan.md section 14 ('ask only for the structure the argument uses'). My proof sketch: the argument below uses only vector-space operations and the convexity/concavity inequalities, no topology. |
| `A : Set V`, `B : Set Z`, `hA : Convex ℝ A`, `hB : Convex ℝ B` | source | Convexity of 𝒜 and ℬ from (1.13)-(1.14). Closedness and non-emptiness are dropped (more general; not needed, see sketch). |
| `L : V → Z → ℝ` | source | Real-valued L. |
| `hL_conv : ∀ p ∈ B, ConvexOn ℝ A (L · p)` | source | Convex in u (1.16), without l.s.c. (dropped, not used). |
| `hL_conc : ∀ u ∈ A, ConcaveOn ℝ B (L u ·)` | source | Concave in p (1.15), without u.s.c. |

Dropping reflexivity, closedness, non-emptiness and semicontinuity makes the Lean statement more general than the book's. Proof sketch that the general statement is true: let u₁,u₂ ∈ A₀ with witnesses p₁,p₂, a,b ≥ 0, a+b=1. By exchange (Mathlib `IsSaddlePointOn.swap_left`), (u₂,p₁) is a saddle point. For y ∈ B, x ∈ A, convexity gives L(au₁+bu₂,y) ≤ aL(u₁,y)+bL(u₂,y) ≤ aL(x,p₁)+bL(x,p₁) = L(x,p₁); and au₁+bu₂ ∈ A. So (au₁+bu₂,p₁) is a saddle point and the point is in A₀. The B₀ case is symmetric using concavity; a product of convex sets is convex.

## Constants and witnesses

The conclusion is three convexity claims, with no constants. A₀ and B₀ are defined in the Lean statement (and the printed Statement) as the projections of the saddle-point set, the book's 𝒜₀ and ℬ₀ (Proposition 1.4). Convexity of A₀ and of B₀ separately is slightly more than the book's convexity of A₀×B₀ (when A₀×B₀ is non-empty these are equivalent; when it is empty both are trivially empty or convex). Nothing is lost.

## Traps

- No junk values: no division, integral, derivative or supremum occurs. `IsSaddlePointOn` does not itself require u ∈ A, p ∈ B, but the Lean A₀ and B₀ include the membership explicitly, as does the printed Statement.
- Vacuity: hypotheses satisfied by L(u,p) = u·p on ℝ×ℝ (empty-set case also fine).
- Restriction of class: none, only generalisation (ruled above).
- Statement standing alone: A₀ and B₀ are defined in the Statement, convex/concave are standard; the saddle-point notion is encoded in the defining formula, which is equivalent to the book's by transitivity. All mathematics is in LaTeX.
- Mathlib restatement: no (about 30 lines using the Mathlib lemma `IsSaddlePointOn.swap_left` as a helper, not a one-lemma proof).

Verdict: PASS

Reasons: the Lean statement is the first sentence of Proposition 1.5 in a more general setting that I proved above; nothing the source asserts is omitted (the uniqueness sentences are covered by the two sibling notes).
