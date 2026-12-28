# Clipped-Hamilton-Jacobi-Source-Preserves-Half-Line-Conjugate: Claude fidelity audit

Verdict: PASS. `clipped_source_preserves_conjugate_and_identifies_coupling` states three pointwise facts about the clipped source max(α, f(0)): it dominates α; the half-line conjugate takes the same value (in EReal) at max(α, f(0)) and at α; and a zero Fenchel defect at (α, m), m ≥ 0, forces max(α, f(0)) = f(m). These are exactly the facts Gomes–Ricciardi use when they replace α by max{α, f(t, x, 0)} in the proof of their existence theorem and conclude α = f(m), and all three are true under the stated hypotheses. Remark, not affecting the verdict: the locators "§2.2, eq. (2.11) and Remark 2.3" and "§6, proof of Theorem 2.6" only partly match the copy held (`literature/papers/GomesRicciardi2026/final_version.tex`): Remark 2.3 (`rem23`, (vanish_Fstar)) matches; the clipping is in the proof of Theorem 7.1 (`teo:ex_mfg`) there.

## Premises, from the source

Gomes and Ricciardi (`final_version.tex`):

- (def:F), (legtransF): F = ∫₀ᵐ f on m ≥ 0, +∞ on m < 0; F*(s) = sup_{m ≥ 0}(sm − F(m)).
- Assumption 1 item 3: f strictly increasing in m.
- Remark 2.3: F*(s) = 0 for s ≤ f(t, x, 0) (with F(0) = 0); F* nondecreasing.
- Proof of Theorem 7.1: "we may assume without loss of generality that α ≥ f(t, x, 0) … by replacing α with max{α, f(t, x, 0)}" (because F* is unchanged), and later "α = f(t, x, m)" a.e., using α = f(m) on {m > 0} and α ≤ f(0) on {m = 0}.

## Comparison of source and note

The note states these at a fixed (t, x), for arbitrary real α, without F(0) = 0 (so F̃* equals −F(0) below f(0) instead of 0), and with the identification as a one-way implication from a zero defect. All three items are in the source's argument. Nothing restricted.

## Comparison of note and Lean

- Item 1: `α ≤ max α (f 0)`. Trivial; matches.
- Item 2: equality of `conjugate (halfLineExtend F) (max α (f 0) • id)` and `conjugate (halfLineExtend F) (α • id)` in EReal, with no finiteness assumption and no `.toReal`. Matches the note ("in [−∞, +∞]").
- Item 3: for m ≥ 0 with F̃*(α) < ⊤ and `(F̃*(α)).toReal + F m - α * m = 0`, `max α (f 0) = f m`. The `.toReal` is genuine: F̃*(α) ≥ αm − F(m) > ⊥ and < ⊤ by hypothesis.

Proof sketch (my own): as in the companion note, F is convex on [0, ∞) with F(n) ≥ F(m) + f(m)(n − m). For β ≤ f(0) and n ≥ 0, βn − F(n) ≤ f(0)n − F(n) ≤ −F(0), with equality at n = 0, so F̃*(β) = −F(0). If α ≥ f(0), max(α, f(0)) = α and item 2 is trivial; if α < f(0), both sides equal −F(0). For item 3, a zero defect gives (m > 0 and α = f(m)) or (m = 0 and α ≤ f(0)). In the first case f(m) > f(0) by strict monotonicity, so max(α, f(0)) = α = f(m); in the second, max(α, f(0)) = f(0) = f(m). Strict monotonicity is used here.

Vacuity: f(s) = s, F = s²/2, α = −1, m = 0: F̃*(−1) = 0 = F̃*(0), defect 0, and max(−1, 0) = 0 = f(0).

## Binders

| Binder or hypothesis | Classification | Note |
|---|---|---|
| `f F : ℝ → ℝ` | source | coupling and primitive at fixed (t, x) |
| `hf_mono : StrictMonoOn f (Ici 0)` | source | Assumption 1 item 3 |
| `hF_deriv` | source | F′ = f on [0, ∞), (def:F) |
| `α : ℝ` | source | the Hamilton–Jacobi source value |
| `m : ℝ`, `0 ≤ m` (item 3) | source | density value |
| `F̃*(α) < ⊤` (item 3) | typing | makes `.toReal` the true value |
| defect `= 0` (item 3) | source | the conjugacy relation αm = F*(α) + F(m) of the proof of Theorem 7.1 |

## Constants and witnesses

None.

## Readability

Standard. No junk values. No challenge exists (none expected).
