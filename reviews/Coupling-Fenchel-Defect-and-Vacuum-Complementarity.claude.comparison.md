# Coupling-Fenchel-Defect-and-Vacuum-Complementarity: Claude fidelity audit

Verdict: PASS. `coupling_fenchel_defect_nonneg_and_eq_zero_iff` states the scalar Fenchel–Young inequality for the half-line extension F̃ of a primitive F of a strictly increasing f, and characterizes its equality case: F̃*(α) + F(m) − αm = 0 with m ≥ 0 if and only if (m > 0 and α = f(m)) or (m = 0 and α ≤ f(0)). This is exactly the pointwise fact Gomes–Ricciardi derive in the proof of their existence theorem, plus its standard converse; it is true under the stated hypotheses, and the `.toReal` is always applied to a finite value. Remark, not affecting the verdict: the locators "§2.2, eqs. (2.8)–(2.11) and Remark 2.3, pp. 6–7" and "§6, proof of Theorem 2.6" only partly match the copy held (`literature/papers/GomesRicciardi2026/final_version.tex`): Remark 2.3 (`rem23`, with (vanish_Fstar)) matches, (def:F) and (legtransF) are numbered in the Introduction there, and the proof is that of Theorem 7.1 (`teo:ex_mfg`). I did not check the Ekeland–Témam page numbers; the statement needs only elementary convex analysis.

## Premises, from the source

Gomes and Ricciardi (`final_version.tex`):

- (def:F): F(t, x, m) = ∫₀ᵐ f(t, x, s) ds for m ≥ 0 and +∞ for m < 0. (legtransF): F*(t, x, s) = sup_{m ≥ 0} (sm − F(m)).
- Assumption 1 item 3: f continuous on (0, ∞) in m, strictly increasing in m (with growth bounds).
- Remark 2.3: F* is nondecreasing; F(m) ≥ f(0)m (after their normalization); F*(s) = 0 for s ≤ f(t, x, 0).
- Proof of Theorem 7.1: from αm = F*(α) + F(m) a.e., "α and m are conjugated variables"; where m > 0, α = F_m(m) = f(m); where m = 0, F*(α) = 0 implies α ≤ f(0).
- Quantifiers: pointwise in (t, x); α real, m ≥ 0.

## Comparison of source and note

The note isolates the scalar statement at fixed (t, x): nonnegativity of the defect (Fenchel–Young) and the equivalence of a zero defect with the vacuum complementarity condition. GR proves the forward implication; the converse is the elementary sufficiency of the first-order condition for a convex function. The note drops the normalization F(0) = 0 (it cancels), the continuity and growth of f, and assumes only that F has (right) derivative f(m) at each m ≥ 0 within [0, ∞). Disclosed in Fidelity. Nothing restricted.

## Comparison of note and Lean

- `conjugate (halfLineExtend F) (α • id) = ⨆ x, (α x : EReal) - halfLineExtend F x = sup_{n ≥ 0} (αn − F(n))` (terms with n < 0 are ⊥). With m ≥ 0 it is ≥ αm − F(m) > ⊥, and `hconj` gives < ⊤, so `.toReal` is the true value.
- The Lean conjunction is: 0 ≤ defect, and defect = 0 ↔ (0 < m ∧ α = f m) ∨ (m = 0 ∧ α ≤ f 0). Matches the note.

Proof sketch (my own): For m > 0, `HasDerivWithinAt F (f m) (Ici 0) m` is a two-sided derivative (Ici 0 is a neighbourhood of m), so F is differentiable on (0, ∞) with F′ = f strictly increasing, continuous at 0 from the right by the within-derivative at 0; hence F is (strictly) convex on [0, ∞) and F(n) ≥ F(m) + f(m)(n − m) for all n, m ≥ 0 (at m = 0 by the right derivative and convexity). Nonnegativity: F̃*(α) ≥ αm − F(m). Zero defect means m maximizes n ↦ αn − F(n) on [0, ∞): if m > 0 the derivative α − f(m) vanishes; if m = 0, (αn − F(n) + F(0))/n ≤ 0 gives α ≤ f(0) as n → 0⁺. Conversely, α = f(m) with m > 0, or α ≤ f(0) with m = 0, plus the supporting inequality gives αn − F(n) ≤ αm − F(m) for all n ≥ 0. Strict monotonicity is not needed for this, but it is a source hypothesis.

Vacuity: f(s) = s, F = s²/2, α = m = 1: F̃*(1) = 1/2 and the defect is 0.

## Binders

| Binder or hypothesis | Classification | Note |
|---|---|---|
| `f F : ℝ → ℝ` | source | coupling and its primitive, (def:F), at fixed (t, x) |
| `hf_mono : StrictMonoOn f (Ici 0)` | source | Assumption 1 item 3 |
| `hF_deriv` | source | F′ = f on [0, ∞), from (def:F) |
| `α : ℝ` | source | the scalar argument of F* |
| `m : ℝ`, `hm : 0 ≤ m` | source | density value, m ≥ 0 |
| `hconj : … < ⊤` | typing | makes `.toReal` the true value of F̃*(α) |

## Constants and witnesses

None.

## Readability

Standard convex analysis. No junk values. No challenge exists (none expected).
