# Fidelity comparison: Ekeland-Gateaux-Almost-Minimizer

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises recorded before reading the Lean

Source read: Ekeland and Témam, Chapter I, §6.2, Theorem I.6.1 and Corollary I.6.1, printed pp. 29–30 (PDF pp. 44–45), and Definition I.5.2 of Gâteaux differentiability, printed p. 23 (PDF p. 38). Setting: V is a Banach space (standing in §6; the corollary is used with the dual norm on V*). F is a lower semicontinuous Gâteaux-differentiable function of V into R, u is a point with F(u) ≤ inf F + ε (ε > 0, inf F finite). Conclusion: there is v with F(v) ≤ F(u), ‖u − v‖ ≤ √ε and ‖F'(v)‖_* ≤ √ε. Gâteaux differentiability (Def. I.5.2): F is a function of V into the extended reals and there is u* in V* (continuous dual) with right-hand directional derivative F'(u; v) = ⟨v, u*⟩ for all v in V.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E, `NormedAddCommGroup`, `NormedSpace ℝ`, `CompleteSpace E` | source | Banach space. |
| F : E → ℝ | source | "function of V into R"; the book allows extended values only in Def. 5.2, the corollary says into R. |
| F' : E → StrongDual ℝ E | source | Gâteaux differential in V*, continuous dual. |
| hlsc : LowerSemicontinuous F | source | l.s.c. |
| hbdd : BddBelow (range F) | standing | Needed for inf F finite, which the theorem assumes (−∞ < inf F); without it `sInf` is the junk value 0. The printed Statement states "bounded below". |
| hderiv : ∀ x v, HasDerivAt (t ↦ F(x+tv)) (F' x v) 0 | source | Two-sided derivative at 0 for every direction, equivalent to the book's right-hand one-sided condition for all v because F'(x) is linear (apply the right-hand condition to v and −v). |
| ε, hε : 0 < ε | source | ε > 0. |
| u, hu : F u ≤ sInf (range F) + ε | source | F(u) ≤ inf F + ε. |

## Conclusion and constants

∃ v with F v ≤ F u, ‖u − v‖ ≤ √ε, ‖F' v‖ ≤ √ε. The dependence on ε is the printed one (√ε in both bounds); no hidden constants. ‖F' v‖ is the operator norm, which is the dual norm ‖·‖_*. Matches (6.15)–(6.17).

## Traps

- Junk values: `sInf (range F)` is genuine as the range is non-empty and bounded below (E non-empty). No fderiv, integrals, division. `Real.sqrt ε` is genuine since ε > 0.
- Vacuity: F(x) = ‖x‖² on a Hilbert space satisfies all hypotheses; conclusion is not trivial.
- Source F valued in extended reals in Def. 5.2: the corollary says into R, so no restriction.
- Statement standing alone: yes, the Gâteaux derivative is defined inline; the Statement matches the Lean.
- Mathlib restatement: no, proof uses Ekeland's principle of the project (`Ekeland.lean`) and a slope argument.

Verdict: PASS

Reasons: all hypotheses and the three conclusions of Corollary I.6.1 are present and nothing is added except the bounded-below hypothesis the source needs for inf F to be finite.
