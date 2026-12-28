# Fidelity comparison: Gateaux-Convex-Iff-Monotone-Derivative

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises recorded before reading the Lean

Source read: Ekeland and Témam, Chapter I, §5.2, Definition I.5.2 (printed p. 23, PDF p. 38), Proposition I.5.4 (pp. 24–25) and Proposition I.5.5 with proof (pp. 25–26, PDF pp. 40–41). Setting: a Gâteaux-differentiable function F of a convex set 𝒜 inside V into R. Definition I.5.2: F is a function of V into the extended reals; it is Gâteaux-differentiable at u if there is u* in V* (continuous dual) with right-hand directional derivative F'(u; v) = ⟨v, u*⟩ for every v in V. Proposition I.5.5: F convex iff F' is monotone, i.e. ⟨u1 − u2, F'(u1) − F'(u2)⟩ ≥ 0 for all u1, u2; the print says "V" where, since F' only exists on 𝒜, "𝒜" is meant (the note says the same; I confirm: for 𝒜 ≠ V the printed quantifier is meaningless and the proof uses only points of 𝒜). The proof: forward by adding two subgradient inequalities, converse by differentiating φ(λ) = F(u + λ(v − u)) on [0,1] and using that φ' is increasing.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E with `NormedAddCommGroup`, `NormedSpace ℝ` | ruled | Book: real t.v.s./l.c.s.; project default is normed spaces (plan.md section 14, functional analysis row). Restriction of class; flagged for the parent. |
| C : Set E, hC : Convex ℝ C | source | 𝒜 convex. |
| F : E → ℝ | source | Real-valued, as in Prop. 5.4/5.5 ("into R"). If F were extended-real valued outside C, set F := 0 where F = +∞: every ray from a point of C has F finite on an initial segment (finiteness of the difference-quotient limit), so derivatives and values on C are unchanged; hence no loss of generality. |
| F' : E → StrongDual ℝ E | source | Gâteaux differential in V*. Only its values on C matter. |
| hderiv : ∀ x ∈ C, ∀ v, HasDerivAt (t ↦ F(x+tv)) (F' x v) 0 | source | Differentiability at points of C in every direction. Two-sided derivative is equivalent to the book's right-hand definition because F'(x) is linear (apply the right-hand limit to v and −v). |
| ConvexOn ℝ C F | source | F convex over 𝒜. |
| ∀ u ∈ C, ∀ v ∈ C, 0 ≤ (F' u − F' v)(u − v) | source | (5.20) with 𝒜 in place of V (see above). |
| iff | source | Both directions are in the source. |

## Mathematical check of the Lean reading

(⇒) tangent inequalities at (u,v) and (v,u) added: F(u)+F'(u)(v−u) ≤ F(v), F(v)+F'(v)(u−v) ≤ F(u); sum gives 0 ≤ (F'(u) − F'(v))(u − v). (⇐) φ(t) = F(u + t(v − u)) is differentiable at every t in [0,1] (points of the segment lie in C, hderiv applies to x = u + t(v−u), direction v−u), with φ'(t) = F'(z_t)(v−u); for s < t, φ'(t) − φ'(s) = (F'(z_t) − F'(z_s))(z_t − z_s)/(t − s) ≥ 0, so φ' is monotone and φ is convex on [0,1]. True as stated.

## Traps

- Junk values: none. No fderiv, integral, division. Derivatives are explicit witnesses.
- Vacuity: F(x) = ‖x‖² with F'(x) = 2⟨x,·⟩ on a Hilbert space satisfies the hypotheses.
- The Statement stands alone; all symbols (including the Gâteaux derivative) are defined inline; convex on C is standard.
- Mathlib restatement: no; proof uses the project's tangent characterization and a monotone-derivative argument.

Verdict: PASS

Reasons: Lean and printed Statement coincide with Proposition I.5.5 under the only sensible reading (quantification over 𝒜), both directions are present, and the statement is true by the sketch above. The printed typo (V for 𝒜) is a possible source erratum. The normed-space restriction relies on the section 14 default and is flagged.
