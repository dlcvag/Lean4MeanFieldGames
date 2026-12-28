# Fidelity comparison: BV-Level-Set-Perimeter-Measurable

Auditor: claude (Anthropic family), 2026-11-22.

## How the project encodes BV (read in `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`)

- `E d = EuclideanSpace ℝ (Fin d)`, Lebesgue measure; sets arbitrary in the predicates, openness a hypothesis of results.
- "Bounded variation": `MemBV Ω u = Integrable u (volume.restrict Ω) ∧ variation Ω u < ⊤`, `variation Ω u` the supremum of `ofReal (∫_Ω u div φ)` over globally defined C^1 fields with compact support in Ω and Euclidean norm ≤ 1: the source's Definition 5.1(i), printed p. 194.
- "Variation measure"/perimeter: not a measure here; `V_Ω(1_E)` stands for ‖∂E‖(U), equal to it by Definition 1.30 (p. 59) and Remark (iii) (p. 197).
- "Derivative measure": `HasBVGradient` (witness); not used in this note.

## Source premises (before reading the Lean)

Evans–Gariepy, revised edition; PDF = printed + 16 (checked at printed 193/209, 194/210, 212/228). Text layer present; I also read the proof of Lemma 5.1.

Lemma 5.1, printed p. 212 (PDF 228): U open; f ∈ BV(U); E_t = {x ∈ U : f > t}. Then t ↦ ‖∂E_t‖(U) is L^1-measurable (Lebesgue measurable). Proof: (x,t) ↦ χ_{E_t}(x) is measurable, so for each test field t ↦ ∫_{E_t} div φ is measurable; the supremum over a countable dense subfamily is measurable.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | source | dimension |
| `Ω`, `hΩ : IsOpen Ω` | standing | printed p. 193 |
| `u : E d → ℝ`, `hu : MemBV Ω u` | source | f ∈ BV(U) (the proof does not need finiteness of the variation, only measurability; harmless) |
| conclusion `Measurable (fun t => variation Ω (indicator {x ∣ t < u x} 1))` | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas): the source's Lemma 5.1 states Lebesgue measurability, Lean's Borel measurability into [0,∞] is stronger and not printed (the note's Fidelity section says so; my own proof sketch is below). Perimeter replaced by the supremum that equals it |

Constants: none.

## Proof sketch (own, for the Borel version)

For a test field φ, g_φ(t) = ∫_Ω 1_{u>t} div φ is right-continuous in t (as t ↓ t_0, {u>t} increases to {u>t_0}, dominated convergence with |div φ| integrable). V(t) = sup_φ ofReal(g_φ(t)). For c ∈ [0,∞), {t : V(t) > c} = ∪_φ {t : g_φ(t) > c}. Each {g_φ > c} has the property that every point t lies with an interval [t, t+δ) inside; any set A with that property equals int A plus a countable set (points of A∖int A are left endpoints of nondegenerate intervals, with pairwise disjoint interiors), hence is Borel; unions of such sets also have the property. So every strict superlevel set of V is Borel and V is Borel measurable. u a.e.-measurable on Ω (integrable) makes each 1_{u>t} a.e.-measurable, so the pairings are integrals. This avoids the source's countable dense family and works for the sup over the whole uncountable test class.

## Traps

- Junk values: `∫` in each pairing is of an integrable function; `ofReal` truncation harmless; values in [0,∞], measurable with the Borel σ-algebra on [0,∞]. No junk.
- Vacuity: none.
- Restriction of class: none; stronger conclusion than the source's. Source-to-Lean conversion of E_t (inside U) to ambient {u>t} is harmless: only values on Ω enter.
- Statement stands alone: yes; V_Ω, E_t, BV defined in the Statement and linked note; LaTeX.
- Mathlib restatement: no.
- Fidelity section: cites Lemma 5.1, printed p. 212 (PDF 228), correct, says Lebesgue measurability in the source versus Borel in Lean, and the proof difference. Accurate.

Verdict: PASS

Reasons: hypotheses match the source's Lemma 5.1 (open U, f ∈ BV(U)), the conclusion is the same measurability, strengthened from Lebesgue to Borel, which I verified true by my own proof sketch; no `excess` binder, no junk-value dependence, correct citation.
