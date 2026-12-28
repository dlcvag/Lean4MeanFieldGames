# Fidelity comparison: BV-Coarea-Converse

Auditor: claude (Anthropic family), 2026-11-22.

## How the project encodes BV (read in `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`)

- Space: `E d = EuclideanSpace ℝ (Fin d)`, Lebesgue measure; domains are arbitrary sets in the predicates, with openness as a hypothesis of results.
- "Bounded variation" (`MemBV Ω u`): `Integrable u (volume.restrict Ω) ∧ variation Ω u < ⊤`, where `variation Ω u = ⨆ φ : UnitField d Ω, ofReal (∫_Ω u div φ)` and a `UnitField` is a globally defined C^1 field with compact support, `tsupport ⊆ Ω` and Euclidean norm ≤ 1. This is the source's Definition 5.1(i) (printed p. 194), C^1_c test fields, |φ| ≤ 1.
- "Variation measure": not constructed as a measure here; the supremum `V_Ω(u)` stands for ‖Du‖(U), which are equal (Definition 1.30, printed p. 59; Remark (iii), p. 197). Likewise `V_Ω(1_E)` stands for the perimeter ‖∂E‖(U).
- "Derivative measure": `HasBVGradient` (witness measure on all of E, finite, no mass off Ω). Not used in this note.

## Source premises (before reading the Lean)

Evans–Gariepy, revised edition; PDF = printed + 16 (checked at printed 193/PDF 209, 194/PDF 210, 212/PDF 228). Text layer present and used.

Theorem 5.9(ii), printed p. 212 (PDF 228): U open (standing assumption, p. 193). If f ∈ L^1(U) and ∫_{-∞}^{∞} ‖∂E_t‖(U) dt < ∞, where E_t = {x ∈ U : f(x) > t}, then f ∈ BV(U). The proof (p. 213, PDF 229) uses the layer-cake formula for f ∈ L^1 and φ ∈ C^1_c(U;R^n), |φ| ≤ 1, giving ∫ f div φ ≤ ∫ ‖∂E_t‖(U) dt. The source's ‖∂E_t‖(U) is only defined when E_t has locally finite perimeter; finiteness of the integral is implicitly understood to include that.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | source | dimension n (d = 0 allowed, harmless) |
| `Ω : Set (E d)`, `hΩ : IsOpen Ω` | standing | "Throughout this chapter, U denotes an open subset of R^n", printed p. 193 |
| `u : E d → ℝ`, `hu : Integrable u (volume.restrict Ω)` | source | f ∈ L^1(U) |
| `hper : ∫⁻ t, variation Ω (indicator {x ∣ t < u x} 1) < ⊤` | source | ∫ ‖∂E_t‖(U) dt < ∞, with the perimeter replaced by the divergence supremum (also meaningful where E_t does not have locally finite perimeter, where it is ∞; this is the right reading of the source) |
| conclusion `MemBV Ω u` | source | f ∈ BV(U) |

Constants: none; no constants in the conclusion.

## Mathematical check of the printed Statement

True. Layer-cake: for φ in the test class, ∫_Ω u div φ = ∫_t (∫_Ω (1_{E_t} − 1_{t<0}) div φ) dt by Fubini (u ∈ L^1, div φ bounded with compact support); ∫_Ω div φ = 0 since φ has compact support inside Ω (it is C^1 on all of E and vanishes off Ω), so the constant term drops. Each inner integral is ≤ V_Ω(1_{E_t}), and the outer integrand is measurable, so ∫_Ω u div φ ≤ ∫⁻ V_Ω(1_{E_t}) dt even if the right-hand integrand's measurability were not known (a measurable function below a function is below its lower integral). Taking the supremum gives V_Ω(u) ≤ ∫⁻ V < ∞, and u is integrable. No convention is needed that the Statement does not state, except that the integral of a [0,∞]-valued function is the standard extended one, which the Statement says. For a reader: the integrand is measurable (this is proved in Lean through a private lemma needing only a.e.-measurability of u; the sibling note BV-Level-Set-Perimeter-Measurable proves it for BV u only). Not an issue for truth.

## Traps

- Junk values: `∫` in `variation` is 0 for non-integrable integrands, but here the integrands u·div φ are integrable (u ∈ L^1, div φ bounded). `ofReal` truncation harmless. The indicator of {u > t} is bounded, a.e.-measurable on Ω because u is, so its pairings are genuine integrals.
- Vacuity: none. Hypotheses satisfiable (u = 0).
- Restriction/extension of the class: none. Same L^1 and open-set class as the source. The source's E_t lives in U while Lean's is ambient; only values on Ω enter.
- Statement stands alone: yes; V_Ω, E_t and BV are defined in the Statement or in the linked [[Bounded-Variation]]; LaTeX is used.
- Mathlib restatement: no.

Verdict: PASS

Reasons: every hypothesis and the conclusion match Theorem 5.9(ii) on printed p. 212 (checked at PDF 228), the openness is the printed standing assumption, the perimeter is replaced by the supremum that equals it, and I verified the Statement is true without any unstated Lean convention. The page citations (p. 212, p. 213 proof, p. 193 standing assumption) are right.
