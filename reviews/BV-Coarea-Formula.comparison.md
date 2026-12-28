# Fidelity comparison: BV-Coarea-Formula

Auditor: claude (Anthropic family), 2026-11-22.

## How the project encodes BV (read in `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`)

- Space: `E d = EuclideanSpace ℝ (Fin d)`, Lebesgue measure; domains are arbitrary sets in the predicates, with openness as a hypothesis of results.
- "Bounded variation" (`MemBV Ω u`): `Integrable u (volume.restrict Ω) ∧ variation Ω u < ⊤`, with `variation Ω u = ⨆ φ : UnitField d Ω, ofReal (∫_Ω u div φ)` over globally defined C^1 fields with compact support in Ω and Euclidean norm ≤ 1. This is Definition 5.1(i), printed p. 194 (C^1_c(U;R^n), |φ| ≤ 1), not boxes or the torus.
- "Variation measure": not built as a measure; `V_Ω(u)` plays the role of ‖Du‖(U), and `V_Ω(1_E)` the role of ‖∂E‖(U). They agree (Definition 1.30, printed p. 59; Remark (iii), p. 197; the project's `gradient_unique_mass`).
- "Derivative measure": `HasBVGradient` (witness vector measure on all of E); not used here.

## Source premises (before reading the Lean)

Evans–Gariepy, revised edition; PDF = printed + 16, confirmed at printed 193/PDF 209, 194/PDF 210 and 212/PDF 228. Text layer used.

Theorem 5.9(i), printed p. 212 (PDF 228): U open; f ∈ BV(U), E_t = {x ∈ U : f > t}. Then E_t has finite perimeter (in U) for L^1-a.e. t, and ‖Df‖(U) = ∫_{−∞}^{∞} ‖∂E_t‖(U) dt. Lemma 5.1 on the same page gives measurability of the integrand. "Finite perimeter in U" is Definition 5.1(ii): χ_E ∈ BV(U), which includes χ_E ∈ L^1(U).

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | source | dimension n |
| `Ω`, `hΩ : IsOpen Ω` | standing | open U, printed p. 193 |
| `u : E d → ℝ`, `hu : MemBV Ω u` | source | f ∈ BV(U) |
| conclusion 1: `∀ᵐ t, variation Ω (indicator {x ∣ t < u x} 1) < ⊤` | standing | The printed conclusion "E_t has finite perimeter" read literally (χ_{E_t} ∈ L^1(U)) is false when |U| = ∞; see below. The Lean states the finite-perimeter (finite-variation) part only, which is what the source means and what is true. Possible source erratum |
| conclusion 2: `variation Ω u = ∫⁻ t, variation Ω (indicator {x ∣ t < u x} 1)` | source | ‖Df‖(U) = ∫ ‖∂E_t‖(U) dt, equality in [0,∞] |

Constants: none.

## Mathematical check and the erratum

Statement true: for u ∈ BV(Ω) the layer-cake identity gives V_Ω(u) ≤ ∫ V_Ω(1_{E_t}) dt (see BV-Coarea-Converse); the reverse inequality is the source's smooth approximation argument (pp. 213–215), and V_Ω(u) < ∞ then gives a.e. finiteness. The integrand is measurable by Lemma 5.1 (sibling note), so the Lebesgue integral in the Statement is the genuine one.

Literal source conclusion is false for |U| = ∞: take U = R^n, f = 0 ∈ BV(U). For every t < 0, E_t = U, and χ_U is not in L^1(U), so E_t does not have finite perimeter in the sense of Definition 5.1(ii), although ‖∂E_t‖(U) = 0. The note says this plainly in its Fidelity section, and the Statement asserts the true, weaker claim (finite variation). When |U| < ∞ the two readings coincide. So the omission of the L^1 clause of "finite perimeter" is a correction of the source, not a dropped conclusion; I classify it `standing`-like (a necessary correction) and list it as a possible erratum. I would have failed an omission of a true conclusion.

## Traps

- Junk values: `variation` uses `∫` which is 0 for non-integrable integrands; here the integrands (u or an indicator of an a.e.-measurable set, times a bounded compactly supported div φ) are integrable. `ofReal` truncation harmless. `∫⁻` of an extended-valued measurable function: fine.
- Vacuity: none (u = 0 satisfies the hypotheses).
- Extra hypothesis/restricted class: none beyond the printed ones. Ambient E_t versus E_t ⊂ U: only values on Ω matter.
- Statement stands alone: yes; V_Ω, BV, E_t are defined in the Statement and the linked note, in LaTeX.
- Mathlib restatement: no.

Verdict: PASS

Reasons: both conclusions are the source's Theorem 5.9(i) (printed p. 212, PDF 228) with perimeters/variation measures expressed by the equal divergence suprema, hypotheses are exactly f ∈ BV(U) and openness. The one deviation (finite variation rather than literally χ_{E_t} ∈ L^1) corrects a literal falsehood of the printed statement on infinite-measure domains and is disclosed plainly in the note's Fidelity section. The parent should note this as a possible erratum in Evans–Gariepy Theorem 5.9(i).
