# Fidelity comparison: BV-Finite-Derivative-Representation

Auditor: claude (Anthropic family), 2026-11-22.

## How the project encodes BV and the derivative (read in `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`)

- `E d = EuclideanSpace ℝ (Fin d)`, Lebesgue measure; sets `Ω` arbitrary in predicates, openness a hypothesis of results.
- "Bounded variation": `MemBV Ω u = Integrable u (volume.restrict Ω) ∧ variation Ω u < ⊤`; `variation Ω u` is the supremum of `ofReal (∫_Ω u div φ)` over `UnitField d Ω` (global C^1, compact support, `tsupport ⊆ Ω`, Euclidean `‖φ x‖ ≤ 1`). This is Definition 5.1(i), printed p. 194.
- "Variation measure": Mathlib `VectorMeasure.variation`; for functions `V_Ω(u)` = ‖Du‖(U) (Definition 1.30, p. 59).
- "Derivative measure": `HasBVGradient Ω u D`, a predicate with witness `D` (finite, no mass off Ω, componentwise representing identity). Here the iff relates the source's definition of BV (the supremum, `MemBV`) to the existence of such a D, which is exactly what Theorem 5.1 and Remark (ii) say; the witness is on the right side of an iff, not a replacement for BV. Rulings: `pending_decisions.md` line 14 (D4); `docs/SPEC_CHANGES.md` lines 55–57.

## Source premises (before reading the Lean)

Evans–Gariepy, revised edition; PDF = printed + 16 (checked at 193/209, 194/210, 195/211, 196/212, 197/213, 212/228). Text layer present.

- Definition 5.1(i), p. 194: f ∈ BV(U) iff f ∈ L^1(U) and the sup over C^1_c(U;R^n), |φ| ≤ 1 is finite.
- Theorem 5.1, pp. 194–195: f ∈ BV_loc(U) has a Radon measure µ and σ, |σ| = 1 µ-a.e., with ∫ f div φ = −∫ φ·σ dµ.
- Remark (ii), p. 197: for f ∈ BV_loc ∩ L^1, f ∈ BV(U) iff ‖Df‖(U) < ∞. Remark (iii): ‖Df‖(V) = the sup.
Combined: BV(U) iff there is a finite representing vector measure on U (the "if" direction: sup ≤ |D|(U); the "only if": Theorem 5.1 and Remark (ii)).

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | source | dimension |
| `Ω`, `hΩ : IsOpen Ω` | standing | printed p. 193 |
| `u : E d → ℝ` | source | f |
| `MemBV Ω u` (left side) | source | Definition 5.1(i) |
| `∃ D, HasBVGradient Ω u D` (right side): `Integrable u` | source | L^1(U) |
| field `D.variation univ < ⊤` | source | finite measure ‖Df‖(U) < ∞, Remark (ii) |
| field `D.variation Ωᶜ = 0` | ruled | zero-extension convention (SPEC_CHANGES 55–56; D4) |
| fields `D.Integrable φ`, `Integrable (u ∂_iφ)` | typing | meaningful integrals |
| field identity `∫_Ω u ∂_iφ = −(∫ φ dD)_i` | source | Theorem 5.1(ii) componentwise |

Both directions of the iff are present. Constants: none. The Statement also adds "in particular |D|(R^d∖Ω) = 0" which is the field `D.variation Ωᶜ = 0` read out of the definition.

## Proof sketch (that the Statement is true as printed)

(⇐) Let φ be a unit field. Its components φ_i are scalar tests, so ∫_Ω u div φ = Σ_i ∫_Ω u ∂_iφ_i = −Σ_i (∫ φ_i dD)_i = −∫ φ·dD, bounded in absolute value by |D|(E) < ∞ (|φ| ≤ 1, Euclidean polar decomposition). So V_Ω(u) ≤ |D|(E). (⇒) The functional L(φ) = −∫_Ω u div φ on C^1_c(Ω;R^n) is bounded by V_Ω(u) in sup norm, extends to C_c(Ω;R^n) by density, and Riesz gives a finite vector measure on the open Ω with total variation ≤ V_Ω(u); extending by zero gives D. The scalar identity follows by testing on φ e_i. This is EG Theorem 5.1 with finiteness from Remark (ii).

## Traps

- Junk values: pairings integrable (u ∈ L^1, bounded compactly supported div φ), `ofReal` truncation harmless (0 and −φ admissible). The vector-measure integral uses an explicit integrability clause. No junk value witnesses either side.
- Vacuity: none (u = 0).
- Restriction of class: the source treats BV_loc in Theorem 5.1, but the iff is about BV(U) (L^1 and finite mass), exactly Remark (ii); not a restriction of the printed iff. Both directions covered.
- Statement stands alone: yes; BV and "represents the weak gradient" through [[Bounded-Variation]] and [[BV-Derivative]], in LaTeX.
- Mathlib restatement: no.
- Fidelity section: cites Definition 5.1(i), Theorem 5.1 and Remarks (ii)–(iii) on pp. 194–197 (correct) and says plainly that the source's measure on U is specialized to a finite measure on all of R^d with no mass off Ω. The "measure on all of R^d" is the project's encoding, disclosed.

Verdict: PASS

Reasons: the iff is Definition 5.1(i), Theorem 5.1 and Remark (ii) combined, with the zero-extension encoding recorded in D4 and the 3 November SPEC_CHANGES entry; the supremum definition of BV is the source's, and the derivative measure appears only as the witness of the existence side. I verified the Statement is true by my own sketch.
