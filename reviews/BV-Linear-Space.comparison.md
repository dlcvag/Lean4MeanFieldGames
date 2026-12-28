# Fidelity comparison: BV-Linear-Space

Auditor: claude (Anthropic family), 2026-11-22.

## How the project encodes BV (read in `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`)

- `E d = EuclideanSpace ℝ (Fin d)`, Lebesgue measure; sets arbitrary in the predicates, openness a hypothesis of results.
- "Bounded variation": `MemBV Ω u = Integrable u (volume.restrict Ω) ∧ variation Ω u < ⊤`, `variation Ω u` the supremum of `ofReal (∫_Ω u div φ)` over `UnitField d Ω` (globally defined C^1 fields with compact support, `tsupport ⊆ Ω`, Euclidean norm ≤ 1). This is Definition 5.1(i), printed p. 194. Not boxes, not the torus.
- "Variation measure": not needed here; the supremum is the source's ‖Du‖(U) (Definition 1.30, p. 59).
- "Derivative measure": `HasBVGradient` (witness); not used here.

## Source premises (before reading the Lean)

Evans–Gariepy, revised edition; PDF = printed + 16 (checked at printed 193/209, 194/210, 212/228). Text layer present.

Definition 5.1(i), printed p. 194: U open (p. 193); BV(U) is the set of f ∈ L^1(U) with finite sup of ∫ f div φ over φ ∈ C^1_c(U;R^n), |φ| ≤ 1. The text speaks of "the space of functions of bounded variation" but prints no statement or proof that BV(U) is closed under sums and scalar multiples. The formalized statement is therefore not printed; it is an elementary consequence of the definition: ∫ (u+v) div φ = ∫ u div φ + ∫ v div φ and ∫ c u div φ = c ∫ u div φ.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | source | dimension |
| `Ω`, `hΩ : IsOpen Ω` | standing | open U, p. 193 |
| `u v : E d → ℝ`, `hu hv : MemBV Ω ·` | source | u, v ∈ BV(U) |
| `c : ℝ` | source | real scalar |
| conclusion `MemBV Ω (u + v)` | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas): closure under sums is not printed in the source, an elementary consequence of the definition (the note's Fidelity section says so; my own proof sketch below) |
| conclusion `MemBV Ω (c • u)` | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas): closure under scalar multiples is not printed in the source, an elementary consequence of the definition (the note's Fidelity section says so; my own proof sketch below) |

Both conclusions the Statement lists are proved. Constants: none (the estimates V(u+v) ≤ V(u) + V(v) and V(cu) = |c| V(u) are the mechanism, not part of the conclusion).

## Proof sketch (own)

u + v and c u are integrable on Ω. For a unit field φ, ∫_Ω (u+v) div φ = ∫_Ω u div φ + ∫_Ω v div φ ≤ V(u) + V(v) (integrands integrable since div φ bounded with compact support), so V(u+v) ≤ V(u) + V(v) < ∞; ∫_Ω c u div φ = c ∫_Ω u div φ; replacing φ by −φ when c < 0 gives V(cu) = |c| V(u) < ∞. The truncation by `ofReal` is harmless since both 0 and −φ are admissible. The Lean proof does this through `variation_seminorm`.

## Traps

- Junk values: the `∫` in `variation` is zero for a non-integrable integrand, but integrands are integrable for integrable u, v, so no junk enters; the sum u + v has no `∞ − ∞` issue since `ofReal` and sup over finite reals. Statement true without convention.
- Vacuity: none (u = v = 0).
- Restriction of class: none; real scalars only, as in the source's real-valued f. The empty domain and d = 0 are covered and true.
- Statement stands alone: yes; BV defined in the Statement (L^1 and finite variation) via [[Bounded-Variation]], in LaTeX.
- Mathlib restatement: no (needs `variation_seminorm`; not a Mathlib lemma).
- Fidelity section (rule 3): "This is an elementary consequence of Evans–Gariepy ... Definition 5.1(i), printed p. 194 ... It is not a separately numbered theorem on those pages." That plainly says it is a consequence, not a printed result. Adequate; I judged by the mathematics, wrote my own sketch, and this is a project lemma (smooth case of nothing; it is the linear-structure remark).

Verdict: PASS

Reasons: the statement is true, the hypotheses are exactly the source's BV conditions with the standing openness, the Fidelity section discloses that the result is a consequence of the definition and not a printed theorem, and every binder is classified without `excess`.
