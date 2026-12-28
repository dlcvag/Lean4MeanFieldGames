# Fidelity comparison: BV-Derivative-Uniqueness-And-Mass

Auditor: claude (Anthropic family), 2026-11-22.

## How the project encodes BV and the derivative (read in `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`)

- `E d = EuclideanSpace ℝ (Fin d)`, Lebesgue measure; sets `Ω` arbitrary in predicates, openness a hypothesis of results.
- "Bounded variation": `MemBV Ω u = Integrable u (volume.restrict Ω) ∧ variation Ω u < ⊤`, `variation Ω u` the supremum over globally defined C^1 fields, compact support in Ω, Euclidean norm ≤ 1, of `ofReal (∫_Ω u div φ)`. This is Definition 5.1(i), printed p. 194.
- "Variation measure": Mathlib's `VectorMeasure.variation` for a vector measure (partition supremum, Euclidean norm of E); for a function, `V_Ω(u)`, which equals ‖Du‖(U) by Definition 1.30 (p. 59) and Remark (iii) (p. 197).
- "Derivative measure": `HasBVGradient Ω u D`, a predicate with witness `D` on all of E: `Integrable u`, `|D|(E) < ∞`, `|D|(Ωᶜ) = 0`, and the componentwise identity `∫_Ω u ∂_iφ = −(∫ φ dD)_i` for scalar C^1 tests supported in Ω (with explicit integrability clauses). It is the source's [Du] of Theorem 5.1 extended by zero; recorded in `pending_decisions.md` line 14 (D4) and `docs/SPEC_CHANGES.md` lines 55–57.

## Source premises (before reading the Lean)

Evans–Gariepy, revised edition; PDF = printed + 16 (checked at 193/209, 194/210, 195/211, 196/212, 197/213, 212/228). Text layer present.

Theorem 5.1 (pp. 194–195): existence of µ, σ with ∫ f div φ = −∫ φ·σ dµ. Notation (p. 196): [Df] = ‖Df‖σ. Definition 1.30 (printed p. 59): the variation measure of a functional L is µ(V) = sup{L(f) : f ∈ C_c, |f| ≤ 1, spt f ⊆ V} for open V, so ‖Df‖(U) = sup_φ ∫ f div φ is the definition of the mass (the C^1 version is the same by density; Remark (iii) states it for V ⊂⊂ U). Uniqueness of the representing measure and the identity "mass of the derivative = V_Ω(u)" for a given representing D are consequences, not separately numbered.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | source | dimension |
| `Ω`, `hΩ : IsOpen Ω` | standing | open U, p. 193 (and needed for uniqueness) |
| `u : E d → ℝ` | source | f |
| `D D'`, `hD`, `hD'`: field `Integrable u` and finite mass `D.variation univ < ⊤` of `HasBVGradient` | source | as in the sibling notes: finite mass and L^1 are source (BV(U)) |
| `D D'`, `hD`, `hD'`: field `D.variation Ωᶜ = 0` of `HasBVGradient` | ruled | the zero-extension convention (D4, `docs/SPEC_CHANGES.md` lines 55–56) |
| `D D'`, `hD`, `hD'`: integrability clauses of `HasBVGradient` | typing | integrability clauses |
| `D D'`, `hD`, `hD'`: identity field of `HasBVGradient` | source | Theorem 5.1(ii) componentwise |
| conclusion `D = D'` | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas): derived from Theorem 5.1 plus Riesz, not a separately numbered theorem (the note's Fidelity section says so); my own proof sketch below |
| conclusion `D.variation univ = variation Ω u` | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas): derived, no printed counterpart; ‖Df‖(U) = sup (Definition 1.30, p. 59; Remark (iii), p. 197); here for the global mass of the zero-extended measure, equal ‖Df‖(U) as |D|(Ωᶜ) = 0 |

Constants: none.

## Proof sketch

Uniqueness: as in `BV-Derivative-Uniqueness`: D − D' annihilates C^1_c(Ω) in each coordinate, hence vanishes on Borel subsets of the open set Ω by density in C_c(Ω) and Riesz; it vanishes off Ω by hypothesis. Mass identity: (≥) for a unit field φ, |∫ u div φ| = |Σ_i ∫ φ_i dD_i| = |∫ φ·dD| ≤ ∫|φ| d|D| ≤ |D|(E), where I use the polar decomposition of D with the Euclidean norm; the sup is V_Ω(u) ≤ |D|(E). (≤) existence (`memBV_iff_gradient`, the sibling note) gives a representing D'' with |D''|(E) ≤ V_Ω(u); by uniqueness D = D'', so |D|(E) ≤ V_Ω(u). True.

## Traps

- Junk values: `variation` pairings integrable (u ∈ L^1, φ bounded with compact support); `D.variation univ` is the standard total variation (not a junk 0), finite by hypothesis; the Statement's equality is in [0,∞] and both sides are finite here.
- Vacuity: none (u = 0, D = 0).
- Restriction/extension of class: none; BV(U) instead of BV_loc covered by D4. Both listed conclusions are proved (conjunction).
- Statement stands alone: yes; V_Ω from the linked note, in LaTeX.
- Mathlib restatement: no.

## Fidelity section (rule 3)

"Uniqueness on the ambient space and the global mass identity are consequences of the source, not a separately numbered theorem." That is a plain statement that the formalized result is derived from, not printed in, the source. Adequate. The cited pages (pp. 194–195, 196–197) are right.

Verdict: PASS

Reasons: both conclusions are true (sketch above), follow from the printed Structure Theorem and Definition 1.30, with no unstated Lean convention and no `excess` binder; the open-set hypothesis is the printed standing one and necessary; the derived nature of the result is disclosed. The derivative measure is witness data, but that matches D4 in `pending_decisions.md` and the 3 November entry in `docs/SPEC_CHANGES.md`.
