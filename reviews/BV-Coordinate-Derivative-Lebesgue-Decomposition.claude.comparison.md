# Fidelity comparison: BV-Coordinate-Derivative-Lebesgue-Decomposition

Auditor: claude (Anthropic family), 2026-11-22.

## How the project encodes BV and the derivative (read in `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`)

- `E d = EuclideanSpace ℝ (Fin d)`, Lebesgue measure; sets `Ω` arbitrary in the predicates.
- "Bounded variation": `MemBV Ω u = Integrable u (volume.restrict Ω) ∧ variation Ω u < ⊤` with `variation` the supremum of `ofReal (∫_Ω u div φ)` over globally defined C^1 fields, compact support, `tsupport ⊆ Ω`, Euclidean norm ≤ 1. This is Definition 5.1(i), printed p. 194. Not used directly in this note.
- "Variation measure" ‖Df‖: for a vector measure, Mathlib's `VectorMeasure.variation` (supremum over partitions of Σ‖D(A_i)‖, Euclidean norm in E); for a function, the supremum `V_Ω(u)`.
- "Derivative measure": `HasBVGradient Ω u D`, a predicate with a given witness `D : VectorMeasure (E d) (E d)`: `Integrable u (vol|Ω)`, `|D|(E) < ∞`, `|D|(Ωᶜ) = 0`, and for each scalar C^1 test φ with compact support in Ω: φ is `D`-integrable, `u ∂_iφ` is integrable on Ω, and `∫_Ω u ∂_iφ = −(∫ φ dD)_i`. For open Ω and BV u this is the source's [Du] = ‖Du‖σ of Theorem 5.1 (printed pp. 194–195) and Notation (p. 196), extended by zero off Ω; existence and the equivalence with MemBV are the sibling `BV-Finite-Derivative-Representation`. The derivative measure is thus given as data, but the note's claim is a property of any such D, not a definition of BV; the project definition of BV itself is the supremum, which is the source's. Recorded ruling for the predicate: `pending_decisions.md` line 14 (D4, "Du the representing finite vector measure") and `docs/SPEC_CHANGES.md` section "3 November 2026" (lines 55–57, finite variation and zero variation off the domain).

## Source premises (before reading the Lean)

Evans–Gariepy, revised edition; PDF = printed + 16, confirmed at printed 193/PDF 209, 194/PDF 210, 195/PDF 211, 196/PDF 212, 197/PDF 213, and 212/PDF 228. Text layer present.

"More Notation", printed pp. 196–197 (PDF 212–213): for f ∈ BV_loc(U), µ^i = ‖Df‖σ^i. By the Lebesgue Decomposition Theorem 1.31 (printed p. 52), µ^i = µ^i_ac + µ^i_s with µ^i_ac ≪ L^n and µ^i_s ⟂ L^n; µ^i_ac = L^n f_i with f_i ∈ L^1_loc(U). This is notation built on Theorem 1.31, not a numbered theorem; it is in U, for each coordinate.

## Binder table (declaration `HasBVGradient.coord_decomposition`)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | source | dimension n |
| `Ω : Set (E d)` (no openness) | ruled | More general than the source's open U; true without openness (see proof sketch). Recorded: `docs/SPEC_CHANGES.md` lines 55–57 (openness is a hypothesis of uses, not stored in predicates) |
| `u : E d → ℝ` | source | f |
| `hD : HasBVGradient Ω u D`, field `Integrable u (vol∣Ω)` | source | f ∈ L^1(U) |
| `hD` field `D.variation univ < ⊤` | source | finite total variation; BV(U) rather than BV_loc (Remark (ii), p. 197). A restriction from BV_loc to BV(U), covered by D4 (`pending_decisions.md` line 14: "u ∈ L^1(Ω) … finite vector measure") |
| `hD` field `D.variation Ωᶜ = 0` | ruled | zero-extension convention, `docs/SPEC_CHANGES.md` lines 55–56 |
| `hD` field `∀ φ : ScalarTest, D.Integrable φ.val` | typing | makes the integral meaningful (automatic for bounded φ and finite D) |
| `hD` field `Integrable (u * ∂_iφ) (vol∣Ω)` | typing | meaningful integral (automatic) |
| `hD` field `∫_Ω u ∂_iφ = −(∫ φ dD)_i` | source | Theorem 5.1(ii) componentwise, vector tests φ e_i (p. 194–195; Notation (i), p. 196) |
| `i : Fin d` | source | coordinate i |
| conclusion: `Integrable (μ.rnDeriv ρ) ρ` | source | f_i ∈ L^1 (here L^1, not only L^1_loc, as D is finite) |
| conclusion: `μ = ρ.withDensityᵥ (μ.rnDeriv ρ) + μ.singularPart ρ` | source | µ^i = µ^i_ac + µ^i_s |
| conclusion: `(μ.singularPart ρ).variation ⟂ₘ ρ` | source | µ^i_s ⟂ L^n |
| conclusion: `(μ.singularPart ρ).variation Ωᶜ = 0` and `(withDensity part).variation Ωᶜ = 0` | ruled | zero-extension convention (the source has measures on U only); `docs/SPEC_CHANGES.md` lines 55–56 |

Here μ = `D.mapRange (proj i)` is the signed measure A ↦ (D(A))_i, ρ = `volume.restrict Ω`.

Constants: none.

## Proof sketch (more general than source: Ω arbitrary)

μ is a finite signed measure with |μ| ≤ |D| (the coordinate has norm at most the Euclidean norm), so |μ|(Ωᶜ) = 0. ρ is σ-finite (a restriction of Lebesgue measure), so the Lebesgue decomposition of a finite signed measure with respect to ρ exists: μ = f ρ + μ_s with f = dμ/dρ ∈ L^1(ρ) and |μ_s| ⟂ ρ. The Jordan decomposition and uniqueness give |fρ|, |μ_s| ≤ |μ|, so both vanish on Ωᶜ. Nothing uses openness. For nonmeasurable Ω the restriction is the usual outer-measure one and the argument is unchanged. For open Ω this is the source's coordinatewise decomposition of the restriction of D to Ω.

## Traps

- Junk values: `rnDeriv`, `singularPart` are the junk-free Mathlib ones for a finite signed measure and a σ-finite measure. No `fderiv`/integral junk is relied on: the clauses are explicit integrability clauses, and the conclusion only uses measure facts.
- Vacuity: no, since `HasBVGradient` is satisfiable (zero function, zero measure).
- Restriction of class: BV(U) rather than BV_loc(U); covered by D4. No omitted conclusion: the source's only assertions are the decomposition, the density, and µ_s ⟂ L^n; Lean has all three, with additional support statements.
- Statement stands alone: the Statement defines μ, ρ, f_μ, μ_s in the text and uses [[BV-Derivative]] for the representing relation; LaTeX throughout. Minor: [[BV-Derivative]]'s printed Statement assumes Ω open while this Statement says Ω ⊆ R^d; the Lean predicate is defined for all sets, so the Statement is a harmless generalization.
- Fidelity text: cites §5.1 More Notation, pp. 196–197 (correct). It does not name Theorem 1.31 (p. 52), which supplies the decomposition; the challenge docstring does. This is the source's notation, so it is printed; no rule-3 problem.
- Mathlib restatement: no. The proof applies the project's `signedMeasure_decomposition*` lemmas (which wrap Mathlib's Lebesgue decomposition for signed measures); more than one or two Mathlib lemmas are involved in the whole.

Verdict: PASS

Reasons: all three source assertions (density in L^1, decomposition, singular part singular) are present for each coordinate; the extra support conclusions follow from the zero-extension convention recorded in `docs/SPEC_CHANGES.md`; openness is dropped, which strengthens the statement, and I verified it is true. The derivative measure is witness data, but this note only claims a property of any such witness, and the witness predicate is recorded in D4 and SPEC_CHANGES.
