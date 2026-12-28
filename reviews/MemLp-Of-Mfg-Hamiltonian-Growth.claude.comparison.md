# Fidelity comparison: MemLp-Of-Mfg-Hamiltonian-Growth

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is the `L^{β'}` membership step of the well-definedness argument in Gomes–Üçer (`main.tex` lines 1472–1475), abstracted to a general measure space, a general normed group for the momentum, and a signed density. Each generalization is true by the sketch below and is the setting plan.md section 14 prescribes for `L^p` estimates. No `excess` hypothesis.

## Source premises (read before the Lean)

`literature/papers/GomesUcer2026/main.tex`.

- Line 605–606: `α > 1`, `β > 1` fixed; line 618: `β' := β/(β−1)`. `γ = αβ'` (line 1472).
- Assumption 2 (lines 611–624): `C > 0`, `V ∈ L^{β'}(Q; ℝ_0^+)`, bounds for a.e. `(t,x) ∈ Q` and all `(p, m) ∈ ℝ^d × ℝ_0^+`. Line 627: upper bound `H ≤ C(|p|^α + V) − m^{β−1}/C`; line 616: lower bound.
- Lines 1472–1475: for `υ ∈ W^{1,γ}(Q)`, `μ ∈ L^β(Q)`, `μ ≥ 0`: `|H(t,x,Dυ,μ)| ≤ C(|Dυ|^α + μ^{β−1} + V)`, and since `|Dυ|^α ∈ L^{γ/α} = L^{β'}`, `μ^{β−1} ∈ L^{β'}`, `V ∈ L^{β'}`, the Hamiltonian term lies in `L^{β'}(Q)`. `Q = (0,T) × 𝕋^d` has finite measure; measurability of `H(t,x,Dυ,μ)` comes from the source's standing regularity of `H` (Carathéodory/continuity in `(p,m)`).
- Quantification: for every admissible `(μ, υ)`; constant `C` from the assumption.

## Note against source

The note keeps the growth bound and the three integrability facts, and concludes `H ∈ L^{β'}`. It drops finiteness of `μ`, `V ≥ 1`/`V ≥ 0`, `m ≥ 0` (replaced by `|m|`), and allows `C ≥ 0`. These are generalizations, not restrictions: the source instance is recovered with `Ω = Q`, `E = ℝ^d`, `p = Dυ`, `m = μ ≥ 0`.

## Lean against note

Signature identical to the challenge `Challenges.AnalysisBase.Lp.GrowthExponents` (checked verbatim). Exponents: `ENNReal.ofReal (a * (b/(b−1)))` = `γ`, `ofReal b` = `β`, `ofReal (b/(b−1))` = `β'`; all are finite and > 1 since `a, b > 1`. Growth bound `|H z| ≤ C * (‖p z‖^a + |m z|^(b−1) + |V z|)` a.e.: bases are nonnegative, so `Real.rpow` has no sign junk.

## Proof sketch for the generalization (section 14 ruling)

On any measure space: `‖p‖^α ∈ L^{β'}` because `∫ (‖p‖^α)^{β'} = ∫ ‖p‖^{γ} < ∞`; `|m|^{β−1} ∈ L^{β'}` because `(β−1)β' = β`; `V ∈ L^{β'}`. `L^{β'}` is a vector space for `β' ≥ 1` on any measure space, so the majorant `C(‖p‖^α + |m|^{β−1} + |V|) ∈ L^{β'}`; an a.e. strongly measurable `H` dominated a.e. by it is in `L^{β'}`. No finiteness of `μ` or sign of `m` is used. True.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `Ω`, `[MeasurableSpace Ω]`, `μ : Measure Ω` | ruled | plan.md section 14 (general measures for `L^p` estimates); source has `Q` with Lebesgue measure; sketch above |
| `E`, `[NormedAddCommGroup E]` | ruled | plan.md section 14 (target spaces: only the structure used); source `ℝ^d`; only `‖·‖` is used |
| `a b C : ℝ` | source | `α, β, C` |
| `ha : 1 < a` | source | line 605 |
| `hb : 1 < b` | source | line 605 |
| `hC : 0 ≤ C` | source | source has `C > 0`; `C ≥ 0` is weaker |
| `p : Ω → E` | source | `Dυ` |
| `m V H : Ω → ℝ` | source | `μ`, `V`, the composed Hamiltonian |
| `hp : MemLp p γ μ` | source | `Dυ ∈ L^γ` |
| `hm : MemLp m β μ` | source | `μ ∈ L^β` |
| `hV : MemLp V β' μ` | source | Assumption 2 |
| `hH : AEStronglyMeasurable H μ` | standing | measurability of `H(t,x,Dυ,μ)` from the source's standing regularity of `H` |
| `hgrowth` | source | line 1474 bound (with `|m|` for `μ ≥ 0`) |

## Vacuity and junk values

No integrals or derivatives are totalized. Hypotheses are satisfiable (all functions zero). `MemLp` is Mathlib's genuine predicate.

## Constants and witnesses

None in the conclusion; it is a membership statement. The source gives no norm bound at this step, so nothing is lost.

## Weak target

This is a lemma extracted from the proof of the well-definedness proposition, as the note says; it is not presented as a numbered theorem of the paper.
