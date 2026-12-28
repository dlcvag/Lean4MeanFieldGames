# Fidelity comparison: Norm-Inner-LpPairing-Le

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. For `g ∈ L^q(μ; E)` the functional `f ↦ ∫ ⟪g, f⟫ dμ` on `L^p(μ; E)` has norm at most `‖g‖_q`. The Lean uses Mathlib's `ContinuousLinearMap.lpPairing` with `B = innerSL ℝ`, which `lpPairing_eq_integral` identifies with `∫ x, ⟪g x, f x⟫ ∂μ`. The statement is true on any measure space and real inner product space, and no hypothesis is in excess.

## Source premises (read before the Lean)

`literature/papers/GomesUcer2026/main.tex`, lines 1472–1485 and the regularized operator near 1516.

- The source works on `Q = (0,T) × 𝕋^d` with Lebesgue measure and vector fields in `ℝ^d`. Coefficients such as `μ D_pH` (in `L^{γ'}`) are paired with `Dν ∈ L^γ` through `∫_Q (…)·Dν`, and line 1482 asserts these pairings are bounded by `C_{μ,υ}‖(η,ν)‖_X`, i.e. they define elements of the dual.
- This is the standard Hölder bound `|∫ g·f| ≤ ‖g‖_{γ'}‖f‖_γ`; the paper does not number it. Exponents are conjugate, `1 ≤ γ, γ' ≤ ∞`.

## Note against source

The note extracts the Hölder bound as a reusable lemma: arbitrary measure space, real inner product space `E` (not necessarily complete), conjugate `p, q ∈ [1, ∞]` including the endpoints. The source's use is recovered with `E = ℝ^d`, `q = γ'`, `p = γ`. Nothing is restricted.

## Lean against note

`norm_inner_lpPairing_le (g : Lp E q μ) : ‖(innerSL ℝ).lpPairing μ q p g‖ ≤ ‖g‖`, with `[Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]`.

- Mathlib (`MeasureTheory/Function/Holder.lean`, line 149): `lpPairing μ p q B : Lp E p μ →L Lp F q μ →L G := (L1.integralCLM' …).postcomp ∘L B.holderL μ p q 1`, requiring `HolderConjugate` of its two exponents (here `q, p`, supplied by symmetry of the instance), `G` complete (here `ℝ`). `lpPairing_eq_integral` gives `lpPairing μ q p B g f = ∫ x, B (g x) (f x) ∂μ` = `∫ ⟪g x, f x⟫`. So the left side is the operator norm of `F_g` on `L^p(μ;E)`, as the note says.
- Identical to the challenge `Challenges.AnalysisBase.Lp.VectorPairing` (checked).

## Proof sketch (generalization)

`‖F_g f‖ ≤ ‖⟪g,f⟫‖_{L^1} ≤ ‖g‖_q ‖f‖_p` by Cauchy–Schwarz pointwise and Hölder on any measure space, for conjugate `p, q ∈ [1,∞]`; hence `‖F_g‖ ≤ ‖g‖_q`. No completeness of `E` and no σ-finiteness is needed for this direction.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `Ω`, `[MeasurableSpace Ω]`, `μ` | ruled | plan.md section 14, general measures; sketch above |
| `E`, `[NormedAddCommGroup E]`, `[InnerProductSpace ℝ E]` | ruled | plan.md section 14, target spaces (inner product used for the pairing); source `ℝ^d` |
| `p q : ℝ≥0∞` | source | `γ, γ'` |
| `[Fact (1 ≤ p)]`, `[Fact (1 ≤ q)]` | typing | required for `Lp` to be normed and for `holderL`; implied by conjugacy |
| `[p.HolderConjugate q]` | source | conjugate exponents |
| `g : Lp E q μ` | source | the coefficient field |

## Vacuity and junk values

The pairing is Mathlib's native construction through `L1.integralCLM'` applied to the genuine `L^1` class of `⟪g, f⟫`; there is no reliance on the Bochner integral's zero value for non-integrable functions. Hypotheses are satisfiable (e.g. `p = q = 2`).

## Constants and witnesses

The bound has constant 1, independent of everything; matches Hölder.

## Weak target

The note says plainly that this is a reusable bound and not a theorem of the paper, and claims neither equality of norms nor surjectivity. Appropriate.
