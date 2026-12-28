# Density-Power-Iterated-Holder-Interpolation: Claude fidelity audit

Verdict: PASS. The Lean states GPV Lemma 4.18's inequality, with κ = 2/(d(θ−1)+2) and 2* = 2d/(d−2). The setting is generalized from smooth nonnegative m on 𝕋ᵈ to a.e. nonnegative m on any measure space, with real d > 2 and β > 0. The proof sketch below shows the general statement is true. Integrability of the left side is concluded, not assumed, so no Bochner junk value enters.

Auditor: Claude (Anthropic seat). Lean: `AnalysisBase.Lp.integral_rpow_mul_le_rpow_mul_rpow_iterated`. Challenge: `Challenges.AnalysisBase.Lp.RegularityInequalities`.

## Premises from the source

Source: GPV 2016, `literature/books/GomesPimentelVoskanyan2016.pdf`, Section 4.4.3, printed p. 44 (with (4.21) on p. 42).

- Standing: β_{n+1} = θβ_n with θ > 1 (4.21), and β_0 > 1, so β_n > 1. d > 2 is fixed in Section 4.4.3, and 2* = 2d/(d−2).
- Lemma 4.18: let m : 𝕋ᵈ → ℝ, d > 2, be smooth and non-negative. Then ∫ m^{β_{n+1}} ≤ (∫ m^{β_n})^{θκ} (∫ m^{2*β_{n+1}/2})^{2(1−κ)/2*}, where κ = 2/(d(θ−1)+2) (4.27).
- Proof: Hölder (interpolation) with 1/(θβ_n) = κ/β_n + 2(1−κ)/(2*θβ_n) (4.28), with 0 ≤ κ ≤ 1.
- Quantifiers: for each d > 2, θ > 1, β_n, and each m. There are no constants.

## Source against note

With β = β_n, the note's inequality is (4.27)–(4.28) verbatim, with s = 2*. The generalization, recorded in the Fidelity section, is to an arbitrary measure space, a.e. nonnegative m with the two endpoint powers integrable, real d > 2, and β > 0. Proof sketch that the general statement is true: let λ = θκ = 2θ/(d(θ−1)+2). Then 0 < λ < 1, since λ < 1 ⇔ (d−2)θ > d−2 ⇔ θ > 1. Also 1 − λ = 2(1−κ)/s, by 1 = θκ + 2(1−κ)/s, which is (4.28) times θβ. And θβ = λβ + (1−λ)·sθβ/2. So m^{θβ} = (m^β)^λ (m^{sθβ/2})^{1−λ} a.e. (where m ≥ 0), and Hölder with exponents 1/λ and 1/(1−λ) gives integrability and ∫ m^{θβ} ≤ (∫ m^β)^λ (∫ m^{sθβ/2})^{1−λ}. Neither finiteness of μ, nor smoothness, nor integrality of d is used. This is a section 14 generalization (general measure, no geometry), with an identified use in the Moser iteration.

## Note against Lean

Lean (`lean/AnalysisBase/Lp/RegularityInequalities.lean:623`) and the challenge (`:86` of the challenge file) are identical. `let s`, `let κ` are transparent abbreviations.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `α`, `[MeasurableSpace α]`, `μ` | ruled | Generalization from 𝕋ᵈ with Lebesgue measure to any measure space, allowed by plan.md section 14. Proof sketch above |
| `d : ℝ`, `hd : 2 < d` | source | d > 2 (Section 4.4.3, Lemma 4.18). Real d is harmless, since only s depends on it |
| `θ : ℝ`, `hθ : 1 < θ` | source | (4.21) |
| `β : ℝ`, `hβ : 0 < β` | standing | β = β_n > 1 standing, weakened to β > 0, which still holds by the sketch |
| `m : α → ℝ`, `hm_nonneg : 0 ≤ᵐ[μ] m` | source | "non-negative function", generalized from smooth to a.e. nonnegative (plan.md section 14) |
| `hm_β : Integrable (m ^ β)` | typing | Automatic for smooth m on 𝕋ᵈ, and needed so the Bochner integral on the right is not a junk 0 |
| `hm_sob : Integrable (m ^ (s·θβ/2))` | typing | As above, for the second factor |

Conclusion: `Integrable (m ^ (θβ)) ∧ ∫ m^{θβ} ≤ (∫ m^β)^{θκ} · (∫ m^{sθβ/2})^{2(1−κ)/s}`. This matches the source's display, with exponents exactly as printed.

## Vacuity, junk values, readability

- The hypotheses hold for m ≡ 1 on a probability space.
- rpow with a negative base is junk, but m ≥ 0 a.e. All three integrals are of integrable functions: the two assumed, and the third concluded. The bases of the outer rpow are integrals of nonnegative functions, so they are ≥ 0.
- The Statement is true as mathematics.

## Constants and witnesses

There are none: the inequality has constant 1, as in the source.

## Mechanical warnings

None.
