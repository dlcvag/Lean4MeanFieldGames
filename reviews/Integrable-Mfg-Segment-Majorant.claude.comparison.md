# Integrable-Mfg-Segment-Majorant: Claude fidelity audit

Verdict: PASS. The integrand is the "fixed integrable majorant" that Gomes–Üçer's hemicontinuity proof asserts at `main.tex` line 1497. It comes from the growth bounds at lines 1475–1479, applied with |Dυ_λ| ≤ |Dῡ| + |Dυ| and μ_λ ≤ μ̄ + μ. Every exponent in it checks by Hölder. The generalization to any measure, normed groups E, F and signed densities is true (sketch below). The note says plainly that pointwise domination and continuity are not part of this statement.

Auditor: Claude (Anthropic seat). Lean: `AnalysisBase.Lp.integrable_mfg_segment_majorant`. Challenge: `Challenges.AnalysisBase.Lp.GrowthExponents`.

## Premises from the source

Source: Gomes–Üçer, `literature/papers/GomesUcer2026/main.tex` (arXiv 2606.28378), lines 1470–1497.

- Setting: Q = (0,T) × 𝕋ᵈ (finite measure). α, β > 1, β' = β/(β−1), γ = αβ'. (μ, υ) ∈ 𝒦 ⊂ L^β × W^{1,γ}, with μ ≥ 0, so Dυ ∈ L^γ. Test (η, ν) ∈ L^β × W^{1,γ}_T, so η ∈ L^β and Dν ∈ L^γ. V ∈ L^{β'} (Assumption on power growth).
- Lines 1475–1479: |H(·, Dυ, μ)| ≤ C(|Dυ|^α + μ^{β−1} + V), and |μ D_pH · Dν| ≤ Cμ(|Dυ|^{α−1} + μ^{(α−1)(β−1)/α} + V^{(α−1)/α})|Dν|. Each term is integrable by Hölder.
- Line 1497: along the segment (μ_λ, υ_λ), "the growth bounds … applied with |Dυ_λ| ≤ |Dῡ| + |Dυ| and μ_λ ≤ μ̄ + μ, provide a fixed integrable majorant".
- So the source asserts that the following is integrable on Q: [(|Dῡ| + |Dυ|)^α + (μ̄ + μ)^{β−1} + V]|η| + (μ̄ + μ)[(|Dῡ| + |Dυ|)^{α−1} + (μ̄ + μ)^{(α−1)(β−1)/α} + V^{(α−1)/α}]|Dν|.

## Source against note

The note's display is exactly this majorant, without the constant C, with p₀, p₁ = Dῡ, Dυ, m₀, m₁ = μ̄, μ, q = Dν, and absolute values |m_i|, |V|. The generalization is to any measure space, any normed groups E, F for p_i and q, and signed m_i. Proof sketch that it is true: P = ‖p₀‖ + ‖p₁‖ ∈ L^γ, M = |m₀| + |m₁| ∈ L^β. Then:
- P^α ∈ L^{γ/α} = L^{β'}, M^{β−1} ∈ L^{β'}, |V| ∈ L^{β'}, each times |η| ∈ L^β, is in L¹.
- M P^{α−1} ‖q‖: 1/β + (α−1)/γ + 1/γ = 1/β + 1/β' = 1.
- M^{1+(α−1)(β−1)/α} ‖q‖: (1 + (α−1)(β−1)/α)/β + (β−1)/(αβ) = 1/β + (β−1)/β = 1.
- M |V|^{(α−1)/α} ‖q‖: 1/β + (α−1)/(αβ') + 1/(αβ') = 1.

Three-factor Hölder needs no finite measure. All powers have positive exponents of nonnegative bases. The Fidelity section says what is not included: pointwise domination of the actual pairings, continuity, and dominated convergence.

## Note against Lean

Lean (`lean/AnalysisBase/Lp/GrowthExponents.lean`, as printed in the note) and challenge (`Challenges/AnalysisBase/Lp/GrowthExponents.lean:56`) are identical. Here γ is written `a * (b / (b - 1))` and β' is written `b / (b - 1)`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `Ω`, `[MeasurableSpace Ω]`, `μ` | ruled | Generalization from the finite cylinder Q to any measure, allowed by plan.md section 14. Proof sketch above |
| `E`, `F`, `[NormedAddCommGroup E]`, `[NormedAddCommGroup F]` | ruled | ℝᵈ generalized to normed groups. Only norms enter (plan.md section 14, sketch above) |
| `a b : ℝ`, `ha : 1 < a`, `hb : 1 < b` | source | α, β > 1 |
| `hp₀`, `hp₁ : MemLp p_i (ofReal γ)` | source | Dῡ, Dυ ∈ L^γ |
| `hm₀`, `hm₁ : MemLp m_i (ofReal b)` | source | μ̄, μ ∈ L^β (sign generalized, with absolute values in the display) |
| `hV : MemLp V (ofReal β')` | source | V ∈ L^{β'} |
| `hη : MemLp η (ofReal b)` | source | η ∈ L^β |
| `hq : MemLp q (ofReal γ)` | source | Dν ∈ L^γ |

Conclusion: `Integrable` of the displayed function, matching the note's display term by term, with `(a - 1) / a * (b - 1)` = (α−1)(β−1)/α. `ENNReal.ofReal` of γ, β, β' > 0 is exact.

## Vacuity, junk values, readability

- The hypotheses hold with all fields 0.
- rpow bases are norms, absolute values or sums of them, so they are ≥ 0. Exponents a, b − 1, a − 1, (a−1)/a and (a−1)(b−1)/a are all > 0, so 0^x = 0 is genuine. There are no integrals in the statement.
- The Statement is true as mathematics. The note is honest that this is only the majorant, not the hemicontinuity.

## Constants and witnesses

There are none: integrability of an explicit function.

## Mechanical warnings

None.
