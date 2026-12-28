# Density-Power-Lq-Holder-Interpolation: Claude fidelity audit

Verdict: PASS. The assigned declaration is GPV (4.24), the Hölder step of Lemma 4.14, with q and κ as in (4.22)–(4.23), generalized to any measure space. The second declaration combines it with a Sobolev bound that is stated as an explicit hypothesis. Both the Statement and the Fidelity section say so. Both are true as written, and no Bochner junk value enters.

Auditor: Claude (Anthropic seat). Lean: `AnalysisBase.Lp.integral_rpow_mul_le_rpow_mul_rpow_of_kappa` (assigned) and `AnalysisBase.Lp.integral_rpow_mul_le_of_sobolev_bound` (also listed by the note, checked too). Challenge: `Challenges.AnalysisBase.Lp.RegularityInequalities`.

## Premises from the source

Source: GPV 2016, `literature/books/GomesPimentelVoskanyan2016.pdf`, Section 4.4.2, printed pp. 41–42.

- Standing: β_{n+1} = θβ_n with θ > 1 (4.21), β_0 > 1. 2* = 2d/(d−2), so d > 2 is implicit. q is chosen with 1 < q < d/(d−2) (4.22), and κ = (d + 2q − dq)/(q[(θ−1)d + 2]) (4.23), from 1/(qβ_{n+1}) = κ/β_n + 2(1−κ)/(2*β_{n+1}).
- Lemma 4.14: let m : 𝕋ᵈ → ℝ be smooth and non-negative with ∫ m = 1. Then there is C with ‖m^{β_{n+1}}‖_{L^q} ≤ C (∫ m^{β_n})^{θκ} [1 + (∫ |D m^{β_{n+1}/2}|²)^{1−κ}].
- Proof: Hölder gives (4.24): ‖m^{β_{n+1}}‖_{L^q} ≤ (∫ m^{β_n})^{θκ} (∫ m^{2*β_{n+1}/2})^{2(1−κ)/2*}. Proposition 4.10 (the torus Sobolev inequality, using ∫ m = 1) gives (4.25), and combining them gives the lemma.

## Source against note

- First bullet: (4.24) with β = β_n and s = 2*. Note that ‖m^{θβ}‖_{L^q} = (∫ m^{qθβ})^{1/q}. Proof sketch on any measure space: (4.23) is equivalent to 1/(qθβ) = κ/β + (1−κ)/(sθβ/2). For 1 < q < d/(d−2) and θ > 1, 0 < κ < 1: κ > 0 ⇔ q(d−2) < d, and κ < 1 ⇔ qθ > 1. The Lyapunov interpolation inequality ‖m‖_{qθβ} ≤ ‖m‖_β^κ ‖m‖_{sθβ/2}^{1−κ}, which is Hölder and needs no finiteness of μ, raised to the power θβ gives the display and the integrability of m^{qθβ}. The source's ∫ m = 1 and smoothness are not needed for this step.
- Second bullet: the same with the Sobolev step replaced by the hypothesis (∫ m^{sθβ/2})^{2/s} ≤ C_S(1 + G), giving ≤ C_S^{1−κ}(∫ m^β)^{θκ}(1 + G^{1−κ}), by (1+G)^{1−κ} ≤ 1 + G^{1−κ} for 0 < 1−κ < 1. With G = ∫ |D m^{θβ/2}|² this is the source's Lemma 4.14 with an explicit constant. The note states the hypothesis in its Statement, and its Fidelity section says the torus Sobolev estimate (4.25) is abstracted as `hsob`. So it does not present the Sobolev inequality as proved. It would be clearer to say in so many words that the source's Lemma 4.14 also proves the Sobolev step, which this note assumes, but the disclosure is unambiguous as written.

## Note against Lean

Lean (`lean/AnalysisBase/Lp/RegularityInequalities.lean:544`, `:561`) and the challenge (`:59`, `:72`) are identical.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `α`, `[MeasurableSpace α]`, `μ` | ruled | Generalization from 𝕋ᵈ to any measure space, allowed by plan.md section 14. Proof sketch above |
| `d : ℝ`, `hd : 2 < d` | standing | Implicit in 2* = 2d/(d−2) and (4.22) |
| `θ : ℝ`, `hθ : 1 < θ` | source | (4.21) |
| `β : ℝ`, `hβ : 0 < β` | standing | β_n > 1 standing, weakened to β > 0, still true by the sketch |
| `q : ℝ`, `hq1 : 1 < q`, `hqd : q < d / (d - 2)` | source | (4.22) |
| `m : α → ℝ`, `hm_nonneg : 0 ≤ᵐ[μ] m` | source | "non-negative", generalized from smooth (plan.md section 14) |
| `hm_β : Integrable (m ^ β)` | typing | Automatic for smooth m on 𝕋ᵈ, and keeps the right-hand integral from being a junk 0 |
| `hm_sob : Integrable (m ^ (s·θβ/2))` | typing | As above |
| `C_S : ℝ`, `hCS : 0 < C_S` (second form) | ruled | The constant of the abstracted Sobolev step. A stepping stone, decided by the owner on 22 November 2026 (plan.md section 7): the Statement names the hypothesis and the Fidelity section says the Sobolev estimate is abstracted |
| `G : ℝ`, `hG : 0 ≤ G` (second form) | ruled | Stands for ∫ \|D m^{θβ/2}\|² ≥ 0. Same ruling, decided 22 November 2026 |
| `hsob : (∫ m^{sθβ/2})^{2/s} ≤ C_S (1 + G)` (second form) | ruled | The abstracted (4.25) / Proposition 4.10. Same ruling, decided 22 November 2026 |

Conclusions: `Integrable (m^{qθβ}) ∧ (∫ m^{qθβ})^{1/q} ≤ (∫ m^β)^{θκ} (∫ m^{sθβ/2})^{2(1−κ)/s}`, and `… ≤ C_S^{1−κ} (∫ m^β)^{θκ} (1 + G^{1−κ})`. Both match the Statement.

## Vacuity, junk values, readability

- The hypotheses hold for m ≡ 1 on a probability space, with G = 0 and C_S = 1.
- rpow with a negative base is junk, but m ≥ 0 a.e. and all integrals are of nonnegative integrable functions (one integrability is concluded). C_S > 0 and G ≥ 0, so their powers are genuine.
- The Statement is true as mathematics.

## Constants and witnesses

The first form has constant 1, sharper than the source's C. The second has the explicit constant C_S^{1−κ}, depending only on the Sobolev constant and κ, which matches the source's C.

## Mechanical warnings

None.
