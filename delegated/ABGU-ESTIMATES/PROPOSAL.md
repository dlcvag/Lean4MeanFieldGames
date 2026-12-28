# ABGU-ESTIMATES: proposal

Both results are in the paper's package, namespace `RankingMFPChallenge.Existence`, files
`Existence/ReferenceEnergy.lean` and `Existence/Estimates.lean`. Setting for both: `T > 0`,
`hH : HypothesisH H DpH`, `hdata : HypothesisData m₀ mT`, `φ⁰ = phi0 T m₀ mT`,
`Ω = (0,T) × (0,1)` with the measure `rectMeasure 0 T 0 1`.

## Remark 3.18 (`finite_energy`, lines 1198-1205): `refEnergy_finite_energy`

Statement: there is `c̃ > 0` such that for every `s ∈ [0,1]` the function
`F(x, -φ⁰_t, φ⁰_x + s)` is integrable on `Ω` and its integral is at most `c̃`.

```lean
theorem refEnergy_finite_energy (hH : HypothesisH H DpH) (hT : 0 < T)
    (hdata : HypothesisData m₀ mT) :
    ∃ cTilde : ℝ, 0 < cTilde ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      Integrable (fun z : SpaceTime => perspective H z.2 (-(partialT T (phi0 T m₀ mT) z))
        (partialX T (phi0 T m₀ mT) z + s)) (rectMeasure 0 T 0 1) ∧
      ∫ z, perspective H z.2 (-(partialT T (phi0 T m₀ mT) z))
        (partialX T (phi0 T m₀ mT) z + s) ∂(rectMeasure 0 T 0 1) ≤ cTilde
```

Supporting lemmas: `refEnergy_continuousOn` (continuity on `Ω̄ × [0,1]`), `refEnergy_bound`,
`refEnergy_abs_partialT_le` (a bound for `φ⁰_t`), `refEnergy_rect_real_univ` (`|Ω| = T`).

## Proposition 3.19 (`Estimates`, lines 1206-1303): `exists_uniform_estimates`

Statement: with `κ = hlower.κ` there is `C`, chosen before `ε` and `ψ`, such that for every
`ε ∈ (0,1]` and every solution `ψ ∈ M₀⁺` of the regularized inequality, the energy density
`|ψ_t + φ⁰_t|^κ / |ψ_x + φ⁰_x + ε|^{κ-1}` is integrable with integral at most `C`, and
`‖ψ_t‖_{L¹} ≤ C`, `‖ψ_x‖_{L¹} ≤ C`. The paper's `ε < 1` is replaced by `ε ≤ 1`, which is what the
proof uses.

```lean
theorem exists_uniform_estimates (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hlower : HypothesisLLowerBound H) (hT : 0 < T)
    (hq : hg.l + 1 ≤ q) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ ψ ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT,
        (∀ w ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT,
          0 ≤ regOperator H hT m₀ mT (one_lt_of_growth hg hq) ε ψ (w - ψ)) →
        Integrable (fun z => |Wt hT q ψ z + partialT T (phi0 T m₀ mT) z| ^ hlower.κ /
            |Wx hT q ψ z + partialX T (phi0 T m₀ mT) z + ε| ^ (hlower.κ - 1))
          (rectMeasure 0 T 0 1) ∧
        (∫ z, |Wt hT q ψ z + partialT T (phi0 T m₀ mT) z| ^ hlower.κ /
            |Wx hT q ψ z + partialX T (phi0 T m₀ mT) z + ε| ^ (hlower.κ - 1)
            ∂(rectMeasure 0 T 0 1) ≤ C) ∧
        (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, |Wt hT q ψ z| ≤ C) ∧
        (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, |Wx hT q ψ z| ≤ C)
```

(`[Fact (1 ≤ ENNReal.ofReal q)]` as in `Approximate.lean`.) `Wt`, `Wx` are the derivative maps of
`W = W^{1,q}_0(Ω)` of `Existence.Operator`; the last two integrals have the form used by
`RectW1p0.memBV_and_variation_le`.

Helpers (one per display of the proof): `est_perspective_part_le` (test with `w = 0`),
`est_step1` (Step 1), `est_pointwise_perspective_le`, `est_energy_le_perspective`,
`est_energy_bound` (Step 2), `est_L1_Wx`, `est_young_pointwise`, `est_L1_Wt` (Step 3).
