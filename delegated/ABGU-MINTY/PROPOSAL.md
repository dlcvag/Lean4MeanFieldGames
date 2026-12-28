# ABGU-MINTY: proposal

Namespace `RankingMFPChallenge.Existence`. All results are proved (no `sorry`).

## `Existence/Minty.lean`

* `minty_green_of_isBVRect`: the Gauss-Green identities of `IsBVRect` for `L.lim`, boundary
  integrals combined (the form the library limit lemma needs).
* `minty_partialT_boundary` (hT) (hη : ContDiffOn ℝ 1 η (closedRect T)) (hb : η = 0 on boundaryRect)
  (ht : t ∈ Icc 0 T) (hx : x = 0 ∨ x = 1) : `partialT T η (t, x) = 0`.
* `minty_C_one`, `minty_C_zero`: `mintyC 0 (t,1) = lagrangian H 1 0 + 1`,
  `mintyC 0 (t,0) = lagrangian H 0 0`.
* `minty_step1` (paper l. 1389-1394): `0 ≤ A_e v (w - v)` and monotonicity give `0 ≤ A_e w (w - v)`.
* `minty_formula` (l. 1395-1426, `secondterm`): for `η ∈ SPlus`,
  `A_e η̃ (η̃ - v) = ∫ bulk - (∫ A v_t + ∫ C v_x) + e (R(η̃)(η̃) - R(η̃)(v))`.
* `minty_inequality` (Proposition 3.22, l. 1384-1467):

```lean
theorem minty_inequality (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hT : 0 < T) (hq : hg.l + 1 ≤ q) {κ : ℝ} (hκ : 1 < κ)
    {ε : ℕ → ℝ} {ψ : ℕ → W hT (ENNReal.ofReal q)}
    (hvi : ∀ k, ∀ w ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT,
      0 ≤ regOperator H hT m₀ mT (one_lt_of_growth hg hq) (ε k) (ψ k) (w - ψ k))
    (L : CompactnessLimit T hT q m₀ mT ε ψ κ) {φ0 φT φL φR : ℝ → ℝ}
    (hbv : IsBVRect T L.lim L.νt L.νx φ0 φT φL φR) {η : SpaceTime → ℝ}
    (hη : η ∈ SPlus T m₀ mT) :
    0 ≤ (∫ z in Ioo 0 T ×ˢ Ioo 0 1, (Ftj H T m₀ mT z.1 z.2 (partialT T η z) (partialX T η z) * partialT T η z
            + Ftm H T m₀ mT z.1 z.2 (partialT T η z) (partialX T η z) * partialX T η z
            + (η z + phi0 T m₀ mT z) * partialX T η z)) -
        (integralSigned L.νt (fun z => Ftj H T m₀ mT z.1 z.2 (partialT T η z) (partialX T η z))
          + integralSigned L.νx (fun z => Ftm H T m₀ mT z.1 z.2 (partialT T η z) (partialX T η z))
          + integralSigned L.νx (fun z => η z + phi0 T m₀ mT z)
          + lagrangian H 0 0 * (∫ t in 0..T, φL t)
          - (lagrangian H 1 0 + 1) * ∫ t in 0..T, φR t)
```
Readable form: `∫_Ω [F̃_j η̃_t + F̃_m η̃_x + (η̃+φ⁰) η̃_x] - [∫ F̃_j D_tψ + ∫ F̃_m D_xψ + ∫ (η̃+φ⁰) D_xψ
+ L(0,0) ∫ψ(t,0) - (L(1,0)+1) ∫ψ(t,1)] ≥ 0`, where `ψ(t,0) = φL`, `ψ(t,1) = φR` are the traces of
`L.lim` and the paper's `F̃_m(t,0,0,·)`, `F̃_m(t,1,0,·)` are already replaced by `L(0,0)`, `L(1,0)`.

## `Existence/MintyLimits.lean`

* `mintyA/B/C/Bulk`, `mintyMap`: the coefficients `F̃_j(·,η̃_t,η̃_x+s)`, `F̃_m(...)`,
  `F̃_m + (η̃+φ⁰)`, and the bulk integrand; `mintyA_zero`, `mintyB_zero`.
* `continuousOn_mintyA_joint`, `continuousOn_mintyB_joint` (Step 3, l. 1432-1444): joint continuity
  on `Ω̄ × [0,1]`; `minty_unif`, `minty_unif_seq`: uniform convergence as `s → 0`.
* `minty_bulk_tendsto` (Step 4, l. 1446-1449).
* `minty_pairing_t`, `minty_pairing_x` (Step 5, l. 1452-1462): wrappers of the library's
  `tendsto_integral_mul_deriv_t/x_of_zero_trace`, for given trace data.
* `minty_toW_ae_v/t/x`: `SPlus.toW` has value/derivatives `η̃, η̃_t, η̃_x` a.e.
* `minty_reg_bound`, `minty_reg_tendsto` (Step 6, l. 1466): `ε_k R(η̃)(ψ_k) → 0`.
* helpers: `minty_tendsto_integral`, `minty_coeff_bound`, `minty_integrableOn_cont/mul`, ...
