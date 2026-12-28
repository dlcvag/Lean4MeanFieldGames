# Proposal: ABGU-OPERATOR-DEFINITION

Namespace `RankingMFPChallenge.Existence`. Files: `Existence/Operator.lean` (definitions),
`Existence/OperatorBounds.lean` (bounds and Proposition 3.13). Standing data: `0 < T`, `q : ℝ` with
`[Fact (1 ≤ ENNReal.ofReal q)]`, `W hT (ENNReal.ofReal q) = W^{1,q}_0(Ω)`, `ν = rectMeasure 0 T 0 1`,
`l = hg.l`, `c = hg.c`, `ε > 0` (the paper's `ε < 1` is not used).

## Definitions (Operator.lean)

- `Ftj H T m₀ mT t x j m := -(Fj H x (-j - φ⁰_t(t,x)) (m + φ⁰_x(t,x)))` (`par. der. F`, l. 1027).
- `Ftm H T m₀ mT t x j m := Fm H x (-j - φ⁰_t(t,x)) (m + φ⁰_x(t,x))` (l. 1029).
- `projX T m₀ mT z b := max (b + φ⁰_x z) 0 - φ⁰_x z`.
- `Gj H T m₀ mT ε z a b := Ftj H T m₀ mT z.1 z.2 a (projX T m₀ mT z b + ε)`, and `Gm` likewise: the
  coefficients of `reg. operator`, evaluated at `a = w_t(z)`, `b = w_x(z)`.
- `lpDual ν hq g hg : StrongDual ℝ (Lp ℝ (ofReal q) ν)`: `f ↦ ∫ g f` for `g ∈ L^{q'}`;
  `lpDualOr ν hq g`: the same if `g ∈ L^{q'}`, else `0`.
- `Wv, Wt, Wx hT q w : SpaceTime → ℝ`: the representatives of `w, w_t, w_x`.
- `perspPart H hT m₀ mT hq ε w`, `rankPart hT m₀ mT hq w`, `regPart hT hq ε w` in `StrongDual ℝ W`:
  the three parts of `Split_operator`.
- `regOperator H hT m₀ mT hq ε : W → StrongDual ℝ W` (`hq : 1 < q`), the sum of the three parts.

Choice for the total map (to be confirmed by the owner): the density argument is
`max (w_x + φ⁰_x) 0 + ε` (the projection `projX`), so `A_ε w` is defined for every `w ∈ W` and is the
paper's operator on `M₀⁺` (a.e. `projX w_x = w_x` there). Alternative: `0` outside `M₀⁺`; rejected
because it is not hemicontinuous-friendly on the segment between a point of `M₀⁺` and one outside.
No hypothesis is needed to state the definitions: `lpDualOr` falls back to `0`, and the paper's
assumptions show the fallback is never used (`memLp_Gj`, `memLp_Gm`, `memLp_rank`).

## Results (OperatorBounds.lean)

Hypotheses `hH : HypothesisH H DpH`, `hdata : HypothesisData m₀ mT`, `hg : HypothesisLGrowth H`,
`hq : hg.l + 1 ≤ q`, `hε : 0 < ε`, `hT : 0 < T`.

1. `abs_lagrangian_le` (Remark 3.9, `upp_bnd_L`): `∃ C > 0, ∀ x ∈ [0,1], ∀ v, |L(x,v)| ≤ C |v|^l + C`.
2. `abs_Fj_le`, `abs_Fm_le`: `|F_j(x,j,m)| ≤ c (|j|/ε)^{l-1} + c`, `|F_m(x,j,m)| ≤ C (|j|/ε)^l + C` for `m ≥ ε`.
3. `abs_Gj_le`, `abs_Gm_le`: the same for `G_j`, `G_m` with `|a + φ⁰_t(z)|`.
4. `aestronglyMeasurable_Gj`, `aestronglyMeasurable_Gm`: measurability of the compositions.
5. `memLp_Gj`, `memLp_Gm`, `memLp_rank`: the three coefficients lie in `L^{q'}(Ω)`,
   `q' = Real.conjExponent q`.
6. `integrable_Gj_mul`, `integrable_Gm_mul`, `integrable_rank_mul`: the integrands are integrable.
7. `bound_Ftj`, `bound_Ftm` (`bound tilde{F}_j`, `bound tilde{F}_m`): constants `C₁ C₂ ≥ 0` with
   `|∫ G_j ζ_t| ≤ C₁ ∫ |w_t + φ⁰_t|^{(l-1) q/(q-1)} + (1/q) ∫ |ζ_t|^q + C₂` and the analogue for `G_m`
   with exponent `l q/(q-1)` and `ζ_x`.
8. `regOperator_apply` (Proposition 3.13): `regOperator ... w ζ` equals the integral formula
   (sum of the four terms), for every `w ∈ W`; `regOperator ... w : StrongDual ℝ W` is the bounded
   linear functional.
9. `Gj_ae_eq_Ftj`, `Gm_ae_eq_Ftm`, `regOperator_apply_of_mem`: for `w ∈ M₀⁺` the formula is the
   paper's, with `F̃_j(t,x,w_t,w_x+ε)`.

Exact Lean signatures are those of the two files.
