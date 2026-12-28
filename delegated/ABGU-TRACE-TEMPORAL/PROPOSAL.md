# ABGU-TRACE-TEMPORAL: proposal

File: `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Existence/TraceTemporal.lean`,
namespace `RankingMFPChallenge.Existence`. Fixed data in every statement: `T > 0` (`hT`),
`hdata : HypothesisData m₀ mT`, `κ > 1`, `L : CompactnessLimit T hT q m₀ mT ε ψ κ` (the bundle of
`Existence/Compactness.lean`, with its constant `L.C`). `S(α,β) = (α,β) × (0,1)`.

## Main results (paper l. 1333-1382)

1. `traceTemp_traces_zero` (final form, `IsBVRect`). If `IsBVRect T L.lim L.νt L.νx φ0 φT φL φR`
   then `φ0 = 0` and `φT = 0` a.e. on `Ioo 0 1`.
   ```
   theorem traceTemp_traces_zero (hT : 0 < T) (hdata : HypothesisData m₀ mT) {κ : ℝ} (hκ : 1 < κ)
       {ε : ℕ → ℝ} {ψ : ℕ → W hT (ENNReal.ofReal q)}
       (L : CompactnessLimit T hT q m₀ mT ε ψ κ) {φ0 φT φL φR : ℝ → ℝ}
       (h : IsBVRect T L.lim L.νt L.νx φ0 φT φL φR) :
       (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), φ0 x = 0) ∧
         (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), φT x = 0)
   ```
2. `traceTemp_traces_zero_of_green`: the same for any trace data `φ0 φT φL φR` (integrable on the
   four sides) satisfying the library's Gauss-Green identities for `L.lim, L.νt, L.νx`, in the form
   of `exists_rectangle_bv_traces` (`a = 0, b = T, c = 0, d = 1`); `traceTemp_traces_zero` is derived
   from it (conversion of `IsBVRect.green_t/green_x`, `traceTemp_integral_sub_mul`).
3. `traceTemp_core`: for a family of time strips `(α h, β h)` of width `h` inside `[0,T]`
   with the slice bound `hend`, if the strip averages `(1/h) ∫_{α h}^{β h} L.lim(t,·) dt`
   converge in `L¹(0,1)` to `φ`, then `φ = 0` a.e. (both ends are instances).

## Lemmas, one per display

| Lean name | Statement | Paper |
|---|---|---|
| `traceTemp_ae_bound_terminal`, `traceTemp_ae_bound_initial` | for `w ∈ W`, a.e. `x`, a.e. `t` in the strip: `|w(t,x)| ≤ ∫_strip |w_t(s,x)| ds` (slice FTC, trace of `w` zero) | l. 1360-1368 |
| `traceTemp_mass` | `∫_{S(α,β)} (w_x + φ⁰_x + ε) = (β-α)(1+ε)` | l. 1347 |
| `traceTemp_young_alg` | `|J| ≤ (1/κ) s^{-(κ-1)} E + ((κ-1)/κ) s M` for `E = |J|^κ/M^{κ-1}`, `s, M > 0` | Young form of Hölder, l. 1340-1346 |
| `traceTemp_young_strip`, `traceTemp_strip_Wt_bound` | `eq:holder_time`: `∫_{S(α,β)} |w_t| ≤ (1/κ) s^{1-κ} C + (2s + sup|φ⁰_t|)(β-α)` for all `s > 0`, `w ∈ M₀⁺` of energy `≤ C`, `0 < ε ≤ 1` | `eq:holder_time`, l. 1348-1352 |
| `traceTemp_strip_ftc`, `traceTemp_strip_Wv_bound` | `∫_{S(α,β)} |w| ≤ (β-α) ∫_{S(α,β)} |w_t|` | l. 1360-1368 |
| `traceTemp_limit_bound` | `|∫_{(α,β)×(0,x₀)} L.lim| ≤ (β-α)((1/κ)s^{1-κ} C + (2s+Mt)(β-α))` (limit `k → ∞` in `L¹`) | `Fub_seq`, l. 1369-1372 |
| `traceTemp_ae_zero_of_primitive`, `traceTemp_ae_zero` | `∫_0^{x₀}φ = 0` for all `x₀` implies `φ = 0` a.e.; limit argument `h → 0`, then `s → ∞` | l. 1373-1382 |

(For all signatures see the Lean file; each statement is stated there with full hypotheses.)

## Deviations from the paper (also in REPORT.md)

* Hölder's inequality with the exponents `κ, κ'` is replaced by the pointwise Young inequality
  `est_young_pointwise` (already in the package) scaled by `s > 0` and integrated. The bound
  obtained is `(1/κ) s^{1-κ} C + O(sδ)` instead of `C^{1/κ} (δ(1+ε))^{(κ-1)/κ}`; optimizing in `s`
  gives the paper's. Only smallness as `δ → 0` is used afterwards. This avoids `MemLp` bookkeeping.
* `eq:holder_time_lim` (lower semicontinuity of the variation on the strip,
  `variation_lowerSemicontinuous`) and `Fub_lim` (Gauss-Green for the limit on the strip) are NOT
  used. They are replaced by `rectangle_bv_traces_tendsto_strip_averages`, which says directly that
  the strip averages of the limit converge in `L¹` to its trace; hence `Fub_seq` alone (with its
  `ε → 0` limit done in `L¹`) gives `∫_0^x trace = 0`. The paper's subtraction of `Fub_seq` and
  `Fub_lim` is replaced by this convergence.
* The paper works with `ψ + φ⁰` and its trace `φ⁰(T,·)`; here only `ψ` is used (`ψ(T,·) = 0`
  for the sequence), so `φ⁰_t` enters only through the bound `|ψ_t| ≤ |ψ_t + φ⁰_t| + sup|φ⁰_t|`.
