Verdict: PASS

# Fidelity audit: `Gaussian-L2-Limit`

**Note:** `vault/AnalysisBase/Stochastic/Gaussian-L2-Limit.md`
**Challenge:** `Challenges.AnalysisBase.Stochastic.GaussianLimit`
**Declarations:** `AnalysisBase.Stochastic.hasGaussianLaw_of_tendsto_lintegral_sq`
**Source:** Øksendal (6th edition, `MR2001996`), Appendix A, Theorem A.7, printed p. 317 (with extended normality from (A.8) and Theorem A.5, printed pp. 316–317).
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

In Appendix A, Theorem A.7 (printed p. 317):

- On a probability space `(Ω, ℱ, P)`, let `X_k : Ω → ℝ^n` (`k ∈ ℕ`) be normal random variables in the extended sense of (A.8) (allowing singular symmetric nonnegative definite covariance matrices; equivalently by Theorem A.5 every linear combination `λ_1 X_1 + ... + λ_n X_n` is real normal, possibly degenerate).
- Let `X : Ω → ℝ^n` be a random variable such that `X_k → X` in `L^2(Ω)`, i.e., `E[‖X_k - X‖^2] → 0` as `k → ∞`.
- Conclusion: `X` is normal (in the extended sense). (The book's proof additionally notes that the mean and covariance matrix converge to those of `X`.)

## Lean signature reviewed

```lean
theorem hasGaussianLaw_of_tendsto_lintegral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {Xlim : Ω → EuclideanSpace ℝ (Fin n)} (hX : ∀ k, HasGaussianLaw (X k) P)
    (hXlim : AEMeasurable Xlim P)
    (hlim : Tendsto (fun k ↦ ∫⁻ ω, ‖X k ω - Xlim ω‖ₑ ^ 2 ∂P) atTop (𝓝 0)) :
    HasGaussianLaw Xlim P
```

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*} {mΩ : MeasurableSpace Ω}` | typing | Ambient sample space and σ-algebra. |
| `{P : Measure Ω}` | source | Measure on `Ω`. |
| `[IsProbabilityMeasure P]` | source | Probability space `(Ω, ℱ, P)`. |
| `{n : ℕ}` | source | Dimension `n` of `ℝ^n`. |
| `{X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}` | source | Sequence `(X_k)_{k ∈ ℕ}` of random vectors in `ℝ^n`. |
| `{Xlim : Ω → EuclideanSpace ℝ (Fin n)}` | source | Limit random vector `X` in `ℝ^n`. |
| `(hX : ∀ k, HasGaussianLaw (X k) P)` | source | Each `X_k` is normal in the extended sense (Mathlib's `HasGaussianLaw` allows degenerate/singular covariance, matching (A.8) and Theorem A.5). |
| `(hXlim : AEMeasurable Xlim P)` | standing | "`X_k → X` in `L^2(Ω)`" presupposes `X` is a random variable (a.e. measurable). Needed explicitly because `∫⁻` is the lower integral and a non-a.e.-measurable function can have `∫⁻ ‖0 - X‖ₑ^2 ∂P = 0` while having no Gaussian law. |
| `(hlim : Tendsto (fun k ↦ ∫⁻ ω, ‖X k ω - Xlim ω‖ₑ ^ 2 ∂P) atTop (𝓝 0))` | source | `E[‖X_k - X‖^2] → 0` as `k → ∞`. |

## Conclusion, edge cases, and junk values

- **Use of `∫⁻`:** Because `hlim` states convergence of the `ℝ≥0∞`-valued Lebesgue integral `∫⁻ ω, ‖X k ω - Xlim ω‖ₑ ^ 2 ∂P` to `0`, there is no Bochner-integral junk value: for all sufficiently large `k`, the integral is finite, and since `X k` is Gaussian (hence in `L^2`), `Xlim` is automatically in `L^2(P)`.
- **Necessity of `hXlim`:** Disclosed clearly in the note's Fidelity section; without `AEMeasurable Xlim P`, the indicator of a set of inner measure `0` and outer measure `1` satisfies `∫⁻ ‖0 - Xlim‖ₑ^2 ∂P = 0` but is not `HasGaussianLaw`.
- **Dimension `n = 0`:** `EuclideanSpace ℝ (Fin 0)` is subsingleton, so `Xlim` is constant and trivially `HasGaussianLaw`.
- **Degenerate covariance:** `HasGaussianLaw` covers Dirac masses (variance `0`) and singular covariances, matching Øksendal's extended sense adopted on p. 316.
- **Witness dependence:** No existential witnesses or constants appear.

## Fidelity section check

The note's Fidelity section accurately documents the match between `HasGaussianLaw` and Øksendal's extended normality (A.8), the necessity of `hXlim`, and the omission of the proof's side remark identifying the mean and covariance limits.

## Verdict

PASS. `hasGaussianLaw_of_tendsto_lintegral_sq` faithfully formalizes Øksendal's Theorem A.7.
