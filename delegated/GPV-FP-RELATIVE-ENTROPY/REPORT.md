# Task Report: `GPV-FP-RELATIVE-ENTROPY`

## Summary

Formalized §4.5 (Relative Entropy, printed pp. 46–47) of Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (`GomesPimentelVoskanyan2016.pdf`), covering Lemma 4.22, Lemma 4.23, Lemma 4.24, and Corollary 4.25.

## Files Created

- `lean/PDEBase/FokkerPlanck/RelativeEntropy.lean` (namespace `PDEBase.FokkerPlanck`):
  - `relativeEntropy_theta_pde` — GPV Lemma 4.22, equation (4.34): for `C²` solutions `m > 0`, `ρ = θ m` of the Fokker–Planck equation on `ℝ^d × [0, T]`, `θ_t + (b - 2 Dm / m) · Dθ = Δθ`.
  - `relativeEntropy_phi_theta_pde` — GPV Lemma 4.22, equation (4.35): for `φ ∈ C²`, `(φ(θ))_t + (b - 2 Dm / m) · D(φ(θ)) = Δ(φ(θ)) - φ''(θ) |Dθ|²`.
  - `relativeEntropy_theta_rpow_pde` — GPV Lemma 4.22, equation (4.36): specializing (4.35) to `φ(z) = z^p` (`θ > 0`), `(θ^p)_t + (b - 2 Dm / m) · D(θ^p) = Δ(θ^p) - p (p - 1) θ^(p - 2) |Dθ|²`.
- `lean/PDEBase/FokkerPlanck/RelativeEntropyIntegral.lean` (namespace `PDEBase.FokkerPlanck`):
  - `relativeEntropy_rpow_integral_identity` — GPV Lemma 4.23, equation (4.37): integrated form over `[0, t]`, `∫ θ(x, t)^p m(x, t) dx - ∫ θ(x, 0)^p m(x, 0) dx = -(4 (p - 1) / p) ∫_0^t ∫ |D(θ^(p/2))|² m dx ds`.
  - `relativeEntropy_rpow_integral_le` — GPV Lemma 4.23 monotonicity: `∫ θ(x, t)^p m(x, t) dx ≤ ∫ θ(x, 0)^p m(x, 0) dx` for `t ∈ [0, T]`.
  - `relativeEntropy_interpolation_le` — GPV Lemma 4.24, equations (4.38)–(4.42): for `0 < a < 1`, `1 < q`, `p = q / a`, `r = (q - a) / (1 - a)`, `∫ ρ^q ≤ ∫ θ^p m + ∫ m^r`.
  - `relativeEntropy_rho_lp_bound` — GPV Corollary 4.25: uniform `L^q` bound `∫ ρ(x, t)^q dx ≤ C₁ + C₂` for `t ∈ [0, T]`.
- `docs/proposals/GPV-FP-RELATIVE-ENTROPY.md`: design proposal.

## Design Notes & Reuse

- **Reuse**: Reuses the periodic torus model from `AnalysisBase.Domains` (`IsPeriodic`, `partialDeriv`, `euclideanCell`, `piCell`, `integrableOn_euclideanCell`) and `AnalysisBase.Domains.BoxIntegrationByParts` (`integral_div_Icc_eq_sum_face_sub`) for periodic divergence / Laplacian vanishing.
- **No new public definitions**: All public declarations are theorems; no new `def` or `structure` was introduced.
- **Strict positivity of `θ`**: In (4.36) and Lemma 4.23, `0 < θ` is assumed so that `z ↦ z^p` is `C²` on the range of `θ` even when `1 < p < 2`.

## Verification

- `lake build PDEBase.FokkerPlanck.RelativeEntropy PDEBase.FokkerPlanck.RelativeEntropyIntegral check_axioms`: succeeded with zero errors or style warnings.
- `lake exe check_axioms PDEBase.FokkerPlanck.RelativeEntropy`: `check_axioms: OK (114 declarations)`.
- `lake exe check_axioms PDEBase.FokkerPlanck.RelativeEntropyIntegral`: `check_axioms: OK (150 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11256 declarations in 471 modules)`, `check_axioms: OK (10417 declarations)`, `coherence: 462 notes, 0 problems`).
