# Report: GT-POISSON-BALL

## Summary

Formalized Theorem 2.6, the Poisson kernel `(2.29)`, the Poisson integral formula `(2.26)`, and the classical Dirichlet problem corollary on balls of arbitrary center and radius from Chapter 2, Section 2.5 (p. 20) of D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order* (Classics in Mathematics, Springer, 2001) in `lean/PDEBase/Elliptic/PoissonBall.lean`:

- **`PDEBase.Elliptic.poissonKernelBall`** (`(2.29)`, p. 20) and **`PDEBase.Elliptic.poissonIntegralBall`** (`(2.26)`–`(2.27)`, p. 20): new definitions for the Poisson kernel and Poisson integral on `ball y₀ R` (`0 < R`, `0 < n`), integrating against `R ^ (n - 1) d(volume.toSphere)(θ)` under the parametrization `θ ↦ y₀ + R • θ` of `sphere y₀ R`.
- **`PDEBase.Elliptic.poissonIntegralBall_eq_ballPoissonIntegral`**: proves that for `0 < n` and `0 < R`, `poissonIntegralBall y₀ R φ x` equals `PDEBase.Elliptic.ballPoissonIntegral (fun θ => φ (y₀ + R • θ)) (R⁻¹ • (x - y₀))`.
- **`PDEBase.Elliptic.gt_poissonIntegralBall_dirichlet`** (Theorem 2.6, p. 20): proves that for `φ` continuous on `sphere y₀ R`, the piecewise Poisson integral `u` is harmonic and `C²` on `ball y₀ R` (via translation/dilation invariance of `HarmonicAt`), continuous on `closedBall y₀ R`, and equal to `φ` on `sphere y₀ R`.
- **`PDEBase.Elliptic.gt_harmonic_eq_poissonIntegralBall`** (Formula `(2.26)`, p. 20): proves that every function `u` harmonic on `ball y₀ R` and continuous on `closedBall y₀ R` satisfies `u x = poissonIntegralBall y₀ R u x` on `ball y₀ R`, deduced directly from Theorem 2.6 and Dirichlet uniqueness `PDEBase.Elliptic.harmonic_dirichlet_uniqueness`.
- **`PDEBase.Elliptic.gt_dirichlet_ball_exists_unique`** (Corollary, p. 20): existence and uniqueness on `closedBall y₀ R` for the classical Dirichlet problem on any ball with continuous boundary data.

## Reuse of Existing Library & New Definitions

- Reused `PDEBase.Interface.Potential` exports only (`ballPoissonKernel`, `ballPoissonIntegral`, `harmonicOnNhd_ballPoissonIntegral`, `tendsto_ballPoissonIntegral`) and `PDEBase.Elliptic.harmonic_dirichlet_uniqueness` (`lean/PDEBase/Elliptic/HarmonicMaximum.lean`), with no direct imports from TauCeti.
- **New definitions needing owner approval:** `PDEBase.Elliptic.poissonKernelBall` and `PDEBase.Elliptic.poissonIntegralBall` (both in `lean/PDEBase/Elliptic/PoissonBall.lean`).
- Statement proposals and design notes are recorded in `docs/proposals/GT-POISSON-BALL.md`.
- **Unfinished items:** none.

## Verification

- `lake build PDEBase.Elliptic.PoissonBall check_axioms`: succeeded (0 errors, 0 lint warnings).
- `lake exe check_axioms PDEBase.Elliptic.PoissonBall`: `check_axioms: OK (61 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11361 declarations in 472 modules)`, `check_axioms: OK (10522 declarations)`, both book PDFs built, `coherence: 549 notes, 0 problems`).
