# Fidelity Audit: `AG-Collision-Intensity`

Verdict: PASS

Rechecked on 9 December 2026: the Lean definitions `CrowdCollision.intensity` and `CrowdCollision.denseEnergy` are unchanged; the note's Statement and Fidelity sections were updated to state explicitly the intended domain ($\psi$ twice differentiable, and $\mathcal{C}[\psi]$ integrable on $\Omega$) and the total-definition convention outside it. Every row of the binder table and every definition verdict still holds.

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §3 (line 497) and §4.2 (`eq:dense_energy_TD2`, lines 688–711).

- For a $C^2$ stream function $\psi$ in the dense incompressible regime ($m \equiv 1$, $v = D^\perp\psi$), the local collision intensity is $\mathcal{C}(x) = \pi^{-1}|TD^2\psi(x)|$ and the dense collision energy is $J[\psi] = \pi^{-1}\int_\Omega |TD^2\psi|\,dx\,dy = \int_\Omega \mathcal{C}(x)\,dx$.

## 2. Table of binders and hypotheses

The note covers two definitions (`CrowdCollision.intensity` and `CrowdCollision.denseEnergy`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(ψ : ℝ × ℝ → ℝ)` (both definitions) | `source` | Stream function $\psi$ (§4.2, line 689). |
| `(p : ℝ × ℝ)` (`intensity`) | `source` | Evaluation point $p = (x, y) \in \mathbb{R}^2$ (line 497). |
| `(Ω : Set (ℝ × ℝ))` (`denseEnergy`) | `standing` | Planar domain $\Omega \subset \mathbb{R}^2$ (§2, line 362; `eq:dense_energy_TD2`, line 709). |

## 3. Definition verdicts

- **Body:** `intensity ψ p = π⁻¹ * euclNorm (TD2 ψ p)` and `denseEnergy Ω ψ = ∫ p in Ω, intensity ψ p` match $\mathcal{C}(p) = \pi^{-1}|TD^2\psi(p)|$ and $J[\psi] = \int_\Omega \mathcal{C}(p)\,dp$ verbatim for $C^2$ stream functions.
- **Carrier / type:** Both return `ℝ`.
- **Well-definedness independently of representatives:** Pointwise definition for `intensity`; `denseEnergy` is an integral over `Ω` and is invariant under a.e. modifications of the integrand.
- **Characterization vs. consistency:** Exact characterization of the pointwise local collision intensity and dense energy for $C^2$ stream functions (distinct from the distributional `energyA` for $W^{1,1}$ functions, transparently documented in the Fidelity section).
- **Arbitrary choice / junk values:** No `Classical.choose`. Uses `fderiv` (via `TD2`) and Bochner integration, which return `0` if $\psi$ is not twice differentiable or `intensity ψ` is not integrable on `Ω`; all theorems using `intensity` and `denseEnergy` apply them to smooth explicit functions on bounded domains.

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Collision-Intensity.md` and the Lean definitions `CrowdCollision.intensity` and `CrowdCollision.denseEnergy` match §3–4.2 accurately.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-Collision-Intensity`.
