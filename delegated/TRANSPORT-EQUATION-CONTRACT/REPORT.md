# Report: TRANSPORT-EQUATION-CONTRACT

## Notes and challenges written

### Vault notes (`vault/PDEBase/FokkerPlanck/`)
- `Transport-Constant-Homogeneous-Solution.md` (`PDEBase.FokkerPlanck.transport_homogeneous_solution`)
- `Transport-Constant-Homogeneous-Uniqueness.md` (`PDEBase.FokkerPlanck.transport_homogeneous_unique`)
- `Transport-Constant-Nonhomogeneous-Solution.md` (`PDEBase.FokkerPlanck.transport_nonhomogeneous_solution`)
- `Transport-Constant-Nonhomogeneous-Uniqueness.md` (`PDEBase.FokkerPlanck.transport_nonhomogeneous_unique`)

### Challenge files (`Challenges/PDEBase/FokkerPlanck/`)
- `Challenges/PDEBase/FokkerPlanck/TransportConstant.lean` (exact signatures of all four public theorems in `PDEBase.FokkerPlanck`, with `sorry` proofs, importing only `Mathlib`)
- `Challenges/PDEBase/FokkerPlanck/TransportConstant.json` (listing all four targets under `theorem_names` and `PDEBase.FokkerPlanck.TransportConstant` as `solution_module`)

## Results left out / unlisted headline results / blocking definitions

- **Results left out:** None. All four proposed theorems are proved in `lean/PDEBase/FokkerPlanck/TransportConstant.lean` and included in both the vault notes and the challenge.
- **Unlisted headline results:** None. The module declares no other public theorems or definitions (all helper lemmas are `private`).
- **Definitions blocking a challenge:** None. All four theorem signatures use only Mathlib definitions.

## Build verification

- Built `Challenges.PDEBase.FokkerPlanck.TransportConstant` via `lake build Challenges.PDEBase.FokkerPlanck.TransportConstant`: succeeded with only the expected `sorry` warnings on the four challenge targets (and the standard Mathlib module-system notice).
- Verified character-for-character equality between all four theorem signatures in `Challenges/PDEBase/FokkerPlanck/TransportConstant.lean` and `lean/PDEBase/FokkerPlanck/TransportConstant.lean`.

## Vacuity, fidelity, and uncertainties

- **Vacuity:** None of the four statements are vacuous:
  - All hypotheses are satisfiable (e.g., $E = \mathbb{R}$, $b = 1$, $g \equiv 0$, $f \equiv 0$, $Df \equiv 0$, $u \equiv 0$).
  - All time and spatial derivatives in the PDE equations are asserted via `HasDerivAt` and `HasFDerivAt` rather than `deriv`/`fderiv`.
  - In the two nonhomogeneous theorems, joint continuity of $f$ on $E \times [0, \infty)$ guarantees that $s \mapsto f(x + (s - t) b, s)$ is continuous on $[0, t]$ and genuinely interval-integrable for every $t \ge 0$, so the Duhamel integral never defaults to zero.
  - No divisions appear in any signature.
- **Fidelity differences from Evans (2010), §2.1 (pp. 18–19):**
  - Evans states the transport equation on $\mathbb{R}^n$ with $b \cdot Du$; Lean generalizes to any real normed space $E$ with `Du b` where `Du : E →L[ℝ] ℝ` is the spatial Fréchet derivative.
  - For the nonhomogeneous solution formula, Evans derives formula (5) formally without stating explicit regularity assumptions on $f$; Lean assumes joint continuity of $f$ and continuous spatial Fréchet differentiability `Df` on $E \times [0, \infty)$, which are sharp for $u \in C^1(E \times [0, \infty))$.
- **Uncertainties:** None.
