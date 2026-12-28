# Report: `STATIONARY-EXISTENCE-PLAN`

- **Task ID:** `STATIONARY-EXISTENCE-PLAN`
- **Branch:** `work/STATIONARY-EXISTENCE-PLAN`
- **Agent:** `antigravity`
- **Date:** 2026-11-05

## Summary of Work

1. **Source Analysis (`GomesPimentelVoskanyan2016.pdf` and `FerreiraGomesUcer2025`):**
   - Mapped the complete stationary second-order existence and regularity chain in `GPV` (Chapters 1, 3, 4, 6, 7, 10, and 11) with exact page and line citations:
     - First-order multiplier identity and energy bound (Proposition 6.3, eqs. `(6.4)`–`(6.6)`, Corollary 6.4, Remark 6.5) and upper bound on the effective Hamiltonian $\overline{H}$ (Proposition 6.1).
     - Second-order Bochner–MFG Hessian and density-gradient identity (Proposition 6.9).
     - Integral Bernstein Sobolev gradient estimate for stationary Hamilton–Jacobi equations (Lemma 3.10, Theorem 3.11) and its application to power couplings $F(m) = m^\alpha$, $0 < \alpha \le \frac{1}{d-1}$ (Theorem 7.1).
     - Stationary congestion bounds ($0 < \alpha < 1$, Lemma 7.2 and Proposition 7.3) and logarithmic coupling $H^1$ bounds on $\ln m$ and $|\ln m|^p$ (Propositions 7.4 and 7.6).
     - Bootstrapping to $W^{1,q}$ for $\ln m$ and $W^{k,q}$ for $(u, m)$ (Propositions 11.1 and 11.2) and the continuation theorem in $F_+^k = \dot{H}^k(\mathbb{T}^d) \times H_+^k(\mathbb{T}^d) \times \mathbb{R}$ via the Implicit Function Theorem and linearized bilinear coercivity (Theorem 11.4 and Claims 11.5–11.12), alongside the Chapter 10 non-local mollification + Schauder fixed-point alternative.
   - Compared `GPV`'s second-order stationary theory against the first-order monotone variational inequality theory of `FerreiraGomesUcer2025` (`ferreiraSolvingMeanFieldGames2025`) and the regularized stationary second-order estimates in the sibling repository `WeakStrongUniqueness/WeakStrongMFG/Quadratic/`.

2. **Inventory of Existing Declarations (`Mathlib`, `lean/`, and Siblings):**
   - Verified exact declaration names in `.lake/packages/mathlib` (`ImplicitFunctionData`, `ContinuousLinearEquiv.ofBijective`, `IsCoercive.continuousLinearEquivOfBilin`, `second_derivative_symmetric`, `eLpNorm_le_eLpNorm_fderiv_of_eq`), `lean/AnalysisBase/Domains/` (`TorusModel.lean`, `TorusWeakDerivative.lean`, `TorusSmoothing.lean`), `lean/AnalysisBase/Sobolev/` (`Torus.lean`, `TorusDensity.lean`, `TorusPoincare.lean`, `TorusLattice.lean`), `lean/AnalysisBase/Monotone/` (`VariationalInequality.lean`, `Stampacchia.lean`), and the sibling repositories `WeakStrongUniqueness/WeakStrongMFG/` (`IntegrationByParts.lean`, `Quadratic/Defs.lean`, `Quadratic/Estimates.lean`, `Quadratic/ImprovedRegularity.lean`, `Quadratic/SobolevEmbedding.lean`, `Quadratic/Rellich.lean`, `Quadratic/Compactness.lean`) and `stationary MFG/StationaryMFG/`.

3. **Compiled First Deliverable Group (Scratch Verification):**
   - Wrote the proposed `Spec/` definition `MFG.StationaryExistence.IsClassicalStationaryMFGSolution` (explicitly flagged for owner approval) and 6 theorem statements (`effectiveHamiltonian_le_of_upperBound`, `stationary_first_order_energy_identity`, `stationary_first_order_energy_bound`, `abs_effectiveHamiltonian_le`, `stationary_second_order_hessian_identity`, `stationary_fokkerPlanck_grad_log_sq_le`) in `~/.gemini/antigravity/brain/e54d4dac-5617-4dbf-a8b8-4f281f4ac2a4/scratch/StationaryExistencePlanCheck.lean`.
   - Verified via `lake env lean` that all 7 declarations compile cleanly (`exit code 0`, warnings only for `sorry`) against the pinned Mathlib and `AnalysisBase.Domains.TorusWeakDerivative`.

4. **Deliverable Groups and Source Imprecisions:**
   - Organized the roadmap into 8 deliverable groups of 4–6 results each, mapped to `MFG/Systems`, `MFG/StationaryExistence`, `AnalysisBase/Sobolev`, `PDEBase/HamiltonJacobi`, `PDEBase/Elliptic`, and `MFG/Uniqueness`.
   - Documented 5 mathematical/typographical subtleties in `GPV` neutrally for the owner (including the missing factor of $\lambda$ in Claim 11.5 eq. `(11.11)` at $\lambda = 0$ and how scaling only $V(x)$ by $\lambda$ in `(11.5)` or inverting $L_0$ triangularly resolves it cleanly).

## Files Modified

- `docs/STATIONARY_EXISTENCE_PLAN.md`
- `delegated/STATIONARY-EXISTENCE-PLAN/REPORT.md`
