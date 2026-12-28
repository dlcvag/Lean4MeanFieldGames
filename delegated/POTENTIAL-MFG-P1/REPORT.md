# Report — `POTENTIAL-MFG-P1`

## 1. Summary of Results Stated and Proved

All 8 target theorems in Groups P1 and P2 of `docs/POTENTIAL_MFG_PLAN.md` §3.3 were checked against
their mathematical sources, documented with proposed note names and exact Lean signatures in
`docs/proposals/POTENTIAL-MFG-P1.md`, and proved without `sorry`, custom axioms, or metaprogramming
on branch `work/POTENTIAL-MFG-P1`:

### Group P1 — `lean/MFG/Potential/Defect.lean` (586 lines)
1. **`MFG.Potential.coupling_fenchel_defect_nonneg_and_eq_zero_iff` (P1.1):** For `StrictMonoOn f (Ici 0)`
   with right-differentiable primitive `F`, proves `0 ≤ (F^*(α)).toReal + F m - α * m` whenever
   `0 ≤ m` and `F^*(α) < ⊤`, and characterizes vanishing defect by the vacuum complementarity
   disjunction `(0 < m ∧ α = f m) ∨ (m = 0 ∧ α ≤ f 0)`.
2. **`MFG.Potential.clipped_source_preserves_conjugate_and_identifies_coupling` (P1.2):** Proves
   `α ≤ max α (f 0)`, the `EReal` conjugate identity `F^*(max α (f 0)) = F^*(α)` (with no finiteness
   assumption), and that zero coupling defect collapses to `max α (f 0) = f m` for all `m ≥ 0`.
3. **`MFG.Potential.hamiltonian_flux_defect_nonneg` (P1.3):** On any real inner product space `E`,
   proves the pointwise Fenchel–Young inequality `0 ≤ m * H p + Φ(m, w).toReal + ⟪w, p⟫` whenever
   `0 ≤ m` and `perspective (hamiltonianLagrangian H) m w < ⊤` (handling both `m > 0` and the
   vacuum pair `(0, 0)`).
4. **`MFG.Potential.hamiltonian_flux_defect_eq_zero_iff` (P1.4):** For convex `H : E → ℝ` with
   `HasFDerivAt H (innerSL ℝ g) p` and `0 ≤ m`, proves that `Φ(m, w) < ⊤` and vanishing
   Hamiltonian-flux defect hold if and only if `w = -m • g`, and evaluates
   `Φ(m, -m • g).toReal = m * (⟪g, p⟫ - H p)`.

Supporting chapter-internal helpers `halfLine_strictConvex`, `halfLine_support`,
`halfLine_coercive_optimizer`, and `measurable_conjugate_halfLineExtend` are also proved in
`Defect.lean` for use in Group P2.

### Group P2 — `lean/MFG/Potential/ClassicalOptimality.lean` (978 lines)
5. **`MFG.Potential.cylinder_primal_dual_weak_duality_c1` (P2.1):** Proves `-J_dual(m, w, mT) ≤ J_primal(v)`
   on `(0, T) × 𝕋^d` between any `C¹` periodic subterminal test `v` (`v(T, ·) ≤ uT` a.e.) and any
   nonnegative integrable density-flux-terminal triple `(m, w, mT)` satisfying the weak continuity
   identity against `v`.
6. **`MFG.Potential.cylinder_classical_solution_minimizes_primal_and_dual` (P2.2):** Proves that any
   classical complementarity solution `(u, m, mT)` on `(0, T) × 𝕋^d` with flux
   `w = -m • dH(·, ∇_x u)` has zero primal–dual gap and simultaneously minimizes both the primal
   functional over `C¹` subterminal competitors and the dual transport functional over nonnegative
   finite-action continuity competitors.
7. **`MFG.Potential.cylinder_smooth_primal_minimizer_euler_lagrange` (P2.3):** Proves the converse
   Euler–Lagrange theorem for a `C¹` periodic primal minimizer `u` on `(0, T) × 𝕋^d` under all
   perturbations `u + ε φ` with `φ.VanishesAt T`: constructs an integrable density `m ≥ 0` via the
   continuous half-line conjugate subgradient `(F_z^*)'(-∂_t u + H(z, ∇_x u))`, establishes a.e.
   Hamilton–Jacobi vacuum complementarity `-∂_t u + H(z, ∇_x u) ≤ f(z, m)` (with equality on
   `{m > 0}`), and differentiates under the cylinder integral (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`)
   to derive the weak continuity equation with drift `-dH(z, ∇_x u)`.
8. **`MFG.Potential.torus_stationary_potential_mfg_saddle_point` (P2.4):** Proves zero duality gap
   and simultaneous primal and dual optimality on `𝕋^d` for stationary/ergodic potential MFGs with
   arbitrary viscosity `ν : ℝ` (covering both first-order `ν = 0` and viscous `ν > 0`).

## 2. What Mathlib and `lean/` Already Had

- **`AnalysisBase.Convex` (`Spec/Convex/Basic.lean`, `Convex/Subgradient.lean`,
  `Convex/ConjugateOptimizer.lean`):** Already provided `conjugate` on `EReal`,
  `hasFDerivAt_of_continuous_subgradient` (used in `halfLine_coercive_optimizer` to differentiate
  `(F_z^*(·)).toReal` on all of `ℝ`), and `halfLine_conjugate_optimizer` (which assumes uniform
  power lower bounds `C⁻¹ m^q - C ≤ F m`; Group P1/P2 needed the general non-power `StrictMonoOn` /
  sequential-coercivity setting of `docs/POTENTIAL_MFG_PLAN.md`).
- **`AnalysisBase.Domains` and `AnalysisBase.Sobolev.Cylinder` (`Spec/Domains/Torus.lean`,
  `Domains/TorusWeakDerivative.lean`, `Spec/Sobolev/Cylinder.lean`, `Sobolev/Cylinder.lean`,
  `Sobolev/CylinderGreen.lean`):** Already provided `torusMeasure`, `SmoothPeriodic`,
  `continuous_comp_torusSection_memLp_top`, `cylinderMeasure`, `C1PeriodicTest`, `toCylinder`,
  `timeDeriv`, `spaceDeriv`, `VanishesAt`, and `L^∞` boundedness of test functions, derivatives,
  and time slices.
- **Mathlib:** Provided `StrictMonoOn.strictConvexOn_of_deriv`, `ConvexOn.le_slope_of_hasDerivWithinAt`,
  `intermediate_value_Icc`, `Monotone.continuous_of_surjective`, `IsLocalMax.hasFDerivAt_eq_zero`,
  `IsLocalMin.hasDerivAt_eq_zero`, `Measurable.iSup`, `Measurable.ereal_toReal`,
  `aestronglyMeasurable_of_tendsto_ae`, and `hasDerivAt_integral_of_dominated_loc_of_deriv_le`.
- **`perspective`:** Confirmed absent from `AnalysisBase` on `main` in this clone (`GR_VARIATIONAL_PLAN`
  Group G5 had not yet landed when `POTENTIAL-MFG-P1` branched). None of P1.1–P1.4 or P2.1–P2.4
  required joint convexity or weak lower semicontinuity of `perspective`, so defining
  `MFG.Potential.perspective` locally in `Defect.lean` allowed all 8 theorems to be proved cleanly.

## 3. What Was Left Out

Nothing was left out: all 8 theorems in Groups P1 and P2 were proved with exact signatures matching
`docs/POTENTIAL_MFG_PLAN.md` §3.3 and `docs/proposals/POTENTIAL-MFG-P1.md`.

## 4. New Definitions Needing the Owner's Approval

Per `TASK.md`, new definitions were kept inside `lean/MFG/Potential/` (never under `Spec/`):

1. **`MFG.Potential.perspective`** (`lean/MFG/Potential/Defect.lean`): `noncomputable def` for the
   extended-real perspective functional `Φ(m, w) = m L(-w / m)` (`m > 0`), `0` at `(0, 0)`, and `⊤`
   otherwise. Intended to unify with `AnalysisBase.Convex.perspective` once Group G5 lands on `main`.
2. **`MFG.Potential.halfLineExtend`** (`lean/MFG/Potential/Defect.lean`): transparent
   `noncomputable abbrev` extending `F : ℝ → ℝ` by `⊤` on `(-∞, 0)`.
3. **`MFG.Potential.hamiltonianLagrangian`** (`lean/MFG/Potential/Defect.lean`): transparent
   `noncomputable abbrev` for `conjugate (fun p => (H p : EReal)) (innerSL ℝ v)`.
4. **`MFG.Potential.c1SpaceGrad`** (`lean/MFG/Potential/ClassicalOptimality.lean`): transparent
   `noncomputable abbrev` assembling `φ.spaceDeriv` into `EuclideanSpace ℝ (Fin d)`.
5. **`MFG.Potential.smoothTorusGrad`** (`lean/MFG/Potential/ClassicalOptimality.lean`): transparent
   `noncomputable abbrev` assembling `φ.derivToTorus` into `EuclideanSpace ℝ (Fin d)`.
6. **`MFG.Potential.smoothTorusLaplacian`** (`lean/MFG/Potential/ClassicalOptimality.lean`):
   transparent `noncomputable abbrev` for `∑ i, partialDeriv i (partialDeriv i φ) (torusSection d x)`.

## 5. Source Checks and Uncertainties

- **Classical vacuum complementarity in P2.3 (`gomesTimeDependentFirstOrder2024`, Proposition 3.1,
  p. 9):** In Gomes & Ricciardi §3.1, Proposition 3.1 displays `-∂_t u + H(x, Du) = f(x, m)` when
  taking the formal first variation of `∫ F^*(-∂_t u + H(x, Du))`, implicitly assuming `m > 0`.
  Because `F^*` is the half-line supremum over `m ≥ 0` (§2.2, eq. (2.9) and Remark 2.3, pp. 6–7),
  its derivative `m = (F^*)'(α)` vanishes on the entire half-line `α ≤ f(x, 0)`, so a smooth primal
  minimizer with vacuum regions satisfies `-∂_t u + H(x, Du) ≤ f(x, m)` with equality where `m > 0`
  (as in §2.2 eq. (2.11) and §6, pp. 26–28), rather than pointwise equality everywhere. Theorem P2.3
  proves this exact complementarity form and records the distinction in its docstring.
- **Measurability of `dH(z, ∇_x u(z))` in P2.3:** Theorem P2.3 assumes Carathéodory measurability
  `∀ p, Measurable (fun z => H z p)` together with `∀ z p, HasFDerivAt (H z) (innerSL ℝ (dH z p)) p`
  without a separate measurability hypothesis on `dH`. Strong measurability of `z ↦ dH z (g z)` was
  proved directly from coordinate difference quotients of `H`.
- **Verification:** `lake build MFG.Potential.Defect MFG.Potential.ClassicalOptimality check_axioms`,
  `lake exe check_axioms MFG.Potential.Defect MFG.Potential.ClassicalOptimality`, and
  `python3 tools/mfg.py check` all pass cleanly.
