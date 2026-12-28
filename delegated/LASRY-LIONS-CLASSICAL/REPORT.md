# Report: `LASRY-LIONS-CLASSICAL` — Lasry–Lions Uniqueness for Classical MFG Solutions

## 1. Summary of Completed Work

All five deliverable groups of `docs/LASRY_LIONS_PLAN.md` were carried out in order and committed
incrementally on branch `work/LASRY-LIONS-CLASSICAL`, culminating in:

1. **Stationary Lasry–Lions uniqueness (`plan.md` §14, "Representative MFG Target"):**
   - `MFG.Uniqueness.stationary_mfg_unique_density` (Group 2)
   - `MFG.Uniqueness.stationary_mfg_unique_grad_and_u_mod_const` (Group 3)
   - `MFG.Uniqueness.stationary_nonseparated_mfg_unique` (Group 2, non-separated $H(x, p, m)$)
2. **Time-dependent classical Lasry–Lions uniqueness (Gomes, Pimentel, and Voskanyan, *Regularity
   Theory for Mean-Field Game Systems*, 2016, Theorem 1.3, printed p. 13, PDF offset = 0, and
   Proposition 3.1, printed p. 19):**
   - `MFG.Uniqueness.periodic_secondOrder_hjb_comparison` and
     `MFG.Uniqueness.periodic_secondOrder_hjb_unique` (Group 4, Proposition 3.1, printed p. 19)
   - `MFG.Uniqueness.periodic_mfg_unique_classical` (Group 5, Theorem 1.3, printed p. 13,
     generalized from $H_0(p) = \frac{1}{2}|p|^2$ and $\nu > 0$ to general convex $H_0(t, x, p)$
     and $\nu \ge 0$, covering both first-order $\nu = 0$ and second-order $\nu > 0$ systems)

Every theorem in `docs/proposals/LASRY-LIONS-CLASSICAL.md` matches its `.lean` file signature
character-for-character, compiles with zero `sorry`s and zero non-standard axioms (`propext`,
`Classical.choice`, `Quot.sound` only), and respects all layering and style rules (lines $\le 100$
columns, files $< 1000$ lines).

### Proved Declarations by Module (3 Definitions + 24 Theorems)

- **Group 1 — `lean/MFG/Uniqueness/LasryLionsMonotone.lean` (170 lines):**
  - `IsLasryLionsMonotone` *(proposed definition)*
  - `spatialLaplacian` *(proposed definition)*
  - `lasryLions_antitone_in_m` (Ferreira–Gomes–Üçer 2025, Remark 2.2, p. 8)
  - `lasryLions_dpH_monotone_in_p` (Ferreira–Gomes–Üçer 2025, Remark 2.2, p. 8)
  - `bregman_lasryLions_identity` (generalizes Gomes–Pimentel–Voskanyan 2016, eq. (1.24), p. 13)
  - `bregman_lasryLions_nonneg` (Gomes–Pimentel–Voskanyan 2016, eq. (1.24), p. 13)
  - `periodic_cell_laplacian_ibp_c2` (periodic cell $\Delta$ IBP on `euclideanCell d`)
- **Group 2 — `lean/MFG/Uniqueness/StationaryDensity.lean` (742 lines):**
  - `spatialGrad` *(proposed definition)*
  - `stationary_weakFP_of_classical` (classical stationary FP $\implies$ weak cell FP)
  - `stationary_lasryLions_pairing` (stationary cross-testing identity)
  - `stationary_mfg_unique_density` (`plan.md` §14 Representative MFG Target: $m_1 = m_2$)
  - `stationary_nonseparated_lasryLions_pairing` (non-separated cross-testing identity)
  - `stationary_nonseparated_mfg_unique` (non-separated uniqueness: $m_1 = m_2 \land Du_1 = Du_2$)
- **Group 3 — `lean/MFG/Uniqueness/StationaryValue.lean` (472 lines):**
  - `periodic_max_grad_zero_laplacian_nonpos` (global maximum test on `euclideanCell d`)
  - `stationary_discounted_hjb_comparison` (Evans, *PDE*, 2nd ed., §10.4, p. 605)
  - `stationary_discounted_hjb_unique` (uniqueness for $\gamma > 0, \nu \ge 0$)
  - `stationary_ergodic_hjb_unique_lambda` (uniqueness of ergodic constant $\lambda_1 = \lambda_2$)
  - `stationary_mfg_unique_grad_and_u_mod_const` ($m_1 = m_2$, $\lambda_1 = \lambda_2$,
    $Du_1 = Du_2$, and $\exists c,\; u_1 - u_2 \equiv c$)
- **Group 4 — `lean/MFG/Uniqueness/TimeDependentComparison.lean` (399 lines):**
  - `cylinder_firstOrder_hjb_comparison` (first-order HJB comparison on $[0, T] \times \mathbb{T}^d$)
  - `cylinder_firstOrder_hjb_unique` (first-order HJB uniqueness on $[0, T] \times \mathbb{T}^d$)
  - `periodic_secondOrder_hjb_comparison` (Gomes–Pimentel–Voskanyan 2016, Proposition 3.1, p. 19)
  - `periodic_secondOrder_hjb_unique` (second-order/degenerate HJB uniqueness for $\nu \ge 0$)
- **Group 5 — `lean/MFG/Uniqueness/TimeDependent.lean` (923 lines):**
  - `cylinder_firstOrder_lasryLions_pairing` (non-vacuous first-order pairing on `cylinderMeasure d T`)
  - `periodic_weakFP_of_classical` (classical time-dependent FP $\implies$ weak spacetime FP)
  - `periodic_secondOrder_lasryLions_pairing` (Gomes–Pimentel–Voskanyan 2016, eq. (1.23), p. 13)
  - `spacetime_coupling_pos_of_strictMono` (strict monotonicity $\implies$ eq. (1.22), p. 13)
  - `periodic_mfg_unique_classical` (Gomes–Pimentel–Voskanyan 2016, **Theorem 1.3**, p. 13)

---

## 2. What Mathlib and the Library Already Provided

Searched Mathlib and `lean/` prior to stating each result:

- **Periodic domain & partial integration by parts (`AnalysisBase.Domains.PeriodicDomain`):**
  `IsPeriodic`, `euclideanCell`, `partialDeriv`, `isPeriodic_partialDeriv_of_contDiff`,
  `periodic_ibp_cell`, `euclideanCell_volume_one`, and `isOpen_univ.measure_eq_zero_iff_eq_zero` /
  `integral_pos_iff_support_of_nonneg_ae` (from Mathlib's `MeasureTheory.Integral.Bochner.Basic`).
  Group 1's `periodic_cell_laplacian_ibp_c2` builds directly on `periodic_ibp_cell` rather than
  re-proving 1D FTC on slices.
- **Spacetime cylinder & quotient torus (`AnalysisBase.Domains.Cylinder`,
  `AnalysisBase.Sobolev.Cylinder`, `AnalysisBase.Sobolev.CylinderGreen`):**
  `UnitAddTorus`, `torusMeasure`, `cylinderMeasure`, `C1PeriodicTest` (with `.toCylinder`,
  `.timeDeriv`, `.spaceDeriv`, compactness bounds `norm_toCylinder_le_sup`, `norm_timeDeriv_le_sup`,
  `norm_spaceDeriv_le_sup`, and vector-space algebraic lemmas). Used directly in Group 4
  (`cylinder_firstOrder_hjb_comparison`, `cylinder_firstOrder_hjb_unique`) and Group 5
  (`cylinder_firstOrder_lasryLions_pairing`).
- **Calculus & extrema in Mathlib:**
  `IsCompact.exists_isMaxOn`, `IsLocalMax.fderiv_eq_zero`, `IsLocalMax.hasDerivAt_eq_zero`,
  `IsLocalMax.deriv2_nonpos`, `HasDerivAt.tendsto_slope_zero_right` (for boundary right-derivative
  sign at $t_0 = 0$), `integral_deriv_eq_sub` (1D FTC on $[0, T]$), `integral_prod` /
  `integral_prod_symm` (Fubini between `Ioo 0 T` and `euclideanCell d`), and
  `Convex.is_constant_of_fderivWithin_eq_zero` (for $Du_1 = Du_2 \implies u_1 - u_2 \equiv c$).
- **Not previously in `lean/` or Mathlib:**
  None of the MFG Lasry–Lions monotonicity identities, Fokker–Planck / HJB cross-testing pairings,
  periodic HJB comparison principles (stationary discounted, ergodic $\lambda$-uniqueness, or
  parabolic/first-order terminal-value comparison), or classical MFG uniqueness theorems existed in
  `lean/` or Mathlib (`PDEBase.MaximumPrinciples` covers Dirichlet boundary conditions on bounded
  domains rather than periodic $\mathbb{T}^d$ or $(0, 1]^d$ domains).

---

## 3. Proposed New Definitions Requiring Owner Approval

Per `TASK.md`, because delegated packets cannot write under `Spec/`, the following three proposed
definitions were placed in the first module using them and require the owner's approval before
promotion to `Spec/`:

1. `MFG.Uniqueness.IsLasryLionsMonotone` (`lean/MFG/Uniqueness/LasryLionsMonotone.lean`) —
   pointwise non-separated Lasry–Lions monotonicity condition for $(H, D_p H)$ on $m_1, m_2 > 0$.
2. `MFG.Uniqueness.spatialLaplacian` (`lean/MFG/Uniqueness/LasryLionsMonotone.lean`) —
   Euclidean coordinate Laplacian $\sum_{i : \mathrm{Fin}\,d} \partial_i (\partial_i u)(x)$.
3. `MFG.Uniqueness.spatialGrad` (`lean/MFG/Uniqueness/StationaryDensity.lean`) —
   Euclidean spatial gradient `WithLp.toLp 2 (fun i => partialDeriv i u x)`.

---

## 4. Findings & Source Comparisons

### Finding F1 — Vacuous-Integral Counterexample to Scratch `cylinder_firstOrder_lasryLions_pairing` (`docs/LASRY_LIONS_PLAN.md` §3.2, lines 623–652)
- **Issue:** In `docs/LASRY_LIONS_PLAN.md` §3.2 (lines 623–652), the scratch signature of
  `cylinder_firstOrder_lasryLions_pairing` omitted integrability/measurability hypotheses on `m₁`,
  `m₂`, and `m₀` and boundedness on `DpH₀` (and quantified `hHJB₁, hHJB₂` over all
  `z : ℝ × UnitAddTorus (Fin d)` rather than `t ∈ Icc 0 T`).
- **Counterexample (in ZFC / Mathlib):** Let $d = 1$, $T > 0$, and let $B \subset \mathbb{R}$ be a
  Bernstein set (so $\mathbf{1}_B$ is not Lebesgue measurable on any nonempty open interval). Set
  $u_1(t, x) = (t - T)^2$, $u_2 = 0$, $H_0 = 0$, $D_p H_0 = 0$, $m_0 = 0$,
  $m_1(T, x) = m_2(T, x) = 0$, and for $t \ne T$, $m_1(t, x) = 2 + \mathbf{1}_B(t)$ and
  $m_2(t, x) = \mathbf{1}_B(t)$, with $F((t, x), r) = -2(t - T)$ for $r \ge 2$ and $0$ for $r < 2$.
  Then `hT_eq`, `hHJB₁`, and `hHJB₂` hold everywhere. For any $\varphi \in C^1_{\mathrm{per}}$,
  both weak Fokker–Planck equations `hFP₁ φ` and `hFP₂ φ` hold as `0 = 0` because whenever
  $\partial_t \varphi$ is not a.e. zero on $(0, T)$, $m_k \partial_t \varphi$ fails to be a.e.
  strongly measurable on `cylinderMeasure 1 T`, causing Mathlib's totalized Bochner integral to
  evaluate the RHS to `0`. However, $m_1 - m_2 \equiv 2$ on $(0, T) \times \mathbb{T}^1$ cancels
  $\mathbf{1}_B$, so the conclusion integral evaluates genuinely to
  $\int_0^T (-2(t - T)) \cdot 2\,dt = 2T^2 > 0 \ne 0$.
- **Fix:** Added explicit `Integrable` hypotheses (`hm₁_int`, `hm₂_int`, `hm₀_int`, `hm₁T_int`,
  `hm₂T_int`) and `MemLp ... ⊤` (`hDpH₀_top`) in `MFG.Uniqueness.cylinder_firstOrder_lasryLions_pairing`,
  and scoped `hHJB₁, hHJB₂` to `t ∈ Icc (0 : ℝ) T`. Similarly, in the Euclidean periodic pairings
  (`stationary_lasryLions_pairing`, `stationary_nonseparated_lasryLions_pairing`,
  `periodic_secondOrder_lasryLions_pairing`), explicit continuity hypotheses ensure every Bochner
  integral is genuinely integrable on the bounded cell/cylinder.

### Finding F2 — Smooth Linear Barrier at $t = 0$ in Proposition 3.1 (Gomes–Pimentel–Voskanyan 2016, printed p. 19)
- Proposition 3.1 on printed p. 19 assumes the HJB differential inequalities on
  $\mathbb{T}^d \times [0, T)$ (including $t = 0$) and perturbs $w = u_1 - u_2$ by $-\delta / t$ in
  its proof sketch, which would divide by zero at $t = 0$ unless restricted to $(0, T]$.
- Because the PDE inequality holds on $[0, T)$ including $t = 0$, perturbing instead by the smooth
  linear barrier $-\delta(T - t)$ in `periodic_secondOrder_hjb_comparison` (and
  `cylinder_firstOrder_hjb_comparison`) avoids division by zero altogether and handles an interior
  or boundary maximum at $t_0 \in [0, T)$ cleanly via the right-hand time derivative slope test on
  $[t_0, T]$.

### Unified Stationary Non-Separated Mass/Eigenvalue Condition
- In `stationary_nonseparated_lasryLions_pairing` and `stationary_nonseparated_mfg_unique`, the
  hypothesis `(lam₁ - lam₂) * ((∫ x in euclideanCell d, m₁ x) - ∫ x in euclideanCell d, m₂ x) = 0`
  simultaneously covers the discounted problem ($\gamma > 0$, $\lambda_1 = \lambda_2 = 0$, where
  total mass is determined by the source $G$ rather than fixed a priori) and the ergodic problem
  ($\gamma = 0$, $G = 0$, $\int m_1 = \int m_2 = 1$).

---

## 5. What Is Left / Open Questions

- **Nothing in Groups 1–5 was omitted or left incomplete.** All 24 target theorems across all five
  modules are proved in full.
- **No mathematical uncertainties remain.** Future work outside the scope of `LASRY-LIONS-CLASSICAL`
  (once owner review promotes the proposed definitions to `Spec/` and creates challenges/notes) is
  connecting weak/Sobolev Fokker–Planck solutions (`MFG-PORRETTA-CROSS`) to weak-solution
  uniqueness.
