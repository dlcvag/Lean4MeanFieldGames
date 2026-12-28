# TIMESPACES-PLAN Worker Report

## What Was Done

1. **Verified branch and scope:** Confirmed `git branch --show-current` is `work/TIMESPACES-PLAN` in `~/WorkLocal/lean4mfg/delegated/TIMESPACES-PLAN`. Only the two allowed files (`docs/TIMESPACES_PLAN.md` and `delegated/TIMESPACES-PLAN/REPORT.md`) were created/modified.
2. **Audited all time-dependent papers and Evans (`Evans2010.pdf`):**
   - Checked `paper_registry/ROADMAP.md`, `paper_registry/analysis/*.md`, `pending_decisions.md` (D3 and L1–L3), `docs/CYLINDER_SOBOLEV.md`, `docs/BV_PLAN.md`, `docs/TIME_DEPENDENT_EXISTENCE_PLAN.md`, `docs/GU_EARLY_PLAN.md`, and sibling `PARABOLIC-PLAN/docs/PARABOLIC_PLAN.md`.
   - Inspected exact `.tex` lines across `GomesUcer2026` (`main.tex` and unincluded `appendices.tex`), `GomesRicciardi2026` (`final_version.tex`), `FerreiraGomesTada2021` (`FGT_Jan2020.tex`), `GomesPimentelSanchezMorgado2015` (`cpde_final.tex`), and `GomesPimentelSanchezMorgado2016` (`super-April2015.tex`), and read page images of L. C. Evans, *Partial Differential Equations* (2nd ed., 2010), Section 5.9 (pp. 299–305), Section 7.1 (pp. 372–388), and Appendix E.5 (pp. 733–734).
   - Confirmed that **no active registered paper needs Lions–Magenes or Aubin–Lions–Simon**: `GomesUcer2026` and `GomesRicciardi2026` operate natively on the cylinder (`Cylinder.lean` + cylinder `BV`), `FerreiraGomesTada2021` needs an isometric bridge (`1 ≤ γ < ∞`) between `Lp (Sobolev.Torus.W1p d γ) γ` and the spatial-weak-gradient submodule on `CylinderLp`, and `GomesPimentelSanchezMorgado2015` Corollary `cor1sec17` (`L2633`) already follows from cylinder Rellich–Kondrachov (`isCompact_cylinderRellich`) because `uregular` (`L2177`) bounds both $D^2_{xx} u^\epsilon$ and $D^2_{xt} u^\epsilon$ in $L^2$.
3. **Searched Mathlib, `lean/`, `main`, and read-only siblings:** Verified exact declaration names in `.lake/packages/mathlib/Mathlib`, `lean/AnalysisBase/Sobolev/Cylinder*.lean`, `main`, `ODE-PICARD`, `INTERVAL-WEAK-DERIVATIVE`, `WeakStrongUniqueness`, and `EllipticPDE-0ccb4cf`.
4. **Compiled Group T1 Lean 4 statements against pinned Mathlib:** Compiled an external scratch file (`~/.gemini/antigravity/brain/0ae2f498-b6e6-4cff-95ae-7ec0c03cf204/scratch/TimeSpacesScratch.lean`, outside the repository) via `lake env lean` with `set_option autoImplicit false`. Exit code was `0` with zero errors and only `declaration uses 'sorry'` warnings on all 6 proposed theorems:
   - `AnalysisBase.TimeSpaces.bochner_weak_time_deriv_unique`
   - `AnalysisBase.TimeSpaces.bochner_weak_time_deriv_zero_const`
   - `AnalysisBase.TimeSpaces.bochner_primitive_has_weak_time_deriv`
   - `AnalysisBase.TimeSpaces.bochner_w1p_continuous_representative`
   - `AnalysisBase.TimeSpaces.bochner_w1p_sup_norm_le`
   - `AnalysisBase.TimeSpaces.bochner_hasWeakTimeDeriv_of_hasDerivAt`
   Zero new `Spec/` definitions were needed for Group T1.
5. **Wrote `docs/TIMESPACES_PLAN.md`:** Documented paper requirements, cylinder-vs.-Bochner comparison, exact existing declarations, compiled Group T1 Lean 4 statements, four ordered deliverable groups (T1–T4, 4–6 results each, mapped to `AnalysisBase/TimeSpaces` in `book/structure.toml`), and six neutral source imprecisions/subtleties for the owner.

## Uncertainties / Owner Decisions

1. **Optional bundled spatial-gradient graph in Group T2:** Group T2.2 can state the target of `Lp (Sobolev.Torus.W1p d p) p (volume.restrict (Ioo 0 T))` either inline as a closed `Submodule ℝ (CylinderLp d T p × (Fin d → CylinderLp d T p))` or via a small owner-approved definition `SpatialSobolevGraph d T p` in `AnalysisBase/Spec/Sobolev/Cylinder.lean` mirroring `SobolevGraph`. Inline requires no `Spec/` change; a named submodule may read slightly cleaner in `FerreiraGomesTada2021`.
2. **Scheduling of Group T4 (Evans §5.9.2 Theorems 3–4):** Because `PARABOLIC_PLAN.md` Group P4 solves smooth-drift periodic Fokker–Planck on $C([0,T]; C^k(\mathbb{T}^d))$ without Galerkin weak solutions, Group T4 (Gelfand-triple calculus / Lions–Magenes) is needed only when textbook coverage of Evans §5.9.2 Theorems 3–4 and §7.1 is scheduled. When scheduled, the owner can decide whether to state Theorem 3 for an inline dense Hilbert embedding `i : V →L[ℝ] H` or exclusively for concrete $H^1_0(U) \subset L^2(U) \subset H^{-1}(U)$ and torus $H^1(\mathbb{T}^d) \subset L^2(\mathbb{T}^d) \subset (H^1(\mathbb{T}^d))^*$.

## Surprises

1. **Mollification-free proof of Evans §5.9.2 Theorem 2 for all `1 ≤ p ≤ ∞`:** Mathlib already proves both the du Bois-Reymond lemma (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`) and Lebesgue differentiation of interval integrals (`IntervalIntegrable.ae_hasDerivAt_integral`) for an **arbitrary real Banach space**. Together with Bochner Fubini on `(0, T) × (0, T)`, this proves all of Evans §5.9.2 Theorem 2 directly for `1 ≤ p ≤ ∞` without mollifiers — bypassing Evans's Step 1 imprecision where mollifier convergence in $L^p(0,T; X)$ is claimed even at $p = \infty$.
2. **Even-reflection subtlety in Evans §5.9.2 Theorem 3:** Evans's Step 1 on p. 303 refers back to Theorem 2's extension ("as in the earlier proof", which extended by $\mathbf{0}$), yet Step 2 integrates up to the endpoints $0$ and $T$; a formal proof must reflect evenly across $0$ and $T$ rather than extending by zero.
3. **Reflexivity of $L^\gamma(0,T; W^{1,\gamma}(\mathbb{T}^d))$ without Radon–Nikodym property:** `FerreiraGomesTada2021` (`WCWS1`, `L1924`) uses reflexivity of $L^\gamma(0,T; W^{1,\gamma}(\mathbb{T}^d))$ for $1 < \gamma < \infty$. Mathlib does not yet have Bochner reflexivity for general uniformly convex/RNP Banach targets, but Group T2.2's isometric equivalence with a closed submodule of `CylinderLp d T γ × (Fin d → CylinderLp d T γ)` gives reflexivity immediately from `MeasureTheory.Lp.uniformConvexSpace` on scalar `CylinderLp`.
4. **`ODE-PICARD` already created `AnalysisBase.TimeSpaces`:** Sibling `ODE-PICARD` already placed `gronwall_integral_le`, `lipschitz_flow_stability`, and `exists_unique_global_cauchy_lipschitz` in `lean/AnalysisBase/TimeSpaces/CauchyLipschitz.lean`, so Group T1 slots cleanly alongside it in `AnalysisBase/TimeSpaces/WeakTimeDerivative.lean`.
