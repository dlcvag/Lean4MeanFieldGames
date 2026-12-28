# Report: `WEAK-SOLUTIONS-PLAN`

## What Was Done

1. **Mapped exact `.tex` requirements across all three MFG papers:**
   - Surveyed `FerreiraGomesUcer2025/FGU-monotone_revised.tex`, `GomesUcer2026/main.tex`, and `FerreiraGomesTada2021/FGT_Jan2020.tex` alongside `paper_registry/ROADMAP.md`, `paper_registry/analysis/*`, `docs/GU_EARLY_PLAN.md`, `docs/GU_STAGE4_PLAN.md`, and `docs/FGU_T2_ROADMAP.md`.
   - Extracted exact line-by-line citations for every weak-solution definition, strong-solution definition, `Strong ⇒ Weak` derivation, regularized cone $\times$ affine-subspace VI splitting, Minty vanishing-regularization limit, and `Weak ⇒ Strong` recovery across the three papers.

2. **Audited Mathlib (`v4.35.0`), `lean/`, `examples/`, unlanded clones, and read-only siblings:**
   - Verified declarations in `.lake/packages/mathlib`, worker baseline `5577fde` (`AnalysisBase.Spec.Monotone.Basic`, `AnalysisBase.Monotone.{VariationalInequality,Stampacchia}`), newer `main` commits (`AffineVariationalInequality`, `OperatorCalculus`, `Pullback`, `PowerMap`, `VanishingRegularization`, and paper-local `examples/FerreiraGomesUcer2025/`), unlanded `GU-HAMILTONIAN-BOUNDS` (`MFG.Systems.HamiltonianBounds`), and read-only siblings (`stationary MFG`, `WeakStrongUniqueness`).
   - Identified the exact shared core not yet factored into `AnalysisBase/Monotone`, `MFG/Systems`, or `MFG/Weak`.

3. **Compiled 10 proposed Lean 4 target statements with `sorry` against pinned Mathlib (`v4.35.0`):**
   - Wrote `~/.gemini/antigravity/brain/0ae2f498-b6e6-4cff-95ae-7ec0c03cf204/scratch/WeakMfgPlanScratch.lean` outside the repository and compiled it via `lake env lean` in `~/WorkLocal/lean4mfg/delegated/WEAK-SOLUTIONS-PLAN` with `autoImplicit = false`, `relaxedAutoImplicit = false`, and `linter.mathlibStandardSet = true` (exit code `0`, zero linter warnings).
   - Compiled statements:
     - `AnalysisBase.Monotone.cone_complementarity_of_prod_vi`
     - `AnalysisBase.Monotone.subspace_eq_zero_of_prod_vi`
     - `AnalysisBase.Monotone.energy_eq_zero_of_prod_vi`
     - `AnalysisBase.Monotone.minty_limit_of_monotone_perturbation`
     - `AnalysisBase.Monotone.directional_nonneg_of_segment_vi`
     - `MFG.Systems.lasryLions_of_convex_sub_monotone`
     - `MFG.Systems.lasryLions_boundary_extension_left`
     - `MFG.Weak.pointwise_strong_to_weak_lower_bound`
     - `MFG.Weak.strong_implies_weak_integral_ineq`
     - `MFG.Weak.weak_pairing_gauge_invariant_of_zero_spatial_integral`

4. **Wrote `docs/WEAK_MFG_PLAN.md`:**
   - Organized the roadmap into 6 deliverable groups (3–5 results each) mapped to `AnalysisBase/Monotone`, `MFG/Systems`, `MFG/Weak`, and `Papers/*`, and documented source imprecisions and convention subtleties neutrally for the owner.

## Uncertainties for Owner Decision

1. **Whether to introduce a `Spec/` predicate `MFG.Systems.IsLasryLionsMonotone`:** All library lemmas in Groups 1–5 are readable and usable without any new `Spec/` definition, which avoids blocking proof tasks on specification approvals. However, paper-level statements in `MFG/Weak` and `Papers/GomesUcer2026` may eventually benefit from a short owner-approved predicate in `lean/MFG/Spec/Systems/Basic.lean`.
2. **Extended integral vs. power-growth `Integrable` in GU `def.weak.sol`:** GU defines `weak-sol` with an extended Lebesgue integral in `(-∞, +∞]` so `strong.is.weak` holds without `onH.powergrowth`, whereas `weak.exists` and `weak.is.strong` assume `onH.powergrowth` (under which the integrand is Bochner `Integrable` for every smooth test pair). Whether `Papers/GomesUcer2026/Spec` should formulate `def.weak.sol` via `lintegral` / integrable negative part (`HasFiniteIntegral f⁻`) or bundle `onH.powergrowth` is an owner modeling choice; Group 3 plans both lemmas so neither choice is blocked.

## Surprises

1. **Why `VanishingRegularization.lean` on `main` does not cover GU, FGT, or FGU Theorem 3:** `AnalysisBase.Monotone.VanishingRegularization` (landed on `main` after `5577fde`) assumes $u_n \rightharpoonup u_0$ in the *same* Banach space $X$ with bounded $\|u_n\|_X$ and a fixed operator $A$. In GU ($u_\varepsilon \to u$ in $BV(Q)$ with $\varepsilon\|u_\varepsilon\|_{W^{1,\gamma}}^\gamma \le C$ and an initial trace defect), FGT ($\sqrt{\varepsilon}\|(m_\varepsilon, u_\varepsilon)\|_{H^{2k}} \le C$ with spatial-mean quotient $\tilde{u}_\varepsilon$), and FGU Theorem 3 ($A_{H^{\varepsilon_n}}$ varies with $n$ and stabilizes locally), that assumption fails — yet all three reduce to the 10-line sequence lemma `minty_limit_of_monotone_perturbation`.
2. **Exact algebraic unification of FGT with Lasry–Lions (`lasryLions_of_convex_sub_monotone`) and elliptic IBP:** FGT postulates $L^2 \times L^2$ monotonicity (`Hyp Hmono`) rather than pointwise Lasry–Lions monotonicity, and remarks (line 2840) on constant $a_{ij}$. In fact, spatial IBP on $\mathbb{T}^d$ makes $\int (a_{ij}\eta)_{x_i x_j} v = \int \eta\, a_{ij} v_{x_i x_j}$ symmetric even for variable $a_{ij}(t, x)$ (so the second-order terms cancel identically in $(F[w_1] - F[w_2])(w_1 - w_2)$!), and a two-term Bregman identity reduces separable $H_0(p) - g$ directly to pointwise Lasry–Lions monotonicity.
3. **Role of the extended `(-∞, +∞]` integral in GU `strong.is.weak`:** At first sight, testing against smooth $(\mu, \upsilon) \in C(\overline{Q}; \mathbb{R}_0^+) \times C^1(\overline{Q})$ looks bounded, making GU's Remark (lines 341–346) on `(-∞, +∞]` integrals seem precautionary. Checking hypotheses line by line revealed that `strong.is.weak` (line 563) deliberately omits `onH.powergrowth`, so $H(t, x, D\upsilon, \mu)$ is only measurable in $(t, x)$ and genuinely need not lie in $L^1(Q)$ — only its negative part is guaranteed integrable via the lower bound in line 578.
