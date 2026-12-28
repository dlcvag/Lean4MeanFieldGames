# Report: `HEAT-POTENTIALS-HOLDER`

Covers tasks `HEAT-KERNEL-DERIVATIVE-MOMENTS` and `HEAT-POTENTIALS-HOLDER` in packet `HEAT-POTENTIALS-HOLDER` on branch `work/HEAT-POTENTIALS-HOLDER`.

## Summary of Deliverables

1. `lean/PDEBase/Parabolic/HeatKernelDerivativeMoments.lean` (1,486 lines, 45 public declarations: 1 `def`, 44 `theorem`; 0 `sorry`) — implements `HEAT-KERNEL-DERIVATIVE-MOMENTS`.
2. `lean/PDEBase/Parabolic/HeatPotentialsHolder.lean` (1,499 lines, 30 public declarations: 2 `structure`, 1 `instance`, 1 `def`, 26 `theorem`; 0 `sorry`) — implements `HEAT-POTENTIALS-HOLDER`.
3. `docs/proposals/HEAT-POTENTIALS-HOLDER.md` — proof-first proposal covering all 75 public declarations with unique non-colliding `Heat-*` vault note names, readable mathematical statements, existing bibliography keys (`evansPartialDifferentialEquations2010`, `Lad`, `GilTru`), and character-for-character verbatim Lean signatures.
4. `bibliography/proposed.bib` — left untouched because existing keys in `bibliography/mfgv10_nn.bib` (`evansPartialDifferentialEquations2010`, `Lad`, `GilTru`) cover all references.

---

## Mapping to `TASK.md` Requirements

### Task 1: `HEAT-KERNEL-DERIVATIVE-MOMENTS` (`HeatKernelDerivativeMoments.lean`)

- **Higher-order spatial smoothness & continuity:** `contDiff_heatKernel` (`ContDiff ℝ ⊤`), `continuous_iteratedFDeriv_heatKernel`, `continuousOn_iteratedFDeriv_heatKernel`.
- **Parabolic scaling & Gaussian/polynomial pointwise decay:** `heatKernel_smul_sqrt`, `heatKernel_eq_rpow_mul_heatKernel_one`, `iteratedFDeriv_heatKernel_eq`, `norm_iteratedFDeriv_heatKernel_eq`, `norm_iteratedFDeriv_heatKernel_one_le_poly`, `exists_norm_iteratedFDeriv_heatKernel_one_mul_rpow_le`, `exists_norm_iteratedFDeriv_heatKernel_le` ($\|D^k\Phi(x,t)\| \le K t^{-k/2} \Phi(x, 2t)$).
- **Weighted $L^1$ moments for all $k \in \mathbb{N}$ and $\alpha \ge 0$:** `integrable_iteratedFDeriv_heatKernel`, `integrable_norm_iteratedFDeriv_heatKernel_mul_rpow`, `heatKernelDerivMoment`, `heatKernelDerivMoment_nonneg`, `integral_norm_iteratedFDeriv_heatKernel_mul_rpow` ($\int \|D^k\Phi(y,t)\|\|y\|^\alpha\,dy = C_{n,k,\alpha} t^{(\alpha - k)/2}$), `integral_norm_iteratedFDeriv_heatKernel_eq`, together with explicit specializations for $k \in \{0, 1, 2, 3\}$ (`heatKernelDerivMoment_zero_zero`, `integral_heatKernel_mul_rpow`, `heatKernelDerivMoment_one_zero_le`, `integral_norm_fderiv_heatKernel_mul_rpow`, `heatKernelDerivMoment_two_zero_le`, `integral_norm_fderiv_fderiv_heatKernel_mul_rpow`, `integral_norm_iteratedFDeriv_three_heatKernel_eq`, `integral_norm_iteratedFDeriv_three_heatKernel_mul_rpow`).
- **Derivative cancellation:** `integral_fderiv_iteratedFDeriv_heatKernel_eq_zero`, `integral_iteratedFDeriv_succ_heatKernel_eq_zero` ($\int D^{k+1}\Phi = 0$), and $k=0, 1$ specializations `integral_fderiv_heatKernel_eq_zero` and `integral_fderiv_fderiv_heatKernel_eq_zero`.
- **Convolution smoothness, supremum decay, and Hölder cancellation decay:** `heatCauchy_iteratedFDeriv_eq`, `contDiff_heatCauchy`, `norm_iteratedFDeriv_heatCauchy_le`, `iteratedFDeriv_succ_heatCauchy_eq_sub`, `norm_iteratedFDeriv_succ_heatCauchy_le_holder` ($\|D^{k+1}(\Phi(t) \star g)(x)\| \le C_{n,k+1,\alpha} H t^{(\alpha - (k+1))/2}$), with specializations for $k+1 \in \{1, 2, 3\}$ (`norm_fderiv_heatCauchy_le_holder`, `norm_fderiv_fderiv_heatCauchy_le_holder`, `norm_iteratedFDeriv_three_heatCauchy_le_holder`).
- **Hessian, Laplacian, and time-derivative identities for `heatCauchy`:** `fderiv_fderiv_heatKernel_eq`, `fderiv_fderiv_heatCauchy_eq_integral`, `laplacian_heatCauchy_eq_integral`, `continuousOn_deriv_heatCauchy_time`, `norm_deriv_heatCauchy_le_mul_fderiv_fderiv`, `abs_heatCauchy_time_sub_le_holder`, `heatCauchy_sub_eq_integral_holder`, `abs_heatCauchy_sub_le_holder`, `deriv_fderiv_heatCauchy_time_props`.

### Task 2: `HEAT-POTENTIALS-HOLDER` (`HeatPotentialsHolder.lean`)

All Hölder estimates use Mathlib's `HolderWith` and `HolderOnWith` (on `ParabolicPoint n` equipped with parabolic distance `dist p q = dist p.space q.space + Real.sqrt (dist p.time q.time)` and `parabolicSlab n T = {p | p.time ∈ Icc 0 T}`), following `docs/HOLDER_PLAN.md`. Hypotheses on $f$ are captured by `IsHolderForcingOn T α f M H` (joint measurability, uniform bound $M$ on $\mathbb{R}^n \times [0, T]$, uniform spatial `HolderWith H α` on $[0, T]$, with no time continuity required).

- **Duhamel potential `w = heatDuhamel f` items (a)–(e):**
  - **(a) Pointwise & spatial derivative bounds and differentiation under the integral:** `heatDuhamel_zero`, `abs_heatDuhamel_le`, `hasFDerivAt_heatDuhamel_holder`, `norm_fderiv_heatDuhamel_le`, `norm_fderiv_heatDuhamel_le_T`, `hasFDerivAt_fderiv_heatDuhamel_holder`, `norm_fderiv_fderiv_heatDuhamel_le`, `norm_fderiv_fderiv_heatDuhamel_le_T`.
  - **(b) Lipschitz & parabolic Hölder regularity of $w$:** `norm_heatDuhamel_space_sub_le`, `norm_heatDuhamel_time_sub_le`, `holderOnWith_heatDuhamel_parabolic_one`, `holderOnWith_heatDuhamel_parabolic`.
  - **(c) Spatial regularity of $Dw$:** `holderWith_fderiv_heatDuhamel_space_lip` (`HolderWith C 1`), `holderWith_fderiv_heatDuhamel_space` (`HolderWith C α`).
  - **(d) Temporal and parabolic regularity of $Dw$:** `holderOnWith_fderiv_heatDuhamel_time_half` (`HolderOnWith C (1/2)`), `holderOnWith_fderiv_heatDuhamel_time` (`HolderOnWith C ((1 + α) / 2)` for `0 < α < 1`), `holderOnWith_fderiv_heatDuhamel_parabolic_one`, `holderOnWith_fderiv_heatDuhamel_parabolic`.
  - **(e) Classical PDE solution:** `heatDuhamel_pde_holder` — when `∀ y, ContinuousOn (fun s => f y s) (Icc 0 T)`, proves `ContDiffOn ℝ 1 (fun t => heatDuhamel f x t) (Ioo 0 T)` and `∂_t w(x, t) - Δ_x w(x, t) = f(x, t)` for all `t ∈ Ioo 0 T`.
- **Cauchy potential `heatSemigroupExt 1 g` for $g \in C^2$ with bounded $g, Dg, D^2 g$ and `HolderWith H₂ α (D² g)`:**
  - `fderiv_fderiv_heatCauchy_eq_conv`, `norm_fderiv_fderiv_heatSemigroupExt_le` ($\|D^2 (\text{heatSemigroupExt } 1\, g(\cdot, t))(x)\| \le M_2$ for $t \ge 0$), `holderWith_fderiv_fderiv_heatSemigroupExt_space`, `holderOnWith_fderiv_fderiv_heatSemigroupExt_time` (`HolderOnWith Ct (α / 2)` on `Ici 0`), `holderOnWith_fderiv_fderiv_heatSemigroupExt_parabolic` (`HolderOnWith C α` on `{p | 0 ≤ p.time}`), and `holderOnWith_fderiv_fderiv_heatSemigroupExt_parabolicSlab` (`HolderOnWith C α` on `parabolicSlab n T`).

---

## Generalizations Made

1. Several Duhamel bounds (`abs_heatDuhamel_le`, `hasFDerivAt_heatDuhamel_holder`, `norm_fderiv_heatDuhamel_le*`, `hasFDerivAt_fderiv_heatDuhamel_holder`, `norm_fderiv_fderiv_heatDuhamel_le*`, `norm_heatDuhamel_space_sub_le`, `norm_heatDuhamel_time_sub_le`, `holderOnWith_*_parabolic_one`, `holderWith_fderiv_heatDuhamel_space_lip`, `heatDuhamel_pde_holder`) hold assuming only `0 < α` rather than `α < 1`; `α ≤ 1` is added where bounded Lipschitz estimates are rescaled to `HolderWith`/`HolderOnWith` exponent `α`, and `α < 1` is used specifically for the time exponent `(1 + α) / 2` in `holderOnWith_fderiv_heatDuhamel_time`.
2. In `HeatKernelDerivativeMoments.lean`, scaling, Gaussian/polynomial decay, weighted $L^1$ moments, integral cancellation, and `heatCauchy` Hölder cancellation decay are proved for arbitrary differentiation order `k : ℕ`, with explicit `k ≤ 3` theorems extracted as direct corollaries.
3. For the homogeneous Cauchy potential `heatSemigroupExt 1 g`, the spatial, temporal (`α / 2`), and parabolic `HolderOnWith` Hessian theorems apply across the full range `0 < α ≤ 2` and globally on `{p : ParabolicPoint n | 0 ≤ p.time}` before restricting to `parabolicSlab n T`.

---

## Comparison with Existing Libraries and Vault Notes

- **Mathlib & TauCeti:** Reused Mathlib's `HolderWith`, `HolderOnWith`, `iteratedFDeriv`, `ContDiff`, `HasFDerivAt`, `fderiv`, Bochner integrals (`MeasureTheory.integral`), and `EuclideanSpace ℝ (Fin n)`. Neither new file imports TauCeti.
- **Existing `PDEBase.Parabolic` Lean modules:**
  - `HeatKernel.lean` (`integral_heatKernel`) and `HeatKernelIntegrals.lean` covered zero- and first-order kernel integrals (`k = 1` without `|y|^α` weights) and did not provide higher-order (`k ≥ 2`) scaling, `|y|^α` moments, or derivative cancellation.
  - `HeatCauchy.lean` and `HeatSmoothing.lean` covered smoothness/PDE of `heatCauchy`, `Lp` contraction/decay, and initial value limits, without quantitative Hölder cancellation rates.
  - `HeatBoundedDuhamel.lean` and `HeatDuhamelForcing.lean` required bounded/Lipschitz/`C¹`/`UniformContinuous` forcing (`IsDuhamelForcingOn`) rather than spatially `α`-Hölder forcing without time continuity.
- **Existing `vault/PDEBase/Parabolic/Heat-*.md` notes:** Existing notes (`Heat-Kernel`, `Heat-Kernel-Smoothness-And-PDE`, `Heat-Cauchy-*`, `Heat-Duhamel-Formula`, `Heat-Duhamel-Nonhomogeneous-Problem`, etc.) document the unit/classical $C^2_1$ Duhamel theory and `Lp` Cauchy theory; none overlap with the 75 proposed `Heat-*` notes.

---

## Omissions and Open Items

- **Omissions:** None. Both `HEAT-KERNEL-DERIVATIVE-MOMENTS` and `HEAT-POTENTIALS-HOLDER` are completely proved with 0 `sorry`.
- **New public definitions needing owner approval (5):**
  1. `PDEBase.Parabolic.heatKernelDerivMoment`
  2. `PDEBase.Parabolic.ParabolicPoint`
  3. `PDEBase.Parabolic.instMetricSpaceParabolicPoint`
  4. `PDEBase.Parabolic.parabolicSlab`
  5. `PDEBase.Parabolic.IsHolderForcingOn`
- **Notes / design remarks:**
  - Per `docs/HOLDER_PLAN.md`, all parabolic and mixed space-time Hölder statements use Mathlib's `HolderWith` / `HolderOnWith`, using `ParabolicPoint n` with parabolic metric `dist p.space q.space + √(dist p.time q.time)` rather than a bundled parabolic Hölder structure.
  - `preflight` emits advisory warnings that both Lean files exceed 1,000 lines (`1,486` and `1,499` lines); both remain under the hard 1,500-line limit and `preflight` exits `0`.

---

## Verification Output

Line counts and `preflight`:

```text
    1486 lean/PDEBase/Parabolic/HeatKernelDerivativeMoments.lean
    1499 lean/PDEBase/Parabolic/HeatPotentialsHolder.lean
    2985 total
Warnings (2), which don't fail the pre-flight:
  lean/PDEBase/Parabolic/HeatKernelDerivativeMoments.lean: the file has 1486 lines, over about 1000: consider splitting it
  lean/PDEBase/Parabolic/HeatPotentialsHolder.lean: the file has 1499 lines, over about 1000: consider splitting it
Pre-flight: no problems found. This doesn't compile anything: `mfg.py check` does.
```

Targeted build and axiom check via `with-slot --light`:

```text
⚠ [9066/9066] Built PDEBase.Parabolic.HeatPotentialsHolder
warning: lean/PDEBase/Parabolic/HeatPotentialsHolder.lean: imports `Mathlib` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
Build completed successfully (9066 jobs).
check_axioms: OK (608 declarations)
```

Proposal verification (`docs/proposals/HEAT-POTENTIALS-HOLDER.md`):

```text
Proposed note count: 75 Unique: 75
Collisions with existing vault notes: []
Lean code block count: 75
Mismatched blocks: 0 []
Total public decls in Lean: 75
Unlisted decls: 0 []
```
