# Report: `HEAT-UNIQUENESS-BOUNDED`

## 1. Summary of What Was Stated and Proved

All three target results from L. C. Evans, *Partial Differential Equations*, 2nd ed. (`evansPartialDifferentialEquations2010`), §2.3.3 (printed pp. 57–59; PDF pp. 73–75, offset `+16`) were stated and proved in full without `sorry`, metaprogramming, or extra axioms, with exact character-for-character Lean signatures documented in `docs/proposals/HEAT-UNIQUENESS-BOUNDED.md`:

1. **Evans §2.3.3, Theorem 5 (printed p. 57) — Uniqueness on bounded domains**
   - **File**: `lean/PDEBase/Parabolic/HeatUniqueness.lean`
   - **Declaration**: `PDEBase.Parabolic.heat_uniqueness_bounded`
   - **Proposed note**: `Heat-Uniqueness-Bounded-Domain`
   - **Proof**: Specializes `PDEBase.Parabolic.classical_comparison` from `lean/PDEBase/Parabolic/WeakMaximumPrinciple.lean` to $a^{ij} = \delta_{ij}$ ($\theta = 1$), $b^i = 0$, $c = 0$, applying comparison in both directions ($u_1 \le u_2$ and $u_2 \le u_1$) on `closure (U ×ˢ Ioc 0 T)`.

2. **Evans §2.3.3, Theorem 6 (printed pp. 57–58) — Maximum principle for the Cauchy problem**
   - **File**: `lean/PDEBase/Parabolic/HeatCauchyMaximum.lean`
   - **Declaration**: `PDEBase.Parabolic.heat_cauchy_maximum_principle`
   - **Proposed note**: `Heat-Cauchy-Maximum-Principle`
   - **Proof**:
     - Extends $u_t - \Delta u = 0$ from `Set.univ ×ˢ Ioo 0 T` to `Set.univ ×ˢ Ioc 0 T` (`derivWithin · (Ioc 0 T)`) by continuity of the $C^2_1$ derivatives and density of $(0, T)$ in $(0, T]$ (`pde_Ioc_of_Ioo`).
     - Proves that the backwards-shifted Gaussian barrier $\psi(x, t) = (\tau_0 - t)^{-n/2} \exp(\|x - y\|^2 / (4(\tau_0 - t)))$ is smooth for $t < \tau_0$ and satisfies $\partial_t \psi - \Delta \psi = 0$ on `(0, T]` (`tychonoffBarrier_heat_eq`).
     - Under the small-time condition $4 a T < 1$, chooses $\tau_0 = \frac{1}{2}(T + \frac{1}{4a}) \in (T, \frac{1}{4a})$, $\gamma = \frac{1}{4\tau_0} - a > 0$, and an explicit large radius $r > 0$ so that $v = u - \mu \psi \le M$ on the parabolic boundary of `Metric.ball y r ×ˢ Ioc 0 T`, applies `PDEBase.Parabolic.weak_maximum_principle`, and lets $\mu \to 0^+$ (`cauchy_upper_bound_small_time`).
     - Removes $4 a T < 1$ by partitioning $[0, T]$ into $N = \lfloor 4 a T \rfloor + 1$ equal steps of length $\delta = T / N$ (so $4 a \delta < 1$) and inducting across time shifts (`cauchy_upper_bound`).

3. **Evans §2.3.3, Theorem 7 (printed p. 59) — Uniqueness for the Cauchy problem**
   - **File**: `lean/PDEBase/Parabolic/HeatCauchyMaximum.lean`
   - **Declaration**: `PDEBase.Parabolic.heat_cauchy_uniqueness`
   - **Proposed note**: `Heat-Cauchy-Uniqueness`
   - **Proof**: Applies `heat_cauchy_maximum_principle` to $w = u_1 - u_2$ and $-w = u_2 - u_1$, each solving the homogeneous heat equation with zero initial data and quadratic exponential bound $(A_1 + A_2) \exp(\max(a_1, a_2) \|x\|^2)$ (`cauchy_sub_le`).

## 2. What Mathlib and the Library Already Had

- **Lean4MFG (`lean/`)**:
  - `lean/PDEBase/Parabolic/WeakMaximumPrinciple.lean` already provided `weak_maximum_principle`, `weak_maximum_principle_nonneg_zeroth_order`, and `classical_comparison` on bounded cylinders `U ×ˢ Ioc 0 T`. Both new modules build directly on this file and adopt its exact representation of $C^2_1$ regularity and spatial derivatives.
  - `lean/PDEBase/Parabolic/HeatKernel.lean` defined `heatKernel` and proved `integral_heatKernel`, but had no PDE or maximum-principle lemmas.
  - Neither bounded-domain heat uniqueness nor the Cauchy maximum principle / Tychonoff-class uniqueness existed anywhere in `lean/`.
- **Mathlib (`.lake/packages/mathlib`)**:
  - Searched `Mathlib/Analysis/` (including `InnerProductSpace/Laplacian.lean`, `InnerProductSpace/Harmonic/`, `InnerProductSpace/Calculus.lean`, `Normed/Module/RCLike/Real.lean`, and `SpecialFunctions/Pow/Deriv.lean`) and `Mathlib/MeasureTheory/`. Mathlib has elliptic harmonic-function definitions and basic calculus (`hasStrictFDerivAt_norm_sq`, `frontier_ball`, `Real.hasDerivAt_rpow_const`), which were used in the barrier calculations, and none of Evans §2.3 Theorems 5–7.

## 3. What Was Left Out

Nothing from the task's targets was left out: Theorems 5, 6, and 7 are all stated and proved. Per `TASK.md`, no challenges or vault notes were created.

## 4. New Definitions Needing Owner Approval

**None.** No new public `def`, `abbrev`, or `structure` declarations were introduced. Internal proof helpers (`gaussExp`, `tychonoffBarrier`, `IsCauchyC21`) in `lean/PDEBase/Parabolic/HeatCauchyMaximum.lean` are marked `private` and do not appear in any public signature.

## 5. Mathematical Fidelity Findings and Design Notes for Review

- **Critical non-vacuity point for `sSup` in Theorem 6 (`heat_cauchy_maximum_principle`)**:
  In Mathlib, `Real` is only a `ConditionallyCompleteLinearOrder` and assigns the default value `sSup S = 0` whenever $S \subseteq \mathbb{R}$ is not `BddAbove`. Consequently, a bare `ℝ`-valued conclusion `sSup (u '' (Set.univ ×ˢ Icc 0 T)) = sSup (Set.range g)` would evaluate to `0 = 0` even for Tychonoff's nonzero, unbounded solution of $u_t - \Delta u = 0$ with zero initial data $g \equiv 0$, failing to imply $u \le 0$. To state Evans's extended-real identity $\sup_{\mathbb{R}^n \times [0, T]} u = \sup_{\mathbb{R}^n} g$ faithfully in `ℝ` without restricting $g$ to bounded-above functions, `heat_cauchy_maximum_principle` concludes the three-part conjunction:
  1. `∀ M : ℝ, (∀ x, g x ≤ M) → ∀ p ∈ Set.univ ×ˢ Icc 0 T, u p ≤ M`,
  2. `BddAbove (u '' (Set.univ ×ˢ Icc 0 T)) ↔ BddAbove (Set.range g)`, and
  3. `sSup (u '' (Set.univ ×ˢ Icc 0 T)) = sSup (Set.range g)`.
- **Domain of the PDE in Theorems 6 and 7**:
  Following Evans eqs. (23) and (30), the PDE hypothesis in `heat_cauchy_maximum_principle` and `heat_cauchy_uniqueness` is stated on the open strip `Set.univ ×ˢ Ioo 0 T` using two-sided `deriv` in time (which is genuine at every $t \in (0, T)$ because `hut` gives `ContDiffOn ℝ 1` on `(0, T]`, a neighborhood of $t$), whereas `hut_cont` uses `derivWithin · (Ioc 0 T)` on `Set.univ ×ˢ Ioc 0 T` to match $u \in C^2_1(\mathbb{R}^n \times (0, T])$.
- **Independent growth constants in Theorem 7**:
  `heat_cauchy_uniqueness` allows independent positive constants $(A_1, a_1)$ and $(A_2, a_2)$ for $u_1$ and $u_2$ rather than forcing shared $(A, a)$, so uniqueness holds across the full union $\bigcup_{A, a > 0} \{u : |u(x, t)| \le A e^{a |x|^2}\}$.

## 6. Verification

All checks passed in `~/WorkLocal/lean4mfg/delegated/HEAT-UNIQUENESS-BOUNDED` on branch `work/HEAT-UNIQUENESS-BOUNDED`:

- `lake build PDEBase.Parabolic.HeatUniqueness PDEBase.Parabolic.HeatCauchyMaximum check_axioms`: passed (`0` errors, `0` linter warnings).
- `lake exe check_axioms PDEBase.Parabolic.HeatUniqueness`: `check_axioms: OK (37 declarations)`.
- `lake exe check_axioms PDEBase.Parabolic.HeatCauchyMaximum`: `check_axioms: OK (102 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (6907 declarations in 274 modules)`, `check_axioms: OK (6907 declarations)`, `coherence: 430 notes, 0 problems`).
