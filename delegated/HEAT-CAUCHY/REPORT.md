# Report: `HEAT-CAUCHY` — The Heat Kernel Solves the Initial-Value Problem

## 1. Summary of Results Stated and Proved

Both target theorems from L. C. Evans, *Partial Differential Equations*, 2nd ed. (`evansPartialDifferentialEquations2010`), Chapter 2, §2.3.1 (PDF page = printed page + 16), together with the smooth/caloric properties of the fundamental solution $\Phi$ on printed p. 46, have been stated and proved completely without `sorry`, new axioms, or metaprogramming:

1. **`lean/PDEBase/Parabolic/HeatCauchy.lean`** (1,252 lines, 53 kernel-checked declarations):
   - `PDEBase.Parabolic.heatKernel_pos`, `PDEBase.Parabolic.heatKernel_nonneg`, and `PDEBase.Parabolic.integrable_heatKernel`: $\Phi(x, t) > 0$, $\Phi(x, t) \ge 0$, and $x \mapsto \Phi(x, t)$ is Bochner integrable on $\mathbb{R}^n$ for every $t > 0$ (deduced from `integral_heatKernel`).
   - `PDEBase.Parabolic.heatKernel_contDiffOn` (Evans §2.3.1, printed p. 46): $\Phi \in C^\infty(\mathbb{R}^n \times (0, \infty))$, stated with `ContDiffOn ℝ (⊤ : ℕ∞)` on `{p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2}`.
   - `PDEBase.Parabolic.heatKernel_heat_eq` (Evans §2.3.1, printed p. 46): $\Phi_t(x, t) - \Delta \Phi(x, t) = 0$ for all $x \in \mathbb{R}^n$ and $t > 0$.
   - `PDEBase.Parabolic.heatCauchy` (Evans §2.3.1, formula (5), printed p. 47): spatial convolution $u(x, t) = \int_{\mathbb{R}^n} \Phi(x - y, t)\,g(y)\,dy$.
   - `PDEBase.Parabolic.heatCauchy_integrable`, `PDEBase.Parabolic.heatCauchy_contDiffOn`, `PDEBase.Parabolic.heatCauchy_heat_eq`, `PDEBase.Parabolic.heatCauchy_tendsto`, and the combined theorem `PDEBase.Parabolic.heatCauchy_initial_value_problem` (Evans §2.3.1, Theorem 1, printed p. 47): for $g \in C(\mathbb{R}^n) \cap L^\infty(\mathbb{R}^n)$ (`Continuous g` and `MemLp g ⊤ volume`), $y \mapsto \Phi(x - y, t)\,g(y)$ is integrable on $\mathbb{R}^n$ for $t > 0$, $u \in C^\infty(\mathbb{R}^n \times (0, \infty))$, $u_t - \Delta u = 0$ on $\mathbb{R}^n \times (0, \infty)$, and $u(x, t) \to g(x^0)$ as $(x, t) \to (x^0, 0)$ with $t > 0$ for every $x^0 \in \mathbb{R}^n$.

2. **`lean/PDEBase/Parabolic/HeatDuhamel.lean`** (2,087 lines, 108 kernel-checked declarations):
   - `PDEBase.Parabolic.heatDuhamel` (Evans §2.3.1, formula (13), printed p. 50): Duhamel's space-time convolution $u(x, t) = \int_0^t \int_{\mathbb{R}^n} \Phi(x - y, t - s)\,f(y, s)\,dy\,ds$.
   - `PDEBase.Parabolic.heatDuhamel_nonhomogeneous_problem` (Evans §2.3.1, Theorem 2, printed p. 50): for $f \in C^2_1(\mathbb{R}^n \times [0, \infty))$ with compact support in $\mathbb{R}^n \times [0, \infty)$, the inner spatial integral is Bochner integrable on $\mathbb{R}^n$ for every $s \in (0, t)$, the outer slice integral is `IntervalIntegrable` on $[0, t]$, $u \in C^2_1(\mathbb{R}^n \times (0, \infty))$, $u_t(x, t) - \Delta u(x, t) = f(x, t)$ for all $x \in \mathbb{R}^n$ and $t > 0$, and $u(x, t) \to 0$ as $(x, t) \to (x^0, 0)$ with $t > 0$ for every $x^0 \in \mathbb{R}^n$.

3. **`docs/proposals/HEAT-CAUCHY.md`**:
   - Proposes vault note names, readable mathematical statements, Evans labels and printed page numbers, non-vacuity and representation notes, and exact character-for-character Lean signatures matching both modules.

---

## 2. What Mathlib and `lean/` Already Had

- **In `lean/`:** `lean/PDEBase/Parabolic/HeatKernel.lean` already defined `PDEBase.Parabolic.heatKernel` and proved its unit integral `PDEBase.Parabolic.integral_heatKernel` (Evans §2.3.1, Lemma on printed p. 46). Neither `heatKernel_heat_eq`, Theorem 1, nor Theorem 2 existed anywhere in `lean/`.
- **In Mathlib (`.lake/packages/mathlib`):** Neither the heat-kernel Cauchy convolution theorem nor Duhamel's formula for the heat equation existed in Mathlib. Our proofs build on Mathlib's:
  - Gaussian integral infrastructure (`GaussianFourier.integral_rexp_neg_mul_sq_norm`),
  - parametric differentiation under Bochner and interval integrals (`hasFDerivAt_integral_of_dominated_of_fderiv_le`, `hasFDerivAt_integral_of_dominated_of_fderiv_le''`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`),
  - iterated Fréchet derivative bounds for products, compositions, and temperate-growth functions (`norm_iteratedFDerivWithin_mul_le`, `norm_iteratedFDerivWithin_comp_le`, `norm_iteratedFDeriv_clm_apply_const`, `Function.hasTemperateGrowth_norm_sq`), and
  - the fundamental theorem of calculus for `intervalIntegral` (`intervalIntegral.integral_eq_sub_of_hasDerivAt`).

---

## 3. What Is Left Out and Why

- **Mathematical targets:** Nothing in the task was left out; both Theorem 1 (`HeatCauchy.lean`) and Theorem 2 (`HeatDuhamel.lean`) are proved in full.
- **Root barrel / challenges / vault notes:** Per task rules, `lean/PDEBase.lean`, `Challenges/`, and `vault/` were not touched. After the owner reviews `docs/proposals/HEAT-CAUCHY.md`, `import PDEBase.Parabolic.HeatCauchy` and `import PDEBase.Parabolic.HeatDuhamel` can be added to `lean/PDEBase.lean` alongside the corresponding vault notes and challenge modules.

---

## 4. New Public Definitions Needing Owner Approval

Both new definitions live in `lean/PDEBase/Parabolic/` (none in `Spec/`):

1. `PDEBase.Parabolic.heatCauchy` in `lean/PDEBase/Parabolic/HeatCauchy.lean`:
   ```lean
   def heatCauchy {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
       (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
     ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n (x - y) t * g y
   ```
2. `PDEBase.Parabolic.heatDuhamel` in `lean/PDEBase/Parabolic/HeatDuhamel.lean`:
   ```lean
   def heatDuhamel {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
       (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
     ∫ s in (0 : ℝ)..t, ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n (x - y) (t - s) * f y s
   ```

---

## 5. Modeling Notes and Items to Check During Review

- **Non-vacuity:** Every theorem explicitly establishes `Integrable` / `IntervalIntegrable` of the convolution integrands and classical differentiability (`ContDiffOn ℝ (⊤ : ℕ∞)` in Theorem 1; `ContDiff ℝ 2` in $x$ and `ContDiffOn ℝ 1` in $t$ on `Ioi 0` in Theorem 2) on open domains before or alongside the PDE identity, so neither `∫`, `fderiv`, nor `deriv` can hold via Mathlib's `0` junk value.
- **$C^\infty$ order in Mathlib v4.35:** `(⊤ : ℕ∞)` (coerced to `WithTop ℕ∞`) is used for $C^\infty$ smoothness, rather than `(⊤ : WithTop ℕ∞)` which denotes real analyticity ($C^\omega$).
- **Curried vs. uncurried signatures:** `heatKernel n x t`, `heatCauchy g x t`, and `heatDuhamel f x t` are curried in `(x, t)` to match `HeatKernel.lean`, while joint regularity (`ContDiffOn`, `ContinuousOn`) and boundary `Tendsto` statements on $\mathbb{R}^n \times (0, \infty)$ use `(fun p : EuclideanSpace ℝ (Fin n) × ℝ => ...)` to match `WeakMaximumPrinciple.lean` and `DAlembert.lean`.
- **File length:** `HeatCauchy.lean` (1,252 lines) and `HeatDuhamel.lean` (2,087 lines) exceed the ~1,000-line soft guideline because all $C^\infty$ slab bounds for iterated Fréchet derivatives and all $C^2_1$ Duhamel slice regularity and cutoff-FTC steps are self-contained inside the two allowed Lean files.

---

## 6. Verification Run

All required checks were executed sequentially in `~/WorkLocal/lean4mfg/delegated/HEAT-CAUCHY` on branch `work/HEAT-CAUCHY` and passed with exit code `0`:

- `lake build PDEBase.Parabolic.HeatCauchy PDEBase.Parabolic.HeatDuhamel check_axioms` — passed (`9055` jobs, 0 errors, 0 linter warnings).
- `lake exe check_axioms PDEBase.Parabolic.HeatCauchy` — `check_axioms: OK (53 declarations)`.
- `lake exe check_axioms PDEBase.Parabolic.HeatDuhamel` — `check_axioms: OK (108 declarations)`.
- `python3 tools/mfg.py check` — passed (`check_replay: OK (6935 declarations in 274 modules)`, `check_axioms: OK (6935 declarations)`, `coherence: 430 notes, 0 problems`).
