# Report for `CONTROL-EULER-LAGRANGE`

## 1. Results stated and proved

All declarations are in `lean/PDEBase/Control/EulerLagrange.lean` under namespace
`PDEBase.Control`, matching `docs/proposals/CONTROL-EULER-LAGRANGE.md` character-for-character
(source: L. C. Evans, *Partial Differential Equations*, 2nd ed., 2010, PDF offset `+16`):

1. `PDEBase.Control.euler_lagrange_equations` (proposed note `Euler-Lagrange-Equations`,
   Section 3.3.1, Theorem 1, printed p. 116 / PDF p. 132): for `t > 0`, a `C²` Lagrangian
   `L : ℝⁿ × ℝⁿ → ℝ` (written `L(v, x)` with velocity first and position second as in Evans
   §3.3.1), and a curve `x ∈ C²([0, t]; ℝⁿ)` minimizing
   `∫ s in 0..t, L (derivWithin w (Set.Icc 0 t) s, w s)` among `w ∈ C²([0, t]; ℝⁿ)` with
   `w 0 = x 0` and `w t = x t`, the momentum curve `r ↦ gradient (fun v => L (v, x r)) (deriv x r)`
   is differentiable at every `s ∈ Set.Ioo 0 t` and satisfies
   `-deriv (fun r => gradient (fun v => L (v, x r)) (deriv x r)) s +
     gradient (fun q => L (deriv x s, q)) (x s) = 0`.
2. `PDEBase.Control.hamiltons_ode` (proposed note `Hamiltons-ODE`, Section 3.3.1, Theorem 2,
   printed p. 119 / PDF p. 135): if `L` is `C²`, `p₀ = D_v L(w, q₀) ↔ w = v(p₀, q₀)` for a `C¹`
   map `v : ℝⁿ × ℝⁿ → ℝⁿ`, `H(p₀, q₀) = ⟪p₀, v(p₀, q₀)⟫ - L(v(p₀, q₀), q₀)`, and
   `x ∈ C²([0, t]; ℝⁿ)` (`0 < t`) solves the Euler–Lagrange system on `(0, t)` with generalized
   momentum `p s = D_v L(ẋ s, x s)` on `(0, t)`, then on `(0, t)` `p` is differentiable, both
   partial maps of `H` are differentiable at `(p s, x s)`,
   `deriv x s = gradient (fun p' => H (p', x s)) (p s)` and
   `deriv p s = -gradient (fun q => H (p s, q)) (x s)`,
   `HasDerivAt (fun r => H (p r, x r)) 0 s`, and `s ↦ H (p s, x s)` is constant on `Set.Ioo 0 t`.

## 2. What Mathlib or the library already had

- **Mathlib:**
  - `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`
    (`Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff`): the fundamental lemma of the
    calculus of variations on open sets for vector-valued locally integrable functions tested
    against smooth compactly supported scalar functions.
  - `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`
    (`Mathlib.Analysis.Calculus.ParametricIntervalIntegral`): differentiation under the interval
    integral sign for the first variation `i'(0) = 0`.
  - `intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt` and
    `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`
    (`Mathlib.MeasureTheory.Integral.IntervalIntegral`): vector-valued integration by parts and
    the fundamental theorem of calculus on intervals.
  - `gradient`, `inner_gradient_left`, `hasGradientAt_iff_hasFDerivAt`, and `HasFDerivAt.inner`
    (`Mathlib.Analysis.InnerProductSpace.Calculus`).
- **Lean4MFG (`lean/`):** `PDEBase.Control.Verification` (on a separate branch) covers dynamic
  programming verification; neither the Euler–Lagrange equations for action minimizers nor the
  Legendre transformation to Hamilton's ODEs and conservation of `H` existed in Mathlib or
  `lean/`.

## 3. What was left out

Nothing was left out. Both target theorems are proved with zero `sorry` and only standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## 4. New definitions needing approval

None. No public `def`, `abbrev`, or `structure` was introduced; only private helper theorems are
used internally.

## 5. Design notes and points to check

- **Regularity and non-vacuity:** Evans states `L` and `v` as smooth (`C^∞`). Relaxing to
  `ContDiff ℝ 2 L` and `ContDiff ℝ 1 v` matches the sharp regularity used in the proofs and
  ensures that every action integrand is continuous (hence interval-integrable) on `[0, t]` via
  `derivWithin _ (Set.Icc 0 t)` and that every `deriv` and `gradient` in the conclusions is paired
  with an explicit differentiability statement.
- **Domain of constancy in Theorem 2:** Equation (8) on p. 118 defines `p(s) := D_v L(ẋ(s), x(s))`
  for `0 < s < t`, leaving `p` unconstrained outside `(0, t)`. Accordingly, constancy of
  `s ↦ H(p(s), x(s))` in `hamiltons_ode` is stated for `s₁, s₂ ∈ Set.Ioo 0 t`.
