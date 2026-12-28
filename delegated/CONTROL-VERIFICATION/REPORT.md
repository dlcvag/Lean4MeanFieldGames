# Report: `CONTROL-VERIFICATION`

## 1. What Was Stated and Proved

In `lean/PDEBase/Control/Verification.lean` (namespace `PDEBase.Control`, matching the exact
signatures recorded in `docs/proposals/CONTROL-VERIFICATION.md`), we stated and proved:

1. `PDEBase.Control.legendre_maximizer_eq_neg_gradient` (`Legendre-Maximizer-Eq-Neg-Gradient`,
   Gomes, Pimentel, and Voskanyan 2016, Section 1.1.1, eqs. (1.7)–(1.8), p. 10): if
   `-⟪q, v⟫ - L(v) ≤ H(q)` for all `q, v ∈ EuclideanSpace ℝ (Fin d)`, equality holds at
   `(p, vStar)`, and `H` is differentiable at `p`, then `vStar = -gradient H p` and
   `L (-gradient H p) = inner ℝ p (gradient H p) - H p`.
2. `PDEBase.Control.verification_subsolution_action_le` (`Verification-Subsolution-Action-Le`,
   Gomes, Pimentel, and Voskanyan 2016, Section 1.1.1, Theorem 1.1 proof, eqs. (1.13)–(1.14),
   p. 11): for `t₀ < T` and `u ∈ C¹(ℝᵈ × [t₀, T])` satisfying the classical subsolution
   inequality `-∂_t u + H(x, D_x u, s) ≤ 0` and terminal bound `u(x, T) ≤ u_T(x)`, together with
   continuous `L` on `ℝᵈ × ℝᵈ × [t₀, T]` satisfying `-⟪p, v⟫ - L(x, v, s) ≤ H(x, p, s)`, every
   `C¹` trajectory `x` on `[t, T]` with continuous velocity `v` and `x(t) = x₀` (`t ∈ [t₀, T]`)
   satisfies `u(x₀, t) ≤ (∫ s in t..T, L (x s) (v s) s) + uT (x T)`.
3. `PDEBase.Control.verification_theorem` (`Verification-Theorem`, Gomes, Pimentel, and
   Voskanyan 2016, Theorem 1.1, Section 1.1.1, p. 11): for `u ∈ C¹(ℝᵈ × [t₀, T])` (`t₀ < T`)
   solving `-∂_t u + H(x, D_x u, s) = 0` with `u(x, T) = u_T(x)`, where `H` is the signed
   Legendre transform of continuous `L` with attained maximizer and `DifferentiableAt` in
   momentum, and any `C¹` feedback trajectory `(xStar, vStar)` on `[t, T]` (`t ∈ [t₀, T]`) with
   `xStar(t) = x₀`, `ContinuousOn vStar (Set.Icc t T)`, and
   `vStar(s) = -gradient (fun q => H (xStar s) q s) (gradient (fun y => u (y, s)) (xStar s))`,
   proves:
   - the exact feedback cost identity
     `u (x₀, t) = (∫ s in t..T, L (xStar s) (vStar s) s) + uT (xStar T)`;
   - optimality of `(xStar, vStar)` among all continuous controls `v` and `C¹` trajectories `x`
     on `[t, T]` starting at `x(t) = x₀`; and
   - both `IsLeast` and `u (x₀, t) = sInf ...` for the set of admissible Bolza costs starting at
     `(x₀, t)` (so `sInf` is guaranteed non-empty and bounded below).

## 2. What Mathlib or the Library Already Had

- **Mathlib (`.lake/packages/mathlib`):** Provided `gradient` / `HasGradientAt` /
  `inner_gradient_left` (`Mathlib.Analysis.Calculus.Gradient.Basic`), `ContDiffOn` /
  `fderivWithin` / `derivWithin` / `HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq`
  (`Mathlib.Analysis.Calculus.ContDiff.Basic`, `Mathlib.Analysis.Calculus.Deriv.Comp`), Fermat's
  extremum test `IsLocalMin.hasFDerivAt_eq_zero`, and the fundamental theorem of calculus
  `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`
  (`Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`). Mathlib had no optimal
  control verification theorem.
- **Library (`lean/`):** `lean/AnalysisBase/Spec/Convex/Basic.lean` defines abstract
  `AnalysisBase.Convex.conjugate`, and `lean/PDEBase/HamiltonJacobi/HopfLax.lean` develops the
  spatially homogeneous Hopf–Lax semigroup and Lipschitz properties, while `lean/PDEBase/Control/`
  did not yet exist on `main`.

## 3. What Is Left Out

Nothing from Theorem 1.1 was left out.

## 4. New Definitions Requiring Approval

None. No new public definitions or `structure`s were introduced; all statements use Mathlib's
`ContDiffOn`, `derivWithin`, `gradient`, `HasDerivWithinAt`, `IntervalIntegrable` / interval
integrals, `IsLeast`, and `sInf` directly.

## 5. Notes on Formalization Choices / Potential Uncertainties

- **Admissible trajectory regularity (`C¹` trajectories with continuous controls):** Section 1.1.1
  introduces the control problem heuristically with `L^∞([t, T], ℝᵈ)` controls on p. 10 and
  applies the classical chain rule and fundamental theorem of calculus pointwise along
  `s ↦ (x(s), s)` in equation (1.13) on p. 11. Following `TASK.md` and `docs/CONTROL_PLAN.md`, we
  state admissibility via `ContinuousOn v (Set.Icc t T)` and
  `∀ s ∈ Set.Icc t T, HasDerivWithinAt x (v s) (Set.Icc t T) s`, which makes all integrands
  continuous (hence genuinely `IntervalIntegrable`), avoids Carathéodory/AC machinery, and
  directly includes the continuous feedback control `vStar`.
- **Signed Legendre transform hypotheses:** Expressing `H(x, p, s) = max_v (-⟪p, v⟫ - L(x, v, s))`
  via `hH_le` and `hH_att` together with `DifferentiableAt ℝ (fun q => H x q s) p` avoids
  conditional `sSup` junk-value issues on `ℝ` and junk-zero gradients while allowing equation
  (1.8) (`legendre_maximizer_eq_neg_gradient`) to be proved directly from Fermat's theorem
  without requiring global 2-uniform convexity of `L`.
