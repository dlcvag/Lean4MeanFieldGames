# Report: `PARABOLIC-WEAK-MAXIMUM-PRINCIPLE`

## What Was Done

1. **Lean 4 proofs (`lean/PDEBase/Parabolic/WeakMaximumPrinciple.lean`)**
   - In `namespace PDEBase.Parabolic`, stated and proved all three classical parabolic maximum and comparison results from L. C. Evans, *Partial Differential Equations*, 2nd ed. (`evansPartialDifferentialEquations2010`), §7.1.4 (printed pp. 389–391):
     - `PDEBase.Parabolic.weak_maximum_principle` (`Parabolic-Weak-Maximum-Principle`, Theorem 8, pp. 389–390): on $U_T = U \times (0, T]$ with $U \subseteq \mathbb{R}^n$ ($n > 0$) bounded, nonempty, and open, $T > 0$, $u \in C^2_1(U_T) \cap C(\bar{U}_T)$, and uniformly parabolic $L$ with $c = 0$, $u_t + Lu \le 0$ implies both attainment of the global maximum over $\bar{U}_T$ on $\Gamma_T = (\bar{U} \times \{0\}) \cup (\partial U \times [0, T])$ and `sSup (u '' closure (U ×ˢ Ioc 0 T)) = sSup (u '' Γ_T)`, and symmetrically $u_t + Lu \ge 0$ implies minimum attainment on $\Gamma_T$ and `sInf (u '' closure (U ×ˢ Ioc 0 T)) = sInf (u '' Γ_T)`.
     - `PDEBase.Parabolic.weak_maximum_principle_nonneg_zeroth_order` (`Parabolic-Weak-Maximum-Principle-Nonnegative-Zeroth-Order`, Theorem 9, pp. 390–391): with continuous $c \ge 0$ on $U_T$, $u_t + Lu \le 0$ implies attainment of an upper bound $\max(u(q), 0)$ for some $q \in \Gamma_T$ together with `sSup (u '' closure (U ×ˢ Ioc 0 T)) ≤ sSup ((fun p => max (u p) 0) '' Γ_T)`, and $u_t + Lu \ge 0$ implies `-max (-u q) 0 ≤ u p` for some $q \in \Gamma_T$ together with `-sSup ((fun p => max (-u p) 0) '' Γ_T) ≤ sInf (u '' closure (U ×ˢ Ioc 0 T))`.
     - `PDEBase.Parabolic.classical_comparison` (`Parabolic-Classical-Comparison`, comparison corollary of Theorem 9, pp. 390–391): with $c \ge 0$ on $U_T$, if $u, v \in C^2_1(U_T) \cap C(\bar{U}_T)$ satisfy $u_t + Lu \le v_t + Lv$ in $U_T$ and $u \le v$ on $\Gamma_T$, then $u \le v$ throughout `closure (U ×ˢ Ioc 0 T)`.
   - Kept all auxiliary lemmas `private`: one-dimensional local-maximum second-derivative test (`isLocalMax_deriv2_nonpos`), directional and tensor-trace Hessian test via Mathlib's `tensorIteratedFDerivTwo` and `IsSymmetric.eigenvectorBasis`, left-hand slope/time-derivative test on `(0, T]` (`nonneg_of_hasDerivWithinAt_Ioc_of_isMaxOn`), parabolic cylinder closure/boundary decomposition lemmas, and the `u(x, t) - ε t` subsolution perturbation cores.

2. **Proposal (`docs/proposals/PARABOLIC-WEAK-MAXIMUM-PRINCIPLE.md`)**
   - Documented the mathematical statements, literature citations (`evansPartialDifferentialEquations2010`, §7.1.4, printed pp. 389–391), representation choices, and exact Lean 4 signatures in `namespace PDEBase.Parabolic`, verified programmatically to match `lean/PDEBase/Parabolic/WeakMaximumPrinciple.lean` character for character.
   - No new public definitions in `Spec/` were required.

## Points of Care / Design Choices

- **Time derivative at the top face $t = T$ (`derivWithin ... (Ioc 0 T)` vs `deriv`)**:
  Because Evans's parabolic cylinder $U_T = U \times (0, T]$ includes $t = T$ while `(0, T]` is closed on the right, `ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T)` guarantees differentiability within `(0, T]` (unique by `uniqueDiffOn_Ioc 0 T`, matching `deriv` on `(0, T)` and the left-hand derivative at $t = T$), whereas an unrestricted `deriv` at $t = T$ can evaluate to Mathlib's junk value `0` if `u` is not differentiably extended to $t > T$. Using `derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2` makes $u_t$ genuine and non-vacuous at every point of $U \times (0, T]$ without requiring an artificial extension to $t > T$.
- **Full $C^2_1(U_T)$ hypotheses**:
  Following Evans Appendix A.3 (printed p. 702), we included both slicewise `ContDiffOn` (`C²` on `U` for each `t ∈ (0, T]`, `C¹` on `(0, T]` for each `x ∈ U`) and joint `ContinuousOn` on `U ×ˢ Ioc 0 T` of the spatial first and second partials and the time derivative, alongside `ContinuousOn` of `a`, `b` (and `c`).

## Verification

- `lake build PDEBase.Parabolic.WeakMaximumPrinciple check_axioms`: passed (`814` lines, max line length `≤ 100`, zero warnings/errors).
- `lake exe check_axioms PDEBase.Parabolic.WeakMaximumPrinciple`: `check_axioms: OK (35 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (1341 declarations in 56 modules)`, `check_axioms: OK (1341 declarations)`, `coherence: 232 notes, 0 problems`).
- Programmatic character-for-character check between `docs/proposals/PARABOLIC-WEAK-MAXIMUM-PRINCIPLE.md` and `lean/PDEBase/Parabolic/WeakMaximumPrinciple.lean`: all 3 signatures match identically.

## Surprises

- Unlike the elliptic weak maximum principle (Evans §6.4.1), where the exponential barrier $e^{\lambda x_1}$ requires boundedness of the coefficients on $U$, the parabolic perturbation $u^\varepsilon(x, t) = u(x, t) - \varepsilon t$ perturbs only the time derivative and leaves spatial derivatives unchanged; moreover, in Theorem 9 (`c ≥ 0`), at an interior maximum $(x_0, t_0) \in U_T$ of $u^\varepsilon$ where $u(x_0, t_0) > \max_{\Gamma_T} u^+ \ge 0$, `u(·, t_0)` itself has a spatial local maximum at $x_0$ and $c(x_0, t_0)\,u(x_0, t_0) \ge 0$, so boundedness of `a`, `b`, or `c` is neither assumed by Evans in §7.1.4 nor needed in the proof.
- In Lean 4 v4.35 / current Mathlib, `derivWithin_fun_sub` no longer takes a `UniqueDiffWithinAt` argument (it handles non-unique-diff points directly via `0 - 0 = 0`), and `ContDiffOn.differentiableOn` takes `one_ne_zero` rather than `1 ≤ 1`.
