# Report: `BREZIS-HILLE-YOSIDA`

## Summary

Formalized Theorem 7.4 (Hille–Yosida) from H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Universitext, Springer, 2011), Chapter 7, Section 7.2, printed pp. 185–189, across the two requested modules:

- `lean/AnalysisBase/Monotone/HilleYosidaUniqueness.lean`
- `lean/AnalysisBase/Monotone/HilleYosida.lean`

with statement proposals in `docs/proposals/BREZIS-HILLE-YOSIDA.md`.

## Results Proved

All declarations live in namespace `AnalysisBase.Monotone`, with zero `sorry` and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`hilleYosida_norm_le`** (`HilleYosidaUniqueness.lean`, Theorem 7.4 Step 1, pp. 185–186):
   - For any monotone linear operator `A : H →ₗ.[ℝ] H` on a real inner product space `H`, any solution `u : ℝ → H` of `du/dt + A u = 0` on `[0, ∞)` (`u t ∈ A.domain` and `HasDerivWithinAt u (-(A ⟨u t, _⟩)) (Set.Ici 0) t` for `t ≥ 0`) satisfies `‖u t‖ ≤ ‖u 0‖` for all `t ≥ 0`.
   - Proved by differentiating `t ↦ ‖u t‖ ^ 2 = ⟪u t, u t⟫` and applying `antitoneOn_of_deriv_nonpos` on `[0, ∞)`.

2. **`hilleYosida_unique`** (`HilleYosidaUniqueness.lean`, Theorem 7.4 Step 1, pp. 185–186):
   - For any monotone linear operator `A`, any two solutions `u, v : ℝ → H` of `du/dt + A u = 0` on `[0, ∞)` with `u 0 = v 0` coincide on `[0, ∞)`.
   - Proved by applying `hilleYosida_norm_le` to `u - v`.

3. **`hilleYosida`** (`HilleYosida.lean`, Theorem 7.4, pp. 185–189):
   - For a real Hilbert space `H`, a maximal monotone linear operator `A : H →ₗ.[ℝ] H` (`IsMaximalMonotoneLinear A`), and any `u₀ : A.domain`, there exists a unique solution `u ∈ C¹([0, ∞); H) ∩ C([0, ∞); D(A))` (represented as `(u, w)` with `u t ∈ A.domain`, `A ⟨u t, _⟩ = w t`, `ContinuousOn u (Ici 0)`, `ContinuousOn w (Ici 0)`, `HasDerivWithinAt u (-w t) (Ici 0) t`, `u 0 = u₀`), satisfying `‖u t‖ ≤ ‖u₀‖` and `‖w t‖ ≤ ‖A u₀‖` for all `t ≥ 0`.
   - Follows Brezis's 6-step proof directly:
     - Approximate flow `u_λ(t) = NormedSpace.exp (t • (-yosidaApprox A lam)) u₀` differentiated via Mathlib's `hasDerivAt_exp_smul_const'`.
     - Step 2 (Lemma 7.1, p. 186): monotonicity of `A_λ` (`yosidaApprox_properties`) gives `‖u_λ(t)‖ ≤ ‖u₀‖`, `‖A_λ u_λ(t)‖ ≤ ‖A u₀‖`, and for `u₀ ∈ D(A²)`, `‖A_λ v_λ(t)‖ ≤ ‖A² u₀‖`.
     - Steps 3–4 (pp. 187–188): uniform Cauchy estimates on `[0, T]` for `u_λ` and `v_λ = du_λ/dt` when `u₀ ∈ D(A²)`.
     - Step 5 (pp. 188–189): uniform limit of derivatives via FTC (`intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le` and `intervalIntegral.integral_hasDerivAt_right` on the continuous extension `s ↦ w (max s 0)`), and passing `(J_λ u_λ(t), A_λ u_λ(t)) ∈ A.graph` to the limit via closedness of `A` (`dense_isClosed_and_resolvent`).
     - Step 6 (Lemma 7.2, p. 189): approximating arbitrary `u₀ ∈ D(A)` in the graph norm by `u_{0,k} = J_{1/(k+1)} u₀ ∈ D(A²)`, using uniqueness (`hilleYosida_unique`) for uniform convergence on `[0, ∞)`, and closing the limit via FTC and closedness of `A`.

## Design Notes

- No new public definitions were introduced; all statements use `IsMonotoneLinear`, `IsMaximalMonotoneLinear`, `monotoneResolvent`, and `yosidaApprox` from `AnalysisBase.Monotone.MaximalMonotoneLinear`.
- Reused Mathlib's `NormedSpace.exp`, `hasDerivAt_exp_smul_const'`, `antitoneOn_of_deriv_nonpos`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_hasDerivAt_right`, and `LinearPMap.mem_graph_iff`.
- Note on `mfg.py check` output: the pre-existing `book/PDEBase/Elliptic/Interval-Dirichlet-Comparison.tex` on this clone's base commit has an unrelated LaTeX Unicode `∞` error when building `status_edition.pdf`; `mfg.py check` exited with code `0` (`check_replay: OK`, `check_axioms: OK`, `coherence: 0 problems`).

## Verification

All commands ran sequentially in `~/WorkLocal/lean4mfg/delegated/BREZIS-HILLE-YOSIDA` on branch `work/BREZIS-HILLE-YOSIDA`:

1. `lake build AnalysisBase.Monotone.HilleYosidaUniqueness AnalysisBase.Monotone.HilleYosida check_axioms`
   - `Build completed successfully (9052 jobs).` (0 errors, 0 linter warnings in both modules beyond the standard `imports Mathlib` notice).
2. `lake exe check_axioms AnalysisBase.Monotone.HilleYosidaUniqueness`
   - `check_axioms: OK (23 declarations)`
3. `lake exe check_axioms AnalysisBase.Monotone.HilleYosida`
   - `check_axioms: OK (44 declarations)`
4. `python3 tools/mfg.py check`
   - `check_replay: OK (11230 declarations in 471 modules), in 90 s`
   - `check_axioms: OK (10391 declarations)`
   - `coherence: 462 notes, 0 problems`
   - Exited with code `0`.
