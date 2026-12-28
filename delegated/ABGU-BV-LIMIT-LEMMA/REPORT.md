# Report: ABGU-BV-LIMIT-LEMMA

## What Was Stated and Proved

Created [RectangleLimit.lean](~/WorkLocal/lean4mfg/delegated/ABGU-BV-LIMIT-LEMMA/lean/AnalysisBase/BoundedVariation/RectangleLimit.lean) (`AnalysisBase.BoundedVariation.RectangleLimit`) formalizing Lemma 3.8 (`lem:limit_bv`, `main.tex` lines 943–957 and Appendix A, lines 1502–1538) of Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*, on an open planar rectangle $\Omega = (a, b) \times (c, d)$ ($a < b$, $c < d$) with compact closure $K = [a, b] \times [c, d]$.

Three public theorems were stated and proved without `sorry` or extra axioms:
1. `AnalysisBase.BoundedVariation.tendsto_integral_mul_deriv_t_of_zero_trace`: first-coordinate (`t`) BV pairing limit lemma given the Gauss–Green formula on $\Omega$, zero-trace $L^1$ approximations $(f_k, g_k)$, $f_k \to f$ in $L^1(\Omega)$, uniform $L^1$ bound on $g_k$, and $\varphi_k \to \varphi$ uniformly on $K$. Proves integrability of all pairings and convergence $\int_\Omega \varphi_k g_k \to \int \varphi\,d\mu_t - \int_c^d (f_b(x)\varphi(b, x) - f_a(x)\varphi(a, x))\,dx$.
2. `AnalysisBase.BoundedVariation.tendsto_integral_mul_deriv_x_of_zero_trace`: symmetric second-coordinate (`x`) counterpart, yielding $\int_\Omega \varphi_k h_k \to \int \varphi\,d\mu_x - \int_a^b (f_d(t)\varphi(t, d) - f_c(t)\varphi(t, c))\,dt$.
3. `AnalysisBase.BoundedVariation.exists_traces_and_tendsto_integral_mul_deriv_of_memBV`: combined `MemBV` statement that invokes `AnalysisBase.BoundedVariation.exists_rectangle_bv_traces` to obtain the integrable traces $f_a, f_b \in L^1(c, d)$ and $f_c, f_d \in L^1(a, b)$ and applies the two coordinate limit lemmas.

No new public definitions were introduced. Nothing from Lemma 3.8 on a planar rectangle was left out.

## Reuse of Mathlib and Existing Library Code

- **Library:** Reused `AnalysisBase.BoundedVariation.exists_rectangle_bv_traces` from [RectangleTrace.lean](~/WorkLocal/lean4mfg/delegated/ABGU-BV-LIMIT-LEMMA/lean/AnalysisBase/BoundedVariation/RectangleTrace.lean) and `AnalysisBase.Spec.BoundedVariation.Basic.MemBV`.
- **Mathlib:** Used `ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints` (Stone–Weierstrass) on the compact rectangle $K = [a, b] \times [c, d]$ for the subalgebra of restrictions of global $C^1(\mathbb{R}^2)$ functions, `SignedMeasure.toJordanDecomposition`, `JordanDecomposition.mutuallySingular`, `Integrable.bdd_mul`, and `intervalIntegral`.

## Extra Detail Needed Beyond the Paper's Proof

The paper's Appendix A proof argues directly with a $C^1(\overline{\Omega})$ uniform approximation $\Phi$ of $\varphi$ and splits $|\int_\Omega \varphi_k \nabla f_k - \Lambda(\varphi)|$ into three terms via $\Phi$. Formalizing this cleanly required making four standard details explicit:
1. **Uniform $C^1(\mathbb{R}^2)$ approximation on $K$:** Built the subalgebra of restrictions of `ContDiff ℝ 1` functions on $\mathbb{R} \times \mathbb{R}$ to $K = [a, b] \times [c, d]$ and applied Stone–Weierstrass (`exists_contDiff_one_uniform_approx_rect`), since `exists_rectangle_bv_traces` takes global `ContDiff ℝ 1` test functions.
2. **Jordan-part support on $\Omega$:** Proved `jordan_parts_compl_eq_zero`, showing that if a signed measure $\mu$ vanishes on all measurable sets disjoint from $\Omega$, then both $\mu^+$ and $\mu^-$ vanish on $\Omega^c$. This ensures continuous functions on $K$ are integrable against $\mu^+$ and $\mu^-$ and gives the variation bound $|\int \psi\,d\mu| \le (\mu^+(\mathrm{univ}) + \mu^-(\mathrm{univ}))\varepsilon$ from a bound on $K$.
3. **Explicit integrability of all pairings:** Proved `integrableOn_mul_continuousOn_rect`, `integrable_jordan_of_continuousOn_rect`, `intervalIntegrable_side_t`, and `intervalIntegrable_side_x` so no integral in the conclusions is vacuous.
4. **Extracting $f \in L^1(\Omega)$ in the `MemBV` wrapper:** Extracted `IntegrableOn f Ω volume` directly from `hgreen Prod.fst contDiff_fst` (since `fderiv ℝ Prod.fst z (1, 0) = 1`).

## Proposal

Wrote [ABGU-BV-LIMIT-LEMMA.md](~/WorkLocal/lean4mfg/delegated/ABGU-BV-LIMIT-LEMMA/docs/proposals/ABGU-BV-LIMIT-LEMMA.md) proposing three vault notes (`Rectangle-BV-Pairing-Limit-T`, `Rectangle-BV-Pairing-Limit-X`, `Rectangle-BV-Pairing-Limit`) with exact Lean signatures.

## Verification

- `lake build AnalysisBase.BoundedVariation.RectangleLimit check_axioms`: succeeded (9058 jobs, zero warnings in `RectangleLimit.lean` apart from the standard `imports Mathlib` notice).
- `lake exe check_axioms AnalysisBase.BoundedVariation.RectangleLimit`: `check_axioms: OK (313 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (11046 declarations in 465 modules)`, `check_axioms: OK (10207 declarations)`, `coherence: 456 notes, 0 problems`).

## Uncertainties

None. The statements match Lemma 3.8 on a planar rectangle and connect directly to `exists_rectangle_bv_traces` in `RectangleTrace.lean`.
