# BV-COAREA: Implementation Report

## Summary

Completed the formalization of the BV coarea formula and its converse in
`lean/AnalysisBase/BoundedVariation/Coarea.lean` and documented the proposed public theorem
signatures in `docs/proposals/BV-COAREA.md`, following L. C. Evans and R. F. Gariepy, *Measure
Theory and Fine Properties of Functions*, revised edition (`evansgariepy2015`), Section 5.5,
Lemma 5.1 and Theorem 5.9, printed p. 212 (PDF p. 228).

## Deliverables

1. **Measurability of superlevel-set perimeter** (`BV-Level-Set-Perimeter-Measurable`,
   `bv_levelSet_perimeter_measurable`):
   - Proved that for every open set $\Omega \subseteq \mathbb{R}^d$ and $u \in \mathrm{BV}(\Omega)$,
     $t \mapsto V_\Omega(\mathbf{1}_{\{u > t\}})$ is Borel measurable on $\mathbb{R}$.
   - Proof expresses `variation Ω (Set.indicator {x | t < u x} 1)` as a countable supremum over
     a dense countable sequence of compactly supported $C^1$ unit vector fields (constructed via
     second-countability of the product metric on $(C_b(\mathbb{R}^d, \mathbb{R}^d) \times
     C_b(\mathbb{R}^d, \mathbb{R}))$ restricted to each compact exhaustion $K_m \subseteq \Omega$),
     where each pairing $t \mapsto \mathrm{ofReal}(\int_\Omega \mathbf{1}_{\{u > t\}}\,\mathrm{div}\,\varphi)$
     is Borel measurable by Fubini's theorem (`MeasureTheory.Measurable.integral_prod_right'`).

2. **Converse coarea theorem for BV functions** (`BV-Coarea-Converse`, `bv_coarea_converse`):
   - Proved the layer-cake identity $u(x) = \int_{\mathbb{R}} K_u(x, t)\,dt$ with
     $K_u(x, t) = \mathbf{1}_{\{u > t\}}(x) - \mathbf{1}_{(-\infty, 0)}(t)$ and
     $\int_{\mathbb{R}} \|K_u(x, t)\|_e\,dt = \|u(x)\|_e$.
   - Applied Fubini (`MeasureTheory.integral_integral_swap`) and $\int_\Omega \mathrm{div}\,\varphi = 0$
     to obtain $\int_\Omega u\,\mathrm{div}\,\varphi = \int_{\mathbb{R}} (\int_\Omega \mathbf{1}_{\{u > t\}}\,\mathrm{div}\,\varphi)\,dt$,
     yielding the unconditional lower bound
     `variation Ω u ≤ ∫⁻ t : ℝ, variation Ω (Set.indicator {x | t < u x} 1)` for all $u \in L^1(\Omega)$
     and hence `MemBV Ω u` whenever the perimeter integral is finite.

3. **Coarea formula for BV functions** (`BV-Coarea-Formula`, `bv_coarea_formula`):
   - Established the $C^1$ upper bound `∫⁻ t : ℝ, variation U (Set.indicator {x | t < f x} 1) ≤ ∫⁻ x in U, ENNReal.ofReal ‖fderiv ℝ f x‖`
     on bounded open sets $U$ by approximating $\mathbf{1}_{(t, \infty)}(f(x))$ in $L^1(U)$ via
     smooth monotone step functions $\eta_\varepsilon(f(x) - t)$, applying lower semicontinuity of
     `variation`, Fatou's lemma (`MeasureTheory.lintegral_liminf_le`), Tonelli's theorem, and
     the fundamental theorem of calculus $\int_{\mathbb{R}} \eta_\varepsilon'(f(x) - t)\,dt = 1$.
   - Proved the $C^2$ variation lower bound `∫⁻ x in U, ENNReal.ofReal ‖fderiv ℝ f x‖ ≤ variation U f`
     by smoothing the dual vector field $v_\varepsilon(x) = -\nabla f(x) / \sqrt{\|\nabla f(x)\|^2 + \varepsilon^2}$
     and multiplying by a compactly supported $C^1$ cutoff $\chi_m$ on the compact exhaustion of $U$.
   - Proved the mollification variation contraction `variation V ((η.normed volume) ⋆ Ω.indicator u) ≤ variation Ω u`
     on open sets $V$ strictly inside $\Omega$ via Fubini and translated unit vector fields
     $z \mapsto \varphi(z + y)$, combined with $L^1$ convergence of mollifications, the layer-cake
     $L^1$ identity $\int_{\mathbb{R}} \|\mathbf{1}_{\{f_k > t\}} - \mathbf{1}_{\{u > t\}}\|_{L^1(V)}\,dt = \|f_k - u\|_{L^1(V)}$,
     fast subsequence extraction (`∑' k, (1/2)^k < ⊤`), lower semicontinuity, Fatou's lemma, and
     monotone convergence across an open exhaustion of $\Omega$.

## Verification

- `lake build AnalysisBase.BoundedVariation.Coarea check_axioms`
- `lake exe check_axioms AnalysisBase.BoundedVariation.Coarea`
- `python3 tools/mfg.py check`
