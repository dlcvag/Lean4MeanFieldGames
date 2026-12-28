# Report: `BV-SOBOLEV-INEQUALITIES`

## Summary of Work

We stated and proved Theorem 5.10(i), (ii), and (iii) of Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (`evansgariepy2015`, Section 5.6.1, printed pp. 216–217) in `namespace AnalysisBase.BoundedVariation`:

1. **`bv_sobolev_inequality`** (`BV-Sobolev-Inequality`, Theorem 5.10(i)):
   For $d \ge 2$, there exists $C_1 > 0$ depending only on $d$ such that for every $f \in BV(\mathbb{R}^d)$ (`MemBV univ f`),
   $$\|f\|_{L^{d/(d-1)}(\mathbb{R}^d)} \le C_1\, V_{\mathbb{R}^d}(f).$$

2. **`bv_poincare_ball`** (`BV-Poincare-Ball`, Theorem 5.10(ii)):
   For $d \ge 2$, there exists $C_2 > 0$ depending only on $d$ such that for every open ball $B(x, r)$ ($r > 0$) and every $f$ with `LocallyIntegrableOn f (ball x r) volume` and `variation (ball x r) f < ⊤`, $f$ is integrable on $B(x, r)$ (`IntegrableOn f (ball x r) volume`) and
   $$\left\|f - \fint_{B(x, r)} f\right\|_{L^{d/(d-1)}(B(x, r))} \le C_2\, V_{B(x, r)}(f).$$

3. **`bv_poincare_ball_zero_set`** (`BV-Poincare-Ball-Zero-Set`, Theorem 5.10(iii)):
   For $d \ge 2$ and $0 < \alpha \le 1$, there exists $C_3 > 0$ depending only on $d$ and $\alpha$ such that for every open ball $B(x, r)$ ($r > 0$) and every $f$ with `LocallyIntegrableOn f (ball x r) volume`, `variation (ball x r) f < ⊤`, and $\alpha\,\mathcal{L}^d(B(x, r)) \le \mathcal{L}^d(B(x, r) \cap \{f = 0\})$,
   $$\|f\|_{L^{d/(d-1)}(B(x, r))} \le C_3\, V_{B(x, r)}(f).$$

## Architecture and Private Helpers

Since `BV-B1` (smooth strict approximation) and `C1-MORREY-POINCARE-BALL` ($C^1$ Poincaré inequality on balls) are on unlanded branches, we proved self-contained `private` helpers in `lean/AnalysisBase/BoundedVariation/SobolevInequalities.lean`:

- **Section 1 (Smooth gradient bound and mollification contraction)**:
  - `lintegral_fderiv_ball_le_variation` and `lintegral_fderiv_univ_le_variation`: for $u \in C^1(\mathbb{R}^d)$, $\int_\Omega \|\nabla u\|_\text{e} \le V_\Omega(u)$ on open balls and on $\mathbb{R}^d$, proved by pairing $u$ with the regularized unit vector field $\zeta(x)\,\nabla u(x) / \sqrt{\|\nabla u(x)\|^2 + \delta^2}$ and integrating by parts (`integral_mul_div_of_contDiff`).
  - `variation_normed_convolution_le`: mollification does not increase variation on shrunk balls ($V_{B(x_0, \rho)}(\phi_\varepsilon \star f) \le V_{B(x_0, r')}(f)$ when $\rho + \varepsilon \le r'$), proved via Fubini and translation invariance of `UnitField`.
- **Section 2 (Theorem 5.10(i))**:
  - `smooth_sobolev_inequality`: extends Mathlib's Gagliardo–Nirenberg–Sobolev inequality (`MeasureTheory.eLpNorm_le_eLpNorm_fderiv_one`) from $C_c^1(\mathbb{R}^d)$ to $u \in C^1(\mathbb{R}^d) \cap L^1(\mathbb{R}^d)$ via radial bump cutoffs at scale $R_m = 2(m+1)$.
  - `bv_sobolev_inequality`: combines mollification (`ae_tendsto_normed_convolution`), `lintegral_fderiv_univ_le_variation`, `variation_normed_convolution_le`, and `Lp.eLpNorm_lim_le_liminf_eLpNorm`.
- **Section 3 (Cubic reflection extension and $C^1$ double-variable Sobolev–Poincaré inequality on balls)**:
  - `radReflect` and `unitBall_sobolev_le`: extends $g \in C^1(\mathbb{R}^d)$ from $B(0, 1)$ across $\partial B(0, 1)$ via the $C^1$-matching cubic radial reflection $\Phi(x) = (2 - \|x\|)^3 \|x\|^{-1} x$ on $1 < \|x\| < 2$, multiplies by a radial cutoff, and applies `eLpNorm_le_eLpNorm_fderiv_one` to bound $\|g\|_{L^{p^*}(B(0, 1))} \le C_{\text{ext}}(\|g\|_{L^1(B(0, 1))} + \|\nabla g\|_{L^1(B(0, 1))})$.
  - `unitBall_double_sobolev_le` and `ball_double_sobolev_le`: applies `unitBall_sobolev_le` to $y \mapsto g(y) - g(z)$ and integrates over $z \in B(x_0, \rho)$ using segment integration (`enorm_sub_le_two_mul_segment`) and affine dilation measure scaling (`map_shift_smul`, `setLIntegral_ball_shift_smul`), yielding
    $$\int_{z \in B(x_0, \rho)}^- \|g - g(z)\|_{L^{p^*}(B(x_0, \rho))}\,dz \le C_{\text{sp}}\,\mathcal{L}^d(B(x_0, \rho))\int_{y \in B(x_0, \rho)}^- \|\nabla g(y)\|_\text{e}\,dy.$$
- **Section 4 (Theorems 5.10(ii) and 5.10(iii))**:
  - `bv_ball_double_sobolev_shrunk_le` and `bv_ball_double_sobolev_le`: passes from smooth $u_k = \phi_k \star (B(x_0, r'').\text{indicator } f)$ on shrunk balls $B(x_0, \rho)$ to $f$ via Fatou's lemma (`Lp.eLpNorm_lim_le_liminf_eLpNorm` and `lintegral_liminf_le'`), and then exhausts $B(x_0, r)$ by $B(x_0, \rho_m)$ as $\rho_m \uparrow r$.
  - `bv_poincare_ball` and `bv_poincare_ball_zero_set`: deduced directly from `bv_ball_double_sobolev_le`.

## Verification

- `lake build AnalysisBase.BoundedVariation.SobolevInequalities check_axioms` passed.
- `lake exe check_axioms AnalysisBase.BoundedVariation.SobolevInequalities` passed (only `propext`, `Classical.choice`, `Quot.sound`).
- `python3 tools/mfg.py check` passed.
