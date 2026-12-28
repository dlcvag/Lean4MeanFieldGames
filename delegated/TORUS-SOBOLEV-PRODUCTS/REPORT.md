# Report: `TORUS-SOBOLEV-PRODUCTS`

## Summary of Work

1. **Literature Inspection and Statement Design (`docs/proposals/TORUS-SOBOLEV-PRODUCTS.md`)**
   - Inspected Evans, *Partial Differential Equations*, second edition (`evansPartialDifferentialEquations2010`), §5.2.3, Theorem 1(iv) (printed p. 261, PDF p. 276); Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (`evansgariepy2015`), §4.2.2, Theorem 4.4(i) and (iii) (printed p. 153, PDF p. 169; proofs on printed pp. 154–155, PDF pp. 170–171); and Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (`brezisFunctionalAnalysisSobolev2010`), §9.1, Proposition 9.4 (printed p. 269, PDF p. 284; proof on pp. 269–270).
   - Stated the three target theorems in namespace `AnalysisBase.Sobolev` using only Mathlib definitions and the reviewed interfaces (`AnalysisBase.Sobolev.Torus.W1p`, `Torus.value`, `Torus.gradient`, `AnalysisBase.Domains.SmoothPeriodic`, `SmoothPeriodic.toTorus`, `SmoothPeriodic.derivToTorus`, `torusMeasure`):
     - `Torus-Sobolev-Smooth-Multiplier` (`torus_sobolev_smooth_multiplier`): for $1 \le p < \infty$, $u \in W^{1,p}(\mathbb{T}^d)$, and $\varphi \in \mathrm{SmoothPeriodic}\;d$, there exists $w \in W^{1,p}(\mathbb{T}^d)$ with $w = \varphi u$ a.e. and $\partial_i w = \varphi\,\partial_i u + u\,\partial_i \varphi$ a.e. for every $i \in \mathrm{Fin}\;d$.
     - `Torus-Sobolev-Bounded-Product` (`torus_sobolev_bounded_product`): for $1 \le p < \infty$ and $u, v \in W^{1,p}(\mathbb{T}^d)$ with essentially bounded values (`MemLp (Torus.value u) ⊤ (torusMeasure d)` and `MemLp (Torus.value v) ⊤ (torusMeasure d)`), there exists $w \in W^{1,p}(\mathbb{T}^d)$ with essentially bounded value (`MemLp (Torus.value w) ⊤ (torusMeasure d)`) such that $w = u v$ a.e. and $\partial_i w = u\,\partial_i v + v\,\partial_i u$ a.e. for every $i \in \mathrm{Fin}\;d$.
     - `Torus-Sobolev-Max` (`torus_sobolev_max`): for $1 \le p < \infty$ and $u, v \in W^{1,p}(\mathbb{T}^d)$, there exists $w \in W^{1,p}(\mathbb{T}^d)$ with $w = \max(u, v)$ a.e. and $\partial_i w = \text{if } v \le u \text{ then } \partial_i u \text{ else } \partial_i v$ a.e. for every $i \in \mathrm{Fin}\;d$.
   - Documented how `torus_sobolev_max` relates to `TorusLattice.inf`: defining $\sup(u, v) = -\inf(-u, -v)$ transforms the `gradient_inf` condition $-v(x) < -u(x)$ into $u(x) < v(x)$, yielding $\partial_i u(x)$ on $\{v \le u\}$ and $\partial_i v(x)$ on $\{u < v\}$, while on $\{u = v\}$ `TorusLattice.gradient_eq_zero_on_zero` implies $\partial_i u = \partial_i v$ almost everywhere.

2. **Lean Proofs (`lean/AnalysisBase/Sobolev/TorusProducts.lean`)**
   - **Smooth multipliers (`mulSmooth`, `torus_sobolev_smooth_multiplier`):** Closed `SmoothPeriodic d` under pointwise multiplication (`mulSmoothPeriodic`) with classical product rule `mulSmoothPeriodic_derivToTorus`, tested $u \in W^{1,p}(\mathbb{T}^d)$ against $\varphi \psi$, and applied `Torus.hasWeakDeriv_of_integral_eq` and `Torus.ofWeakGradient`.
   - **Bounded Sobolev products (`mulBounded`, `torus_sobolev_bounded_product`):**
     - Proved `norm_smoothConvolution_le`, showing that the smooth periodic convolution $V_n = \mathrm{smoothConvolution}\;\kappa_n\;v$ of an essentially bounded function $v \in L^\infty(\mathbb{T}^d)$ is bounded everywhere by $\|v\|_{L^\infty(\mathbb{T}^d)}$.
     - Applied `mulSmooth` to $u$ and the smooth convolution approximations $\varphi_{n_k}$ of $v$ along an a.e.-convergent subsequence, passed to the $L^p$ limit via `tendsto_bounded_mul_fixed` (for $\varphi_{n_k} u$ and $\varphi_{n_k} \partial_i u$) and `tendsto_fixed_bounded_mul` (for $u \partial_i \varphi_{n_k}$), and concluded membership in `Torus.weakGradientGraph d p` from `Torus.weakGradientGraph_closed`.
   - **Pointwise maximum (`sup`, `torus_sobolev_max`):** Defined `sup hp u v := -TorusLattice.inf hp (-u) (-v)` and deduced `value_sup` and `gradient_sup` directly from `TorusLattice.value_inf`, `TorusLattice.gradient_inf`, and `min_neg_neg`.

## Verification

- `lake build AnalysisBase.Sobolev.TorusProducts check_axioms` succeeded with 0 warnings and 0 errors.
- `lake exe check_axioms AnalysisBase.Sobolev.TorusProducts` passed (`check_axioms: OK`).
- `python3 tools/mfg.py check` passed all gates.
- Signature agreement between `docs/proposals/TORUS-SOBOLEV-PRODUCTS.md` and `lean/AnalysisBase/Sobolev/TorusProducts.lean` verified character for character.

## Notes and Observations

- Proving `torus_sobolev_smooth_multiplier` first makes the proof of `torus_sobolev_bounded_product` particularly clean: only $v$ needs to be approximated by smooth convolutions $\varphi_n$, since $u \cdot \varphi_n \in W^{1,p}(\mathbb{T}^d)$ already satisfies the Leibniz rule by `mulSmooth`.
