# Report: `TORUS-LIPSCHITZ-CHAIN-RULE`

## Summary of Work

1. **Literature Inspection and Statement Design (`docs/proposals/TORUS-LIPSCHITZ-CHAIN-RULE.md`)**
   - Inspected Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (`evansgariepy2015`), §4.2.2, Theorem 4.4 (statement on printed p. 153, PDF p. 169; proof on printed pp. 154–155, PDF pp. 170–171). (Ambrosio–Fusco–Pallara `AFP2000` is not present under `literature/`, so only `evansgariepy2015` is cited.)
   - Formulated the three target theorems in namespace `AnalysisBase.Sobolev` using only Mathlib definitions and the reviewed interfaces (`AnalysisBase.Sobolev.Torus.W1p`, `Torus.value`, `Torus.gradient`, `AnalysisBase.Domains.HasWeakDeriv`, `torusMeasure`):
     - `Torus-Weak-Gradient-Zero-On-Level-Set` (`torus_gradient_eq_zero_on_level_set`): for $1 \le p \le \infty$, $u \in W^{1,p}(\mathbb{T}^d)$, $c \in \mathbb{R}$, and $i \in \mathrm{Fin}\;d$, $\partial_i u(x) = 0$ almost everywhere where $u(x) = c$.
     - `Torus-Weak-Gradient-Zero-On-Null-Preimage` (`torus_gradient_eq_zero_on_null_preimage`): for $1 \le p \le \infty$, $u \in W^{1,p}(\mathbb{T}^d)$, any Lebesgue-null set $N \subseteq \mathbb{R}$ (`volume N = 0`), and $i \in \mathrm{Fin}\;d$, $\partial_i u(x) = 0$ almost everywhere where $u(x) \in N$.
     - `Torus-Lipschitz-Chain-Rule` (`torus_lipschitz_chain_rule`): for $1 \le p < \infty$, $u \in W^{1,p}(\mathbb{T}^d)$, and $G : \mathbb{R} \to \mathbb{R}$ satisfying `LipschitzWith K G`, there exists $w \in W^{1,p}(\mathbb{T}^d)$ such that $w(x) = G(u(x))$ a.e. and $\partial_i w(x) = G'(u(x))\,\partial_i u(x)$ a.e. for every $i \in \mathrm{Fin}\;d$, where $G'$ is Mathlib's `deriv G`.

2. **Lean Proofs (`lean/AnalysisBase/Sobolev/TorusChainRule.lean`)**
   - **Level sets (`torus_gradient_eq_zero_on_level_set`):** Reduced to `Torus.gradient_eq_zero_on_zero` applied to $u - \mathrm{const}(c) \in W^{1,p}(\mathbb{T}^d)$, which holds for all $1 \le p \le \infty$.
   - **$C^1$ chain rule on $W^{1,p}(\mathbb{T}^d)$ (`hasWeakDeriv_comp_c1`):** Extended the smooth chain rule to $C^1$ scalar functions $F : \mathbb{R} \to \mathbb{R}$ with bounded derivative by establishing full-cell periodic integration by parts at $C^1$ regularity (`periodic_cell_integration_by_parts_c1`) and passing to the limit along smooth convolution approximations $U_n \to u$ in $W^{1,p}(\mathbb{T}^d)$ for $1 \le p < \infty$.
   - **Null preimage (`torus_gradient_eq_zero_on_null_preimage`):**
     - Used the continuous embedding $W^{1,p}(\mathbb{T}^d) \hookrightarrow W^{1,1}(\mathbb{T}^d)$ on the probability space $\mathbb{T}^d$ (`toW11`) to cover the full range $1 \le p \le \infty$ including $p = \infty$.
     - For any open set $U \subseteq \mathbb{R}$ with $\mathrm{volume}(U) < \infty$, approximated $\mathbf{1}_U$ pointwise from below by the continuous functions $\psi_n(t) = \min((n+1)\,\mathrm{infDist}(t, U^c), 1) \in [0, 1]$, whose $C^1$ primitives $F_n(t) = \int_0^t \psi_n(s)\,ds$ satisfy $|F_n(t)| \le \int_{\mathbb{R}} \mathbf{1}_U = (\mathrm{volume}\;U).\mathrm{toReal}$ uniformly in $n$ and $t$.
     - Applied `hasWeakDeriv_comp_c1` to $F_n \circ u_1$ and dominated convergence as $n \to \infty$ to obtain $\left|\int_{\mathbb{T}^d} \mathbf{1}_U(u_1)\,\partial_i u_1\,\varphi\right| \le (\mathrm{volume}\;U).\mathrm{toReal}\int_{\mathbb{T}^d} |\partial_i \varphi|$.
     - By outer regularity (`Set.exists_isOpen_lt_of_lt`), enclosed $N$ in a decreasing sequence of open sets $V_m \supseteq N$ with $\mathrm{volume}(V_m) < (m+1)^{-1}$ and $G = \bigcap_m V_m \supseteq N$, deduced $\mathrm{HasWeakDeriv}\;i\;0\;(\mathbf{1}_G(u_1)\,\partial_i u_1)$, and invoked `HasWeakDeriv.unique` with `hasWeakDeriv_zero` to conclude $\partial_i u = 0$ a.e. on $u^{-1}(N)$.
   - **Lipschitz chain rule (`torus_lipschitz_chain_rule`):**
     - Approximated the $K$-Lipschitz function $G$ by its $C^1$ Steklov averages $G_n(t) = (n+1)\int_t^{t+(n+1)^{-1}} G(\tau)\,d\tau$, which satisfy $G_n \to G$ pointwise, $|G_n'(t)| = (n+1)|G(t+(n+1)^{-1}) - G(t)| \le K$ everywhere, and $G_n'(t) \to G'(t)$ at every point where $G$ is differentiable (`HasDerivAt.tendsto_slope_zero`).
     - Combined Rademacher's theorem on $\mathbb{R}$ (`LipschitzWith.ae_differentiableAt_real`) with `torus_gradient_eq_zero_on_null_preimage` applied to the Lebesgue-null non-differentiability set $N = \{t \in \mathbb{R} : \neg\mathrm{DifferentiableAt}\;\mathbb{R}\;G\;t\}$ so that $G_n'(u(x))\,\partial_i u(x) \to G'(u(x))\,\partial_i u(x)$ almost everywhere on $\mathbb{T}^d$ (both sides vanish where $u(x) \in N$).
     - Passed to the weak-derivative limit via dominated convergence against each smooth periodic test function and constructed $w \in W^{1,p}(\mathbb{T}^d)$ using `Torus.ofWeakGradient`.

## Verification

- `lake build AnalysisBase.Sobolev.TorusChainRule check_axioms` succeeded with 0 warnings and 0 errors.
- `lake exe check_axioms AnalysisBase.Sobolev.TorusChainRule` passed (`check_axioms: OK`).
- `python3 tools/mfg.py check` passed all gates.
- Signature agreement between `docs/proposals/TORUS-LIPSCHITZ-CHAIN-RULE.md` and `lean/AnalysisBase/Sobolev/TorusChainRule.lean` verified character for character.

## Notes and Observations

- Proving the open-set indicator bound with the $C^1$ primitives of $\min((n+1)\,\mathrm{infDist}(\cdot, U^c), 1)$ and the Lipschitz chain rule with $C^1$ Steklov averages $G_n(t) = (n+1)\int_t^{t+(n+1)^{-1}} G$ completely avoids 1D Euclidean convolution/mollifier machinery while keeping all derivatives elementary via `intervalIntegral.integral_hasDerivAt_right`.
- Embedding $W^{1,p}(\mathbb{T}^d) \hookrightarrow W^{1,1}(\mathbb{T}^d)$ via `MemLp.mono_exponent` on the finite-measure torus allows `torus_gradient_eq_zero_on_null_preimage` to hold across the entire range $1 \le p \le \infty$, matching `torus_gradient_eq_zero_on_level_set`.
