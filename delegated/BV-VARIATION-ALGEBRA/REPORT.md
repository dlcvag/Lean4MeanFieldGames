# Report: `BV-VARIATION-ALGEBRA`

## Summary of Work

We stated and proved the four elementary algebraic and geometric properties of the total variation
and the space $BV(\Omega)$ from Evans and Gariepy, *Measure Theory and Fine Properties of
Functions*, revised edition (`evansgariepy2015`, Section 5.1, printed pp. 193–194) in
`lean/AnalysisBase/BoundedVariation/VariationAlgebra.lean` (namespace
`AnalysisBase.BoundedVariation`), with matching proposals in
`docs/proposals/BV-VARIATION-ALGEBRA.md`:

1. **`variation_seminorm`** (`Variation-Seminorm`):
   On an open set $\Omega \subset \mathbb{R}^d$, for locally integrable functions
   $u, v \in L^1_{\mathrm{loc}}(\Omega)$ and any $c \in \mathbb{R}$,
   $$V_\Omega(u + v) \le V_\Omega(u) + V_\Omega(v) \quad\text{and}\quad V_\Omega(c \bullet u) = |c|\,V_\Omega(u).$$
   Subadditivity uses the local integrability of $u$ and $v$ to establish that $x \mapsto u(x)\,\operatorname{div}\varphi(x)$ and $x \mapsto v(x)\,\operatorname{div}\varphi(x)$ are integrable on $\Omega$ for every compactly supported $C^1$ test vector field $\varphi$ (`integrableOn_mul_div`), so the Bochner integral is additive before taking the supremum. Absolute homogeneity holds unconditionally by pairing with $-\varphi$ when $c < 0$.

2. **`bv_linear_space`** (`BV-Linear-Space`):
   On an open set $\Omega \subset \mathbb{R}^d$, if $u, v \in BV(\Omega)$ and $c \in \mathbb{R}$,
   then $u + v \in BV(\Omega)$ and $c \bullet u \in BV(\Omega)$.

3. **`variation_monotone_domain`** (`Variation-Monotone-Domain`):
   For open sets $\Omega' \subseteq \Omega \subset \mathbb{R}^d$ and $u \in L^1(\Omega)$,
   $$V_{\Omega'}(u) \le V_\Omega(u),$$
   since every compactly supported unit test field in $\Omega'$ is also a valid unit test field in $\Omega$ with the same divergence pairing integral.

4. **`variation_translation_invariance`** (`Variation-Translation-Invariance`):
   For an open set $\Omega \subset \mathbb{R}^d$, $u : \mathbb{R}^d \to \mathbb{R}$, and
   $h \in \mathbb{R}^d$,
   $$V_{\Omega - h}\bigl(u(\cdot + h)\bigr) = V_\Omega(u) \quad\text{and}\quad V_{-\Omega}\bigl(u(-\,\cdot)\bigr) = V_\Omega(u),$$
   proved by transporting unit test vector fields via $\psi(y) = \varphi(y - h)$ for translation and $\psi(y) = -\varphi(-y)$ for reflection (where the outer minus sign cancels the Jacobian sign of $y \mapsto -y$ in the divergence).

## Verification

- `lake build AnalysisBase.BoundedVariation.VariationAlgebra check_axioms` passed.
- `lake exe check_axioms AnalysisBase.BoundedVariation.VariationAlgebra` passed.
- `python3 tools/mfg.py check` passed.
