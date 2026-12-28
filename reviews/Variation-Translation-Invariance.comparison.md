# Audit comparison: `Variation-Translation-Invariance`

Verdict: PASS

## Source reconstruction

- **Source:** L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), §5.1, Definition 5.1(i) (printed p. 194) with the standing open-set convention of §5.1 (printed p. 193). Not a separately numbered theorem in the source, but an immediate consequence of the variational supremum definition and translation/reflection invariance of Lebesgue measure.
- **Premises in source:**
  - Dimension $d \in \mathbb{N}$, open set $\Omega \subseteq \mathbb{R}^d$, locally integrable (or integrable) function $u : \mathbb{R}^d \to \mathbb{R}$, and translation vector $h \in \mathbb{R}^d$.
- **Conclusion in source:** $V_{\Omega - h}(u(\cdot + h)) = V_\Omega(u)$ and $V_{-\Omega}(u(-\,\cdot)) = V_\Omega(u)$ in $[0, \infty]$.

## Binder table

Target declaration: `AnalysisBase.BoundedVariation.variation_translation_invariance` in `Challenges.AnalysisBase.BoundedVariation.VariationAlgebra`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Ambient Euclidean dimension $d$ of $\mathbb{R}^d$ (includes $d = 0$, where both sides are `0`). |
| `{Ω : Set (E d)}` | source | Domain $\Omega \subseteq \mathbb{R}^d$. |
| `(hΩ : IsOpen Ω)` | standing | Open-set convention of Evans–Gariepy §5.1 (p. 193) for BV domains. |
| `(u : E d → ℝ)` | ruled | Generalizes $u \in L^1_{\mathrm{loc}}(\Omega)$ to arbitrary functions `u : E d → ℝ` for the totalized variational supremum, as permitted by plan.md section 14; see generalization proof sketch below. |
| `(h : E d)` | source | Translation vector $h \in \mathbb{R}^d$. |

## Generalization proof sketch

Every locally integrable function $u \in L^1_{\mathrm{loc}}(\Omega)$ is an instance of `u : E d → ℝ` (for which every compactly supported divergence pairing is genuinely integrable), so `variation_translation_invariance` directly implies the classical translation and reflection invariance of variation. Conversely, for an arbitrary function `u : E d → ℝ`, the maps $\varphi \mapsto (y \mapsto \varphi(y - h))$ and $\varphi \mapsto (y \mapsto -\varphi(-y))$ are bijections between `UnitField d ((fun x => x + h) ⁻¹' Ω)` / `UnitField d ((fun x => -x) ⁻¹' Ω)` and `UnitField d Ω` satisfying $\operatorname{div}(\varphi(\cdot - h))(y) = (\operatorname{div}\varphi)(y - h)$ and $\operatorname{div}(-\varphi(-\cdot))(y) = (\operatorname{div}\varphi)(-y)$. By translation and reflection invariance of Lebesgue measure, each Bochner integral (including the default `0` when non-integrable) is preserved, so the suprema over the bijective test classes are equal.

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** No existential witnesses or constants are introduced.
- **No junk values or vacuity:** The Statement and Fidelity section explicitly note the zero-default convention for non-integrable pairings when `u` is arbitrary, and that for locally integrable `u` all pairings are honest integrals.
- **Note vs. Lean:** The note's Statement and Fidelity section match `variation_translation_invariance` faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `Variation-Translation-Invariance`.
