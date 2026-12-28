# Fidelity Audit Comparison: `Cylinder-Sobolev-Space`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

**Source:** Brezis (2011), §9.1 (printed pp. 263–264, Proposition 9.1) together with project decision D3 (`comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md` and `docs/SPEC_CHANGES.md`).

- **Dimension, time horizon, and exponent:** Let $d \in \mathbb{N}$ be the spatial dimension, $T \in \mathbb{R}$ be the time horizon, and $1 \le p \le \infty$.
- **First-order Sobolev space as a closed graph:** The first-order Sobolev space $W^{1,p}((0, T) \times \mathbb{T}^d)$ consists of functions $u \in L^p(\mu_{d,T})$ admitting a weak time derivative $g_t \in L^p(\mu_{d,T})$ (tested against smooth/$\mathcal{C}^1$ spatially periodic test functions vanishing at $t = 0$ and $t = T$) and weak spatial partial derivatives $g_i \in L^p(\mu_{d,T})$ for $i \in \{1, \dots, d\}$ (tested against smooth/$\mathcal{C}^1$ spatially periodic test functions). Under decision D3, this space is represented as the closed weak-derivative graph inside the finite product $L^p(\mu_{d,T})^{1 + 1 + d}$ equipped with the inherited product maximum norm, together with the continuous linear coordinate projections for the value, time derivative, and spatial derivatives.

## 2. Binder and Hypothesis Classification (`weakGraph`, `Jet`, `SobolevGraph`, `valueMap`, `timeDerivativeMap`, `spaceDerivativeMap`)

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(d : ℕ)` | `source` | Spatial dimension $d$ of the torus $\mathbb{T}^d$. |
| `(T : ℝ)` | `source` | Time horizon $T$. |
| `(p : ℝ≥0∞)` | `source` | Lebesgue exponent $p \in [0, \infty]$. |
| `[Fact (1 ≤ p)]` | `source` | Standing Sobolev hypothesis $1 \le p \le \infty$ required for normed $L^p$ space and dual pairing. |
| `(i : Fin d)` | `source` | Spatial coordinate index $i \in \{0, \dots, d-1\}$ in `spaceDerivativeMap`. |

## 3. Five Definition Verdicts

1. **Verdict on body — PASS:** `Jet d T p` is `Option (Option (Fin d)) → CylinderLp d T p` (`none` = value, `some none` = time derivative, `some (some i)` = $i$th spatial derivative); `weakGraph d T p` is the intersection (`⨅`) of the kernels of the continuous linear integration-by-parts functionals $\int g_t \varphi + \int u \partial_t \varphi = 0$ (for $\varphi$ with $\varphi(0, \cdot) = \varphi(T, \cdot) = 0$) and $\int g_i \varphi + \int u \partial_{x_i} \varphi = 0$ (for all $C^1$ spatially periodic $\varphi$); `SobolevGraph d T p` is `↥(weakGraph d T p)`; and `valueMap`, `timeDerivativeMap`, `spaceDerivativeMap` are the corresponding continuous linear coordinate projections.
2. **Verdict on carrier or type — PASS:** `weakGraph d T p` is a `Submodule ℝ (Jet d T p)`, `SobolevGraph d T p` is a normed subspace inheriting the finite-product sup norm, and the projection maps have type `SobolevGraph d T p →L[ℝ] CylinderLp d T p`.
3. **Verdict on representative independence — PASS:** All pairings inside `weakGraph` are defined on `CylinderLp` classes via Mathlib's `(ContinuousLinearMap.mul ℝ ℝ).lpPairing`, which is independent of representatives.
4. **Verdict on characterization of source meaning — PASS:** By `mem_weakGraph_iff` and `valueMap_injective`, a jet belongs to `weakGraph d T p` if and only if its coordinates satisfy `HasWeakTimeDeriv` and `HasWeakSpaceDeriv i` for every $i$, and the value class uniquely determines all derivative classes, matching Brezis §9.1 and decision D3.
5. **Verdict on arbitrary choice / junk values — PASS:** Because every descended test function and its derivatives are proved to belong to $L^\infty(\mu_{d,T}) \subseteq L^q(\mu_{d,T})$ (since $\mu_{d,T}$ is a finite measure), the `lpPairing` functionals never evaluate Bochner integrals on non-integrable junk cases. No `Classical.choose` is used.

## 4. Mechanical Checks (`mfg.py coherence`)

No mechanical warnings are printed for `Cylinder-Sobolev-Space`.
