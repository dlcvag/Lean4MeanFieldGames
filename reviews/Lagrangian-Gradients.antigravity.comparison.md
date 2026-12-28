# Fidelity audit: `Lagrangian-Gradients`

Rechecked on 12 December 2026 against fingerprint `7e39a5d0c8a1802ceae023c4ca4ecdd7d9b442a4664b2eb469fec48d2b6747bc`: the Lean definitions `PDEBase.Control.DxL` and `PDEBase.Control.DvL` (`lean/PDEBase/Spec/Control/Action.lean:38, 41`) are unchanged since `2e7efa77`, and `vault/PDEBase/Control/Lagrangian-Gradients.md:13` only added the `[[Velocity-Path]]` wikilink, resolving the earlier `mfg.py coherence` warning. Every binder row and verdict remains PASS.

- **Note:** `vault/PDEBase/Control/Lagrangian-Gradients.md`
- **Lean declarations (2):**
  - `PDEBase.Control.DxL` (`lean/PDEBase/Spec/Control/Action.lean:38`)
  - `PDEBase.Control.DvL` (`lean/PDEBase/Spec/Control/Action.lean:41`)
- **Challenge:** none (definition note in `Spec/`)
- **Fingerprint:** `7e39a5d0c8a1802ceae023c4ca4ecdd7d9b442a4664b2eb469fec48d2b6747bc` (earlier audit at `2e7efa77`: `122f64f9f7fdcd62e2676d87fffd2e5f832b4d6331f2ac277e368de9215d32dc`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix D (`literature/books/Tran2021/appendix-minimizers.tex`), lines 27–30 and 217–230 (partial gradients $D_x L$, $D_v L$ and $D_x H$, $D_p H$ in Euler–Lagrange and Hamilton's equations).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `literature/books/Tran2021/appendix-minimizers.tex` (lines 19–30, 217–230):
- For a $C^2$ function $L = L(x, v)$ on $\mathbb{T}^n \times \mathbb{R}^n$ (or Hamiltonian $H(x, p)$), $D_x L(x, v)$ denotes the classical gradient with respect to the first variable $x$ and $D_v L(x, v)$ denotes the classical gradient with respect to the second variable $v$. They appear in the linear growth bound $\lvert D_v L(y, v) \rvert \le C(1 + \lvert v \rvert)$ (line 29), the Euler–Lagrange equation $\frac{d}{dt}(D_v L(\gamma, \gamma')) = D_x L(\gamma, \gamma')$ (line 220), and Hamilton's system $X' = D_p H(X, P)$, $P' = -D_x H(X, P)$ (lines 226–227).

## Binder and hypothesis audit

Every binder of `PDEBase.Control.DxL` and `PDEBase.Control.DvL` (`lean/PDEBase/Spec/Control/Action.lean:38–41`) is listed below (neither uses a bundled structure):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `d` | `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{R}^d$, lifted via `Euc d = EuclideanSpace ℝ (Fin d)` (includes $d = 0$, where `Euc 0` is a singleton and every gradient is `0`). |
| `L` | `(L : PDEBase.Control.Euc d → PDEBase.Control.Euc d → ℝ)` | source | Scalar function $L(x, v)$ on $\mathbb{R}^d \times \mathbb{R}^d$ (differentiability is kept outside the total operator, matching Mathlib's `gradient` and `AnalysisBase.Domains.partialDeriv`). |
| `x` | `(x : PDEBase.Control.Euc d)` | source | Position argument $x \in \mathbb{R}^d$. |
| `v` | `(v : PDEBase.Control.Euc d)` | source | Velocity (or momentum) argument $v \in \mathbb{R}^d$. |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - `DxL L x v := gradient (fun y => L y v) x` computes the Euclidean Riesz gradient of the first-variable slice $y \mapsto L(y, v)$ at $x$.
   - `DvL L x v := gradient (L x) v` computes the Euclidean Riesz gradient of the second-variable slice $w \mapsto L(x, w)$ at $v$.
2. **Carrier / type — PASS:**
   - Uses `Euc d = EuclideanSpace ℝ (Fin d)` (`plan.md` section 14) with total maps, consistent with Mathlib's `gradient` and `AnalysisBase.Domains.partialDeriv`.
3. **Well-defined independently of representatives — PASS:**
   - Canonical total functions on `Euc d` with no quotient or representative choice; for $\mathbb{Z}^d$-periodic $L(\cdot, v)$, both `DxL` and `DvL` are $\mathbb{Z}^d$-periodic in $x$.
4. **Characterizes what the source means — PASS:**
   - Whenever $y \mapsto L(y, v)$ is differentiable at $x$ (resp. $w \mapsto L(x, w)$ at $v$), `DxL L x v` and `DvL L x v` are the exact classical partial gradients $D_x L(x, v)$ and $D_v L(x, v)$ of Tran's Appendix D (and similarly $D_x H$ and $D_p H$ when applied to a Hamiltonian $H$).
5. **Dependence on arbitrary choice / junk values — PASS:**
   - No `Classical.choose` is used. As standard for total derivative operators in Lean/Mathlib (`gradient`, `fderiv`), `DxL` and `DvL` return `0` where the respective partial map is not Fréchet-differentiable. Both `## Behaviour` (line 25) and `Vacuity check` (line 31) explicitly disclose this convention and note that theorems using them assume at least $C^1$ regularity so the fallback `0` is never reached.

## Vacuity, prose, and coherence checks

- **Vacuity / non-triviality:** Total functions giving exact partial gradients on smooth Lagrangians (e.g., for $L(x, v) = \frac{1}{2}\lVert v \rVert^2 + V(x)$, `DxL L x v = ∇V(x)` and `DvL L x v = v`).
- **Docstrings and note prose:** Both docstrings (`lean/PDEBase/Spec/Control/Action.lean:37, 40`) and `vault/PDEBase/Control/Lagrangian-Gradients.md` accurately describe `DxL` and `DvL`.
- **Mechanical `mfg.py coherence` check:** `mfg.py coherence` reports `1336 notes, 0 problems` with zero mechanical warnings for `Lagrangian-Gradients` (the earlier missing `[[Velocity-Path]]` wikilink is fixed, and no zero-argument `Prop` appears in its closure).
