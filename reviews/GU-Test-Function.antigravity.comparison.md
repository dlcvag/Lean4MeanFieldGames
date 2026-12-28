# Independent comparison for `GU-Test-Function`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Gomes and Üçer (2026) (`main.tex`, lines 271 and 338), test functions on the closed cylinder $\bar Q = [0, T] \times \mathbb{T}^d$ belong to $C^1(\bar Q)$ (not required to vanish at $t = 0$ or $t = T$), with classical time derivative $\varphi_t = \partial_t \varphi$ and classical spatial gradient $D\varphi = (\partial_{x_1}\varphi, \dots, \partial_{x_d}\varphi)$.

## Five definition checks

1. **Body:**
   - `structure TestFunction (d : ℕ)` bundles `toFun : STField d`, `contDiff : ContDiff ℝ 1 toFun`, and `periodic : IsPeriodicInSpace toFun`.
   - `TestFunction.timeDeriv φ := fun z => fderiv ℝ φ.toFun z ((1 : ℝ), (0 : Point d))` is $\partial_t \varphi$.
   - `TestFunction.spaceGradient φ := fun z i => fderiv ℝ φ.toFun z ((0 : ℝ), (Pi.basisFun ℝ (Fin d) i : Point d))` is $D\varphi$.
   All five declarations match $C^1(\bar Q)$ and its derivatives accurately.
2. **Carrier and type:** `TestFunction d : Type` with a `CoeFun` instance to `STField d`; `timeDeriv : TestFunction d → STField d`; `spaceGradient : TestFunction d → STGradient d`.
3. **Well-definedness independent of representatives:** `toFun` is a concrete $C^1$ spatially periodic function on $\mathbb{R} \times \mathbb{R}^d$, whose restriction to $[0, T] \times \mathbb{R}^d$ descends canonically to $C^1(\bar Q)$. By standard $C^1$ extension across $t = 0, T$, every $C^1(\bar Q)$ function arises as such a restriction.
4. **Characterization vs. mere consistency:** Exact characterization of $C^1(\bar Q)$ (via global $C^1$ spatially periodic representatives) together with its classical time derivative and spatial gradient.
5. **Arbitrary choice and junk values:** Because `φ.contDiff : ContDiff ℝ 1 φ.toFun` guarantees differentiability everywhere on $\mathbb{R} \times \mathbb{R}^d$, `fderiv ℝ` in `timeDeriv` and `spaceGradient` always gives the true Fréchet derivative and never falls back to its junk value `0`. No `Classical.choose` is used.

## Binder and field table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `(d : ℕ)` in `TestFunction`, and `{d : ℕ}` in `timeDeriv`, `spaceGradient` | source | Spatial dimension $d$ of $\mathbb{T}^d$. |
| `toFun : STField d` | source | Underlying test function $\varphi : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$. |
| `contDiff : ContDiff ℝ 1 toFun` | source | $C^1$ regularity of $\varphi \in C^1(\bar Q)$ (lines 271, 338). |
| `periodic : IsPeriodicInSpace toFun` | source | Spatial $\mathbb{Z}^d$-periodicity representing a function on $[0, T] \times \mathbb{T}^d$. |
| `(φ : TestFunction d)` in `timeDeriv` and `spaceGradient` | source | Test function $\varphi \in C^1(\bar Q)$ being differentiated. |

## Note vs. Lean check

The note accurately describes `TestFunction`, `.mk`, `.toFun`, `.timeDeriv`, and `.spaceGradient`, including the global-$C^1$-extension representation of $C^1(\bar Q)$ and the fact that `fderiv` is never vacuous. No discrepancies found.
