# Fidelity audit: `Periodic-Tonelli-Lagrangian`

Rechecked on 12 December 2026 against fingerprint `a7128ef39f50e2704424ea97b565e2a6a5497b163f2268a44bf6a906ef8324f4`: `PDEBase.Control.IsPeriodicTonelli` and `IsPeriodicTonelli.mk` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:46–51`) are unchanged since `5f07e8f2`, and `vault/PDEBase/Control/Periodic-Tonelli-Lagrangian.md:13` only added the `[[Velocity-Path]]` wikilink, resolving the earlier `mfg.py coherence` warning. Every binder row and verdict remains PASS.

- **Note:** `vault/PDEBase/Control/Periodic-Tonelli-Lagrangian.md`
- **Lean declarations (2):**
  - `PDEBase.Control.IsPeriodicTonelli` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:46–51`)
  - `PDEBase.Control.IsPeriodicTonelli.mk` (structure constructor)
- **Challenge:** none (definition note in `Spec/`)
- **Fingerprint:** `a7128ef39f50e2704424ea97b565e2a6a5497b163f2268a44bf6a906ef8324f4` (earlier audit at `5f07e8f2`: `e9d96192a59eb197f666d8fc91ad2b1f1c9b2f11114f3f3360c2946ef047dfc4`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix D (`literature/books/Tran2021/appendix-minimizers.tex`, standing assumption `\eqref{eq: L Tonelli}`, lines 17–35) and Chapter 7 (`literature/books/Tran2021/chapter-weakkam.tex`, `\eqref{eq: L weak KAM}`, lines 25–30).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `literature/books/Tran2021/appendix-minimizers.tex` (lines 17–25):
- Standing assumption `\eqref{eq: L Tonelli}`: $L = L(y, v) : \mathbb{T}^n \times \mathbb{R}^n \to \mathbb{R}$ satisfies
  1. $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$, and
  2. there exists $\theta > 0$ such that $\theta I_n \le D^2_{vv} L(y, v) \le \theta^{-1} I_n$ for all $(y, v) \in \mathbb{T}^n \times \mathbb{R}^n$ (in the Loewner / quadratic-form order on symmetric $n \times n$ matrices).

## Binder and hypothesis audit

Every parameter of `PDEBase.Control.IsPeriodicTonelli` and every field of its constructor `IsPeriodicTonelli.mk` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:46–51`) is listed below:

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{T}^n, \mathbb{R}^n$, lifted via `Euc n = EuclideanSpace ℝ (Fin n)` (includes $n = 0$). |
| `L` | `(L : PDEBase.Control.Euc n → PDEBase.Control.Euc n → ℝ)` | source | Lagrangian $L(y, v)$ lifted from $\mathbb{T}^n \times \mathbb{R}^n$ to $\mathbb{R}^n \times \mathbb{R}^n$. |
| `θ` | `(θ : ℝ)` | source | Uniform convexity parameter $\theta$ of `\eqref{eq: L Tonelli}`. |
| `theta_pos` | `0 < θ` | source | Positivity $\theta > 0$ in `\eqref{eq: L Tonelli}`. |
| `periodic` | `∀ v, AnalysisBase.Domains.IsPeriodic (fun y => L y v)` | source | $\mathbb{Z}^n$-periodicity in $y$, encoding $L$ on $\mathbb{T}^n \times \mathbb{R}^n$ (`plan.md` section 14). |
| `contDiff` | `ContDiff ℝ 2 (Function.uncurry L)` | source | Joint $C^2$ regularity $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$. |
| `hess_lower` | `∀ y v w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (L y)) v w w` | source | Lower quadratic-form bound $\theta I_n \le D^2_{vv} L(y, v)$ (genuine second derivative by `contDiff`). |
| `hess_upper` | `∀ y v w, fderiv ℝ (fderiv ℝ (L y)) v w w ≤ θ⁻¹ * ‖w‖ ^ 2` | source | Upper quadratic-form bound $D^2_{vv} L(y, v) \le \theta^{-1} I_n$. |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - The `Prop`-valued structure packs `theta_pos`, `periodic`, `contDiff`, `hess_lower`, and `hess_upper`. Because `contDiff` guarantees that $v \mapsto L(y, v)$ is $C^2$ everywhere, `fderiv ℝ (fderiv ℝ (L y)) v` is the genuine symmetric bilinear Hessian $D^2_{vv} L(y, v)$, and the quadratic-form bounds $\theta \lVert w \rVert^2 \le D^2_{vv} L(y, v)[w, w] \le \theta^{-1} \lVert w \rVert^2$ are equivalent to the Loewner matrix inequalities $\theta I_n \le D^2_{vv} L(y, v) \le \theta^{-1} I_n$.
2. **Carrier / type — PASS:**
   - `IsPeriodicTonelli {n : ℕ} (L : Euc n → Euc n → ℝ) (θ : ℝ) : Prop` uses `Euc n = EuclideanSpace ℝ (Fin n)` (`plan.md` section 14) with $\mathbb{Z}^n$-periodicity representing $\mathbb{T}^n$.
3. **Well-defined independently of representatives — PASS:**
   - Direct structure predicate on `(L, θ)`; `periodic` guarantees $L$ descends canonically to $\mathbb{T}^n \times \mathbb{R}^n$, and the remaining conditions (`contDiff`, `hess_lower`, `hess_upper`) are translation-invariant in $y$.
4. **Characterizes what the source means — PASS:**
   - Exact characterization of Tran's standing assumption `\eqref{eq: L Tonelli}` (`appendix-minimizers.tex:19–25`) and `\eqref{eq: L weak KAM}` (`chapter-weakkam.tex:25–30`). All consequences stated in `## Behaviour` (line 26: $\frac{\theta}{4}\lVert v \rVert^2 - K \le L(y, v) \le \theta^{-1}\lVert v \rVert^2 + K$, $\lVert D_v L(y, v) \rVert \le C(1 + \lVert v \rVert)$, convexity in $v$, and the example $L(y, v) = \frac{1}{2}\lVert v \rVert^2 - V(y)$ with $\theta = 1$) hold rigorously.
5. **Dependence on arbitrary choice / junk values — PASS:**
   - No `Classical.choose` is used. `fderiv ℝ (fderiv ℝ (L y)) v` appears only in a structure that also requires `ContDiff ℝ 2 (Function.uncurry L)`, so `L y` is globally $C^2$ and no `fderiv` junk value `0` can ever occur.

## Vacuity, prose, and coherence checks

- **Vacuity / non-triviality:** Satisfiable ($L(y, v) = \frac{1}{2}\lVert v \rVert^2 - V(y)$ for $C^2$ periodic $V$, $\theta = 1$) and falsifiable ($L(y, v) = \lVert v \rVert^4$ fails `hess_upper` for $n \ge 1$).
- **Docstring and note prose:** The docstring (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:44–45`) and `vault/PDEBase/Control/Periodic-Tonelli-Lagrangian.md` accurately match Lean and Tran (2021).
- **Mechanical `mfg.py coherence` check:** `mfg.py coherence` reports `1336 notes, 0 problems` with zero mechanical warnings for `Periodic-Tonelli-Lagrangian` (the earlier missing `[[Velocity-Path]]` wikilink is fixed, and no zero-argument `Prop` appears in its closure).
