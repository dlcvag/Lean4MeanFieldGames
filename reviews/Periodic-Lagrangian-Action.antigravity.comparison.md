# Fidelity audit: `Periodic-Lagrangian-Action`

- **Note:** `vault/PDEBase/Control/Periodic-Lagrangian-Action.md`
- **Lean declaration:** `PDEBase.Control.lagAction` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:50–51`)
- **Challenge:** none (definition note in `Spec/`)
- **Fingerprint:** `90cf4b26dcb34df849e09eedefbf5f4f2845c5ae8a6e86127ecdade1a1df5175`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix D (`literature/books/Tran2021/appendix-minimizers.tex`, lines 19–43) and Chapter 7 (`literature/books/Tran2021/chapter-weakkam.tex`, lines 97–100).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `literature/books/Tran2021/appendix-minimizers.tex` (lines 19–43) and `chapter-weakkam.tex` (lines 97–100):
- Standing assumption `\eqref{eq: L Tonelli}`: $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{vv} L(y, v) \le \theta^{-1} I_n$ for some $\theta > 0$.
- Given $T > 0$ and $\gamma \in \mathrm{AC}([0, T], \mathbb{T}^n)$, the action functional is
  $$A_T[\gamma] = \int_0^T L(\gamma(s), \gamma'(s))\,ds.$$

## Binder and hypothesis audit

Every binder of `PDEBase.Control.lagAction` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:50–51`) is listed below (the definition uses no bundled structure):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{T}^n, \mathbb{R}^n$, lifted via `Euc n = EuclideanSpace ℝ (Fin n)` (includes $n = 0$). |
| `L` | `(L : PDEBase.Control.Euc n → PDEBase.Control.Euc n → ℝ)` | standing | Lagrangian $L(y, v)$ lifted to $\mathbb{R}^n \times \mathbb{R}^n$ (periodicity and Tonelli growth hypotheses are left to theorems). |
| `T` | `(T : ℝ)` | standing | Time horizon $T$ (`appendix-minimizers.tex:39`; the source takes $T > 0$, while Lean defines the interval integral for any $T \in \mathbb{R}$). |
| `x` | `(x : PDEBase.Control.Euc n)` | source | Initial point $\gamma(0)$ lifted from $\mathbb{T}^n$ to $\mathbb{R}^n$, pairing with `ω` to specify the path `path x 0 ω`. |
| `ω` | `(ω : ℝ → PDEBase.Control.Euc n)` | source | Velocity $\gamma'$ of the path `path x 0 ω`. |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - `∫ s in (0 : ℝ)..T, L (path x 0 ω s) (ω s)` computes the interval integral of $s \mapsto L(\gamma(s), \omega(s))$ over `[0, T]` along `path x 0 ω s = x + ∫ σ in 0..s, ω σ`.
2. **Carrier / type — PASS:**
   - Uses `Euc n = EuclideanSpace ℝ (Fin n)` (`plan.md` section 14) and a total real-valued interval integral (`ℝ`), matching the library's pattern for `path`, `cauchyAction`, and `DxL`/`DvL`.
3. **Well-defined independently of representatives — PASS:**
   - Depends only on the Lebesgue-a.e. equivalence class of `ω` on `uIoc 0 T` (both `path x 0 ω s` for $s \in \mathrm{uIcc}\ 0\ T$ and the outer interval integral are invariant under a.e. modifications of `ω` on `uIoc 0 T`). Moreover, when $L(\cdot, v)$ is $\mathbb{Z}^n$-periodic, `path (x + k) 0 ω s = path x 0 ω s + k` for any $k \in \mathbb{Z}^n$, so `lagAction L T (x + k) ω = lagAction L T x ω`; hence the action of a lifted torus curve is independent of the choice of lift $x$.
4. **Characterizes what the source means — PASS:**
   - Under `IsPeriodicTonelli L θ`, $T > 0$, and $\omega \in L^2((0, T])$, `path x 0 ω` is an absolutely continuous curve with derivative $\omega$ a.e. and $s \mapsto L(\mathrm{path}\ x\ 0\ \omega\ s, \omega(s))$ is integrable by the quadratic growth bounds on $L$, so `lagAction L T x ω` equals Tran's torus action functional $\int_0^T L(\gamma(s), \gamma'(s))\,ds$.
5. **Dependence on arbitrary choice / junk values — PASS:**
   - No `Classical.choose` is used. As with Mathlib's Bochner `intervalIntegral` (and `path`), `lagAction` evaluates to `0` when the integrand is not `IntervalIntegrable` on `0..T` (and `path` evaluates its integral to `0` where `ω` is not `IntervalIntegrable`). This total-function convention is explicitly disclosed in `## Behaviour` (line 25) and `Vacuity check` (line 31), and avoided whenever `T ≥ 0`, `Admissible 2 T 0 ω`, and `IsPeriodicTonelli L θ` hold.

## Vacuity, prose, and coherence checks

- **Vacuity / non-triviality:** Total functional evaluating to the exact action on smooth/Tonelli Lagrangians and integrable velocities (e.g., for $L(y, v) = \frac{1}{2}\lVert v \rVert^2$ and constant $\omega(s) \equiv v_0$ on $[0, T]$, `lagAction L T x ω = (T / 2) * ‖v₀‖ ^ 2`).
- **Docstring and note prose:** The docstring (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:48–49`) and `vault/PDEBase/Control/Periodic-Lagrangian-Action.md` accurately describe `lagAction` and its integrability/junk-value behavior.
- **Mechanical `mfg.py coherence` check:** No problems and no `Prop`-without-arguments warnings for `Periodic-Lagrangian-Action`.
