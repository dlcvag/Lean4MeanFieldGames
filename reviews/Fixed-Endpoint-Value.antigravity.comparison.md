# Fidelity audit: `Fixed-Endpoint-Value`

Re-audited on 12 December 2026 against fingerprint `1b416b17c22fb76058c78622b508bb4fd1cd7cf52f26ca692fec2cdf38acd559`: commits `e557eff1c` and `979493824` resolved both defects from the earlier objection at `a2abaea2` (`b08a4d67a91636b162ef8bccd89a268a45bb03d6b5ce5cb1b4bdf8671f45181f`). `PDEBase.Control.fixedEndpointValue` now requires `IntervalIntegrable (fun s => L (path x₀ 0 ω s) (ω s)) volume 0 T` in the infimum subtype (logged in `docs/SPEC_CHANGES.md`, 12 December 2026), the Lean docstring documents the `ℝⁿ` lift and `T > 0`, and `vault/PDEBase/Control/Fixed-Endpoint-Value.md` fixes the false nonemptiness claim at `T = 0, x₀ ≠ x₁` and documents the remaining `ciInf` junk values.

- **Note:** `vault/PDEBase/Control/Fixed-Endpoint-Value.md`
- **Lean declaration:** `PDEBase.Control.fixedEndpointValue` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:74–77`)
- **Challenge:** none (definition note in `Spec/`)
- **Fingerprint:** `1b416b17c22fb76058c78622b508bb4fd1cd7cf52f26ca692fec2cdf38acd559` (earlier objection at `a2abaea2`: `b08a4d67a91636b162ef8bccd89a268a45bb03d6b5ce5cb1b4bdf8671f45181f`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix D (`literature/books/Tran2021/appendix-minimizers.tex`), standing assumption `\eqref{eq: L Tonelli}` (lines 19–25), fixed parameters $T > 0, x_1 \in \mathbb{T}^n$ (line 39), and Lemma D.2 (`lem: existence of minimizers with fixed endpoints`, lines 59–66).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `literature/books/Tran2021/appendix-minimizers.tex` (lines 17–25, 39, 59–75):
- Standing assumption `\eqref{eq: L Tonelli}`: $L = L(y, v) \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ and $\exists \theta > 0$ such that $\theta I_n \le D^2_{vv} L(y, v) \le \theta^{-1} I_n$ for all $(y, v) \in \mathbb{T}^n \times \mathbb{R}^n$, giving quadratic bounds $\frac{\theta}{2}\lVert v \rVert^2 - K_0 \le L(y, v) \le \frac{1}{2\theta}\lVert v \rVert^2 + K_0$.
- Standing fixed parameters (line 39): $T > 0$ and $x_1 \in \mathbb{T}^n$.
- **Lemma D.2** (lines 59–66): for fixed $x_0 \in \mathbb{T}^n$,
  $$V(x_0) = \inf\left\{ \int_0^T L(\gamma(s), \gamma'(s))\,ds : \gamma \in \mathrm{AC}([0, T], \mathbb{T}^n),\ \gamma(0) = x_0,\ \gamma(T) = x_1 \right\}.$$

## Binder and hypothesis audit

Every binder of `PDEBase.Control.fixedEndpointValue` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:74–77`) is listed below (the definition takes no bundled structure):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{T}^n, \mathbb{R}^n$, lifted via `Euc n = EuclideanSpace ℝ (Fin n)` (includes $n = 0$, which is non-vacuous and gives $T \cdot L(0, 0)$). |
| `L` | `(L : PDEBase.Control.Euc n → PDEBase.Control.Euc n → ℝ)` | standing | Lagrangian $L(y, v)$ of `\eqref{eq: L Tonelli}` lifted to $\mathbb{R}^n \times \mathbb{R}^n$; periodicity and Tonelli regularity/convexity are supplied as hypotheses on theorems using `fixedEndpointValue`. |
| `T` | `(T : ℝ)` | standing | Time horizon $T$ (`appendix-minimizers.tex:39`); the source fixes $T > 0$, theorems supply `0 < T`, and the docstring and note document that $T \le 0$ has no meaning. |
| `x₀` | `(x₀ : PDEBase.Control.Euc n)` | source | Initial point $x_0$ of Lemma D.2, lifted from $\mathbb{T}^n$ to $\mathbb{R}^n$. |
| `x₁` | `(x₁ : PDEBase.Control.Euc n)` | standing | Fixed terminal point $x_1$ (`appendix-minimizers.tex:39`), lifted from $\mathbb{T}^n$ to $\mathbb{R}^n$. |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - `⨅ ω : {ω : ℝ → Euc n // Admissible 2 T 0 ω ∧ path x₀ 0 ω T = x₁ ∧ IntervalIntegrable (fun s => L (path x₀ 0 ω s) (ω s)) volume 0 T}, lagAction L T x₀ ω.1`, where `Admissible 2 T 0 ω` is `MemLp ω 2 (volume.restrict (Ioc 0 T))` (`lean/PDEBase/Spec/Control/Action.lean:34–35`), `path x₀ 0 ω s = x₀ + ∫ σ in 0..s, ω σ` (`lean/PDEBase/Spec/Control/Path.lean:36`), and `lagAction L T x₀ ω = ∫ s in 0..T, L (path x₀ 0 ω s) (ω s)` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:55–56`).
   - Requiring `IntervalIntegrable (fun s => L (path x₀ 0 ω s) (ω s)) volume 0 T` (matching `CauchyAdmissible`) excludes paths of infinite or non-integrable action, so Lean's Bochner junk `0` cannot enter the infimum. For the earlier counterexample $n = 1, T = 1, x_0 = x_1 = 0, L(y, v) = \lVert v \rVert^4 + 1$, non-integrable $L^2$ velocities are excluded and `fixedEndpointValue L 1 0 0 = 1`.
   - For $T > 0$, `Admissible 2 T 0 ω` implies `ω ∈ L¹(0, T)`, so `path x₀ 0 ω` is genuinely absolutely continuous on $[0, T]$ with derivative $\omega$ a.e. and `path x₀ 0 ω 0 = x₀`, and `IntervalIntegrable ... volume 0 T` is exact Lebesgue integrability on $[0, T]$.
2. **Carrier / type — PASS:**
   - Uses `Euc n = EuclideanSpace ℝ (Fin n)` (`plan.md` section 14) and `ℝ` (`ciInf`). Under `IsPeriodicTonelli L θ` and $T > 0$, the subtype is nonempty (containing the constant velocity $(x_1 - x_0)/T$), every $L^2$ velocity has integrable action, and the action is bounded below by $-K T$, so the `ℝ`-valued infimum is exact.
3. **Well-defined independently of representatives — PASS (for $T > 0$):**
   - For $T > 0$, `Admissible 2 T 0 ω`, `path x₀ 0 ω s` ($s \in [0, T]$), `IntervalIntegrable (fun s => L (path x₀ 0 ω s) (ω s)) volume 0 T`, and `lagAction L T x₀ ω` depend only on the Lebesgue-a.e. equivalence class of $\omega$ on $(0, T]$.
   - When $L(\cdot, v)$ is $\mathbb{Z}^n$-periodic, shifting both endpoints simultaneously by the same lattice vector $(x_0 + k, x_1 + k)$ ($k \in \mathbb{Z}^n$) leaves `fixedEndpointValue L T x₀ x₁` invariant. (Shifting a single endpoint changes the homotopy class, as disclosed.)
4. **Characterizes what the source means — PASS (with disclosed $\mathbb{R}^n$-lift difference):**
   - Under `IsPeriodicTonelli L θ` and $T > 0$, an absolutely continuous path on $[0, T]$ with finite action has $\gamma' \in L^2(0, T)$ and integrable action by the quadratic lower bound, so restricting from $\mathrm{AC}$ to $L^2$ velocities with integrable action preserves the infimum exactly.
   - Both endpoints are fixed in $\mathbb{R}^n$, giving the fixed-homotopy-class lift $V_{\mathbb{R}^n}(x_0, x_1)$ rather than Tran's torus infimum $V_{\mathbb{T}^n}([x_0]) = \inf_{k \in \mathbb{Z}^n} V_{\mathbb{R}^n}(x_0 + k, x_1) = \inf_{k \in \mathbb{Z}^n} V_{\mathbb{R}^n}(x_0, x_1 + k)$. Both the Lean docstring (`PeriodicTonelli.lean:65–72`) and the vault note (`## Statement` and `## Fidelity`, including the explicit example $n = 1, T = 1, L(y, v) = \frac{1}{2}v^2, x_0 = 0, x_1 = 1$) state this difference and relation explicitly.
5. **Dependence on arbitrary choice / junk values — PASS:**
   - No `Classical.choose` is used.
   - Bochner integral junk `0` for non-integrable integrands is eliminated by `IntervalIntegrable`.
   - Under `IsPeriodicTonelli L θ` and $T > 0$, the subtype is nonempty and bounded below, so no `ciInf` junk value occurs. Outside that regime (`T ≤ 0`, empty admissible set such as `T = 0, x₀ ≠ x₁`, or unbounded-below `L`), Mathlib's `ℝ`-valued `ciInf` returns `0`; both the Lean docstring and `## Behaviour` / `Vacuity check` disclose this accurately, and every theorem using `fixedEndpointValue` supplies `IsPeriodicTonelli L θ` and `0 < T`.

## Vault note check

- `vault/PDEBase/Control/Fixed-Endpoint-Value.md` matches the Lean definition, accurately describes `## Behaviour`, cites `appendix-minimizers.tex` lines 39 and 59–66, `paper_registry/misprints/Tran2021.md` (misprint 20), and `docs/SPEC_CHANGES.md`, and discloses the $\mathbb{R}^n$-lift and $L^2$-with-integrable-action differences cleanly.

## Mechanical `mfg.py coherence` check

- `mfg.py coherence` reports `1336 notes, 0 problems` with zero warnings and no zero-argument `Prop` in the closure of `Fixed-Endpoint-Value`.
