# Fidelity Audit: `Velocity-Path`

- **Note:** `vault/PDEBase/Control/Velocity-Path.md`
- **Declarations:** `PDEBase.Control.Euc`, `PDEBase.Control.path` (`lean/PDEBase/Spec/Control/Path.lean`, lines 29 and 36); `PDEBase.Control.Admissible` (`lean/PDEBase/Spec/Control/Action.lean`, lines 34–35)
- **Challenge:** none (`type: "definition"`)
- **Fingerprint:** `14cd7dad9d0658fe4c9e3467a3380663a94bdb6da005be477539117b64a69fd7`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/appendix-minimizers.tex` (lines 15–43, 168–171), `literature/books/Tran2021/chapter2-HJ.tex` (lines 750–759), and `literature/books/Tran2021/chapter-weakkam.tex` (lines 96–110, 148–160)
- **System / Worker:** `antigravity` / `antigravity-audit-1`

## Premises from source (before reading Lean)

In Tran (2021):

- **Ambient space:** Euclidean space $\mathbb{R}^n$ (`chapter2-HJ.tex`, lines 673–759) or the flat $n$-dimensional torus $\mathbb{T}^n = \mathbb{R}^n / \mathbb{Z}^n$ (`appendix-minimizers.tex`, lines 17–18, 38–43; `chapter-weakkam.tex`, lines 96–110, 148–160), with dimension $n \ge 1$ implicit.
- **Paths and velocities in Chapter 2 (`chapter2-HJ.tex`, lines 750–759, display `eq:u optimal control Cauchy` and Remark):** For $(x, t) \in \mathbb{R}^n \times [0, \infty)$, admissible paths are absolutely continuous curves $\gamma \in \mathrm{AC}([0, t], \mathbb{R}^n)$ ending at $\gamma(t) = x$; equivalently, $\gamma(s) = x + \int_t^s \omega(\sigma)\,d\sigma = x - \int_s^t \omega(\sigma)\,d\sigma$ for a velocity $\omega = \gamma' \in L^1([0, t], \mathbb{R}^n)$.
- **Paths and velocities in Appendix D (`appendix-minimizers.tex`, lines 19–43, 168–171):** Fix $T > 0$ and $x_1 \in \mathbb{T}^n$. Admissible curves for the variational problem `eq: value function u` are $\gamma \in \mathrm{AC}([0, T], \mathbb{T}^n)$ with $\gamma(T) = x_1$. Under the periodic Tonelli hypothesis `eq: L Tonelli` ($\theta I_n \le D^2_{vv} L \le \theta^{-1} I_n$), the quadratic coercivity and growth bounds $\frac{\theta}{2}\|v\|^2 - K_0 \le L(y, v) \le \frac{1}{2\theta}\|v\|^2 + K_0$ imply that an absolutely continuous curve $\gamma$ on $[0, T]$ has finite action if and only if its velocity satisfies $\gamma' \in L^2([0, T], \mathbb{R}^n)$ (lines 33–35 and 169–171). Lifting a curve $\gamma \in \mathrm{AC}([0, T], \mathbb{T}^n)$ with a chosen anchor lift $x \in \mathbb{R}^n$ of $\gamma(t)$ puts torus curves with $\gamma(t) = [x]$ in bijection with lifted curves $\tilde{\gamma}(s) = x + \int_t^s \omega(\sigma)\,d\sigma$ in $\mathbb{R}^n$.

## Table of binders

The note covers three declarations: `PDEBase.Control.Euc`, `PDEBase.Control.Admissible`, and `PDEBase.Control.path` (none takes hypothesis or structure binders):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `Euc`: `(d : ℕ)` | `source` | Spatial dimension $d$ (called $n$ in Tran, `appendix-minimizers.tex`, line 17). Degenerate $d = 0$ is permitted by `ℕ` and consistent. |
| `Admissible`: `{d : ℕ}` | `source` | Dimension of the velocity codomain $\mathbb{R}^d$. |
| `Admissible`: `(r : ℝ)` | `ruled (docs/SPEC_CHANGES.md; plan.md section 14)` | General $L^r$ integrability exponent moved unchanged from `PDEBase.Control.ActionValueBasics` to `PDEBase.Spec.Control.Action` (`docs/SPEC_CHANGES.md`, 11 December 2026) and allowed under `plan.md` section 14 for shared use with general $r$-growth Tonelli Lagrangians (`FirstVariation`, `OptimalTrajectoryUniqueness`). Instantiating `r = 2` recovers $L^2((t, T]; \mathbb{R}^d)$ for Appendix D; proof sketch below. |
| `Admissible`: `(T : ℝ)` | `source` | Time horizon $T$ (`appendix-minimizers.tex`, line 39), unbundled as a real number (theorems supply $T > 0$ or $t \le T$). |
| `Admissible`: `(t : ℝ)` | `ruled (docs/SPEC_CHANGES.md; plan.md section 14)` | General starting time $t$ (Appendix D uses $t = 0$; `Admissible` was moved unchanged from `ActionValueBasics` per `docs/SPEC_CHANGES.md` to support general subintervals $[t, T]$ in dynamic programming and first-variation arguments). Instantiating `t = 0` recovers $(0, T]$; proof sketch below. |
| `Admissible`: `(ω : ℝ → Euc d)` | `source` | Velocity curve $\omega = \gamma'$ on time, extended to a total function on $\mathbb{R}$ (only values a.e. on $(t, T]$ are read). |
| `path`: `{d : ℕ}` | `source` | Dimension of the Euclidean state space $\mathbb{R}^d$. |
| `path`: `(x : Euc d)` | `source` | Anchor point $x = \gamma(t) \in \mathbb{R}^d$ (lifted from $\mathbb{T}^d$ in Appendix D). |
| `path`: `(t : ℝ)` | `source` | Anchor time $t$ where $\gamma(t) = x$ ($t = 0$ for forward paths in Appendix D; terminal time $t$ for backward paths in `cauchyValue`). |
| `path`: `(ω : ℝ → Euc d)` | `source` | Velocity function $\omega = \gamma'$. |
| `path`: `(s : ℝ)` | `source` | Evaluation time $s$ along the curve $\gamma(s)$. |

No `excess` binders or hypotheses.

**Proof sketch for the `ruled` generalizations (`r : ℝ`, `t : ℝ` in `Admissible`):** For any $t \le T$ and any real $r \ge 1$, the restricted Lebesgue measure on $(t, T]$ is finite (measure $T - t < \infty$), so `MemLp ω (ENNReal.ofReal r) (volume.restrict (Ioc t T))` implies `MemLp ω 1 (volume.restrict (Ioc t T))`, i.e. `IntegrableOn ω (Ioc t T) volume`. Consequently, `s ↦ path x t ω s = x + ∫ σ in t..s, ω σ` is absolutely continuous on $[t, T]$ with $\gamma(t) = x$ and $\gamma' = \omega$ a.e. on $(t, T]$. At $t = 0$ and $r = 1$ this characterizes all of $\mathrm{AC}([0, T], \mathbb{R}^d)$; at $t = 0$ and $r = 2$ it characterizes $W^{1,2}([0, T], \mathbb{R}^d)$, which under Tran's quadratic Tonelli bounds (`appendix-minimizers.tex`, lines 33–35, 169–171) equals the set of finite-action curves in $\mathrm{AC}([0, T], \mathbb{R}^d)$.

## Definition checks

1. **Body:**
   - `Euc d := EuclideanSpace ℝ (Fin d)` (`lean/PDEBase/Spec/Control/Path.lean:29`) defines standard $d$-dimensional Euclidean space with the $\ell^2$ inner product and norm.
   - `Admissible r T t ω := MemLp ω (ENNReal.ofReal r) (volume.restrict (Ioc t T))` (`lean/PDEBase/Spec/Control/Action.lean:34–35`) defines $L^r((t, T]; \mathbb{R}^d)$ membership for $r > 0$. Since $\{t\}$ has Lebesgue measure zero, $L^r((t, T]) = L^r([t, T])$.
   - `path x t ω s := x + ∫ σ in t..s, ω σ` (`lean/PDEBase/Spec/Control/Path.lean:36`) defines the oriented interval integral from $t$ to $s$ shifted by $x$, giving `path x t ω t = x` and functioning both forward ($s \ge t$) and backward ($s \le t$, as used in `cauchyValue`).
   - All three bodies match the note's `## Statement` and their Lean docstrings.

2. **Carrier or type:**
   - `Euc : ℕ → Type` matches $\mathbb{R}^d$ under the explicit Euclidean setting of `plan.md` section 14.
   - `Admissible : {d : ℕ} → ℝ → ℝ → ℝ → (ℝ → Euc d) → Prop` (note the argument order `r T t`, horizon `T` before start time `t`, matching the Lean docstring).
   - `path : {d : ℕ} → Euc d → ℝ → (ℝ → Euc d) → ℝ → Euc d` represents trajectories in the universal cover $\mathbb{R}^d$ rather than quotienting into $\mathbb{T}^d$.

3. **Representative independence:**
   - **Velocity representatives:** `MemLp` on `volume.restrict (Ioc t T)` is invariant under modifying $\omega$ on a Lebesgue-null subset of $(t, T]$ or arbitrarily outside $(t, T]$. Likewise, for $s \in [t, T]$ (or any $s$ such that $\omega_1 = \omega_2$ a.e. on `uIoc t s`), `∫ σ in t..s, ω₁ σ = ∫ σ in t..s, ω₂ σ`, so `path x t ω s` depends only on the a.e. equivalence class of $\omega$.
   - **Torus lift representatives:** Shifting the anchor point $x \mapsto x + k$ ($k \in \mathbb{Z}^d$) yields `path (x + k) t ω s = path x t ω s + k`, so the projected curve in $\mathbb{T}^d$ is independent of the choice of lift $x$ of $\gamma(t) \in \mathbb{T}^d$.

4. **Characterization vs source:**
   - For fixed anchor $(x, t)$, the map $\omega \mapsto \operatorname{path}(x, t, \omega)$ is an exact bijection between $L^1([t, T]; \mathbb{R}^d)$ (modulo a.e. equality) and $\mathrm{AC}([t, T], \mathbb{R}^d)$ with $\gamma(t) = x$ (by the Fundamental Theorem of Calculus for Lebesgue integrals).
   - Restricting to $r = 2$ (`Admissible 2 T 0 ω`) characterizes $W^{1,2}([0, T], \mathbb{R}^d)$, which under Tran's Appendix D periodic Tonelli hypothesis (`eq: L Tonelli`) coincides with the finite-action curves in $\mathrm{AC}([0, T], \mathbb{R}^d)$.
   - For single-endpoint torus variational problems such as `eq: value function u` (`appendix-minimizers.tex`, lines 40–43, cited in `## Fidelity` line 29), lifting with a fixed terminal lift $\tilde{x}_1 \in \mathbb{R}^d$ and free initial lift $x_0 \in \mathbb{R}^d$ preserves the exact infimum because $L$ and $g$ are $\mathbb{Z}^d$-periodic. (Precision caveat: for fixed-both-endpoints torus problems such as Lemma D.2 and Definition 7.1, fixing both lifted endpoints $x_0, x_1 \in \mathbb{R}^d$ restricts to one homotopy/winding class rather than minimizing over $x_1 + \mathbb{Z}^d$; that issue belongs to the fixed-endpoint definitions and has already been flagged on `Action-Minimizer` and `Fixed-Endpoint-Value`, not to `path` itself, which anchors only one endpoint.)

5. **Arbitrary choice and junk values:**
   - None of `Euc`, `Admissible`, or `path` uses `Classical.choose`.
   - **Exponent clamping in `Admissible`:** When $r \le 0$, `ENNReal.ofReal r = 0`, and Mathlib's `memLp_zero_iff_aestronglyMeasurable` makes `Admissible r T t ω` equivalent to `AEStronglyMeasurable ω (volume.restrict (Ioc t T))` (a.e. measurability on $(t, T]$). When $T \le t$, `Ioc t T = ∅`, so `Admissible r T t ω` is vacuously true for every $\omega$. The $r \le 0$ behavior is disclosed in `## Statement` line 13, and every vault/challenge theorem using `Admissible` takes $r = 2$ (and $0 < T$ or $0 \le T$).
   - **Bochner junk value in `path`:** When $\omega$ is not integrable between $t$ and $s$, Mathlib's `intervalIntegral` returns `0`, making `path x t ω s = x`. This is explicitly disclosed in both the Lean docstring (`lean/PDEBase/Spec/Control/Path.lean`, lines 34–35) and the note (`## Behaviour` line 25 and `Vacuity check` line 33), and is excluded on $[t, T]$ by `Admissible 2 T 0 ω` (and on $[0, t]$ by `CauchyAdmissible L x t ω`) in every challenge theorem that invokes `path`.

## Source against note

- `## Statement`, `## Why it matters`, and `## Behaviour` faithfully describe `Euc`, `Admissible`, and `path` and their relation to Tran's Appendix D setting (`appendix-minimizers.tex`, lines 15–43 and 168–171).
- Two non-blocking housekeeping observations in `## Fidelity` / front matter (not mathematical defects in the definitions or statements):
  1. **Stale module provenance (`## Fidelity`, line 29):** Line 29 states that all three definitions were moved from `PDEBase.Control.ActionValueBasics` to `PDEBase.Spec.Control.Action` on 11 December 2026. After merging `main` (`docs/SPEC_CHANGES.md`, 11 December 2026, "`Euc` and `path` defined once, in `Spec/Control/Path.lean`"), `Euc` and `path` reside in `PDEBase.Spec.Control.Path` (moved 10 December 2026), and only `Admissible` resides in `PDEBase.Spec.Control.Action`.
  2. **Duplicate `lean:` ownership with `Cauchy-Value-Function`:** `PDEBase.Control.Euc` and `PDEBase.Control.path` are already listed in the `lean:` front matter of `vault/PDEBase/Control/Cauchy-Value-Function.md` (line 7, already approved on `main`). Listing them again in `Velocity-Path.md` overrides their reverse-map owner in `mfg.py coherence` and is the root cause of 7 of the 9 pre-existing `coherence` failures on `docs/tran-ch7-notes` (see Mechanical warnings below).
- Minor wording precisions (non-blocking): `## Statement` line 13 says "asks only measurability" for $r \le 0$ (strictly: a.e. strong measurability on $(t, T]$) and does not note the degenerate empty-interval case $T \le t$ where `Ioc t T = ∅`.

## Note against Lean

- `Euc`, `Admissible`, and `path` match `## Statement` and `## Behaviour` in types, quantifiers, integral orientation (`∫ σ in t..s`), and junk-value behavior.
- All three Lean docstrings accurately describe their declarations.
- Verified across `Challenges/` and `vault/` that every challenge theorem using `Admissible` takes $r = 2$, and every challenge theorem using `path` assumes `Admissible 2 T 0` (directly or via `IsActionMinimizer`) or `CauchyAdmissible`.

## Vacuity and junk values

- **Satisfiability and non-triviality:** For any $d \ge 1$, $r = 2$, $t = 0$, $T = 1$, $\omega \equiv 0$ satisfies `Admissible 2 1 0 ω` with `path x 0 ω s = x`; conversely, $\omega(s) = s^{-1}$ (for $s > 0$, $0$ otherwise, in coordinate $0$) fails `Admissible 2 1 0 ω`.
- **Junk values:** Both `ENNReal.ofReal r = 0` ($r \le 0$) and the Bochner integral junk `0` when $\omega$ is not integrable between $t$ and $s$ are transparently documented in the note and docstrings, and excluded in theorems by admissibility hypotheses.

## Mechanical warnings

- `python3 tools/mfg.py coherence` reports zero warnings for `Velocity-Path` itself and no zero-argument `Prop`-valued definition in its closure.
- Note that 7 of the 9 pre-existing `coherence` failures on branch `docs/tran-ch7-notes` (`Action-Minimizer-Speed-Bound`, `Cauchy-Value-DPP`, `Cauchy-Value-Function`, `Equi-Absolutely-Continuous-Paths`, `Fixed-Endpoint-Value-Lower-Semicontinuous`, `Lagrangian-Gradients`, `Periodic-Tonelli-Lagrangian`) report missing wikilinks to `Velocity-Path`, largely because `Velocity-Path` shares `PDEBase.Control.Euc` and `PDEBase.Control.path` in its `lean:` list with `Cauchy-Value-Function`; this branch coherence cleanup will be required before landing.

## Verdict

Verdict: PASS

All three definitions (`Euc`, `Admissible`, `path`), their Lean docstrings, and the mathematical claims of `Velocity-Path` are faithful to Tran (2021) under the project's specification conventions, with junk values and edge-case exponents transparently disclosed. The stale module path in `## Fidelity` line 29 and duplicate `lean:` ownership of `Euc` and `path` with `Cauchy-Value-Function` are recorded above as branch-coherence housekeeping items rather than mathematical or fidelity defects.
