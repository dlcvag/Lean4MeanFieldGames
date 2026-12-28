# Fidelity Audit: `Lax-Oleinik-Semigroup`

- **Note:** `vault/PDEBase/Control/Lax-Oleinik-Semigroup.md`
- **Declaration:** `PDEBase.Control.laxOleinikSemigroup` (`lean/PDEBase/Spec/Control/LaxOleinikSemigroup.lean`, lines 30–34)
- **Challenge:** none (`type: "definition"`)
- **Fingerprint:** `1250edfc63c5f20ff504ac1813c420a909e9f39ab37cf90c9a3e182360040f1c`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter-weakkam.tex` (lines 17–30, 148–175) and `literature/books/Tran2021/chapter2-HJ.tex` (lines 750–759, 880–894)
- **System / Worker:** `antigravity` / `antigravity-audit-1`

## Premises from source (before reading Lean)

In Tran (2021), Chapter 7 (`chapter-weakkam.tex`, lines 17–30 and 148–168):

- **Standing setting of Chapter 7 (lines 17–30, displays `eq: H weak KAM` and `eq: L weak KAM`):**
  - Spatial dimension $n \ge 1$ (implicit in $\mathbb{T}^n \times \mathbb{R}^n$).
  - $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{pp} H(y, p) \le \theta^{-1} I_n$, and corresponding Legendre-dual Lagrangian $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{vv} L(y, v) \le \theta^{-1} I_n$ for some $\theta > 0$.
- **Definition 7.3 (`chapter-weakkam.tex`, lines 148–168):**
  - Given initial data $u_0 \in C(\mathbb{T}^n)$, time $t \ge 0$, and point $x \in \mathbb{T}^n$, the Lax–Oleinik semigroup $\{T_t^-\}_{t \ge 0}$ is defined as the Cauchy value function $u(x, t)$:
    $$T_t^- u_0(x) = u(x, t) = \inf\left\{ \int_0^t L(\gamma(s), \gamma'(s))\,ds + u_0(\gamma(0)) : \gamma \in \mathrm{AC}([0, t], \mathbb{T}^n),\; \gamma(t) = x \right\}.$$
  - Because only the terminal point $\gamma(t) = x$ is fixed while $\gamma(0)$ is free, lifting a torus curve $\gamma \in \mathrm{AC}([0, t], \mathbb{T}^n)$ with $\gamma(t) = [x]$ to the universal cover $\mathbb{R}^n$ with terminal lift $\tilde{\gamma}(t) = x$ is a bijection onto $\mathrm{AC}([0, t], \mathbb{R}^n)$ ending at $x$, preserving both the action and initial cost whenever $L(\cdot, v)$ and $u_0$ are $\mathbb{Z}^n$-periodic.

## Table of binders

`PDEBase.Control.laxOleinikSemigroup` has five binders (no hypothesis or structure binders):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Spatial dimension $n$ of $\mathbb{T}^n \times \mathbb{R}^n$ in Tran, Chapter 7 (`chapter-weakkam.tex`, lines 18–29). Degenerate $n = 0$ is permitted by `ℕ` and consistent (giving $t \cdot L(0, 0) + u_0(0)$). |
| `(L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Lagrangian $L(y, v)$ in Definition 7.3 (`chapter-weakkam.tex`, lines 24–30, 165), represented unbundled as a $\mathbb{Z}^n$-periodic lift on $\mathbb{R}^n \times \mathbb{R}^n$ (`plan.md` section 14); periodicity and Tonelli regularity live in theorem hypotheses (`IsPeriodicTonelli`). |
| `(t : ℝ)` | `source` | Time parameter $t$ of the family $\{T_t^-\}_{t \ge 0}$ (Definition 7.3, lines 164–167), unbundled as a real number with $t \ge 0$ supplied by theorem hypotheses. |
| `(u₀ : EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Initial data $u_0 \in C(\mathbb{T}^n)$ (Definition 7.3, lines 148, 164–165), represented unbundled as a $\mathbb{Z}^n$-periodic lift on $\mathbb{R}^n$. |
| `(x : EuclideanSpace ℝ (Fin n))` | `source` | Evaluation point $x \in \mathbb{T}^n$ (Definition 7.3, lines 164–165), represented by a lift $x \in \mathbb{R}^n$. |

No `excess` binders or hypotheses.

## Definition checks

1. **Body:**
   - `laxOleinikSemigroup L t u₀ x := cauchyValue L u₀ x t` (`lean/PDEBase/Spec/Control/LaxOleinikSemigroup.lean:30–34`).
   - Unfolding `cauchyValue` (`lean/PDEBase/Spec/Control/CauchyValue.lean:55–60`):
     `sInf {r : ℝ | ∃ ω, CauchyAdmissible L x t ω ∧ r = cauchyAction L u₀ x t ω}`,
     where `CauchyAdmissible L x t ω` requires both `IntervalIntegrable ω volume 0 t` and `IntervalIntegrable (fun r => L (path x t ω r) (ω r)) volume 0 t`, `path x t ω r = x + ∫ σ in t..r, ω σ = x - ∫ σ in r..t, ω σ` ends at `path x t ω t = x`, and `cauchyAction L u₀ x t ω = (∫ r in 0..t, L (path x t ω r) (ω r)) + u₀ (path x t ω 0)`.
   - This matches Tran's Definition 7.3 ($T_t^- u_0(x) = u(x, t)$), the note's `## Statement`, and the Lean docstring verbatim.

2. **Carrier or type:**
   - `{n : ℕ} → (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) → ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ`.
   - Ordering the arguments as `(L) (t) (u₀) (x)` allows partial application `laxOleinikSemigroup L t : (ℝⁿ → ℝ) → (ℝⁿ → ℝ)` to act directly as an operator $T_t^-$ on initial functions, matching Tran's notation $T_t^- u_0(x)$.
   - Representing $\mathbb{T}^n$ functions as $\mathbb{Z}^n$-periodic lifts on `EuclideanSpace ℝ (Fin n)` follows `plan.md` section 14.

3. **Representative independence:**
   - **Velocity representative $\omega$:** Both `CauchyAdmissible L x t ω` and `cauchyAction L u₀ x t ω` depend on $\omega$ only modulo a.e. equality on `uIoc 0 t`, matching $\gamma \in \mathrm{AC}([0, t], \mathbb{R}^n)$.
   - **Torus lift representative $x$:** When $L(\cdot, v)$ and $u_0$ are $\mathbb{Z}^n$-periodic, shifting $x \mapsto x + k$ ($k \in \mathbb{Z}^n$) shifts `path (x + k) t ω r = path x t ω r + k`, leaving `CauchyAdmissible` and `cauchyAction` completely unchanged (`laxOleinikSemigroup_isPeriodic` in `lean/PDEBase/Control/LaxOleinikSemigroup.lean:75–100`). Hence `laxOleinikSemigroup L t u₀` is $\mathbb{Z}^n$-periodic and independent of the lift representative $x$ of $[x] \in \mathbb{T}^n$.

4. **Characterization vs source:**
   - For $t \ge 0$, any $\mathbb{Z}^n$-periodic-in-$y$ bounded-below $L$ (in particular any `IsPeriodicTonelli L θ`), and any $\mathbb{Z}^n$-periodic bounded-below $u_0$ (in particular $u_0 \in C(\mathbb{T}^n)$), `laxOleinikSemigroup L t u₀ x` characterizes **exactly** Tran's Definition 7.3 infimum over $\gamma \in \mathrm{AC}([0, t], \mathbb{T}^n)$ with $\gamma(t) = [x]$:
     - Fixing only the terminal lift $\gamma(t) = x$ leaves $\gamma(0)$ free over all of $\mathbb{R}^n$, so lifting gives an exact action-preserving bijection with $\mathrm{AC}([0, t], \mathbb{T}^n)$ ending at $[x]$ (no winding-class restriction occurs here, unlike fixed-both-endpoints problems).
     - Curves in $\mathrm{AC}([0, t], \mathbb{R}^n)$ ending at $x$ are in exact bijection with $\omega \in L^1([0, t], \mathbb{R}^n)$ via $\gamma(s) = x - \int_s^t \omega$.
     - Requiring `IntervalIntegrable (fun r => L (path x t ω r) (ω r)) volume 0 t` excludes only curves whose action is $+\infty$ (when $L$ is bounded below), so it neither removes any finite-action competitor nor admits any Bochner-junk-$0$ competitor.

5. **Arbitrary choice and junk values:**
   - No `Classical.choose` is used.
   - **Bochner integral junk `0`:** Completely excluded by `CauchyAdmissible` requiring integrability of both $\omega$ and $r \mapsto L(\gamma(r), \omega(r))$ on $[0, t]$ (or $[t, 0]$ if $t < 0$).
   - **`Real.sInf` junk `0`:** `sInf` on `ℝ` returns `0` if the set is empty or not bounded below. For every $t \in \mathbb{R}$ the set is nonempty, witnessed by $\omega \equiv 0$ (constant curve $\gamma \equiv x$, constant integrand $L(x, 0)$). For $t \ge 0$ with $L \ge -K$ and $u_0 \ge -M$ (in particular under `IsPeriodicTonelli L θ` and continuous $\mathbb{Z}^n$-periodic $u_0$), every admissible action is at least $-K t - M$, so the set is bounded below and no `sInf` junk value arises.
   - **Negative times $t < 0$:** The total extension via `cauchyValue` evaluates $-\int_t^0 L(\gamma, \omega) + u_0(\gamma(0))$; this is explicitly disclosed in `## Fidelity` line 39 (and in `[[Cauchy-Value-Function]]`) and is unused by all semigroup results, which require $t \ge 0$.

## Source against note

- `## Statement`, `## Why it matters`, `## Behaviour`, and `## Fidelity` accurately reflect Tran (2021), Definition 7.3 (`chapter-weakkam.tex`, lines 161–168) and its relationship to Definition 2.22 (`[[Cauchy-Value-Function]]`), Appendix D, and Lemma 7.4 (`[[Lax-Oleinik-Semigroup-Properties]]`).
- Every behaviour claim in `## Behaviour` (line 30) is verified:
  - $T_0^- u_0 = u_0$ holds unconditionally (`laxOleinikSemigroup_zero`, since at $t = 0$ every admissible velocity has action $u_0(x)$).
  - Under `IsPeriodicTonelli L θ` and $u_0$ continuous and $\mathbb{Z}^n$-periodic, $T_t^- u_0$ is continuous and $\mathbb{Z}^n$-periodic for $t \ge 0$ (`laxOleinikSemigroup_isPeriodic`, `laxOleinikSemigroup_continuous`), and the infimum is attained (trivially at $t = 0$; for $t > 0$ because $V + u_0$ is lower semicontinuous on compact $\mathbb{T}^n$, as in Appendix D).
  - For $L(y, v) = \frac{1}{2}\|v\|^2$ and $t > 0$ (with bounded-below $u_0$ so the infimum is finite), $T_t^- u_0(x) = \inf_y (u_0(y) + \|x - y\|^2/(2t))$ by Cauchy–Schwarz and straight-line comparison (Tran, Theorem 2.25, `chapter2-HJ.tex`, lines 880–894).
- Move into `PDEBase.Spec.Control.LaxOleinikSemigroup` on 11 December 2026 is recorded in `docs/SPEC_CHANGES.md`.

## Note against Lean

- `## Statement` matches `PDEBase.Control.laxOleinikSemigroup` (`lean/PDEBase/Spec/Control/LaxOleinikSemigroup.lean:30–34`) and `cauchyValue` (`lean/PDEBase/Spec/Control/CauchyValue.lean:34–60`) in types, argument order, curve formula $\gamma(s) = x - \int_s^t \omega$, and admissibility conditions.
- The Lean docstring accurately describes the declaration.

## Vacuity and junk values

- **Witness:** $L(y, v) = \frac{1}{2}\|v\|^2$ (`IsPeriodicTonelli L 1`), $u_0 \equiv 0$, $t \ge 0$: $\omega \equiv 0$ is admissible with action $0$, every admissible velocity has action $\ge 0$, so `laxOleinikSemigroup L t 0 x = 0`. At $t = 0$, `laxOleinikSemigroup L 0 u₀ x = u₀ x` for arbitrary $L, u_0, x$.
- **Junk values:** Both `Real.sInf` (`0` on empty/unbounded-below sets) and the negative-time extension $t < 0$ are explicitly discussed in `## Fidelity` and `Vacuity check` (lines 36, 39, 42), and excluded by hypotheses in all results (`[[Lax-Oleinik-Semigroup-Properties]]`). Bochner integral junk `0` is ruled out structurally by `CauchyAdmissible`.

## Mechanical warnings

- `python3 tools/mfg.py coherence` reports zero warnings for `Lax-Oleinik-Semigroup` (none of the 9 pre-existing missing-wikilink errors on `docs/tran-ch7-notes` involve this note).
- No zero-argument `Prop`-valued definition appears in the closure.

## Verdict

Verdict: PASS

`PDEBase.Control.laxOleinikSemigroup` faithfully defines Tran's Lax–Oleinik semigroup (Definition 7.3) via `cauchyValue`, avoids the Bochner-integral junk trap through `CauchyAdmissible`, preserves the exact torus infimum via single-endpoint lifting, and matches its note and docstring in full.
