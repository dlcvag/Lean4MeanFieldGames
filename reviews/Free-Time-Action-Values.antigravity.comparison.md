# Fidelity audit: `Free-Time-Action-Values`

- **Note:** `vault/PDEBase/HamiltonJacobi/Free-Time-Action-Values.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.freeTimeActionValues`
- **Specification module:** `lean/PDEBase/Spec/HamiltonJacobi/AubrySetLoops.lean` (lines 47–52)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Theorem 7.41 (`eq: rep of S(x,y)`, `literature/books/Tran2021/chapter-weakkam.tex`, lines 1787–1794), with owner decisions 1, 2, and 4 in `docs/proposals/TRAN-CH7-STATEMENTS.md` (lines 883–884, 886).

## Source definition (premises first)

In `chapter-weakkam.tex`, lines 1790–1793 (`eq: rep of S(x,y)`), $S(x, y)$ is the infimum of the set of action values
$$\Bigl\{ \int_0^t \bigl(L(\gamma(s), \gamma'(s)) + \overline{H}(0)\bigr)\,ds : \gamma \in \mathrm{AC}([0, t], \mathbb{T}^n) \text{ for } t > 0,\; \gamma(0) = y,\; \gamma(t) = x \Bigr\}.$$

## Binder and parameter audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n \ge 0$ of $\mathbb{T}^n$ (modeled on $\mathbb{R}^n$). |
| `(L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Lagrangian $L(x, v)$ (`chapter-weakkam.tex`, line 1791). |
| `(c : ℝ)` | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2, line 884)` | Level parameter $c$ standing in for $\overline{H}(0)$; theorems pin $c = \overline{H}(0)$ via `IsCellConstant (hamOfTonelli L) 0 c`. |
| `(x y : EuclideanSpace ℝ (Fin n))` | `source` | Terminal point $x$ and starting point $y$ lifted from $\mathbb{T}^n$ to $\mathbb{R}^n$, preserving the exact argument order of $S(x, y)$. |

## Definition audit

1. **Body:**
   $$\{ r : \exists t > 0,\; \exists \omega,\; \mathrm{CauchyAdmissible}\ L\ x\ t\ \omega \land (\exists k : \mathrm{Fin}\ n \to \mathbb{Z},\; \mathrm{path}\ x\ t\ \omega\ 0 = y + k) \land r = \int_0^t (L(\mathrm{path}\ x\ t\ \omega\ s, \omega(s)) + c)\,ds \}.$$
   - `path x t ω s = x + ∫ σ in t..s, ω σ` satisfies $\gamma(t) = x$ and $\gamma(0) = y + k$, with $\gamma'(s) = +\omega(s)$ almost everywhere on $[0, t]$, accurately encoding all lifted curves $\gamma \in \mathrm{AC}([0, t], \mathbb{T}^n)$ from $[y]$ at $0$ to $[x]$ at $t$.
   - **Verdict on body:** PASS.
2. **Carrier / type:** Returns `Set ℝ` (owner decision 4 in `docs/proposals/TRAN-CH7-STATEMENTS.md`, line 886), enabling theorems to state `IsGLB (freeTimeActionValues L c x y) ...` directly without any `Real.sInf` fallback. **Verdict on carrier / type:** PASS.
3. **Well-definedness independent of representatives:** Unconditionally invariant under lattice translations $y \mapsto y + m$ ($m \in \mathbb{Z}^n$) by shifting $k \mapsto k - m$, and invariant under $x \mapsto x + m$ whenever $L(\cdot, v)$ is $\mathbb{Z}^n$-periodic because $\mathrm{path}\ (x + m)\ t\ \omega\ s = \mathrm{path}\ x\ t\ \omega\ s + m$ and $\omega$ does not change. **Verdict on representative independence:** PASS.
4. **Exact characterization:** Under `IsPeriodicTonelli L θ`, $L(x, v) \ge \frac{\theta}{4}\|v\|^2 - K$ ensures both that every absolutely continuous curve with finite action has $\omega = \gamma' \in L^2 \subseteq L^1$ and that excluding paths where $s \mapsto L(\gamma(s), \omega(s))$ fails to be interval integrable removes only $+\infty$-action paths. Thus `freeTimeActionValues L c x y` matches the set of finite-valued actions in `eq: rep of S(x,y)` exactly. **Verdict on characterization:** PASS.
5. **Arbitrary choice / junk values:** Pure set comprehension using no `sInf`, `Classical.choose`, or `Classical.epsilon`. `CauchyAdmissible L x t ω` explicitly enforces `IntervalIntegrable ω volume 0 t` (so `path x t ω` is genuinely absolutely continuous with derivative $\omega$ a.e.) and `IntervalIntegrable (fun s => L (path x t ω s) (ω s)) volume 0 t` (preventing Lean's `∫ = 0` junk value on non-integrable Lagrangians). **Verdict on arbitrary choice:** PASS.

## Edge cases and note consistency

- For $n = 0$, $\mathbb{R}^0 = \{0\}$, `freeTimeActionValues L c 0 0 = {t * (L 0 0 + c) : t > 0}` (equals $\{0\}$ when $c = -L(0, 0)$).
- `vault/PDEBase/HamiltonJacobi/Free-Time-Action-Values.md` prose, metadata, and `## Fidelity` accurately match the Lean definition and Theorem 7.41.

Verdict: PASS
