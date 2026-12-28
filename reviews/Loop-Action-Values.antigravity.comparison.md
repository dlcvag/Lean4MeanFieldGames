# Fidelity audit: `Loop-Action-Values`

- **Note:** `vault/PDEBase/HamiltonJacobi/Loop-Action-Values.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.loopActionValues`
- **Specification module:** `lean/PDEBase/Spec/HamiltonJacobi/AubrySetLoops.lean` (lines 59–64)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Theorem 7.42 (`eq: y in Aubry`, `literature/books/Tran2021/chapter-weakkam.tex`, lines 1800–1808) and Definition 7.44 (`eq: def y in Aubry`, lines 1952–1959), with owner decisions 1, 2, and 4 in `docs/proposals/TRAN-CH7-STATEMENTS.md` (lines 883–884, 886).

## Source definition (premises first)

In `chapter-weakkam.tex`, lines 1804–1807 and 1955–1958 (`eq: y in Aubry` and `eq: def y in Aubry`), the projected Aubry set criterion for fixed $\delta > 0$ takes the infimum of the set of loop actions
$$\Bigl\{ \int_0^t \bigl(L(\gamma(s), \gamma'(s)) + \overline{H}(0)\bigr)\,ds : \gamma \in \mathrm{AC}([0, t], \mathbb{T}^n) \text{ for } t > \delta,\; \gamma(0) = \gamma(t) = y \Bigr\}.$$

## Binder and parameter audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n \ge 0$ of $\mathbb{T}^n$ (modeled on $\mathbb{R}^n$). |
| `(L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Lagrangian $L(x, v)$ (`chapter-weakkam.tex`, lines 1804, 1955). |
| `(c : ℝ)` | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2, line 884)` | Level parameter $c$ standing in for $\overline{H}(0)$; theorems pin $c = \overline{H}(0)$ via `IsCellConstant (hamOfTonelli L) 0 c`. |
| `(δ : ℝ)` | `source` | Duration lower bound $\delta$ (`chapter-weakkam.tex`, lines 1807, 1958); theorems assume `0 < δ`. |
| `(y : EuclideanSpace ℝ (Fin n))` | `source` | Base point $y \in \mathbb{T}^n$ lifted to $\mathbb{R}^n$. |

## Definition audit

1. **Body:**
   $$\{ r : \exists t > \delta,\; \exists \omega,\; \mathrm{CauchyAdmissible}\ L\ y\ t\ \omega \land (\exists k : \mathrm{Fin}\ n \to \mathbb{Z},\; \mathrm{path}\ y\ t\ \omega\ 0 = y + k) \land r = \int_0^t (L(\mathrm{path}\ y\ t\ \omega\ s, \omega(s)) + c)\,ds \}.$$
   - With `γ = path y t ω`, $\gamma(t) = y$ and $\gamma(0) = y + k$ for some $k \in \mathbb{Z}^n$, with $\gamma'(s) = +\omega(s)$ almost everywhere on $[0, t]$, faithfully capturing closed loops on $\mathbb{T}^n$ of duration $t > \delta$ (which implies $t > 0$ when $\delta > 0$) based at $[y]$ across all homotopy classes.
   - **Verdict on body:** PASS.
2. **Carrier / type:** Returns `Set ℝ` (owner decision 4 in `docs/proposals/TRAN-CH7-STATEMENTS.md`, line 886), enabling `projectedAubrySetByLoops` and Theorem 7.42 to use `IsGLB` without any `Real.sInf` fallback. **Verdict on carrier / type:** PASS.
3. **Well-definedness independent of representatives:** For any $m \in \mathbb{Z}^n$, $\mathrm{path}\ (y + m)\ t\ \omega\ s = \mathrm{path}\ y\ t\ \omega\ s + m$, so $\mathrm{path}\ (y + m)\ t\ \omega\ 0 = (y + m) + k \iff \mathrm{path}\ y\ t\ \omega\ 0 = y + k$; when $L(\cdot, v)$ is $\mathbb{Z}^n$-periodic, `loopActionValues L c δ (y + m) = loopActionValues L c δ y` holds identically. **Verdict on representative independence:** PASS.
4. **Exact characterization:** Under `IsPeriodicTonelli L θ` and $\delta > 0$, `loopActionValues L c δ y` corresponds bijectively to the set of finite-valued actions of absolutely continuous loops on $\mathbb{T}^n$ based at $[y]$ of duration $t > \delta$ ($L$ is bounded below, so non-integrable Lagrangians only drop $+\infty$-action paths). Matches Tran's strict condition $t > \delta$. **Verdict on characterization:** PASS.
5. **Arbitrary choice / junk values:** Pure set comprehension with no `sInf`, `Classical.choose`, or `Classical.epsilon`; `CauchyAdmissible` enforces interval integrability of both $\omega$ and $s \mapsto L(\mathrm{path}\ y\ t\ \omega\ s, \omega(s))$, excluding Bochner integral `0` fallbacks. **Verdict on arbitrary choice:** PASS.

## Edge cases and note consistency

- For $n = 0$, $\mathbb{R}^0 = \{0\}$, and for $\delta > 0$, $c = -L(0, 0)$, `loopActionValues L c δ 0 = {0}`.
- `vault/PDEBase/HamiltonJacobi/Loop-Action-Values.md` prose, metadata, and `## Fidelity` accurately match the Lean definition, including recording row 74 of `paper_registry/misprints/Tran2021.md` ($t > \delta$ vs $T \ge \delta$).

Verdict: PASS
