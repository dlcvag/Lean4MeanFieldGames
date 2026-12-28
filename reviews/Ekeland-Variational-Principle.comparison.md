# Audit comparison: `Ekeland-Variational-Principle`

Verdict: PASS

## Source reconstruction

- **Source:** I. Ekeland and R. Témam, *Convex Analysis and Variational Problems* (SIAM, 1999), Chapter I, §6.2, Theorem 6.1 (printed pp. 29–30, equations (6.8)–(6.10)), and Ekeland (1974), Theorem 1.1.
- **Premises in source:**
  - A Banach space $V$ (generalized in Ekeland 1974 to a complete metric space $(X, d)$).
  - Extended-real form: a proper, lower semicontinuous function $f : X \to \mathbb{R} \cup \{+\infty\}$ bounded below, $\varepsilon > 0$, and $u \in X$ with $f(u) \le \inf_X f + \varepsilon$.
  - Real-valued starting-point form: a lower semicontinuous function $\varphi : X \to \mathbb{R}$ bounded below, $\varepsilon > 0$, and an arbitrary $u \in X$.
- **Conclusion in source:**
  - Extended-real form (at $\lambda = 1$): there exists $v \in X$ such that $f(v) \le f(u)$, $d(u, v) \le 1$, $f(v) + \varepsilon d(u, v) \le f(u)$, and $f(v) < f(w) + \varepsilon d(v, w)$ for all $w \ne v$.
  - Real-valued form: there exists $v \in X$ such that $\varphi(v) + \varepsilon d(u, v) \le \varphi(u)$ and $\varphi(v) < \varphi(w) + \varepsilon d(v, w)$ for all $w \ne v$.

## Binder table

Target declarations: `AnalysisBase.Convex.ekeland_variational_principle` and `AnalysisBase.Convex.ekeland_variational_principle_real` in `Challenges.AnalysisBase.Convex.Ekeland`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{X : Type u_1}`, `[MetricSpace X]`, `[CompleteSpace X]` (both declarations) | ruled | Generalizes Ekeland–Témam Theorem 6.1's Banach space to an arbitrary complete metric space (as in Ekeland 1974), permitted by plan.md section 14; see generalization proof sketch below. |
| `(f : X → EReal)` (`ekeland_variational_principle`) | source | Extended-real functional in Ekeland–Témam Theorem 6.1. |
| `(hf : IsProper f)` (`ekeland_variational_principle`) | source | Properness (never $-\infty$, finite somewhere) in Theorem 6.1. |
| `(hlsc : LowerSemicontinuous f)` (`ekeland_variational_principle`) | source | Lower semicontinuity of $f$ in Theorem 6.1. |
| `(hbdd : ∃ m : ℝ, ∀ x, (m : EReal) ≤ f x)` (`ekeland_variational_principle`) | source | Boundedness below ($\inf_X f > -\infty$) in Theorem 6.1. |
| `{ε : ℝ}`, `(hε : 0 < ε)` (both declarations) | source | Positive tolerance/slope parameter $\varepsilon > 0$ in Theorem 6.1. |
| `{u : X}`, `(hu : f u ≤ (⨅ x, f x) + (ε : EReal))` (`ekeland_variational_principle`) | source | $\varepsilon$-minimizer $u$ in Theorem 6.1. |
| `(φ : X → ℝ)` (`ekeland_variational_principle_real`) | source | Real-valued functional in the real-valued form. |
| `(hlsc : LowerSemicontinuous φ)` (`ekeland_variational_principle_real`) | source | Lower semicontinuity of $\varphi$. |
| `(hbdd : BddBelow (Set.range φ))` (`ekeland_variational_principle_real`) | source | Boundedness below of $\varphi$. |
| `(u : X)` (`ekeland_variational_principle_real`) | source | Arbitrary starting point $u \in X$ (also witnesses nonemptiness of $X$). |

## Generalization proof sketch

Every Banach space is a complete metric space, so both declarations directly imply Ekeland–Témam's Banach-space Theorem 6.1. Conversely, the complete-metric-space statements are true by the standard nested-closed-sets construction: starting at $u_0 = u$, define $S(x) = \{z \in X : \varphi(z) + \varepsilon d(x, z) \le \varphi(x)\}$, inductively pick $u_{n+1} \in S(u_n)$ within $2^{-n}$ of $\inf_{S(u_n)} \varphi$, verify $\operatorname{diam}(S(u_n)) \to 0$ so $(u_n)$ is Cauchy, and use completeness and lower semicontinuity to get $v = \lim u_n \in \bigcap_n S(u_n)$ with $S(v) = \{v\}$. Restricting to the closed sublevel set $\{x : f(x) \le f(u)\}$ yields the extended-real form, and $f(u) \le \inf_X f + \varepsilon$ gives $d(u, v) \le 1$.

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** The strict perturbed minimizer `v : X` depends on `X, f` (or `φ`), `ε`, and `u`, matching the source.
- **No junk values or vacuity:** `hf : IsProper f` excludes `⊥`, so `f v + ↑(ε * dist u v)` and `f w + ↑(ε * dist v w)` never form indeterminate `EReal` sums. `u : X` witnesses nonemptiness of `X`, so `⨅ x, f x` is a genuine finite infimum (bounded below by `m` and above by `f x₀ < ⊤`).
- **Note vs. Lean:** The note's Statement and Fidelity section match both declarations faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `Ekeland-Variational-Principle`.
