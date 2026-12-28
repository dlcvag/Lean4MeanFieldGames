# Audit comparison: `Almost-Critical-Minimizing-Sequence`

Verdict: PASS

## Source reconstruction

- **Source:** I. Ekeland and R. Témam, *Convex Analysis and Variational Problems* (SIAM, 1999), Chapter I, §6.2, Corollary 6.1 (printed p. 30, equations (6.11)–(6.17)).
- **Premises in source:**
  - A real Banach space $V$ with continuous dual $V^*$.
  - A function $F : V \to \mathbb{R}$ that is lower semicontinuous, bounded below on $V$, and Gâteaux-differentiable everywhere on $V$ with Gâteaux derivative $F'(x) \in V^*$.
- **Conclusion in source:** Corollary 6.1 yields, for every $\varepsilon > 0$ and $\varepsilon$-minimizer $u$, a point $v_\varepsilon \in V$ close to $u$ with $F(v_\varepsilon) \le F(u)$ and $\|F'(v_\varepsilon)\|_{V^*} \le \sqrt{\varepsilon}$; its immediate sequential consequence is the existence of a minimizing sequence $(u_n)_{n \in \mathbb{N}}$ in $V$ with $F(u_n) \to \inf_{x \in V} F(x)$ and $\|F'(u_n)\|_{V^*} \to 0$.

## Binder table

Target declaration: `AnalysisBase.Convex.almost_critical_minimizing_sequence` in `Challenges.AnalysisBase.Convex.Ekeland`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type u_1}` | source | Real Banach space $V$ in Ekeland–Témam Chapter I, §6.2, Corollary 6.1. |
| `[NormedAddCommGroup E]`, `[NormedSpace ℝ E]`, `[CompleteSpace E]` | source | Real Banach space structure on $E$, as in Corollary 6.1. |
| `(f : E → ℝ)` | source | Real-valued functional $F : V \to \mathbb{R}$ in Corollary 6.1. |
| `(f' : E → StrongDual ℝ E)` | source | Gâteaux derivative map $F' : V \to V^*$ in Corollary 6.1 (tied to `f` by `hderiv`). |
| `(hlsc : LowerSemicontinuous f)` | source | Lower semicontinuity of $F$ in Corollary 6.1. |
| `(hbdd : BddBelow (Set.range f))` | source | Boundedness below of $F$ in Corollary 6.1. |
| `(hderiv : ∀ x v : E, HasDerivAt (fun t : ℝ => f (x + t • v)) (f' x v) 0)` | source | Everywhere Gâteaux differentiability of $F$ with continuous linear derivative `f' x` (equivalent to Ekeland–Témam's right-derivative definition by applying to $v$ and $-v$ and linearity of `f' x`). |

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** The minimizing sequence `u : ℕ → E` depends on `E, f, f'` (and the hypotheses), matching the source.
- **No junk values or vacuity:**
  - `E` is a `NormedAddCommGroup` and therefore nonempty (`0 : E`), and `hbdd : BddBelow (Set.range f)` ensures `sInf (Set.range f)` is the genuine real infimum $\inf_{x \in E} f(x)$, never a junk `0`.
  - `‖f' (u n)‖` is the operator norm on `StrongDual ℝ E`.
  - Neither Fréchet differentiability nor continuity of `f'` is assumed.
- **Note vs. Lean:** The note's Statement and Fidelity section match `almost_critical_minimizing_sequence` accurately, and clearly explain that this is the sequential consequence of Corollary 6.1 without the proximity bound.

## Coherence warnings

None reported by `mfg.py coherence` for `Almost-Critical-Minimizing-Sequence`.
