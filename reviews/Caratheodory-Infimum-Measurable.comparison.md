# Audit comparison: `Caratheodory-Infimum-Measurable`

Verdict: PASS

## Source reconstruction

- **Source:** I. Ekeland and R. Témam, *Convex Analysis and Variational Problems* (SIAM, 1999), Chapter VIII, §1.4, Theorem 1.2 and its immediate consequence (printed pp. 236–237), with standing domain $\Omega \subseteq \mathbb{R}^n$ (p. 231) and Definition 1.1 of normal integrands (p. 232).
- **Premises in source:**
  - An open set $\Omega \subseteq \mathbb{R}^n$ with Lebesgue measure, a fixed nonempty compact set $B \subseteq \mathbb{R}^p$, and a normal integrand $f : \Omega \times B \to \overline{\mathbb{R}}$ (or in the Carathéodory specialization, a real-valued Carathéodory function $f : X \times \mathbb{R}^m \to \mathbb{R}$).
- **Conclusion in source:** The infimum $v(x) = \inf_{y \in B} f(x, y)$ is measurable, and there exists a measurable function $u : \Omega \to B$ attaining the minimum $f(x, u(x)) = v(x)$.

## Binder table

Target declaration: `AnalysisBase.Lp.caratheodory_infimum_measurable` in `Challenges.AnalysisBase.Lp.CaratheodoryFunctions`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{X : Type u_1}`, `[MeasurableSpace X]` | ruled | Generalizes Ekeland–Témam's open set $\Omega \subseteq \mathbb{R}^n$ to an arbitrary measurable space, as permitted by plan.md section 14; see generalization proof sketch below. |
| `{m : ℕ}` | source | Dimension of the Euclidean control space $\mathbb{R}^m$ in Ekeland–Témam Chapter VIII, Theorem 1.2. |
| `{f : X × EuclideanSpace ℝ (Fin m) → ℝ}` | ruled | Restricts Ekeland–Témam's extended-real integrand to real-valued functions; satisfies the restricted-statement rule decided 22 November 2026 in plan.md section 7 (named in Statement, true as written, explained in Fidelity). |
| `(hmeas : ∀ y, Measurable (fun x => f (x, y)))` | ruled | Pointwise measurability in $x$ for every $y$ (Carathéodory setting, restricting normal integrands); satisfies the restricted-statement rule decided 22 November 2026 in plan.md section 7 (named in title and Statement, true as written, explained in Fidelity). |
| `(hcont : ∀ x, Continuous (fun y => f (x, y)))` | ruled | Pointwise continuity in $y$ on $\mathbb{R}^m$ for every $x$ (Carathéodory setting, restricting lower-semicontinuous normal integrands); satisfies the restricted-statement rule decided 22 November 2026 in plan.md section 7 (named in title and Statement, true as written, explained in Fidelity). |
| `{C : Set (EuclideanSpace ℝ (Fin m))}`, `(hC : IsCompact C)` | source | Fixed compact subset $C \subseteq \mathbb{R}^m$ in Theorem 1.2. |
| `(hCne : C.Nonempty)` | standing | Standing nonemptiness of the compact feasible set $C$ (necessary for existence of `u x ∈ C` and a genuine finite real infimum). |

## Generalization proof sketch

Any open subset $\Omega \subseteq \mathbb{R}^n$ with its Borel (or Lebesgue) $\sigma$-algebra is a measurable space. For an arbitrary measurable space $(X, \mathcal{M})$ and Carathéodory $f : X \times \mathbb{R}^m \to \mathbb{R}$, continuity in $y$ reduces $\inf_{y \in C} f(x, y)$ to a countable infimum over a dense sequence $(y_k)$ in the separable compact set $C$, proving measurability of $v(x)$. Inductively selecting at step $j$ the first ball $B(y_k, 2^{-j})$ intersecting $C$ (and the previous ball) on which $\inf f(x, \cdot)$ equals $v(x)$ produces a measurable Cauchy sequence whose pointwise limit $u(x) \in C$ is measurable and satisfies $f(x, u(x)) = v(x)$ by continuity.

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** The measurable selector `u : X → EuclideanSpace ℝ (Fin m)` depends on `X, m, f, C`.
- **No junk values or vacuity:** `hC`, `hCne`, and `hcont` guarantee that `fun y : C => f (x, y)` attains its minimum on the nonempty compact set `C`, so `⨅ y : C, f (x, y)` in `ℝ` is a genuine finite minimum, never a junk `0`.
- **Note vs. Lean:** The note's Statement and Fidelity section match `caratheodory_infimum_measurable` faithfully, including the explicit Carathéodory restriction relative to Ekeland–Témam's normal integrands.

## Coherence warnings

None reported by `mfg.py coherence` for `Caratheodory-Infimum-Measurable`.
