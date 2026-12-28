# Audit comparison: `Caristi-Fixed-Point`

Verdict: PASS

## Source reconstruction

- **Source:** Caristi's fixed point theorem (Caristi 1976, Theorem 2.1'; Ekeland 1979, Theorem 2, derived from Ekeland–Témam 1999, Chapter I, §6.2, Theorem 6.1, registered as `Ekeland`).
- **Premises in source:**
  - A nonempty complete metric space $(X, d)$.
  - A self-map $T : X \to X$ (no continuity assumed).
  - A lower semicontinuous function $\varphi : X \to \mathbb{R}$ that is bounded below on $X$.
  - For every $x \in X$, $d(x, T(x)) \le \varphi(x) - \varphi(T(x))$.
- **Conclusion in source:** There exists $x \in X$ with $T(x) = x$.

## Binder table

Target declaration: `AnalysisBase.Convex.caristi_fixed_point` in `Challenges.AnalysisBase.Convex.Ekeland`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{X : Type u_1}` | source | Underlying set of the metric space $(X, d)$. |
| `[MetricSpace X]`, `[CompleteSpace X]` | source | Complete metric space structure on $X$. |
| `[Nonempty X]` | standing | Standing convention that metric spaces are nonempty (necessary: an empty space satisfies the hypotheses vacuously but has no fixed point). |
| `(T : X → X)` | source | Self-map $T : X \to X$ (no continuity assumed). |
| `(φ : X → ℝ)` | source | Real-valued potential $\varphi : X \to \mathbb{R}$. |
| `(hlsc : LowerSemicontinuous φ)` | source | Lower semicontinuity of $\varphi$. |
| `(hbdd : BddBelow (Set.range φ))` | source | Boundedness below of $\varphi$ (necessary: $T(x) = x + 1$ and $\varphi(x) = -x$ on $\mathbb{R}$ have no fixed point). |
| `(hT : ∀ (x : X), dist x (T x) ≤ φ x - φ (T x))` | source | Caristi potential-decrease inequality. |

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** The fixed point `x : X` depends on `X, T, φ`.
- **No junk values or vacuity:** `φ` is real-valued so `φ x - φ (T x)` is always well-defined; `[Nonempty X]` and `hbdd` are mathematically necessary; no continuity of `T` is assumed.
- **Note vs. Lean:** The note's Statement and Fidelity section match `caristi_fixed_point` faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `Caristi-Fixed-Point`.
