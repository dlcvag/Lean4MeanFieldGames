# Fidelity Audit Comparison: `Coercive-Operator`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

**Source:** Ferreira, Gomes and Üçer (2025), Definition 2.1(b) (coercivity of an operator $A : X \to X'$ on a subset $D \subseteq X$).

- **Ambient space and operator:** Let $X$ be a real normed (or Banach) space with continuous dual $X'$, let $D \subseteq X$ be a subset, and let $A : X \to X'$ be a (possibly nonlinear) operator.
- **Definition:** $A$ is **coercive on $D$** if there exists an anchor point $v_0 \in D$ such that
  $$\lim_{\substack{\lVert v \rVert \to \infty \\ v \in D}} \frac{\langle A v - A v_0, v - v_0 \rangle}{\lVert v \rVert} = +\infty$$
  (with the convention that when $D$ is bounded and nonempty, the limit as $\lVert v \rVert \to \infty$ in $D$ holds vacuously for any $v_0 \in D$).

## 2. Binder and Hypothesis Classification (`AnalysisBase.Monotone.IsCoerciveOperator`)

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{X : Type*}` | `source` | Carrier type of the real normed space $X$. |
| `[NormedAddCommGroup X]` | `source` | Normed additive commutative group structure on $X$. |
| `[NormedSpace ℝ X]` | `source` | Real vector space structure on $X$. |
| `(D : Set X)` | `source` | Subset $D \subseteq X$ on which coercivity is defined. |
| `(A : X → StrongDual ℝ X)` | `source` | Operator $A : X \to X'$ taking values in the continuous dual `StrongDual ℝ X`. |

## 3. Five Definition Verdicts

1. **Verdict on body — PASS:** The body `∃ v₀ ∈ D, Tendsto (fun v : X => (A v - A v₀) (v - v₀) / ‖v‖) (Bornology.cobounded X ⊓ 𝓟 D) atTop` directly formalizes $\exists v_0 \in D, \lim_{\lVert v \rVert \to \infty, \, v \in D} \langle A v - A v_0, v - v_0 \rangle / \lVert v \rVert = +\infty$.
2. **Verdict on carrier or type — PASS:** `IsCoerciveOperator` is a predicate (`Prop`) on `(D : Set X)` and `(A : X → StrongDual ℝ X)` over any real normed space `X`.
3. **Verdict on representative independence — PASS:** Point-set and dual-element operations `(A v - A v₀) (v - v₀) / ‖v‖` are defined directly on elements of `X` and `StrongDual ℝ X`, with no quotient representative choices involved.
4. **Verdict on characterization of source meaning — PASS:** On unbounded sets $D$, `Bornology.cobounded X ⊓ 𝓟 D` is the filter of complements of bounded subsets of $X$ intersected with $D$, so `Tendsto ... atTop` characterizes $\forall M \in \mathbb{R}, \exists R > 0, \forall v \in D, \lVert v \rVert \ge R \implies \langle A v - A v_0, v - v_0 \rangle / \lVert v \rVert \ge M$. On bounded nonempty sets $D$, `Bornology.cobounded X ⊓ 𝓟 D = ⊥`, so `IsCoerciveOperator D A` holds for any $v_0 \in D$, matching the source and note. On $D = \emptyset$, `∃ v₀ ∈ D, ...` is false.
5. **Verdict on arbitrary choice / junk values — PASS:** Although `/ 0 = 0` in Lean at $v = 0$, the filter `Bornology.cobounded X ⊓ 𝓟 D` restricts eventually to $\{v \in D : \lVert v \rVert \ge 1\}$, where $\lVert v \rVert \ne 0$, so the division-by-zero junk value at $v = 0$ has no effect on the predicate. No `Classical.choose` is used.

## 4. Mechanical Checks (`mfg.py coherence`)

No mechanical warnings are printed for `Coercive-Operator`.
