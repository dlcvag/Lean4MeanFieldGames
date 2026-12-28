# Fidelity Audit Comparison: `Monotone-Operator`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

**Source:** Ferreira, Gomes and Üçer (2025), Definition 2.1(a) (monotonicity of an operator $A : X \to X'$ on a subset $D \subseteq X$).

- **Ambient space and operator:** Let $X$ be a real normed (or Banach) space with continuous dual $X'$, let $D \subseteq X$ be a subset, and let $A : X \to X'$ be a (possibly nonlinear) operator.
- **Definition:** $A$ is **monotone on $D$** if for all $v_1, v_2 \in D$,
  $$\langle A v_1 - A v_2, v_1 - v_2 \rangle \ge 0.$$

## 2. Binder and Hypothesis Classification (`AnalysisBase.Monotone.IsMonotoneOperator`)

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{X : Type*}` | `source` | Carrier type of the real normed space $X$. |
| `[NormedAddCommGroup X]` | `source` | Normed additive commutative group structure on $X$. |
| `[NormedSpace ℝ X]` | `source` | Real vector space structure on $X$. |
| `(D : Set X)` | `source` | Subset $D \subseteq X$ on which monotonicity is defined. |
| `(A : X → StrongDual ℝ X)` | `source` | Operator $A : X \to X'$ taking values in the continuous dual `StrongDual ℝ X`. |

## 3. Five Definition Verdicts

1. **Verdict on body — PASS:** The body `∀ ⦃v₁⦄, v₁ ∈ D → ∀ ⦃v₂⦄, v₂ ∈ D → 0 ≤ (A v₁ - A v₂) (v₁ - v₂)` directly formalizes $\forall v_1, v_2 \in D, \langle A v_1 - A v_2, v_1 - v_2 \rangle \ge 0$.
2. **Verdict on carrier or type — PASS:** `IsMonotoneOperator` is a predicate (`Prop`) on `(D : Set X)` and `(A : X → StrongDual ℝ X)` over any real normed space `X`.
3. **Verdict on representative independence — PASS:** Subtraction and evaluation `(A v₁ - A v₂) (v₁ - v₂)` act directly on points of `X` and elements of `StrongDual ℝ X`, with no quotient representative choices.
4. **Verdict on characterization of source meaning — PASS:** Exactly characterizes the monotonicity condition $\langle A v_1 - A v_2, v_1 - v_2 \rangle \ge 0$ for all $v_1, v_2 \in D$.
5. **Verdict on arbitrary choice / junk values — PASS:** No partial operations, junk values, or `Classical.choose` are used.

## 4. Mechanical Checks (`mfg.py coherence`)

No mechanical warnings are printed for `Monotone-Operator`.
