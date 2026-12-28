# Fidelity Audit Comparison: `Hemicontinuous-Operator`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

**Source:** Ferreira, Gomes and Üçer (2025), Definition 2.1(c) (hemicontinuity of an operator $A : X \to X'$ on a subset $D \subseteq X$).

- **Ambient space and operator:** Let $X$ be a real normed (or Banach) space with continuous dual $X'$, let $D \subseteq X$ be a (convex) subset, and let $A : X \to X'$ be a (possibly nonlinear) operator.
- **Definition:** $A$ is **hemicontinuous on $D$** if for all $u, v \in D$ and all $w \in X$, the scalar map
  $$[0, 1] \ni t \longmapsto \langle A((1 - t) u + t v), w \rangle \in \mathbb{R}$$
  is continuous on $[0, 1]$.

## 2. Binder and Hypothesis Classification (`AnalysisBase.Monotone.IsHemicontinuousOperator`)

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{X : Type*}` | `source` | Carrier type of the real normed space $X$. |
| `[NormedAddCommGroup X]` | `source` | Normed additive commutative group structure on $X$. |
| `[NormedSpace ℝ X]` | `source` | Real vector space structure on $X$. |
| `(D : Set X)` | `source` | Subset $D \subseteq X$ on which hemicontinuity is defined. |
| `(A : X → StrongDual ℝ X)` | `source` | Operator $A : X \to X'$ taking values in the continuous dual `StrongDual ℝ X`. |

## 3. Five Definition Verdicts

1. **Verdict on body — PASS:** The body `∀ ⦃u⦄, u ∈ D → ∀ ⦃v⦄, v ∈ D → ∀ w : X, ContinuousOn (fun t : ℝ => A ((1 - t) • u + t • v) w) (Set.Icc 0 1)` directly formalizes continuity of $t \mapsto \langle A((1 - t) u + t v), w \rangle$ on $[0, 1]$ for all $u, v \in D$ and $w \in X$.
2. **Verdict on carrier or type — PASS:** `IsHemicontinuousOperator` is a predicate (`Prop`) on `(D : Set X)` and `(A : X → StrongDual ℝ X)` over any real normed space `X`.
3. **Verdict on representative independence — PASS:** All operations (`(1 - t) • u + t • v`, evaluation of `StrongDual ℝ X` on `w : X`, and `ContinuousOn` on `Set.Icc 0 1`) act directly on points and continuous linear functionals without quotient representative choices.
4. **Verdict on characterization of source meaning — PASS:** On any convex set $D \subseteq X$, the segment $(1 - t) u + t v$ lies in $D$ for all $t \in [0, 1]$, and `ContinuousOn ... (Set.Icc 0 1)` is the exact subspace continuity of the weak-* directional pairing along segments required by Ferreira–Gomes–Üçer (2025) and Minty's lemma.
5. **Verdict on arbitrary choice / junk values — PASS:** No partial operations, junk values, or `Classical.choose` are used.

## 4. Mechanical Checks (`mfg.py coherence`)

No mechanical warnings are printed for `Hemicontinuous-Operator`.
