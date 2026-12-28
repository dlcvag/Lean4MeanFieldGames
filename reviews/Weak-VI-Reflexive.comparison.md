# Fidelity Audit Comparison: `Weak-VI-Reflexive`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

**Source:** Ferreira, Gomes and Üçer (2025), Theorem `thm:monotone.abstract-weak` (existence of a weak variational inequality solution in $\overline{K}$ on a reflexive Banach space).

- **Space, convex set, and operator:** Let $X$ be a reflexive real normed (or Banach) space with continuous dual $X'$, let $K \subseteq X$ be a (nonempty) convex subset, and let $A : X \to X'$ be a monotone and coercive operator on $K$ (coercivity on $K$ includes the existence of an anchor point $v_0 \in K$, so $K \ne \emptyset$).
- **Conclusion:** There exists $u \in \overline{K}$ solving the weak variational inequality
  $$\forall v \in K, \quad \langle A v, v - u \rangle \ge 0.$$

## 2. Binder and Hypothesis Classification (`AnalysisBase.Monotone.exists_weak_vi`)

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{X : Type*}` | `source` | Carrier type of the real normed space $X$. |
| `[NormedAddCommGroup X]` | `source` | Normed additive commutative group structure on $X$. |
| `[NormedSpace ℝ X]` | `source` | Real vector space structure on $X$. |
| `(hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))` | `source` | Reflexivity of $X$ (surjectivity of the canonical evaluation map into $X''$). |
| `{K : Set X}` | `source` | Convex subset $K \subseteq X$. |
| `(hK : Convex ℝ K)` | `source` | Convexity of $K$. |
| `{A : X → StrongDual ℝ X}` | `source` | Operator $A : X \to X'$. |
| `(hmono : IsMonotoneOperator K A)` | `source` | Monotonicity of $A$ on $K$. |
| `(hcoer : IsCoerciveOperator K A)` | `source` | Coercivity of $A$ on $K$ (which entails $K$ is nonempty). |

## 3. Constants, Witness Dependencies, Vacuity, and Definitions in Closure

- **Witness and constant dependencies:** The conclusion `∃ u ∈ closure K, ∀ v ∈ K, 0 ≤ A v (v - u)` asserts a single point $u \in \overline{K}$ working simultaneously for all $v \in K$, matching the source.
- **Vacuity and junk values:** Because `IsCoerciveOperator K A` requires `∃ v₀ ∈ K, ...`, $K$ is nonempty. No partial operations or junk values affect the statement.
- **Note vs. Lean & Challenge:** The prose statement in `vault/AnalysisBase/Monotone/Weak-VI-Reflexive.md` matches `AnalysisBase.Monotone.exists_weak_vi` and `Challenges.AnalysisBase.Monotone.VariationalInequality` (second theorem) exactly.
- **Definitions in closure:** Project definitions `AnalysisBase.Monotone.IsMonotoneOperator` and `AnalysisBase.Monotone.IsCoerciveOperator` have been audited and verified.

## 4. Mechanical Checks (`mfg.py coherence`)

No mechanical warnings are printed for `Weak-VI-Reflexive`.
