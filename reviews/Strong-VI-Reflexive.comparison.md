# Fidelity Audit Comparison: `Strong-VI-Reflexive`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

**Source:** Ferreira, Gomes and Üçer (2025), Theorem `thm:monotone.abstract-weak` combined with Remark `rmk:hemicontinuous-upgrade` (Browder–Minty existence theorem for strong variational inequalities on a reflexive Banach space).

- **Space, convex set, and operator:** Let $X$ be a reflexive real normed (or Banach) space with continuous dual $X'$, let $K \subseteq X$ be a closed convex subset, and let $A : X \to X'$ be a monotone, coercive, and hemicontinuous operator on $K$ (note that coercivity on $K$ includes the existence of an anchor point $v_0 \in K$, so $K$ is nonempty).
- **Conclusion:** There exists $u \in K$ solving the strong variational inequality
  $$\forall v \in K, \quad \langle A u, v - u \rangle \ge 0.$$

## 2. Binder and Hypothesis Classification (`AnalysisBase.Monotone.exists_strong_vi`)

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{X : Type*}` | `source` | Carrier type of the real normed space $X$. |
| `[NormedAddCommGroup X]` | `source` | Normed additive commutative group structure on $X$. |
| `[NormedSpace ℝ X]` | `source` | Real vector space structure on $X$. |
| `(hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))` | `source` | Reflexivity of $X$ (surjectivity of the canonical evaluation map into $X''$). |
| `{K : Set X}` | `source` | Subset $K \subseteq X$. |
| `(hK : Convex ℝ K)` | `source` | Convexity of $K$. |
| `(hK_closed : IsClosed K)` | `source` | Closedness of $K$. |
| `{A : X → StrongDual ℝ X}` | `source` | Operator $A : X \to X'$. |
| `(hmono : IsMonotoneOperator K A)` | `source` | Monotonicity of $A$ on $K$. |
| `(hcoer : IsCoerciveOperator K A)` | `source` | Coercivity of $A$ on $K$ (which entails $K$ is nonempty). |
| `(hhemi : IsHemicontinuousOperator K A)` | `source` | Hemicontinuity of $A$ on $K$. |

## 3. Constants, Witness Dependencies, Vacuity, and Definitions in Closure

- **Witness and constant dependencies:** The conclusion `∃ u ∈ K, ∀ v ∈ K, 0 ≤ A u (v - u)` asserts a single solution $u \in K$ tested against all $v \in K$, matching the strong variational inequality of the source.
- **Vacuity and junk values:** Because `IsCoerciveOperator K A` requires `∃ v₀ ∈ K, ...`, $K$ is nonempty. No partial operations or junk values affect the statement.
- **Note vs. Lean & Challenge:** The prose statement in `vault/AnalysisBase/Monotone/Strong-VI-Reflexive.md` matches `AnalysisBase.Monotone.exists_strong_vi` and `Challenges.AnalysisBase.Monotone.VariationalInequality` (fourth theorem) exactly.
- **Definitions in closure:** Project definitions `AnalysisBase.Monotone.IsMonotoneOperator`, `AnalysisBase.Monotone.IsCoerciveOperator`, and `AnalysisBase.Monotone.IsHemicontinuousOperator` have been audited and verified.

## 4. Mechanical Checks (`mfg.py coherence`)

No mechanical warnings are printed for `Strong-VI-Reflexive`.
