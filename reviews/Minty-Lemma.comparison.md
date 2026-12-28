# Fidelity Audit Comparison: `Minty-Lemma`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

**Source:** Ferreira, Gomes and Üçer (2025), Remark `rmk:hemicontinuous-upgrade` (Minty's lemma upgrading a weak variational inequality solution to a strong variational inequality solution).

- **Space, convex set, and operator:** Let $X$ be a real normed (or Banach) space with continuous dual $X'$, let $K \subseteq X$ be a convex subset, and let $A : X \to X'$ be a hemicontinuous operator on $K$.
- **Weak solution hypothesis:** Let $u \in K$ satisfy the weak variational inequality
  $$\forall v \in K, \quad \langle A v, v - u \rangle \ge 0.$$
- **Conclusion:** $u$ satisfies the strong variational inequality
  $$\forall v \in K, \quad \langle A u, v - u \rangle \ge 0.$$

## 2. Binder and Hypothesis Classification (`AnalysisBase.Monotone.strong_vi_of_weak_vi`)

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{X : Type*}` | `source` | Carrier type of the real normed space $X$. |
| `[NormedAddCommGroup X]` | `source` | Normed additive commutative group structure on $X$. |
| `[NormedSpace ℝ X]` | `source` | Real vector space structure on $X$. |
| `{K : Set X}` | `source` | Convex subset $K \subseteq X$. |
| `(hK : Convex ℝ K)` | `source` | Convexity of $K$. |
| `{A : X → StrongDual ℝ X}` | `source` | Operator $A : X \to X'$. |
| `(hA : IsHemicontinuousOperator K A)` | `source` | Hemicontinuity of $A$ on $K$. |
| `{u : X}` | `source` | Candidate solution point $u$. |
| `(hu : u ∈ K)` | `source` | Membership $u \in K$. |
| `(hweak : ∀ v ∈ K, 0 ≤ A v (v - u))` | `source` | Weak variational inequality $\langle A v, v - u \rangle \ge 0$ for all $v \in K$. |

## 3. Constants, Witness Dependencies, Vacuity, and Definitions in Closure

- **Witness and constant dependencies:** The conclusion `∀ v ∈ K, 0 ≤ A u (v - u)` is universally quantified over $v \in K$ for the given $u \in K$, with no hidden constants or witnesses.
- **Vacuity and junk values:** Because `u ∈ K` is assumed, $K$ is nonempty. No partial operations or junk values appear.
- **Note vs. Lean & Challenge:** The prose statement in `vault/AnalysisBase/Monotone/Minty-Lemma.md` matches `AnalysisBase.Monotone.strong_vi_of_weak_vi` and `Challenges.AnalysisBase.Monotone.VariationalInequality` (third theorem) exactly.
- **Definitions in closure:** Project definition `AnalysisBase.Monotone.IsHemicontinuousOperator` has been audited and verified.

## 4. Mechanical Checks (`mfg.py coherence`)

No mechanical warnings are printed for `Minty-Lemma`.
