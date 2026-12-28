# Fidelity Audit Comparison: `Weak-VI-Polytope`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

**Source:** Ferreira, Gomes and Üçer (2025), finite-dimensional polytope case of the Debrunner–Flor weak variational inequality theorem.

- **Space, finite set, and operator:** Let $X$ be a real normed space with continuous dual $X'$, let $F \subset X$ be a finite nonempty subset with convex hull $C = \operatorname{conv}(F)$, and let $A : X \to X'$ be a monotone operator on $C$.
- **Conclusion:** There exists $u \in \operatorname{conv}(F)$ solving the weak variational inequality on $\operatorname{conv}(F)$:
  $$\forall v \in \operatorname{conv}(F), \quad \langle A v, v - u \rangle \ge 0.$$

## 2. Binder and Hypothesis Classification (`AnalysisBase.Monotone.exists_weak_vi_convexHull`)

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{X : Type*}` | `source` | Carrier type of the real normed space $X$. |
| `[NormedAddCommGroup X]` | `source` | Normed additive commutative group structure on $X$. |
| `[NormedSpace ℝ X]` | `source` | Real vector space structure on $X$. |
| `{F : Finset X}` | `source` | Finite subset $F \subset X$. |
| `(hF : F.Nonempty)` | `source` | Nonemptiness of $F$. |
| `{A : X → StrongDual ℝ X}` | `source` | Operator $A : X \to X'$. |
| `(hA : IsMonotoneOperator (convexHull ℝ (F : Set X)) A)` | `source` | Monotonicity of $A$ on $\operatorname{conv}(F)$. |

## 3. Constants, Witness Dependencies, Vacuity, and Definitions in Closure

- **Witness and constant dependencies:** The conclusion `∃ u ∈ convexHull ℝ (F : Set X), ∀ v ∈ convexHull ℝ (F : Set X), 0 ≤ A v (v - u)` asserts a single point $u \in \operatorname{conv}(F)$ working simultaneously for all $v \in \operatorname{conv}(F)$, matching the source.
- **Vacuity and junk values:** Because `F.Nonempty` is assumed, `convexHull ℝ (F : Set X)` is nonempty. No partial operations or junk values occur.
- **Note vs. Lean & Challenge:** The prose statement in `vault/AnalysisBase/Monotone/Weak-VI-Polytope.md` matches `AnalysisBase.Monotone.exists_weak_vi_convexHull` and `Challenges.AnalysisBase.Monotone.VariationalInequality` (first theorem) exactly.
- **Definitions in closure:** Project definition `AnalysisBase.Monotone.IsMonotoneOperator` has been audited and verified; `convexHull` is Mathlib's standard convex hull.

## 4. Mechanical Checks (`mfg.py coherence`)

No mechanical warnings are printed for `Weak-VI-Polytope`.
