# Fidelity Audit Comparison: `Stampacchia`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

**Source:** Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Theorem 5.6 (printed p. 138).

- **Hilbert space and bilinear form:** Let $H$ be a real Hilbert space and let $a : H \times H \to \mathbb{R}$ be a continuous and coercive bilinear form on $H$ (so there exists $c > 0$ such that $a(v, v) \ge c \lVert v \rVert^2$ for all $v \in H$).
- **Convex set and linear functional:** Let $K \subseteq H$ be a nonempty, closed, convex subset, and let $\varphi \in H'$ be a continuous linear functional on $H$.
- **Conclusion:** There exists a unique element $u \in K$ such that for all $v \in K$,
  $$a(u, v - u) \ge \langle \varphi, v - u \rangle.$$

## 2. Binder and Hypothesis Classification (`AnalysisBase.Monotone.existsUnique_stampacchia`)

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{H : Type*}` | `source` | Carrier type of the real Hilbert space $H$. |
| `[NormedAddCommGroup H]` | `source` | Normed additive commutative group structure on $H$. |
| `[InnerProductSpace ℝ H]` | `source` | Real inner product space structure on $H$. |
| `[CompleteSpace H]` | `source` | Completeness of $H$ (Hilbert space). |
| `{a : H →L[ℝ] H →L[ℝ] ℝ}` | `source` | Continuous bilinear form $a$ on $H$. |
| `(ha : IsCoercive a)` | `source` | Coercivity of $a$ (`∃ C > 0, ∀ u, C * ‖u‖ * ‖u‖ ≤ a u u`). |
| `{K : Set H}` | `source` | Subset $K \subseteq H$. |
| `(hK : Convex ℝ K)` | `source` | Convexity of $K$. |
| `(hKc : IsClosed K)` | `source` | Closedness of $K$. |
| `(hKne : K.Nonempty)` | `source` | Nonemptiness of $K$. |
| `(φ : StrongDual ℝ H)` | `source` | Continuous linear functional $\varphi \in H'$. |

## 3. Constants, Witness Dependencies, Vacuity, and Definitions in Closure

- **Witness and constant dependencies:** The conclusion `∃! u, u ∈ K ∧ ∀ v ∈ K, φ (v - u) ≤ a u (v - u)` asserts both existence and uniqueness of the solution $u \in K$ for the given $(a, K, \varphi)$, matching Brezis Theorem 5.6.
- **Vacuity and junk values:** Because `K.Nonempty` is assumed, $K$ is nonempty. All maps (`a`, `φ`) are bundled continuous linear maps (`→L[ℝ]`, `StrongDual ℝ H`), so no partial operations or junk values occur.
- **Note vs. Lean & Challenge:** The prose statement in `vault/AnalysisBase/Monotone/Stampacchia.md` matches `AnalysisBase.Monotone.existsUnique_stampacchia` and `Challenges.AnalysisBase.Monotone.Stampacchia` (only theorem) exactly.
- **Definitions in closure:** Uses only standard Mathlib definitions (`InnerProductSpace`, `CompleteSpace`, `IsCoercive`, `Convex`, `IsClosed`, `Set.Nonempty`, `StrongDual`, `ExistsUnique`).

## 4. Mechanical Checks (`mfg.py coherence`)

No mechanical warnings are printed for `Stampacchia`.
