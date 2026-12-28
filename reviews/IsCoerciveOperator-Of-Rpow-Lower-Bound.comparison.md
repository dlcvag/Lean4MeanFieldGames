# Fidelity Audit Comparison: `IsCoerciveOperator-Of-Rpow-Lower-Bound`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

**Source:** Gomes and Üçer (2026), `main.tex`, `eq:coercive.Aepsi` and its conclusion at lines 1534–1546 (combined with Definition 2.1(b) of coercivity).

- **Space, set, and operator:** Let $X$ be a real normed space with continuous dual $X'$, let $K \subseteq X$ be a subset with $0 \in K$, and let $A : X \to X'$ be an operator.
- **Eventual superlinear lower bound:** Suppose there exist constants $r > 1$, $c > 0$, $C \in \mathbb{R}$, and $R \in \mathbb{R}$ such that for all $x \in K$ with $\lVert x \rVert \ge R$,
  $$\langle A(x) - A(0), x \rangle \ge c \lVert x \rVert^r - C.$$
- **Conclusion:** $A$ is coercive on $K$ (with $0 \in K$ witnessing $\langle A(x) - A(0), x \rangle / \lVert x \rVert \to +\infty$ as $\lVert x \rVert \to \infty$, $x \in K$).

## 2. Binder and Hypothesis Classification (`AnalysisBase.Monotone.isCoerciveOperator_of_rpow_lower_bound`)

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{X : Type*}` | `source` | Carrier type of the real normed space $X$. |
| `[NormedAddCommGroup X]` | `source` | Normed additive commutative group structure on $X$. |
| `[NormedSpace ℝ X]` | `source` | Real vector space structure on $X$. |
| `{K : Set X}` | `source` | Admissible subset $K \subseteq X$. |
| `(hzero : (0 : X) ∈ K)` | `source` | Admissibility of the origin $0 \in K$. |
| `{A : X → StrongDual ℝ X}` | `source` | Operator $A : X \to X'$. |
| `{r c C R : ℝ}` | `source` | Exponent $r$, leading coefficient $c$, additive constant $C$, and threshold radius $R$. |
| `(hr : 1 < r)` | `source` | Superlinearity hypothesis $r > 1$. |
| `(hc : 0 < c)` | `source` | Positivity of the leading coefficient $c > 0$. |
| `(hbound : ∀ x ∈ K, R ≤ ‖x‖ → c * ‖x‖ ^ r - C ≤ (A x - A 0) x)` | `source` | Eventual power lower bound on $\langle A x - A 0, x \rangle$ for $x \in K$ with $\lVert x \rVert \ge R$. |

## 3. Constants, Witness Dependencies, Vacuity, and Definitions in Closure

- **Witness and constant dependencies:** The conclusion `AnalysisBase.Monotone.IsCoerciveOperator K A` is a `Prop` witnessed by $v_0 = 0 \in K$.
- **Vacuity and junk values:** Because `0 ∈ K`, $K$ is nonempty. Along `Bornology.cobounded X ⊓ 𝓟 K`, $\lVert x \rVert \ge 1 > 0$ eventually, so neither the real power `‖x‖ ^ r` nor the division by `‖x‖` inside `IsCoerciveOperator` relies on zero/negative junk values.
- **Note vs. Lean & Challenge:** The prose statement in `vault/AnalysisBase/Monotone/IsCoerciveOperator-Of-Rpow-Lower-Bound.md` matches `AnalysisBase.Monotone.isCoerciveOperator_of_rpow_lower_bound` and `Challenges.AnalysisBase.Monotone.AffineVariationalInequality` (second theorem) exactly.
- **Definitions in closure:** Project definition `AnalysisBase.Monotone.IsCoerciveOperator` has been audited and verified.

## 4. Mechanical Checks (`mfg.py coherence`)

No mechanical warnings are printed for `IsCoerciveOperator-Of-Rpow-Lower-Bound`.
