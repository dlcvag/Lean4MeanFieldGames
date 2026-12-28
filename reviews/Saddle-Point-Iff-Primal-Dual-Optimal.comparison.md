# Audit comparison: `Saddle-Point-Iff-Primal-Dual-Optimal`

Verdict: PASS

## Source reconstruction

- **Source:** I. Ekeland and R. Témam, *Convex Analysis and Variational Problems* (SIAM, 1999), Chapter VI, §1, Definition 1.1 and Proposition 1.2 (printed pp. 166–167), and §3.1, equations (3.15)–(3.16) (printed p. 179).
- **Premises in source:**
  - Sets $A, B$, a payoff function $L : A \times B \to \mathbb{R}$ (or $\overline{\mathbb{R}}$), and a feasible pair $(a, b) \in A \times B$.
- **Conclusion in source:** $(a, b)$ is a saddle point of $L$ on $A \times B$ ($L(a, y) \le L(a, b) \le L(x, b)$ for all $x \in A, y \in B$) if and only if $a$ minimizes $x \mapsto \sup_{y \in B} L(x, y)$ over $A$, $b$ maximizes $y \mapsto \inf_{x \in A} L(x, y)$ over $B$, and $\inf_{x \in A} \sup_{y \in B} L(x, y) = \sup_{y \in B} \inf_{x \in A} L(x, y)$.

## Binder table

Target declaration: `AnalysisBase.Convex.isSaddlePointOn_iff_primal_dual_optimal` in `Challenges.AnalysisBase.Convex.Minimax`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type u_1}`, `{F : Type u_2}` | source | Ambient types carrying the feasible sets $A, B$. |
| `{β : Type u_3}`, `[CompleteLinearOrder β]` | ruled | Generalizes Ekeland–Témam's real/extended-real codomain to any complete linear order, as permitted by plan.md section 14; see generalization proof sketch below. |
| `{A : Set E}`, `{B : Set F}` | source | Feasible sets $A, B$ in Ekeland–Témam Chapter VI, Proposition 1.2. |
| `(L : E → F → β)` | source | Payoff function $L$ in Proposition 1.2. |
| `{a : E}`, `(ha : a ∈ A)` | source | Feasible primal point $a \in A$ in Proposition 1.2. |
| `{b : F}`, `(hb : b ∈ B)` | source | Feasible dual point $b \in B$ in Proposition 1.2. |

## Generalization proof sketch

Any real-valued payoff $L : E \to F \to \mathbb{R}$ embeds order-preservingly into the complete linear order `EReal` via `fun x y => (L x y : EReal)`, recovering Ekeland–Témam's real/extended-real characterization. Conversely, in any `CompleteLinearOrder β`, if `IsSaddlePointOn A B L a b` (i.e. `∀ x ∈ A, ∀ y ∈ B, L a y ≤ L x b`), then `⨆ y ∈ B, L a y ≤ ⨅ x ∈ A, L x b`, while `ha : a ∈ A` and `hb : b ∈ B` give `⨅ x ∈ A, ⨆ y ∈ B, L x y ≤ ⨆ y ∈ B, L a y` and `⨅ x ∈ A, L x b ≤ ⨆ y ∈ B, ⨅ x ∈ A, L x y`, and weak duality `⨆ y ∈ B, ⨅ x ∈ A, L x y ≤ ⨅ x ∈ A, ⨆ y ∈ B, L x y` forces all four quantities equal, yielding the three equalities. Conversely, the three equalities imply `⨆ y ∈ B, L a y = ⨅ x ∈ A, L x b`, so for every `x ∈ A` and `y ∈ B`, `L a y ≤ ⨆ y' ∈ B, L a y' = ⨅ x' ∈ A, L x' b ≤ L x b`, which is `IsSaddlePointOn A B L a b`.

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** No existential witnesses or constants are introduced.
- **No junk values or vacuity:** Complete lattice suprema and infima in `CompleteLinearOrder β` exist unconditionally without boundedness or junk defaults; `ha : a ∈ A` and `hb : b ∈ B` ensure `A` and `B` are nonempty and make Mathlib's `IsSaddlePointOn A B L a b` equivalent to `∀ x ∈ A, ∀ y ∈ B, L a y ≤ L a b ∧ L a b ≤ L x b`.
- **Note vs. Lean:** The note's Statement and Fidelity section match `isSaddlePointOn_iff_primal_dual_optimal` faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `Saddle-Point-Iff-Primal-Dual-Optimal`.
