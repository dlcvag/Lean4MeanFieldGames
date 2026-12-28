# Audit comparison: `Von-Neumann-Minimax`

Verdict: PASS

## Source reconstruction

- **Source:** I. Ekeland and R. Témam, *Convex Analysis and Variational Problems* (SIAM, 1999), Chapter VI, §2.1, Proposition 2.1 (printed p. 171) and Remark 2.1 (printed p. 174), with standing hypotheses (1.13)–(1.16) (p. 168).
- **Premises in source:**
  - Real separated topological vector spaces $E, F$ (Remark 2.1; Proposition 2.1 uses reflexive Banach spaces with bounded closed convex sets).
  - Nonempty compact convex subsets $A \subseteq E$ and $B \subseteq F$.
  - A real-valued function $L : A \times B \to \mathbb{R}$ that is convex and lower semicontinuous in $x \in A$ for each $y \in B$, and concave and upper semicontinuous in $y \in B$ for each $x \in A$.
- **Conclusion in source:** There exists a saddle point $(a, b) \in A \times B$ of $L$ on $A \times B$ (i.e., $L(a, y) \le L(a, b) \le L(x, b)$ for all $x \in A, y \in B$).

## Binder table

Target declaration: `AnalysisBase.Convex.von_neumann_minimax` in `Challenges.AnalysisBase.Convex.Minimax`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type u_1}`, `{F : Type u_2}` | source | Ambient spaces of $A$ and $B$ in Ekeland–Témam Chapter VI, Remark 2.1. |
| `[TopologicalSpace E]`, `[AddCommGroup E]`, `[Module ℝ E]`, `[IsTopologicalAddGroup E]`, `[ContinuousSMul ℝ E]` | ruled | Generalizes Ekeland–Témam Remark 2.1's separated TVS by omitting Hausdorffness, as permitted by plan.md section 14; see generalization proof sketch below. |
| `[TopologicalSpace F]`, `[AddCommGroup F]`, `[Module ℝ F]`, `[IsTopologicalAddGroup F]`, `[ContinuousSMul ℝ F]` | ruled | Generalizes Ekeland–Témam Remark 2.1's separated TVS by omitting Hausdorffness, as permitted by plan.md section 14; see generalization proof sketch below. |
| `{A : Set E}`, `{B : Set F}`, `(L : E → F → ℝ)` | source | Feasible sets $A, B$ and real-valued payoff $L$. |
| `(hA_ne : A.Nonempty)`, `(hA_conv : Convex ℝ A)`, `(hA_comp : IsCompact A)` | source | Nonempty compact convex set $A$ in Remark 2.1. |
| `(hB_ne : B.Nonempty)`, `(hB_conv : Convex ℝ B)`, `(hB_comp : IsCompact B)` | source | Nonempty compact convex set $B$ in Remark 2.1. |
| `(hL_conv : ∀ y ∈ B, ConvexOn ℝ A fun x => L x y)` | source | Convexity in $x \in A$ for each $y \in B$. |
| `(hL_conc : ∀ x ∈ A, ConcaveOn ℝ B fun y => L x y)` | source | Concavity in $y \in B$ for each $x \in A$. |
| `(hL_cont_x : ∀ y ∈ B, ContinuousOn (fun x => L x y) A)` | ruled | Restricts Ekeland–Témam's lower semicontinuity in $x$ to continuity in $x$; satisfies the restricted-statement rule decided 22 November 2026 in plan.md section 7 (named in Statement, true as written, and Fidelity explicitly notes the source uses only one-sided semicontinuity). |
| `(hL_cont_y : ∀ x ∈ A, ContinuousOn (fun y => L x y) B)` | ruled | Restricts Ekeland–Témam's upper semicontinuity in $y$ to continuity in $y$; satisfies the restricted-statement rule decided 22 November 2026 in plan.md section 7 (named in Statement, true as written, and Fidelity explicitly notes the source uses only one-sided semicontinuity). |

## Generalization proof sketch

Every separated topological vector space is a topological vector space, so dropping Hausdorffness generalizes Remark 2.1's ambient spaces. The theorem holds without Hausdorffness because continuous functions on compact sets attain their extrema (no Hausdorff assumption needed for compactness in the domain), and Sion's minimax equality holds in arbitrary real topological vector spaces (proved via finite intersection property of closed sublevel sets in compact spaces); combining minimax equality with attainment of $\inf_{x \in A} \sup_{y \in B} L(x, y)$ and $\sup_{y \in B} \inf_{x \in A} L(x, y)$ yields a saddle point $(a, b) \in A \times B$.

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** The saddle point `a ∈ A, b ∈ B` depends on `E, F, A, B, L`, matching the source.
- **No junk values or vacuity:** `a ∈ A` and `b ∈ B` are explicitly concluded, making Mathlib's `IsSaddlePointOn A B L a b` equivalent to `∀ x ∈ A, ∀ y ∈ B, L a y ≤ L a b ∧ L a b ≤ L x b`.
- **Note vs. Lean:** The note's Statement and Fidelity section match `von_neumann_minimax` accurately, including explicit disclosure of the separate-continuity restriction relative to Ekeland–Témam.

## Coherence warnings

None reported by `mfg.py coherence` for `Von-Neumann-Minimax`.
