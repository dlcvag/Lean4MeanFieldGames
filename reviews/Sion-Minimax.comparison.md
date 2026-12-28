# Audit comparison: `Sion-Minimax`

Verdict: PASS

## Source reconstruction

- **Source:** M. Sion, *On general minimax theorems*, Pacific J. Math. 8 (1958), Corollary 3.3 (p. 174), with related discussion in Ekeland and Témam (1999), Chapter VI, §2.2 (registered as `Ekeland`).
- **Premises in source:**
  - Real topological vector spaces $E$ and $F$.
  - A nonempty compact convex subset $A \subseteq E$ and a convex subset $B \subseteq F$.
  - A real-valued function $L : E \times F \to \mathbb{R}$ such that for every $y \in B$, $x \mapsto L(x, y)$ is lower semicontinuous and quasiconvex on $A$, and for every $x \in A$, $y \mapsto L(x, y)$ is upper semicontinuous and quasiconcave on $B$.
- **Conclusion in source:** $\inf_{x \in A} \sup_{y \in B} L(x, y) = \sup_{y \in B} \inf_{x \in A} L(x, y)$ in $\overline{\mathbb{R}} = [-\infty, +\infty]$.

## Binder table

Target declaration: `AnalysisBase.Convex.sion_minimax` in `Challenges.AnalysisBase.Convex.Minimax`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type u_1}`, `{F : Type u_2}` | source | Ambient spaces of $A$ and $B$ in Sion (1958) Corollary 3.3. |
| `[TopologicalSpace E]`, `[AddCommGroup E]`, `[Module ℝ E]`, `[IsTopologicalAddGroup E]`, `[ContinuousSMul ℝ E]` | source | Real topological vector space structure on $E$ (no Hausdorff or local convexity assumed). |
| `[TopologicalSpace F]`, `[AddCommGroup F]`, `[Module ℝ F]`, `[IsTopologicalAddGroup F]`, `[ContinuousSMul ℝ F]` | source | Real topological vector space structure on $F$ (no Hausdorff or local convexity assumed). |
| `{A : Set E}`, `{B : Set F}` | source | Feasible sets $A \subseteq E$ and $B \subseteq F$. |
| `(L : E → F → ℝ)` | source | Real-valued payoff function $L$. |
| `(hA_ne : A.Nonempty)` | standing | Standing nonemptiness of the compact minimizing set $A$ (necessary in `EReal`: if $A = B = \emptyset$, LHS is `⊤` and RHS is `⊥`). |
| `(hA_conv : Convex ℝ A)` | source | Convexity of $A$ in Sion (1958) Corollary 3.3. |
| `(hA_comp : IsCompact A)` | source | Compactness of $A$ in Sion (1958) Corollary 3.3. |
| `(hB_conv : Convex ℝ B)` | source | Convexity of $B$ in Sion (1958) Corollary 3.3 (`B` need not be compact or nonempty). |
| `(hL_lsc : ∀ y ∈ B, LowerSemicontinuousOn (fun x => L x y) A)` | source | Lower semicontinuity of $x \mapsto L(x, y)$ on $A$ for each $y \in B$. |
| `(hL_qconv : ∀ y ∈ B, QuasiconvexOn ℝ A fun x => L x y)` | source | Quasiconvexity of $x \mapsto L(x, y)$ on $A$ for each $y \in B$. |
| `(hL_usc : ∀ x ∈ A, UpperSemicontinuousOn (fun y => L x y) B)` | source | Upper semicontinuity of $y \mapsto L(x, y)$ on $B$ for each $x \in A$. |
| `(hL_qconc : ∀ x ∈ A, QuasiconcaveOn ℝ B fun y => L x y)` | source | Quasiconcavity of $y \mapsto L(x, y)$ on $B$ for each $x \in A$. |

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** No existential witnesses or constants are introduced.
- **No junk values or vacuity:** The equality is stated in the complete linear order `EReal`, so unbounded suprema/infima are genuine extended-real values rather than junk zeros. With `hA_ne`, even the edge case `B = ∅` gives `⊥ = ⊥` without vacuity.
- **Note vs. Lean:** The note's Statement and Fidelity section match `sion_minimax` faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `Sion-Minimax`.
