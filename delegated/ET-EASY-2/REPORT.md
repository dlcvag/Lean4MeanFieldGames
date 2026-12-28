# Report for ET-EASY-2

## Summary

All four requested results from Ekeland and Témam, *Convex Analysis and Variational Problems*
(1999; scanned PDF `literature/books/foundations/EkelandTemam1999.pdf` with PDF page = printed
page + 15) were stated and proved in `lean/AnalysisBase/Convex/EkelandTemamComplements.lean`
(`namespace AnalysisBase.Convex`), with proposed note specifications in `docs/proposals/ET-EASY-2.md`.

## Results stated and proved

1. **Corollary I.1.3 (printed p. 5, PDF p. 20) — `exists_supporting_hyperplane_of_mem_frontier`**
   (proposed note: `Convex-Boundary-Supporting-Hyperplane`).
   For a convex set `A ⊆ E` with `(interior A).Nonempty` and any boundary point `u ∈ frontier A`,
   there exists `p : StrongDual ℝ E` with `p ≠ 0`, `∀ y ∈ A, p y ≤ p u`, and `sSup (p '' A) = p u`.
   *Note on boundary points of non-closed convex sets:* Ekeland–Témam's prose defines a supporting
   point with $u \in \mathscr{A}$, which need not hold on $\partial \mathscr{A}$ when $\mathscr{A}$
   is not closed (for example $\mathscr{A} = (0, 1) \subset \mathbb{R}$, $u = 0 \in \partial \mathscr{A}
   \setminus \mathscr{A}$). Stating `∀ y ∈ A, p y ≤ p u` and `sSup (p '' A) = p u` for
   `u ∈ frontier A` captures the exact supporting-hyperplane property for all convex sets with
   nonempty interior, and when $u \in A$ (in particular when $A$ is closed), $u$ attains the
   maximum of $p$ on $A$.
2. **Corollary I.6.1 (printed p. 30, PDF p. 45) — `ekeland_gateaux_sqrt`**
   (proposed note: `Ekeland-Gateaux-Almost-Minimizer`).
   For a lower semicontinuous function `F : E → ℝ` bounded below on a Banach space `E` and
   Gâteaux-differentiable everywhere with derivative `F' : E → StrongDual ℝ E`, any `ε > 0` and
   `ε`-minimizer `u` (`F u ≤ sInf (Set.range F) + ε`) admit `v : E` with `F v ≤ F u`,
   `‖u - v‖ ≤ √ε`, and `‖F' v‖ ≤ √ε` (equations (6.14)–(6.17)).
3. **Proposition I.6.1 (printed p. 29, PDF p. 44) — `exists_cone_maximal`**
   (proposed note: `Bishop-Phelps-Conical-Maximal`).
   For a Banach space `E`, `m > 0`, and a closed **nonempty** set `S ⊆ E × ℝ` with
   `BddBelow (Prod.snd '' S)`, there exists `p ∈ S` such that every `q ∈ S` satisfying
   `(q.2 - p.2) + m * ‖q.1 - p.1‖ ≤ 0` equals `p`.
   *Source fix:* Proposition I.6.1 as printed omits $S \neq \emptyset$. Without `S.Nonempty` the
   statement is false for $S = \emptyset$: $\emptyset$ is closed and $\operatorname{Prod.snd} '' \emptyset
   = \emptyset$ is bounded below (in $\overline{\mathbb{R}}$, $\inf \emptyset = +\infty > -\infty$),
   yet $\emptyset$ has no maximal element (Ekeland–Témam's Zorn-lemma proof tacitly assumes the
   empty chain has an upper bound in $S$).
4. **Proposition I.3.2 (printed p. 16, PDF p. 31) — `real_epigraph_biconjugate_eq_closure_convexHull`**
   (proposed note: `Biconjugate-Epigraph-Closed-Convex-Hull`).
   For any `F : E → EReal` with a continuous affine minorant, the real epigraph
   `{q : E × ℝ | conjugate (conjugate F) (NormedSpace.inclusionInDoubleDual ℝ E q.1) ≤ (q.2 : EReal)}`
   of the restricted biconjugate (`Γ`-regularization) equals
   `closure (convexHull ℝ {q : E × ℝ | F q.1 ≤ (q.2 : EReal)})`. Both proper `F` and the constant
   `F ≡ ⊤` (which also admits continuous affine minorants and belongs to $\Gamma(V)$) are handled.

## What Mathlib and the library already had

- **Mathlib:** `geometric_hahn_banach_of_nonempty_interior_point`
  (`Mathlib/Analysis/LocallyConvex/Separation.lean`) gives `p ≠ 0` and `∀ y ∈ A, p y ≤ p u` for any
  `u ∉ interior A`; `exists_supporting_hyperplane_of_mem_frontier` builds on it and adds
  `sSup (p '' A) = p u` using `u ∈ closure A`.
- **Library (`lean/AnalysisBase/Convex/`):**
  - `Ekeland.lean` has `ekeland_variational_principle_real`, `ekeland_variational_principle`,
    `caristi_fixed_point`, and `almost_critical_minimizing_sequence`. Note that
    `almost_critical_minimizing_sequence` only constructs a minimizing sequence with `‖f' (u n)‖ → 0`
    (Remark 6.2) without an input `ε`-minimizer `u` or the localization bound `‖u - v‖ ≤ √ε` of
    Corollary I.6.1, and `Ekeland.lean` proves Ekeland's principle directly on `X` rather than via a
    cone lemma on `E × ℝ`. Both `ekeland_gateaux_sqrt` and `exists_cone_maximal` are proved cleanly
    from `ekeland_variational_principle_real`.
  - `Biconjugation.lean` (`biconjugate_greatest_minorant`) and `Interfaces.lean`
    (`convexOn_iff_convex_real_epigraph`, `lowerSemicontinuous_iff_closed_real_epigraph`) provide
    the greatest-minorant characterization and real-epigraph bridges used in
    `real_epigraph_biconjugate_eq_closure_convexHull`.

## Left out

None. All four results were proved without `sorry`.

## New definitions requiring owner approval

None. Only one `private` helper lemma (`norm_gateaux_le_of_ekeland_min`) was added inside
`lean/AnalysisBase/Convex/EkelandTemamComplements.lean`.

## Uncertainties

None on mathematical correctness. One minor design choice is worth noting for review:
- In `exists_cone_maximal` (Proposition I.6.1), the conical order relation
  `(u, a) ≤ (v, b) ↔ (b - a) + m * ‖v - u‖ ≤ 0` is written inline in the theorem conclusion rather
  than introducing a new `Spec/` or file-local predicate, keeping zero new public definitions.

## Verification

- `lake build AnalysisBase.Convex.EkelandTemamComplements check_axioms` — passed.
- `lake exe check_axioms AnalysisBase.Convex.EkelandTemamComplements` — `check_axioms: OK (67 declarations)`.
- `python3 tools/mfg.py check` — passed.
