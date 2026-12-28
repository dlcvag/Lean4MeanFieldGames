# Report: ET-CONVEX-ELEMENTARY

## Summary

Source: I. Ekeland and R. Témam, *Convex Analysis and Variational Problems* (SIAM, 1999), Chapter I, Section 2 (Propositions I.2.1–I.2.3 and Corollary I.2.1, printed pp. 7–10; PDF pp. 22–25) and Chapter VI, Section 1 (Propositions VI.1.1 and VI.1.3, printed pp. 166 and 168; PDF pp. 181 and 183).

### Stated and proved

In `lean/AnalysisBase/Convex/ExtendedRealConvexity.lean` (namespace `AnalysisBase.Convex`), matching `docs/proposals/ET-CONVEX-ELEMENTARY.md`:

- `erealAddUpper`: upper addition on `EReal` (`⊤ +_upper ⊥ = ⊥ +_upper ⊤ = ⊤`, matching Proposition I.2.2(ii), p. 9).
- `ERealConvex`: convexity of an arbitrary extended-real function $F : E \to \overline{\mathbb{R}}$ (possibly taking $\bot$ or identically $\top$) via inequality (2.1) (Definition I.2.1, p. 7).
- `erealConvex_iff_convex_realEpigraph`: Proposition I.2.1 (p. 9) — `ERealConvex F` iff the real epigraph `{(u, a) : E × ℝ | F u ≤ (a : EReal)}` is convex, with no properness hypothesis.
- `erealConvex_pos_smul`, `erealConvex_add_upper`, `erealConvex_iSup`: Proposition I.2.2(i)–(iii) (p. 9) — convexity is preserved by positive real scalar multiplication, upper addition, and arbitrary pointwise suprema.
- `lowerSemicontinuous_iff_isClosed_realEpigraph`: Proposition I.2.3 (p. 10) — on any topological space `E`, `LowerSemicontinuous F` iff the real epigraph is closed in `E × ℝ`, with no properness hypothesis.
- `lscRegularization`: lower semicontinuous regularization $\overline{F}$ as the pointwise supremum of lower semicontinuous minorants of $F$ (§I.2.2, p. 10).
- `realEpigraph_lscRegularization` and `lscRegularization_eq_liminf`: Corollary I.2.1, eqs. (2.10)–(2.11) (p. 10) — $\operatorname{epi} \overline{F} = \overline{\operatorname{epi} F}$ and $\overline{F}(u) = \liminf_{v \to u} F(v)$.

In `lean/AnalysisBase/Convex/MinimaxCriteria.lean` (namespace `AnalysisBase.Convex`), matching `docs/proposals/ET-CONVEX-ELEMENTARY.md`:

- `minimax_inequality`: Proposition VI.1.1 (eq. (1.1), p. 166) — thin restatement of Mathlib's `iSup₂_iInf₂_le_iInf₂_iSup₂` for a real-valued `L : E → F → ℝ` lifted to `EReal`.
- `isSaddlePointOn_of_le_of_ge`: Proposition VI.1.3 (eqs. (1.10)–(1.12), p. 168) — thin restatement via `IsSaddlePointOn` and Mathlib's `isSaddlePointOn_value` for real-valued `L` lifted to `EReal`.

### What Mathlib and the library already had

- `AnalysisBase.Convex.convexOn_iff_convex_real_epigraph` and `lowerSemicontinuous_iff_closed_real_epigraph` in `lean/AnalysisBase/Convex/Interfaces.lean` required `IsProper f` and a `NormedAddCommGroup E`; the new theorems remove both restrictions.
- Mathlib's `Mathlib/Order/SaddlePoint.lean` already has `iSup₂_iInf₂_le_iInf₂_iSup₂`, `IsSaddlePointOn`, and `isSaddlePointOn_value`; `MinimaxCriteria.lean` provides thin restatements in the book's real-valued setting with suprema/infima in `EReal`.
- Mathlib had `LowerSemicontinuous`, `LowerSemicontinuous.isClosed_epigraph`, and `lowerSemicontinuous_iSup`, but no `lscRegularization` or `ERealConvex`.

### What is left out

None — all six results named in the task are proved without `sorry`.

### New definitions needing owner approval

All in `lean/AnalysisBase/Convex/ExtendedRealConvexity.lean` (namespace `AnalysisBase.Convex`):
1. `erealAddUpper`
2. `ERealConvex`
3. `lscRegularization`

### Verification

- `lake build AnalysisBase.Convex.ExtendedRealConvexity AnalysisBase.Convex.MinimaxCriteria check_axioms`: succeeded (0 errors, 0 warnings other than the standard `import Mathlib` module notice).
- `lake exe check_axioms AnalysisBase.Convex.ExtendedRealConvexity AnalysisBase.Convex.MinimaxCriteria`: `check_axioms: OK (23 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11365 declarations in 473 modules)`, `check_axioms: OK (10526 declarations)`, `coherence: 549 notes, 0 problems`, both book PDFs built).
