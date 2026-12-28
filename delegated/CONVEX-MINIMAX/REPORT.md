# Report: CONVEX-MINIMAX — Minimax Theorems and Saddle Points

## Summary of Work

Implemented and proved all three minimax and saddle-point results requested in `delegated/CONVEX-MINIMAX/TASK.md` in `lean/AnalysisBase/Convex/Minimax.lean` (`namespace AnalysisBase.Convex`) and documented their exact statements, bibliography citations, and Lean 4 signatures in `docs/proposals/CONVEX-MINIMAX.md`:

1. **`Saddle-Point-Iff-Primal-Dual-Optimal`** (`AnalysisBase.Convex.isSaddlePointOn_iff_primal_dual_optimal`):
   - **Statement:** For a function `L : E → F → β` taking values in a `[CompleteLinearOrder β]` and elements `a ∈ A`, `b ∈ B`, `IsSaddlePointOn A B L a b` holds if and only if `(⨆ y ∈ B, L a y) = (⨅ x ∈ A, ⨆ y ∈ B, L x y)`, `(⨅ x ∈ A, L x b) = (⨆ y ∈ B, ⨅ x ∈ A, L x y)`, and `(⨅ x ∈ A, ⨆ y ∈ B, L x y) = (⨆ y ∈ B, ⨅ x ∈ A, L x y)`.
   - **Proof:** Proved from Mathlib's `isSaddlePointOn_iff`, `isSaddlePointOn_iff'`, and `isSaddlePointOn_value` (`Mathlib.Order.SaddlePoint`).
   - **Citation:** Ekeland and Témam (1999, `Ekeland`), Chapter VI, Section 1, Definition 1.1 (printed p. 166) and Proposition 1.2 (printed p. 167, eq. (1.3)–(1.9)), and Section 3.1 (printed p. 179, eq. (3.15)–(3.16)).

2. **`Von-Neumann-Minimax`** (`AnalysisBase.Convex.von_neumann_minimax`):
   - **Statement:** For nonempty compact convex sets `A ⊆ E` and `B ⊆ F` in real topological vector spaces and `L : E → F → ℝ` that is convex and continuous on `A` in the first variable and concave and continuous on `B` in the second variable, there exists `(a, b) ∈ A × B` satisfying `IsSaddlePointOn A B L a b`.
   - **Proof:** Proved directly from Mathlib's `Sion.exists_isSaddlePointOn` (`Mathlib.Topology.Sion`) via `ContinuousOn.lowerSemicontinuousOn`, `ContinuousOn.upperSemicontinuousOn`, `ConvexOn.quasiconvexOn`, and `ConcaveOn.quasiconcaveOn`.
   - **Citation:** Ekeland and Témam (1999, `Ekeland`), Chapter VI, Section 2.1, Proposition 2.1 (printed p. 171, eq. (2.1)–(2.2)) and Remark 2.1 (printed p. 174).

3. **`Sion-Minimax`** (`AnalysisBase.Convex.sion_minimax`):
   - **Statement:** For a nonempty compact convex set `A ⊆ E`, a convex set `B ⊆ F` (not assumed compact) in real topological vector spaces, and `L : E → F → ℝ` that is lower semicontinuous and quasiconvex on `A` in the first variable and upper semicontinuous and quasiconcave on `B` in the second variable, `(⨅ x ∈ A, ⨆ y ∈ B, (L x y : EReal)) = ⨆ y ∈ B, ⨅ x ∈ A, (L x y : EReal)`.
   - **Proof:** Proved from Mathlib's `Sion.minimax'` (`Mathlib.Topology.Sion`) by lifting `L x y` into `EReal` along `EReal.orderEmbedding` (`continuous_coe_real_ereal`).
   - **Citation:** Ekeland and Témam (1999, `Ekeland`), Chapter VI, Orientation (printed p. 165, eq. (0.3)–(0.4)) and Section 2.2, Proposition 2.3 (printed p. 175, eq. (2.27)); Sion (1958).

## Design Decisions and Observations

- **Why `EReal` in `sion_minimax` and `[CompleteLinearOrder β]` in `isSaddlePointOn_iff_primal_dual_optimal`:**
  In `sion_minimax`, only `A` is assumed compact while `B` is an arbitrary convex set, so `y ↦ L x y` need not be bounded above on `B`. Casting `L x y` to `EReal` (`(L x y : EReal)`) avoids Lean's junk value `0` for unbounded real suprema/infima and matches both Ekeland–Témam eq. (0.3)–(0.4) and Mathlib's `Sion.minimax'`. Similarly, stating `isSaddlePointOn_iff_primal_dual_optimal` for any `[CompleteLinearOrder β]` matches `Mathlib.Order.SaddlePoint` (`isSaddlePointOn_iff`, `isSaddlePointOn_value`) and applies directly to `EReal`.
- **No new definitions needed:** All concepts (`IsSaddlePointOn`, `QuasiconvexOn`, `QuasiconcaveOn`, `LowerSemicontinuousOn`, `UpperSemicontinuousOn`) are already in Mathlib.

## Verification

- `lake build AnalysisBase.Convex.Minimax check_axioms` succeeded with zero errors.
- `lake exe check_axioms AnalysisBase.Convex.Minimax` verified only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `python3 tools/mfg.py check` passed all checks.
