# Report: ET-EASY-2-CONTRACT

## Notes written

All 4 note names in the packet matched proved theorems in `lean/AnalysisBase/Convex/EkelandTemamComplements.lean`:

1. `vault/AnalysisBase/Convex/Convex-Boundary-Supporting-Hyperplane.md` (`theorem`, `AnalysisBase.Convex.exists_supporting_hyperplane_of_mem_frontier`, `challenge: "Challenges.AnalysisBase.Convex.EkelandTemamComplements"`).
2. `vault/AnalysisBase/Convex/Ekeland-Gateaux-Almost-Minimizer.md` (`theorem`, `AnalysisBase.Convex.ekeland_gateaux_sqrt`, `challenge: "Challenges.AnalysisBase.Convex.EkelandTemamComplements"`).
3. `vault/AnalysisBase/Convex/Bishop-Phelps-Conical-Maximal.md` (`theorem`, `AnalysisBase.Convex.exists_cone_maximal`, `challenge: "Challenges.AnalysisBase.Convex.EkelandTemamComplements"`).
4. `vault/AnalysisBase/Convex/Biconjugate-Epigraph-Closed-Convex-Hull.md` (`theorem`, `AnalysisBase.Convex.real_epigraph_biconjugate_eq_closure_convexHull`, `challenge: "Challenges.AnalysisBase.Convex.EkelandTemamComplements"`).

## Challenge written and built

- `Challenges/AnalysisBase/Convex/EkelandTemamComplements.lean` + `.json`: covers all 4 public theorems in `AnalysisBase.Convex.EkelandTemamComplements` (only Mathlib and `AnalysisBase.Spec.Convex.Basic` are needed; no definition outside `Spec/`/`Interface/` blocks any theorem).
- Built with `lake build Challenges.AnalysisBase.Convex.EkelandTemamComplements` (succeeded).

## Headline proved results with no note name in the packet

- None.

## Vacuity, fidelity, and notes

- No vacuous, false, or misformalized statements were found.
- In `Bishop-Phelps-Conical-Maximal.md`, noted that Proposition I.6.1 on p. 29 of Ekeland–Témam omits the nonemptiness hypothesis $S \ne \emptyset$ tacitly used in its proof, which Lean explicitly adds as `hS_ne : S.Nonempty`.
- Uses existing bibliography key `Ekeland`.
