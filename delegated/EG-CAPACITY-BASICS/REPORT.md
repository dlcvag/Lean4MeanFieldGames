# Report: EG-CAPACITY-BASICS

## Summary

Defined the homogeneous Sobolev space $K^p(\mathbb{R}^n)$ and $p$-capacity $\operatorname{Cap}_p$
for $1 \le p < n$ following Evans–Gariepy (`evansgariepy2015`), Section 4.7.1 (printed pp. 170–175),
and proved all requested results — including Theorem 4.13 (all three parts), Theorem 4.14 (outer
measure), and Theorem 4.15(i)–(iv) (outer regularity, scaling, affine-isometry / translation
invariance, and capacity of balls) — with zero `sorry`s.

## Files Created

1. `lean/AnalysisBase/Sobolev/CapacitySpace.lean`:
   - `HasWeakGradient`, `InCapacitySpace` (Definition 4.9, p. 171).
   - `inCapacitySpace_gagliardo_nirenberg` (Theorem 4.12(ii), p. 172).
   - `inCapacitySpace_max`, `inCapacitySpace_min` (Theorem 4.13(i), p. 172).
   - `inCapacitySpace_min_const` (Theorem 4.13(ii), p. 173).
   - `inCapacitySpace_iSup` (Theorem 4.13(iii), p. 173).
2. `lean/AnalysisBase/Sobolev/Capacity.lean`:
   - `pCapacity` (Definition 4.10, p. 171), `pCapacityOuterMeasure` and
     `pCapacityOuterMeasure_apply` (Theorem 4.14, p. 174).
   - `pCapacity_empty`, `pCapacity_mono` (Remark (iii), p. 171), `pCapacity_iUnion_le`
     (Theorem 4.14, p. 174).
   - `pCapacity_eq_iInf_isOpen` (Theorem 4.15(i), p. 175).
   - `pCapacity_smul` (Theorem 4.15(ii), p. 175).
   - `pCapacity_affineIsometry`, `pCapacity_vadd` (Theorem 4.15(iii), p. 175).
   - `pCapacity_ball`, `pCapacity_closedBall` (Theorem 4.15(iv), p. 175).
3. `docs/proposals/EG-CAPACITY-BASICS.md`: proposed note names, statements, and exact Lean
   signatures.

## New Definitions Requiring Owner Approval

- `AnalysisBase.Sobolev.HasWeakGradient` (`lean/AnalysisBase/Sobolev/CapacitySpace.lean`)
- `AnalysisBase.Sobolev.InCapacitySpace` (`lean/AnalysisBase/Sobolev/CapacitySpace.lean`)
- `AnalysisBase.Sobolev.pCapacity` (`lean/AnalysisBase/Sobolev/Capacity.lean`)
- `AnalysisBase.Sobolev.pCapacityOuterMeasure` (`lean/AnalysisBase/Sobolev/Capacity.lean`)

Note on design: `InCapacitySpace p f g` carries the weak gradient `g` explicitly (matching the
library's whole-space weak-derivative convention in `SobolevLines.lean` and `LipschitzWeak.lean`)
so `pCapacity` takes the infimum over pairs `(f, g)` without requiring a global choice function.
`Capacity.lean` imports `CapacitySpace.lean` because Theorem 4.14 (countable subadditivity) depends
directly on Theorem 4.13(ii)–(iii).

## Reuse of Existing Library & Mathlib

- Search confirmed neither Mathlib nor `lean/` had Sobolev capacity or $K^p$.
- Reused `AnalysisBase.Sobolev.gagliardo_nirenberg_sobolev_c1` (`SobolevInequalitiesC1.lean`),
  `AnalysisBase.Sobolev.sobolev_restricted_to_lines` (`SobolevLines.lean`),
  `AnalysisBase.Lp.mollifier_tendsto_lp` (`Mollification.lean`), and
  `AnalysisBase.Lp.exists_representer_of_sigmaFinite` (`DualitySigmaFinite.lean`, for the
  weighted $L^1(h\,dx)^* = L^\infty(h\,dx)$ step of Theorem 4.13(iii), which works uniformly for
  all $1 \le p < n$ including $p = 1$).
- Reused Mathlib's `Measure.map_addHaar_smul`, `Measure.integral_comp_inv_smul`,
  `AffineIsometryEquiv`, `LinearIsometryEquiv.measurePreserving`, and
  `LipschitzWith.comp_absolutelyContinuousOnInterval`.

## What Is Left

None of the requested items are left undone. The remaining parts of Theorem 4.15 — (v) Hausdorff
measure bound, (vi) Lebesgue measure bound, (vii) strong subadditivity, (viii)–(ix) continuity
along increasing/compact-decreasing sequences — were not requested in this task.

## Verification

- `lake build AnalysisBase.Sobolev.Capacity check_axioms`: succeeded cleanly.
- `lake exe check_axioms AnalysisBase.Sobolev.CapacitySpace AnalysisBase.Sobolev.Capacity`:
  `OK (263 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11310 declarations in 471 modules)`,
  `check_axioms: OK (10471 declarations)`, `coherence: 462 notes, 0 problems`).
