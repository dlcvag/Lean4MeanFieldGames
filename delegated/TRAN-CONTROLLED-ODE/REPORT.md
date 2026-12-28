# Report: `TRAN-CONTROLLED-ODE`

## Summary

Formalized Lemma 2.2 (`chapter2-HJ.tex`, lines 76–86; proof at lines 91–106) from Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, in the setting of Section 2.1
(`chapter2-HJ.tex`, lines 44–72), in `lean/PDEBase/Control/ControlledODE.lean`, together with its
proposal in `docs/proposals/TRAN-CONTROLLED-ODE.md`.

## Files Created

- `docs/proposals/TRAN-CONTROLLED-ODE.md`: proposed note names, readable statements, and exact
  Lean signatures.
- `lean/PDEBase/Control/ControlledODE.lean` (namespace `PDEBase.Control`):
  - `intervalIntegrable_controlled_rhs`: shows that Tran's Section 2.1 hypotheses (`V` a compact
    metric space with Borel σ-algebra, `b` continuous and bounded by `C`, `v` measurable, `y`
    continuous on `[0, ∞)`) imply `IntervalIntegrable (fun τ => b (y τ) (v τ)) volume 0 t` for
    all `t ≥ 0`.
  - `controlledODE_lipschitz_time`: Lemma 2.2(a), `‖y t - y s‖ ≤ C * |t - s|` for all `t, s ≥ 0`.
  - `controlledODE_gronwall_initial`: Lemma 2.2(b), `‖yx t - yz t‖ ≤ Real.exp (C * t) * ‖x - z‖`
    for all `t ≥ 0`.
  - `controlledODE_unique`: uniqueness corollary of Lemma 2.2(b) when `x = z`.

## Existing Library / Mathlib Reuse

- Reused `AnalysisBase.TimeSpaces.gronwall_integral_le`
  (`lean/AnalysisBase/TimeSpaces/CauchyLipschitz.lean`, line 38), which already proves the
  integral form of Grönwall's inequality for continuous functions on `[a, b]`.
- Checked `Mathlib/Analysis/ODE/Gronwall.lean` (its ODE trajectory lemmas require pointwise
  derivatives) and `Mathlib/Analysis/ODE/PicardLindelof.lean` (which requires the vector field to
  be continuous in time at every `x`, not merely measurable in time).

## Existence of Controlled Trajectories (Left Out as Instructed)

- As noted in `TASK.md`, Mathlib's Picard–Lindelöf theorem does not cover Carathéodory
  (measurable-in-time) right-hand sides. Accordingly, global existence of a trajectory for an
  arbitrary measurable control `v` is left out and stays a hypothesis for downstream results;
  uniqueness is proved in `controlledODE_unique`.

## Proof Fidelity, Definitions, and Misprints

- Both parts (a) and (b) follow Tran's proofs verbatim (`chapter2-HJ.tex`, lines 92–106), using
  the integral form of the ODE directly so no pointwise differentiability of `y` is needed.
- No new public definitions were introduced.
- No misprints were found in Section 2.1 or Lemma 2.2 (`chapter2-HJ.tex`, lines 44–106).

## Verification

- `lake build PDEBase.Control.ControlledODE check_axioms`: succeeded with zero warnings (besides
  the standard `import Mathlib` module-system notice).
- `lake exe check_axioms PDEBase.Control.ControlledODE`:
  `check_axioms: OK (26 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK`, `check_axioms: OK`,
  `coherence: 686 notes, 0 problems`).
