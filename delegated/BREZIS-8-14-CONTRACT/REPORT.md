# Report: BREZIS-8-14-CONTRACT

## Notes and challenges written

### Vault notes (`vault/AnalysisBase/Sobolev/`)
All four proposed notes were written, all without a `challenge` field because every theorem in `lean/AnalysisBase/Sobolev/IntervalDual.lean` depends on definitions outside `Spec/` and `Interface/`:
- `Interval-Sobolev-Spaces.md` (`definition`, covering `IntervalJet`, `intervalSobolevGraph`, `intervalSobolevZero`, and their characterization/closedness/completeness lemmas)
- `Interval-Sobolev-Zero-Dual.md` (`theorem`, `intervalSobolevZero_strongDual_representation`, `existsUnique_intervalSobolevZero_functional`)
- `Interval-Sobolev-Zero-Dual-Bounded.md` (`theorem`, `intervalSobolevZero_strongDual_representation_bounded`)
- `Interval-Sobolev-Dual.md` (`theorem`, `intervalSobolevGraph_strongDual_representation`, `existsUnique_intervalSobolevGraph_functional`)

### Challenge files
- **None created.** `Challenges/AnalysisBase/Sobolev/IntervalDual.{lean,json}` was not created because every public theorem/instance in `lean/AnalysisBase/Sobolev/IntervalDual.lean` references definitions outside `Spec/` and `Interface/` (and `tools/lean/CheckChallenge.lean` rejects empty `theorem_names`).

## Definitions blocking challenges

Three public definitions in `lean/AnalysisBase/Sobolev/IntervalDual.lean` live outside `Spec/` and `Interface/`:
1. `AnalysisBase.Sobolev.IntervalJet`
2. `AnalysisBase.Sobolev.intervalSobolevGraph`
3. `AnalysisBase.Sobolev.intervalSobolevZero`

These block every theorem in the module (`mem_intervalSobolevGraph_iff`, `isClosed_intervalSobolevGraph`, `instCompleteSpaceIntervalSobolevGraph`, `isClosed_intervalSobolevZero`, `instCompleteSpaceIntervalSobolevZero`, `intervalSobolevZero_le_intervalSobolevGraph`, `mem_intervalSobolevZero_Ioo_iff`, `intervalSobolevZero_strongDual_representation`, `existsUnique_intervalSobolevZero_functional`, `intervalSobolevZero_strongDual_representation_bounded`, `intervalSobolevGraph_strongDual_representation`, `existsUnique_intervalSobolevGraph_functional`). Moving these definitions into `Spec/` (or unifying them with `AnalysisBase.Sobolev.Interval.W1p` in `Spec/`) will enable the challenge.

## Results left out / unlisted headline results / build verification

- **Results left out from notes:** None. All four proposed notes were written and cover all public declarations in `lean/AnalysisBase/Sobolev/IntervalDual.lean`.
- **Unlisted headline results:** None.
- **Challenge modules built:** None (no challenge module was created).

## Vacuity, fidelity, and uncertainties

- **Vacuity:** None of the definitions or theorems are vacuous:
  - All hypotheses are satisfiable (e.g., $I = (0, 1)$, $p = 2$, $F = 0$).
  - Every representation theorem explicitly asserts `Integrable` for `f₀ * v` and `f₁ * v'` on `volume.restrict I`, preventing default-zero Bochner integrals.
  - `intervalSobolevZero_strongDual_representation_bounded` states the gradient-dual norm identity via `IsLeast` rather than `sSup`, avoiding empty-set/unbounded `sSup` junk values.
- **Fidelity differences from Brezis (2011), §8.3, Proposition 8.14 and Remark 21 (pp. 219–220):**
  - The bounded-interval $f_0 = 0$ clause explicitly states the dual norm with respect to the gradient norm `‖v'‖_{L^p}` (not the sum norm `‖v‖_{L^p} + ‖v'‖_{L^p}`), matching Brezis's proof via Poincaré's inequality.
  - Note: `IntervalDual.lean` introduces `IntervalJet`, `intervalSobolevGraph`, and `intervalSobolevZero` in `AnalysisBase.Sobolev`, duplicating the `W1p` graph carrier of `AnalysisBase.Sobolev.Interval.W1p` in `IntervalBanach.lean`; unifying them when promoting to `Spec/` is recommended.
- **Uncertainties:** None.
