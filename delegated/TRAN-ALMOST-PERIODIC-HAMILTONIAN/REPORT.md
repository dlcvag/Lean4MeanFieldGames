# Report: `TRAN-ALMOST-PERIODIC-HAMILTONIAN`

## Summary

Formalized Definition 5.3 (`def: almost periodic H`), the separable Hamiltonian lemma `H(y, p) = G(p) - V(y)`, and Example 5.4 (`H(y, p) = |p| - (2 - cos y - cos(√2 y))` in dimension `1`) from Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter-almostperiodic.tex`, lines 95–123), in `lean/PDEBase/HamiltonJacobi/AlmostPeriodicHamiltonian.lean` (namespace `PDEBase.HamiltonJacobi`), and documented all proposals in `docs/proposals/TRAN-ALMOST-PERIODIC-HAMILTONIAN.md`.

### Definitions and results stated and proved

1. **`translateInSpace`** and **`IsAlmostPeriodicInSpace`** (Definition 5.3, `chapter-almostperiodic.tex`, lines 95–102):
   `IsAlmostPeriodicInSpace H` states that for every `R > 0`, `H` restricts to a bounded uniformly continuous function `h : (ℝⁿ × closedBall 0 R) →ᵇ ℝ` whose set of space-translates `{translateInSpace h z | z ∈ ℝⁿ}` has compact closure in the uniform norm. Boundedness and uniform continuity on each `ℝⁿ × closedBall 0 R` are built into the definition so that the translates lie in `BUC(ℝⁿ × closedBall 0 R)`.
2. **`isAlmostPeriodicInSpace_iff_totallyBounded`**:
   Equivalence of `IsAlmostPeriodicInSpace H` with total boundedness of `Set.range (translateInSpace h)` for each `R > 0`.
3. **`isAlmostPeriodicInSpace_const_momentum_iff`**:
   For `V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ`, `IsAlmostPeriodicInSpace (fun y _ => V y) ↔ AnalysisBase.FunctionalAnalysis.IsAlmostPeriodic V`.
4. **`isAlmostPeriodicInSpace_sub`**:
   For continuous `G : ℝⁿ → ℝ` and almost periodic `V : ℝⁿ →ᵇ ℝ`, `IsAlmostPeriodicInSpace (fun y p => G p - V y)`.
5. **`example_quasiperiodic_isAlmostPeriodicInSpace`** and **`example_quasiperiodic_coercive`** (Example 5.4, `chapter-almostperiodic.tex`, lines 115–123; basic assumptions lines 105–113):
   In `EuclideanSpace ℝ (Fin 1)`, `H(y, p) = ‖p‖ - (2 - Real.cos (y 0) - Real.cos (Real.sqrt 2 * y 0))` is almost periodic in `y` and uniformly coercive (`lim_{|p| → ∞} (⨅ y, H(y, p)) = +∞`).

### What Mathlib and the library already had

- Reused `AnalysisBase.FunctionalAnalysis.AlmostPeriodic` (`IsAlmostPeriodic`, `translate`, `isAlmostPeriodic_iff_seq`, `IsAlmostPeriodic.add`, `isAlmostPeriodic_of_periodic_scale`).
- Note that `AnalysisBase.FunctionalAnalysis.translate` collides with `_root_.translate` when unqualified, so it is qualified in proofs.

### New definitions awaiting owner approval

- `PDEBase.HamiltonJacobi.translateInSpace`
- `PDEBase.HamiltonJacobi.IsAlmostPeriodicInSpace`

### Misprints / Uncertainties

- None found in Definition 5.3 or Example 5.4. Nothing left unproved.

## Verification

- `lake build PDEBase.HamiltonJacobi.AlmostPeriodicHamiltonian check_axioms`: succeeded with 0 errors and 0 style warnings.
- `lake exe check_axioms PDEBase.HamiltonJacobi.AlmostPeriodicHamiltonian`:
  `check_axioms: OK (85 declarations)`
- `python3 tools/mfg.py check`: exited 0:
  - `check_replay: OK (22670 declarations in 1027 modules), in 242 s`
  - `check_axioms: OK (17957 declarations)`
  - `coherence: 986 notes, 0 problems`
