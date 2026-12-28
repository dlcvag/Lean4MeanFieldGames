# Report: `TRAN-HBAR-FLAT-PARTS`

Formalization of Section 4.4.2 ("Flat parts of `H̄`") of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter-periodic.tex`): Definition 4.22 (lines 1238–1242), Theorem 4.23 (`thm: flat part H bar`, statement lines 1253–1258, proof lines 1266–1304), and Example 4.25 (lines 1348–1366).

**Files created (only the three allowed files):**
- `docs/proposals/TRAN-HBAR-FLAT-PARTS.md`
- `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianFlatParts.lean`
- `delegated/TRAN-HBAR-FLAT-PARTS/REPORT.md`

---

## 1. What was stated and proved

All three items from `TASK.md` were stated in `docs/proposals/TRAN-HBAR-FLAT-PARTS.md` and proved in `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianFlatParts.lean` (664 lines, 7 public declarations):

1. `HasFlatPartAtMin` and `hasFlatPartAtMin_iff_of_isMinOn` (proposed note: `Effective-Hamiltonian-Flat-Part-Def`, Definition 4.22): defines a flat part at the minimum as `(interior {p | IsMinOn f Set.univ p}).Nonempty` and proves equivalence with `(interior {p | f p = f p₀}).Nonempty` whenever `IsMinOn f Set.univ p₀`.
2. `effectiveHamiltonian_half_sq_sub_eq_zero_near_zero` and `hasFlatPartAtMin_effectiveHamiltonian_half_sq_sub` (proposed note: `Effective-Hamiltonian-Flat-Part-Trapped`, Theorem 4.23): for `H(y, p) = ½ |p|² - V(y)` with `V` continuous, `ℤⁿ`-periodic, `0 ≤ V`, `V y₀ = 0`, and every zero of `V` in `[0, 1]ⁿ` lying in `(0, 1)ⁿ`, proves `∃ r > 0, ∀ p, ‖p‖ < r → effectiveHamiltonian hH p = 0`, and deduces `HasFlatPartAtMin (effectiveHamiltonian hH)`.
3. `effectiveHamiltonian_half_sq_sub_fst`, `not_hasFlatPartAtMin_half_sq_sub_fst`, and `not_trap_half_sq_sub_fst` (proposed note: `Effective-Hamiltonian-No-Flat-Part-Channel`, Example 4.25): proves `H̄(p₁, p₂) = K̄(p₁) + ½ p₂²` for `V(y₁, y₂) = V₀(y₁)`, proves `¬ HasFlatPartAtMin (effectiveHamiltonian hH)` whenever `V₀` is continuous with `0 ≤ V₀` and `V₀ t₀ = 0`, and records the 3-line check that `htrap` fails at `(1/2, 0)` when `V₀ (1/2) = 0`.

---

## 2. What Mathlib and the library already had

- **From the library:**
  - `effectiveHamiltonian_half_sq_sub` and `effectiveHamiltonian_le_of_contDiff` (`lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianConvex.lean`), providing Lemma 4.21 (`H̄(0) = 0`, `0 ≤ H̄`) and the `C¹` periodic test-function upper bound half of Theorem 4.13.
  - `isCompact_cellCube` and `isCellConstant_effectiveHamiltonian` (`CellProblem.lean`, `CellProblemExistence.lean`).
  - `contDiff_latticeSum`, `latticeSum_periodic`, `fderiv_latticeSum_on_cell`, `openUnitCell` (`lean/AnalysisBase/Sobolev/CylinderPeriodicExtension.lean`), used to construct the `C¹` `ℤⁿ`-periodic test function from a cell-supported function on `(0, 1)ⁿ`.
  - Private helpers `gradient_periodic` and `continuous_gradient` from `EffectiveHamiltonianConvex.lean:275–287` were restated privately in `EffectiveHamiltonianFlatParts.lean` without editing `EffectiveHamiltonianConvex.lean`.
- **From Mathlib (including minimizer search):**
  - `IsCompact.exists_cthickening_subset_open`, `Metric.self_subset_thickening`, `Metric.isOpen_thickening`, `Metric.closure_thickening_subset_cthickening`, `Metric.cthickening_subset_thickening'`, `Metric.thickening_subset_thickening` (`Topology/MetricSpace/Thickening.lean`).
  - `exists_contDiff_support_eq_eq_one_iff` (`Geometry/Manifold/PartitionOfUnity.lean:788`), giving the `[0, 1]`-valued `C¹` cutoff `χ`.
  - `IsMinOn` and `isMinOn_univ_iff` (`Order/Filter/Extr.lean:132`). Note: we searched Mathlib for `argmin`; `Function.argmin` / `Function.argminOn` (`Order/WellFounded.lean`) require a well-founded order (`wellFounded_lt`) and return a single element, not the set of all minimizers on `ℝⁿ`, so `{p | IsMinOn f Set.univ p}` is the right Mathlib notion here.

---

## 3. What is left

Nothing from `TASK.md` was left out (items 1, 2, and 3, including the optional `not_trap_half_sq_sub_fst` check, are all complete). Theorem 4.26 is outside scope as noted in `TASK.md`.

---

## 4. New definitions needing owner approval

- **`PDEBase.HamiltonJacobi.HasFlatPartAtMin`** (defined in `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianFlatParts.lean`, not under `Spec/`): defines a flat part at the minimum for `f : EuclideanSpace ℝ (Fin n) → ℝ` as `(interior {p | IsMinOn f Set.univ p}).Nonempty`.

---

## 5. Signature change from `TASK.md` (`Ṽ` → `V₀`), proof adherence, and Example 4.25 route

- **Binder rename `{Ṽ : ℝ → ℝ}` → `{V₀ : ℝ → ℝ}` in Example 4.25:** `TASK.md` proposed `{Ṽ : ℝ → ℝ}` (`U+1E7C`, Latin capital letter V with tilde) in the three Example 4.25 signatures. Lean 4's lexer rejects `U+1E7C` as an identifier character (`expected token`). Per `TASK.md`'s instruction ("if one is wrong or awkward, change it before proving, and say why in the report"), we renamed the binder to `V₀` (and `hṼ` → `hV₀`, `hṼnn` → `hV₀nn`) in both `docs/proposals/TRAN-HBAR-FLAT-PARTS.md` and `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianFlatParts.lean`, keeping the two identical byte-for-byte.
- **Theorem 4.23 proof adherence:** Followed the book's proof (`chapter-periodic.tex`, lines 1266–1304) step by step: Lemma 4.21 gives the lower bound; thickening the compact zero set `K₀ ⊆ openUnitCell n` gives `K₀ ⊆ U₁ ⊆ closure U₁ ⊆ U₂ ⊆ closure U₂ ⊆ openUnitCell n`; compactness gives `ε₀ > 0` on `cellCube n \ U₁`; the cutoff `χ` and `CylinderPeriodicExtension.latticeSum` construct the smooth periodic test function `φ` equal to `-⟪p, y⟫` modulo constants on `U₁` and `0` outside `U₂` on `euclideanCell n`; and `effectiveHamiltonian_le_of_contDiff` finishes the upper bound `H̄(p) ≤ 0` for `‖p‖ < r`. Notice `htrap` over `[0, 1]ⁿ` is equivalent to compact containment `{V = 0} ⊂⊂ (0, 1)ⁿ` because `K₀` is closed and bounded.
- **Route used for the formula of Example 4.25 (`effectiveHamiltonian_half_sq_sub_fst`):** The book states `H̄(p₁, p₂) = K̄(p₁) + ½ p₂²` with no proof ("it is clear", line 1361). Here we prove it by lifting a continuous `1`-periodic viscosity cell solution `w` of the 1D cell problem for `K` at `EuclideanSpace.single 0 (p 0)` (from `isCellConstant_effectiveHamiltonian`) to `v(y) = w(EuclideanSpace.single 0 (y 0))` on `ℝ²`. Four private Fréchet differential helpers (`isSupergradient_lift2_snd_eq_zero`, `isSupergradient_lift2_fst`, `isSubgradient_lift2_snd_eq_zero`, `isSubgradient_lift2_fst`) show that every super- or subgradient `q` of `v` has `q 1 = 0` and projects to `EuclideanSpace.single 0 (q 0)` in the super-/subdifferential of `w`, making `v` a continuous periodic viscosity solution of the 2D cell problem at `K̄(single 0 (p 0)) + ½ p 1 ^ 2`. Uniqueness of the cell constant (`effectiveHamiltonian_eq_of_isCellConstant`) yields the identity. As noted in `TASK.md`, our Example 4.25 statements are slightly more general than the book's `{Ṽ = 0} = {1/2}`, requiring only `0 ≤ V₀` and `V₀ t₀ = 0`.

---

## 6. Misprints

No new misprints were found in `chapter-periodic.tex`, lines 1238–1366 (noting only the standard PDE abuse of reusing the generic symbol `C` in lines 1287 and 1295–1298 of the proof).

---

## 7. Uncertainties

- `HasFlatPartAtMin` is stated for any function `f : EuclideanSpace ℝ (Fin n) → ℝ` rather than specialized to `effectiveHamiltonian hH`; this seems cleaner and matches `hasFlatPartAtMin_iff_of_isMinOn`, while remaining easy to specialize if preferred.
- The helper corollary `not_trap_half_sq_sub_fst` is grouped under the `Effective-Hamiltonian-No-Flat-Part-Channel` proposal note alongside `effectiveHamiltonian_half_sq_sub_fst` and `not_hasFlatPartAtMin_half_sq_sub_fst`.

---

## 8. Verification

- **Branch:** `work/TRAN-HBAR-FLAT-PARTS`
- **`python3 tools/mfg.py fix --dry-run`:** `Nothing to fix.`
- **`python3 tools/mfg.py preflight`:** `Pre-flight: no problems found.`
- **`python3 tools/mfg.py with-slot --light --purpose "Build EffectiveHamiltonianFlatParts and check_axioms" -- sh -c 'lake build PDEBase.HamiltonJacobi.EffectiveHamiltonianFlatParts check_axioms && lake exe check_axioms PDEBase.HamiltonJacobi.EffectiveHamiltonianFlatParts'`:**
  - `Build completed successfully (9100 jobs).` (zero errors; zero lint/deprecation warnings on `EffectiveHamiltonianFlatParts.lean`, only the repo-wide Mathlib `consider adding module` notice).
  - `check_axioms: OK (935 declarations)`.
- **Proposal vs. Lean check:** all 3 Lean blocks (7 declarations) in `docs/proposals/TRAN-HBAR-FLAT-PARTS.md` match `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianFlatParts.lean` verbatim byte-for-byte; zero forbidden tokens; 664 lines, max column 99.
