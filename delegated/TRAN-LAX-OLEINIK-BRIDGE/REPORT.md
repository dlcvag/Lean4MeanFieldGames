# Report: `TRAN-LAX-OLEINIK-BRIDGE`

Branch: `work/TRAN-LAX-OLEINIK-BRIDGE`
Proposal: `docs/proposals/TRAN-LAX-OLEINIK-BRIDGE.md`

---

## 1. What Was Stated and Proved

All 6 results (11 public theorems, 0 new public definitions) were formalized and proved across the 4 permitted modules in namespace `PDEBase.Control`, with every `EuclideanSpace ℝ (Fin n)` written out in full and every helper kept `private`:

1. **`lean/PDEBase/Control/LaxOleinikViscosity.lean`** (341 lines) — Results 1 and 2:
   - `convexOn_hamOfTonelli`: `ConvexOn ℝ Set.univ (hamOfTonelli L y)` under `IsPeriodicTonelli L θ`.
   - `lagrangianOfHamiltonian_hamOfTonelli`: `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian (hamOfTonelli L) = L` (Tran, `chapter-weakkam.tex`, lines 24–31, in the `IsPeriodicTonelli L θ` convention).
   - `hamOfTonelli_superlinear`: uniform superlinearity of `hamOfTonelli L` in `p`.
   - `isPeriodicCoerciveHamiltonian_hamOfTonelli`: `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian (hamOfTonelli L)`.
   - `laxOleinikSemigroup_isViscositySolution`: for continuous `ℤⁿ`-periodic `u₀`, `(t, x) ↦ laxOleinikSemigroup L t u₀ x` solves `∂_t u + hamOfTonelli L x (Du) = 0` on `(0, ∞) × ℝⁿ` in the viscosity sense, equals `u₀` at `t = 0`, and is continuous and bounded on every strip `[0, T] × ℝⁿ` (`chapter-weakkam.tex`, lines 148–168; Theorem 2.25, `chapter2-HJ.tex`, lines 816–820).

2. **`lean/PDEBase/Control/LaxOleinikLipschitz.lean`** (300 lines) — Result 3:
   - `laxOleinikSemigroup_lipschitz`: space–time Lipschitz regularity on `[0, ∞) × ℝⁿ` when `u₀` is Lipschitz (`LipschitzWith K₀ u₀`) and `ℤⁿ`-periodic.
   - `laxOleinikSemigroup_unique_of_lipschitz`: uniqueness of space–time Lipschitz viscosity solutions of `∂_t w + hamOfTonelli L x (Dw) = 0` on `(0, T) × ℝⁿ` with initial datum `u₀` (`chapter-weakkam.tex`, line 176; `chapter-convextorus.tex`, line 670).

3. **`lean/PDEBase/Control/WeakKAM.lean`** (101 lines) — Result 4 (Tran, Theorem 7.5):
   - `laxOleinikSemigroup_of_isCellSolution`: every continuous `ℤⁿ`-periodic cell solution `v` of `IsCellSolution (hamOfTonelli L) 0 c v` satisfies `laxOleinikSemigroup L t v x + c * t = v x` for all `t ≥ 0` and `x ∈ ℝⁿ` (`chapter-weakkam.tex`, lines 207–214).
   - `exists_weakKAM_solution`: existence of continuous `ℤⁿ`-periodic `v` and real `c` (namely `effectiveHamiltonian (isPeriodicCoerciveHamiltonian_hamOfTonelli hL) 0`) solving `laxOleinikSemigroup L t v x + c * t = v x` (`chapter-weakkam.tex`, lines 196–214, label `thm: weak KAM theorem`).

4. **`lean/PDEBase/Control/BackwardCharacteristics.lean`** (815 lines) — Results 5 and 6:
   - `exists_laxOleinikSemigroup_minimizer`: for Lipschitz `ℤⁿ`-periodic `u₀`, `t > 0`, and `x ∈ ℝⁿ`, `laxOleinikSemigroup L t u₀ x` is attained by a `CauchyAdmissible L x t` velocity `ω` whose path `path x t ω` is `C¹` on `[0, t]` with `ω = derivWithin (path x t ω) (Set.Icc 0 t)` a.e. on `(0, t]` (`chapter-weakkam.tex`, lines 171–174; finding `TRAN-DEF-2-22-AC`).
   - `exists_backward_characteristic`: for every `p ∈ ℝⁿ`, continuous `ℤⁿ`-periodic cell solution `v` of `hamOfTonelli L y (p + Dv) = c` (forced to equal `H̄(p)` by `isCellConstant_unique`), and `x ∈ ℝⁿ`, existence of a backward calibrating curve `ξ ∈ C¹((-∞, 0]; ℝⁿ)` with `ξ 0 = x` satisfying `⟨p, ξ(t₁)⟩ + v(ξ(t₁)) - ⟨p, ξ(t₂)⟩ - v(ξ(t₂)) = ∫_{t₂}^{t₁} (L(ξ(t), ξ'(t)) + c)` for all `t₂ < t₁ ≤ 0` (Theorem 6.11, `chapter-convextorus.tex`, lines 645–697, label `thm: backward characteristics E-p`).

---

## 2. Existing Library Search

Running `python3 tools/mfg.py search --in project` for `laxOleinik`, `hamOfTonelli`, `cauchyValue`, and `IsCellSolution` on `main` showed that `laxOleinikSemigroup`, `cauchyValue`, `cauchyValue_isViscositySolution`, `hamOfTonelli`, `IsCellSolution`, `cauchy_unique_of_lipschitz`, `cauchy_space_lipschitz_of_time_lipschitz`, `viscosity_comparison_of_static_lipschitz_supersolution` / `_subsolution`, `exists_minimizer_initialCost_regularity`, and `minimizer_regularity` existed on `main`, while none of Results 1–6 (the bridge connecting `laxOleinikSemigroup` to `cauchyValue_isViscositySolution`, `laxOleinikSemigroup` Lipschitz/uniqueness, weak KAM, `CauchyAdmissible` minimizer attainment, or backward characteristics) existed in the library. Note that the private lemma `cauchyValue_lipschitz_close_to_init` in `LaxOleinikSemigroup.lean` was restated privately as `cauchyValue_lipschitz_close_to_init_local` in `LaxOleinikLipschitz.lean` without editing `LaxOleinikSemigroup.lean`.

No new public definitions were introduced.

---

## 3. Route Choices, Gaps Bridged, and Misprints

1. **Direction (`IsPeriodicTonelli L θ` vs. Hamiltonian assumptions):** Every result assumes `IsPeriodicTonelli L θ` and takes `H = hamOfTonelli L`, matching the existing control library; the converse derivation (`H` → `L`) is omitted.
2. **Lipschitz class in Result 3:** The book states uniqueness (`chapter-weakkam.tex`, line 176; `chapter-convextorus.tex`, line 670) without specifying a solution class or global Lipschitz structure `con:H-Lip`. Because `hamOfTonelli L` grows quadratically in `p`, `cauchy_unique_of_lipschitz` requires Lipschitz initial data `u₀` and viscosity solutions Lipschitz in space and time; Result 3 makes both hypotheses explicit.
3. **Comparison form in Result 4:** `laxOleinikSemigroup_of_isCellSolution` proves `laxOleinikSemigroup L t v x + c * t = v x` directly via `viscosity_comparison_of_static_lipschitz_supersolution` and `viscosity_comparison_of_static_lipschitz_subsolution` (comparing the viscosity solution `(t, x) ↦ T_t⁻ v x` against the separated cell solution `(t, x) ↦ v x - c t`), realizing the uniqueness step in the book's proof of Theorem 7.5 in comparison form.
4. **`C¹` junction gap in Theorem 6.11 (`chapter-convextorus.tex`, line 687):** The book splices unit-time minimizers on `[-(k + 1), -k]` and states "It is clear that `ξ` is `C¹`", without proving that the one-sided derivatives match at `-k`. We bridged this gap by proving that the concatenation of two consecutive unit-time minimizers forms an `IsActionMinimizer` on `[0, 2]` (against competitors using `T_2⁻ v = v - 2c` from Result 4(a)), and applying `minimizer_regularity` (`MinimizerRegularity.lean`) to obtain `C²` regularity across `-k`.
5. **Misprint (`chapter-convextorus.tex`, line 690):** In the proof of Theorem 6.11, line 690 integrates `L(ξ(r), ξ'(r))` over `r ∈ [s, 1]`, where `L(η(r), η'(r))` over `[s, 1]` (or `ξ` over `[-k + s, -k + 1]`) is meant. Our formalization uses `ξ` over `[-k + s, -k + 1]`.

---

## 4. Verification

All edits were checked after the final source edit:

- `python3 tools/mfg.py fix` → exited `0` (`Nothing to fix.`).
- `python3 tools/mfg.py with-slot --purpose "build TRAN-LAX-OLEINIK-BRIDGE and check axioms" -- sh -c 'lake build PDEBase.Control.LaxOleinikViscosity PDEBase.Control.LaxOleinikLipschitz PDEBase.Control.WeakKAM PDEBase.Control.BackwardCharacteristics check_axioms && lake exe check_axioms PDEBase.Control.LaxOleinikViscosity PDEBase.Control.LaxOleinikLipschitz PDEBase.Control.WeakKAM PDEBase.Control.BackwardCharacteristics'` → exited `0` (`Build completed successfully (9128 jobs).`, `check_axioms: OK (1290 declarations)`).
- `python3 tools/mfg.py preflight` → exited `0` (`Pre-flight: no problems found.`).
- File lengths: 341 (`LaxOleinikViscosity.lean`), 300 (`LaxOleinikLipschitz.lean`), 101 (`WeakKAM.lean`), 815 (`BackwardCharacteristics.lean`), all under 1,000 lines and ≤ 100 columns.
