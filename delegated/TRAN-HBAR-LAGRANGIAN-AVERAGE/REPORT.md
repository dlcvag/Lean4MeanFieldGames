# Report: TRAN-HBAR-LAGRANGIAN-AVERAGE

Branch: `work/TRAN-HBAR-LAGRANGIAN-AVERAGE`

## What Was Stated and Proved

Wrote the proof-first proposal `docs/proposals/TRAN-HBAR-LAGRANGIAN-AVERAGE.md` (with all five
proposed notes and verbatim theorem signatures) and formalized all five items (seven public
theorems) across three Lean modules with zero `sorry`, zero extra axioms, and `private` helpers only:

1. **Item 1 (`PDEBase.Control.CauchyValueZeroDataLipschitz`, 343 lines, max 99 columns):**
   - `PDEBase.Control.cauchyValue_zeroData_lipschitz`: under continuity, lower bound `cL ≤ L z v`,
     and upper bound `‖v‖ ≤ 1 → L z v ≤ M`, `cauchyValue L (fun _ => 0) x t` satisfies global
     growth `|u(x, t)| ≤ K * t` (`t ≥ 0`), time-Lipschitz `|u(x, t) - u(x, s)| ≤ K * |t - s|`,
     and space-Lipschitz `|u(x, t) - u(y, t)| ≤ K * ‖x - y‖`.
   - `PDEBase.Control.cauchyValue_zeroData_continuousOn_isBounded`: joint continuity and boundedness
     of `(t, x) ↦ cauchyValue L (fun _ => 0) x t` on `Set.Icc 0 T ×ˢ Set.univ` for every `T : ℝ`.

2. **Item 2 (`PDEBase.HamiltonJacobi.EffectiveHamiltonianLagrangian`):**
   - `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_shift`: for convex superlinear `H y`,
     `lagrangianOfHamiltonian (fun z q => H z (p + q)) y v = lagrangianOfHamiltonian H y v - ⟪p, v⟫`.
   - `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.uniform_superlinear_of_superlinear`:
     for continuous `ℤⁿ`-periodic `H` convex and superlinear in `p` at every `y`, superlinearity is
     uniform in `y`.
   - Privately (`shifted_hamiltonian_bdd`, `shifted_hamiltonian_uc`,
     `shifted_hamiltonian_uniform_superlinear`, `shifted_lagrangian_props`): established all
     hypotheses of `cauchyValue_isViscositySolution` for `fun z q => H z (p + q)` and the
     hypotheses of item 1 for `fun z v => lagrangianOfHamiltonian H z v - ⟪p, v⟫`.

3. **Item 3 (`PDEBase.HamiltonJacobi.EffectiveHamiltonianLagrangian`, Theorem 4.16 value-function form):**
   - `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.tendstoUniformly_neg_cauchyValue_div`:
     `-cauchyValue (fun z v => lagrangianOfHamiltonian H z v - ⟪p, v⟫) 0 y t / t → effectiveHamiltonian hH p`
     uniformly in `y` as `t → ∞`.

4. **Item 4 (`PDEBase.HamiltonJacobi.EffectiveHamiltonianLagrangian`, Theorem 4.16 supremum form, 573 lines, max 100 columns):**
   - `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.tendstoUniformly_sSup_lagrangian_average`:
     uniform convergence in `y` as `t → ∞` of
     `sSup {r | ∃ ω, CauchyAdmissible (lagrangianOfHamiltonian H) y t ω ∧ r = (1 / t) * ∫₀ᵗ (⟪p, ω s⟫ - L(path y t ω s, ω s))}`
     to `effectiveHamiltonian hH p`.

5. **Item 5 (`PDEBase.HamiltonJacobi.EffectiveHamiltonianNoFlatPart`, Theorem 4.26, 321 lines, max 100 columns):**
   - `PDEBase.HamiltonJacobi.effectiveHamiltonian_half_sq_sub_no_flat_part`: for
     `H(y, p) = ½‖p‖² - V(y)` satisfying `IsPeriodicCoerciveHamiltonian` with continuous `V ≥ 0`
     and a unit-speed `C¹` curve `ξ : [0, ∞) → ℝⁿ` in `{V = 0}` with `(τ m)⁻¹ • ξ (τ m) → p₀ ≠ 0`,
     `(∀ lam > 0, 0 < effectiveHamiltonian hH (lam • p₀))` and
     `interior {p | effectiveHamiltonian hH p = 0} = ∅`. Because `HasFlatPartAtMin` (`TRAN-HBAR-FLAT-PARTS`)
     is not on `main`, emptiness of the interior of the zero/minimum set is stated directly.

## What Mathlib and the Library Already Had

- Search verified that `LaxOleinikSemigroup.lean` proves Lipschitz estimates only under the stronger
  `IsPeriodicTonelli` hypotheses and does not cover item 1's general continuity and unit-ball upper
  bound setting.
- Used directly from the library: `CauchyValue.lean` (`cauchyAdmissible_zero`, `cauchyValue_bddBelow`,
  `cauchyValue_le_action`, `cauchyValue_zero`, `cauchyAction_concat`), `LagrangianOfHamiltonian.lean`
  (`lagrangianOfHamiltonian_eq_iSup`, `lagrangianOfHamiltonian_bounded_on_ball`,
  `lagrangianOfHamiltonian_uniformContinuousOn_ball`), `HopfLax.lean` (`Superlinear.exists_bound`),
  `CauchyValueViscosity.lean` (`cauchyValue_isViscositySolution`), `CellProblem.lean` (`cellCube`,
  `isCompact_cellCube`, `exists_cellCube_shift`, `bounded_of_periodic_fst`),
  `EffectiveHamiltonianLargeTime.lean` (`tendstoUniformly_effectiveHamiltonian`),
  `EffectiveHamiltonianConvex.lean` (`convexOn_effectiveHamiltonian`, `effectiveHamiltonian_neg`,
  `effectiveHamiltonian_half_sq_sub`), and `MechanicalHamiltonian.lean`
  (`lagrangianOfHamiltonian_mechanical`).
- Used from Mathlib: `intervalIntegral.integral_comp_add_right`, `IntervalIntegrable.comp_add_right_iff`,
  `generalized_tube_lemma`, `isCompact_sphere`, `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le`,
  `ContinuousLinearMap.intervalIntegral_comp_comm`, `tendstoUniformly_congr`, and
  `Convex.combo_interior_self_mem_interior`.

## Proof Routes Used

- **Book proofs followed:**
  - Theorem 4.16 (`tendstoUniformly_neg_cauchyValue_div` and `tendstoUniformly_sSup_lagrangian_average`)
    follows `chapter-periodic.tex` lines 1034–1047 directly: applies Theorem 2.25 to the shifted
    Hamiltonian `H(y, p + ·)` with zero initial data, feeds that solution into Theorem 4.12, and
    equates the negated infimal action over `t` with the `sSup` over `CauchyAdmissible` velocities.
  - Theorem 4.26, first conjunct, follows `chapter-periodic.tex` lines 1386–1406 using the rescaled
    test curve `γ(s) = ξ(α s)` (`α = λ‖p₀‖²`), evaluated in the value-function form of Theorem 4.16
    (`tendstoUniformly_neg_cauchyValue_div` + `cauchyValue_le_action`).
- **Routes for implicit steps (no printed proof in book):**
  - Item 1 (`cauchyValue_zeroData_lipschitz`): concatenation with constant `0` velocity for upper
    time increment (`M * h`), time-shifted velocity `ω (· + h)` for lower time increment (`-cL * h`),
    concatenation with constant unit velocity `(x - y) / ‖x - y‖` on `[t - δ, t]` when `‖x - y‖ ≤ t`
    and direct growth bound when `‖x - y‖ > t`. Joint continuity and `[0, T] × ℝⁿ` boundedness follow
    from the global Lipschitz constant and linear growth.
  - Item 2(a) (`lagrangianOfHamiltonian_shift`): rewrites both sides via `lagrangianOfHamiltonian_eq_iSup`
    and reindexes `q ↦ q ± p`.
  - Item 2(b) (`uniform_superlinear_of_superlinear`): chooses `R_y ≥ 1` per `y` giving slope at least
    `K₁ + B + 1` where `B` bounds `|H(·, 0)|`, covers `cellCube n` by finitely many open neighborhoods
    where `H(z, q) - H(z, 0) > K₁ * R_y` on the sphere `‖q‖ = R_y` (using `generalized_tube_lemma`
    and `isCompact_sphere`), and lifts via ray convexity and `ℤⁿ`-periodicity.
  - Item 2(c): private boundedness, uniform continuity (`uniformContinuousOn_ball`), and uniform
    superlinearity of the shifted Hamiltonian; continuity of `L'` via `lagrangianOfHamiltonian_uniformContinuousOn_ball`
    on balls, unit-ball upper bound via `lagrangianOfHamiltonian_bounded_on_ball`, and global lower
    bound `-sup_z |H(z, p)|` at `q = 0`.
  - Item 5, second conjunct (`interior {H̄ = 0} = ∅`): closes the gap omitted at the end of Tran's
    proof using Lemma 4.21 (`H̄ ≥ 0 = H̄(0)`), Theorem 4.14 (convexity of `{H̄ = 0}`), and Theorem 4.18
    (symmetry `H̄(-q) = H̄(q)`), showing via `Convex.combo_interior_self_mem_interior` that nonempty
    interior forces `0 ∈ interior {H̄ = 0}`, contradicting `H̄(λ p₀) > 0` for small `λ > 0`.

## Misprints, New Definitions, What Is Left, and Open Notes

- **Misprints / imprecisions:** Inventory row 4.16 notes that `chapter-periodic.tex` lines 1023–1030
  omits the admissible path class and endpoint condition; following the proof (line 1044) and finding
  `TRAN-DEF-2-22-AC`, the formalization uses absolutely continuous lifts in `ℝⁿ` ending at `y` at
  time `t` (`CauchyAdmissible`). No new typographical misprint was found in `chapter-periodic.tex`
  lines 1023–1047 or 1370–1406.
- **New definitions:** `none`.
- **What is left:** `none`.
- **What I am unsure of:** `none`.

## Verification

- `python3 tools/mfg.py fix --dry-run` -> `Nothing to fix.`
- `python3 tools/mfg.py preflight` -> `Pre-flight: no problems found.`
- Build via `with-slot`:
  `lake build PDEBase.Control.CauchyValueZeroDataLipschitz PDEBase.HamiltonJacobi.EffectiveHamiltonianLagrangian PDEBase.HamiltonJacobi.EffectiveHamiltonianNoFlatPart check_axioms`
  -> `Build completed successfully (9106 jobs).` Zero errors; only the repository-wide
  `consider adding module` notices on `Mathlib`-importing files.
- Axiom checks:
  - `lake exe check_axioms PDEBase.Control.CauchyValueZeroDataLipschitz` -> `check_axioms: OK (84 declarations)`
  - `lake exe check_axioms PDEBase.HamiltonJacobi.EffectiveHamiltonianLagrangian` -> `check_axioms: OK (807 declarations)`
  - `lake exe check_axioms PDEBase.HamiltonJacobi.EffectiveHamiltonianNoFlatPart` -> `check_axioms: OK (856 declarations)`
- Python verification confirmed all 7 public theorem signatures in the three Lean files match
  `docs/proposals/TRAN-HBAR-LAGRANGIAN-AVERAGE.md` byte-for-byte, with zero forbidden tokens and all
  lines at most 100 columns.
