# Report: HEAT-ENERGY-UNIQUENESS-CONTRACT

## Notes written

All four note names in `allowed_paths` matched proved headline declarations in `lean/PDEBase/Parabolic/EnergyUniqueness.lean` and `lean/PDEBase/Parabolic/EnergyUniquenessTorus.lean`, and all four notes were written in `vault/PDEBase/Parabolic/` without a `challenge` field:

1. `vault/PDEBase/Parabolic/Heat-Energy-Uniqueness-Interval.md` — `PDEBase.Parabolic.EnergyUniqueness.uniqueness`
2. `vault/PDEBase/Parabolic/Heat-Backwards-Uniqueness-Interval.md` — `PDEBase.Parabolic.EnergyUniqueness.backwards_uniqueness`
3. `vault/PDEBase/Parabolic/Heat-Energy-Uniqueness-Torus.md` — `PDEBase.Parabolic.EnergyUniquenessTorus.uniqueness`
4. `vault/PDEBase/Parabolic/Heat-Backwards-Uniqueness-Torus.md` — `PDEBase.Parabolic.EnergyUniquenessTorus.backwards_uniqueness`

Each note uses the canonical bibliography key `evansPartialDifferentialEquations2010` and `authored_by: ["antigravity"]`, with no `task` or `challenge` field and no generated section.

## Challenges left out and blocking definition

No challenge files (`Challenges/PDEBase/Parabolic/EnergyUniqueness.lean`, `Challenges/PDEBase/Parabolic/EnergyUniqueness.json`, `Challenges/PDEBase/Parabolic/EnergyUniquenessTorus.lean`, `Challenges/PDEBase/Parabolic/EnergyUniquenessTorus.json`) were created, and no challenge modules were built.

- **Blocking definition:** `PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution`, defined in `lean/PDEBase/Parabolic/EnergyUniqueness.lean` (outside `Spec/` and `Interface/`).
- Every one of the four headline theorems uses `ClassicalSolution` directly in its signature. Per `TASK.md`, challenges may import only `Mathlib`, `Spec/` and `Interface/`, definitions must not be moved or copied, and empty challenge files must not be created.
- **Unblocking path:** Move `ClassicalSolution` into a `PDEBase/Spec/` module (e.g., `lean/PDEBase/Spec/ParabolicClassicalSolution.lean` or similar), add a definition note for it, link `[[...]]` to that definition note from the four theorem statements, and then create the two challenge pairs.

## Unmatched note names and unnamed declarations

- **Unmatched note names in `allowed_paths`:** None. All four note names matched proved headline theorems.
- **New project definition without a note name in `allowed_paths`:**
  - `PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution` (structure in `lean/PDEBase/Parabolic/EnergyUniqueness.lean`). Suggested note name: `Heat-Classical-Solution-Interval.md` (once moved to `Spec/`).
- **Other notable declarations in the modules (internal helpers / witnesses, not separate headline results in the proposal):**
  - `PDEBase.Parabolic.EnergyUniqueness.zeroSolution` and `PDEBase.Parabolic.EnergyUniqueness.exists_classicalSolution` (non-vacuity and sufficiency witnesses for `ClassicalSolution`).
  - `PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution.energy_antitone` (monotonicity of the $L^2$ energy under vanishing boundary flux; internal helper, though potentially reusable if ever promoted).

## Validation performed

- Verified `git branch --show-current` is `work/HEAT-ENERGY-UNIQUENESS-CONTRACT`.
- Ran read-only Python validation using `tools/project.py` (`load_notes`, `load_challenges`, `bibliography_keys`) and `tools/book.py` (`check_statement`, `fragment`) on all four notes: all parsed cleanly, passed `check_statement` with zero issues, used valid canonical bibliography key `evansPartialDifferentialEquations2010`, and produced valid LaTeX fragments.
- No Lean builds were run because no challenge files were created (all four theorems are blocked by `ClassicalSolution`).
- Zero files under `lean/` were modified.

## Vacuity and fidelity review

No vacuous or false statements were found. Key observations recorded in each note's `## Fidelity` section:

- **Non-vacuity:** `zeroSolution` witnesses an explicit homogeneous solution on any rectangle $[0, T] \times [a, b]$ (and is $1$-periodic in both `value` and `dx` for the torus theorems), and `exists_classicalSolution` proves that every $C^2$ function on $[0, T] \times [a, b]$ admits the `ClassicalSolution` derivative witnesses for its induced forcing. Standard Fourier modes (e.g., $e^{-(\pi/(b-a))^2 t}\sin(\pi(x-a)/(b-a))$ on $[a, b]$ and $e^{-4\pi^2 t}\cos(2\pi x)$ on $[0, 1]$) give nontrivial homogeneous examples.
- **No default-value traps:** `ClassicalSolution` asserts actual differentiability via `HasDerivAt` rather than `fderiv`, and none of the four statements contain integrals or division.
- **Fidelity vs. Evans (2010), §2.3.4, Theorems 10–11 (pp. 63–65):**
  - All four theorems are restricted to one spatial dimension rather than bounded smooth domains $U \subset \mathbb{R}^n$.
  - Forward uniqueness (`EnergyUniqueness.uniqueness`) requires joint $C^2$ regularity on $[0, T] \times [a, b]$ instead of Evans's parabolic $C^{2,1}$ class (though the proof only uses $C^{2,1}$).
  - Backwards uniqueness (`EnergyUniqueness.backwards_uniqueness`) requires only $C^2$ regularity (strictly weaker than Evans's $C^\infty$ assumption) and uses a reflected-time pairing plus iterated halving rather than Evans's logarithmic convexity proof.
  - The two torus theorems (`EnergyUniquenessTorus.uniqueness`, `EnergyUniquenessTorus.backwards_uniqueness`) are one-dimensional periodic analogues not printed as separate theorems in Evans. They represent $\mathbb{R}/\mathbb{Z}$ via $1$-periodic lifts on $\mathbb{R}$ with $C^2$ regularity and the PDE checked on $[0, 1]$. Note that `ClassicalSolution 0 1 T f` constrains `dx` only on $(0, 1)$ (and by continuity at $0, 1$), while `Function.Periodic (u.dx t) 1` is required on all of $\mathbb{R}$; this is non-vacuous and satisfied by any $1$-periodic $C^2$ lift using its spatial derivative on $\mathbb{R}$.
  - Because `ClassicalSolution` has no vault note yet, the four `## Statement` sections spell out its fields inline rather than linking to a definition note.

## Uncertainties

- None on the mathematical content or blocking analysis. When `ClassicalSolution` is later moved to `Spec/` and given a definition note, the four theorem notes will need to be updated to link to it and add their `challenge` fields.
