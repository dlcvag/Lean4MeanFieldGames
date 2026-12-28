# Report: `FP-CLASSICAL-BASICS-CONTRACT`

## Summary

Completed the public contract (vault notes and challenge files) for `lean/PDEBase/FokkerPlanck/ClassicalBasics.lean` without modifying any file under `lean/`.

## Files written

### Challenge files
- `Challenges/PDEBase/FokkerPlanck/ClassicalBasics.lean` — imports only `Mathlib` and `AnalysisBase.Spec.Domains.Torus`; declares all four proved theorems in `namespace PDEBase.FokkerPlanck` with character-for-character identical signatures and `sorry` proofs, and no file-level `variable` or `universe` declarations.
- `Challenges/PDEBase/FokkerPlanck/ClassicalBasics.json` — lists all four theorem names with `solution_module: "PDEBase.FokkerPlanck.ClassicalBasics"` and standard `permitted_axioms`.

### Vault notes (`vault/PDEBase/FokkerPlanck/`)
- `Transport-Mass-Conservation.md` (`PDEBase.FokkerPlanck.transport_mass_conservation`)
- `Fokker-Planck-Mass-Conservation.md` (`PDEBase.FokkerPlanck.fokker_planck_mass_conservation`)
- `Transport-Positivity-Preservation.md` (`PDEBase.FokkerPlanck.transport_nonneg`)
- `Fokker-Planck-Positivity-Preservation.md` (`PDEBase.FokkerPlanck.fokker_planck_nonneg`)

All four notes use canonical bibliography key `GPV` (verified present in `bibliography/mfgv10_nn.bib`), link `[[Smooth-Periodic-Function]]` (for `AnalysisBase.Domains.IsPeriodic` and `AnalysisBase.Domains.partialDeriv`), and the two mass-conservation notes also link `[[Torus-Measure]]` (for `AnalysisBase.Domains.euclideanCell`).

## Unmatched names, omitted results, and blocking definitions

- **Omitted results:** None. All four proposed note names match the four public theorems proved in `lean/PDEBase/FokkerPlanck/ClassicalBasics.lean`.
- **Headline results with no note name:** None. All other declarations in `ClassicalBasics.lean` are `private` helper theorems, and the module introduces no new definitions.
- **Definitions blocking a challenge:** None. All project definitions appearing in the theorem signatures (`AnalysisBase.Domains.IsPeriodic`, `AnalysisBase.Domains.partialDeriv`, `AnalysisBase.Domains.euclideanCell`) live in `AnalysisBase.Spec.Domains.Torus`.

## Checks run

1. **Lean build:** `lake build Challenges.PDEBase.FokkerPlanck.ClassicalBasics` succeeded (exit code 0), with zero style/linter warnings (only the expected `sorry` and `import Mathlib` warnings).
2. **Signature verification:** Verified character-for-character equality of all four theorem signatures between `Challenges/PDEBase/FokkerPlanck/ClassicalBasics.lean` and `lean/PDEBase/FokkerPlanck/ClassicalBasics.lean`.
3. **Read-only Python validation:** Ran `tools/project.py` (`load_notes`, `load_challenges`, `bibliography_keys`) and `tools/book.py` (`check_statement`, `fragment`) on all four notes:
   - `GPV` is in the canonical bibliography.
   - `Challenges.PDEBase.FokkerPlanck.ClassicalBasics` loads cleanly.
   - All four notes have zero `check_statement` errors, no `task` field, and render cleanly via `book.fragment`.

## Vacuity and fidelity check

No vacuity bugs or mathematical discrepancies were found:
- **Time derivatives:** `hT : 0 < T` gives `UniqueDiffOn ℝ (Set.Icc 0 T)`, and `ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T)` ensures `s ↦ m (x, s)` is $C^1$ on `[0, T]`, so `derivWithin` is a genuine derivative (two-sided on `(0, T)`, one-sided at endpoints) and never takes a junk value.
- **Spatial derivatives:** `ContDiffOn ℝ 1` on `m` and `b` (plus `∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t))` in the two Fokker–Planck theorems) guarantees global spatial differentiability of `b_i m`, `m`, and `∂_{x_i} m`, so `partialDeriv` never defaults to `0` from non-differentiability.
- **Integrals:** Continuity of `m (·, t)` and `m₀ = m (·, 0)` on `[0, 1]^d` guarantees integrability on `euclideanCell d`, so the Bochner integrals in both mass-conservation theorems are genuine.
- **Satisfiability:** All four theorems are non-vacuously satisfiable (e.g. constant solutions $m \equiv c$, traveling waves $m(x, t) = 1 + \sin(2\pi(x_1 - t))$ with $b = e_1$ for transport, and $m(x, t) = 1 + e^{-4\pi^2 t}\cos(2\pi x_1)$ with $b = 0$ for Fokker–Planck).
- **Notable fidelity points (recorded in each note's `## Fidelity` section):**
  - `GPV` §4.1 assumes $m_0 \ge 0$ and $\int_{\mathbb{T}^d} m_0 = 1$ as standing assumptions; the Lean theorems drop unit normalization (and drop $m_0 \ge 0$ in mass conservation), which is strictly more general.
  - `transport_nonneg` and `fokker_planck_nonneg` retain `hb_per` (spatial periodicity of `b`) to match the torus setting of `GPV`, although the minimum-principle proof does not use `hb_per`.
  - `d : ℕ` permits $d = 0$, where spatial sums vanish and the PDE reduces to $\partial_t m = 0$.

## Uncertainties

None blocking. Exact theorem, equation, and printed page references to `GPV` (Propositions 4.1 and 4.3, equations (4.1)–(4.3) and (4.6), printed pp. 35–36) were taken from `docs/proposals/FP-CLASSICAL-BASICS.md` and the module docstrings in `ClassicalBasics.lean`.
