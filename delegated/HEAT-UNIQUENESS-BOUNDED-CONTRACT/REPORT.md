# Report: `HEAT-UNIQUENESS-BOUNDED-CONTRACT`

## Summary of Created Files

### Vault Notes (`vault/PDEBase/Parabolic/`)
- `vault/PDEBase/Parabolic/Heat-Uniqueness-Bounded-Domain.md` — documents `PDEBase.Parabolic.heat_uniqueness_bounded` (`Challenges.PDEBase.Parabolic.HeatUniqueness`).
- `vault/PDEBase/Parabolic/Heat-Cauchy-Maximum-Principle.md` — documents `PDEBase.Parabolic.heat_cauchy_maximum_principle` (`Challenges.PDEBase.Parabolic.HeatCauchyMaximum`).
- `vault/PDEBase/Parabolic/Heat-Cauchy-Uniqueness.md` — documents `PDEBase.Parabolic.heat_cauchy_uniqueness` (`Challenges.PDEBase.Parabolic.HeatCauchyMaximum`).

### Challenges (`Challenges/PDEBase/Parabolic/`)
- `Challenges/PDEBase/Parabolic/HeatUniqueness.lean` and `Challenges/PDEBase/Parabolic/HeatUniqueness.json` — declares `PDEBase.Parabolic.heat_uniqueness_bounded` with exact signature copied character-for-character from `lean/PDEBase/Parabolic/HeatUniqueness.lean`, importing only `Mathlib`.
- `Challenges/PDEBase/Parabolic/HeatCauchyMaximum.lean` and `Challenges/PDEBase/Parabolic/HeatCauchyMaximum.json` — declares `PDEBase.Parabolic.heat_cauchy_maximum_principle` and `PDEBase.Parabolic.heat_cauchy_uniqueness` with exact signatures copied character-for-character from `lean/PDEBase/Parabolic/HeatCauchyMaximum.lean`, importing only `Mathlib`.

## Omissions, Extra Headline Results, and Blocking Definitions

- **Results left out:** None. All three proposed theorems are proved in the two modules and all three are included in both the vault notes and the challenges. No new public definitions were introduced by the proposal or the modules.
- **Headline results without a note name:** None. All other declarations in `lean/PDEBase/Parabolic/HeatCauchyMaximum.lean` are `private` helper lemmas/definitions, and `lean/PDEBase/Parabolic/HeatUniqueness.lean` declares only `heat_uniqueness_bounded`.
- **Blocking definitions outside `Spec/` and `Interface/`:** None. All three signatures use only `Mathlib` primitives.
- **Missing bibliography keys:** None. `evansPartialDifferentialEquations2010` is present in `bibliography/mfgv10_nn.bib`.

## Checks Performed

1. **Challenge builds** (run sequentially, one at a time):
   - `lake build Challenges.PDEBase.Parabolic.HeatUniqueness` — succeeded (exit 0, only expected `sorry` warning and module-system import note).
   - `lake build Challenges.PDEBase.Parabolic.HeatCauchyMaximum` — succeeded (exit 0, only expected `sorry` warnings and module-system import note).
2. **Exact signature comparison:** Verified character-for-character identity between `lean/` and `Challenges/` for all three theorems (`heat_uniqueness_bounded`, `heat_cauchy_maximum_principle`, `heat_cauchy_uniqueness`).
3. **Read-only Python validation:**
   - `project.load_notes`, `project.load_challenges`, `project.bibliography_keys` loaded all three notes, both challenge configs, and verified `evansPartialDifferentialEquations2010`.
   - `book.check_statement` returned `[]` (no errors) for all three notes, and `book.fragment` rendered all three cleanly.

## Vacuity and Fidelity Audit

No vacuity bugs, false statements, or material divergences from L. C. Evans (*Partial Differential Equations*, 2nd ed., §2.3.3, Theorems 5–7, printed pp. 57–59) were found:

- **`heat_uniqueness_bounded`** (Evans §2.3.3, Theorem 5, p. 57): Hypotheses are satisfiable (e.g., $u_1 = u_2 = 0$, $f = g = 0$). Spatial `fderiv` and second `fderiv` are genuine two-sided derivatives because $U$ is open and $x \mapsto u_k(x, t)$ is `ContDiffOn ℝ 2` on $U$. Time derivative `derivWithin · (Ioc 0 T)` is genuine on all of $(0, T]$ including at $t = T$ because $T > 0$ gives `UniqueDiffOn` on `Ioc 0 T` and $t \mapsto u_k(x, t)$ is `ContDiffOn ℝ 1` on `Ioc 0 T`. Continuity of $f$ and $g$ (`hf_cont`, `hg_cont`) matches Evans and remains in the contract even though unused in the proof.
- **`heat_cauchy_maximum_principle`** (Evans §2.3.3, Theorem 6, pp. 57–58): Hypotheses are satisfiable (e.g., constant functions $u = c$, $g = c$). On $\mathbb{R}^n \times (0, T)$, `ContDiff ℝ 2` in space and `ContDiffOn ℝ 1 · (Ioc 0 T)` in time make both spatial second `fderiv` and temporal `deriv` genuine two-sided derivatives (no junk values). The three-part conclusion (universal upper-bound preservation, `BddAbove` equivalence, and `sSup` equality) avoids the Mathlib `Real.sSup` junk-value pitfall where unbounded sets have `sSup = 0`.
- **`heat_cauchy_uniqueness`** (Evans §2.3.3, Theorem 7, p. 59): Hypotheses are satisfiable (e.g., $u_1 = u_2 = 0$, $f = g = 0$, $A_k = a_k = 1$). Derivatives on $\mathbb{R}^n \times (0, T)$ are genuine as above. Independent growth constants $(A_1, a_1)$ and $(A_2, a_2)$ faithfully formalize uniqueness across the full Tychonoff growth class. Continuity of $f$ and $g$ (`hf_cont`, `hg_cont`) and `ha₂` match Evans's symmetric statement even though unused in the proof.

## Open Questions / Uncertainties

None.
