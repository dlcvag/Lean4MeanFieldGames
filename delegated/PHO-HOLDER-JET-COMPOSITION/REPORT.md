# Report: `PHO-HOLDER-JET-COMPOSITION`

Clean room: I did not consult na0b/phigherorder-lean in any form.

## 1. What was stated and proved

All requested composition and coefficient-field results were proposed in
`docs/proposals/PHO-HOLDER-JET-COMPOSITION.md` and proved (with zero `sorry`) in
`lean/AnalysisBase/Holder/JetComposition.lean` (`namespace AnalysisBase.Holder`), with signatures
matching character for character:

1. **Structural helpers over `HolderJetBound` (`JetBounds.lean`):**
   - `HolderJetBound.congr_of_isOpen`: congruence transfer of `HolderJetBound m κ K` between two
     maps agreeing on an open set `U`.
   - `HolderJetBound.of_fderiv`: lifts `DifferentiableOn ℝ f U`, `‖f‖ ≤ K` on `U`, and
     `HolderJetBound m κ K (_root_.fderiv ℝ f) U` to `HolderJetBound (m + 1) κ K f U`.
2. **Compositions `Φ ∘ H` (Result 1):**
   - `HolderJetBound.comp_zero`: at order `j = 0`, if `Φ : E' → W` is `C¹` on a convex open `V`
     with `‖Φ‖, ‖DΦ‖ ≤ C` on `V`, and `H : E → E'` maps `U` into `V` with `HolderJetBound 0 κ D H U`,
     then `Φ ∘ H` has `HolderJetBound 0 κ (max C (C * D)) (Φ ∘ H) U`.
   - `holderJetCompBound`: explicit recursive bound depending only on `j`, `κ`, `C`, `D`, and `d`.
   - `HolderJetBound.comp.{uE, uE', uW}` and `exists_holderJetBound_comp.{uE, uE', uW}`: for any
     `j`, `κ ≤ 1`, convex open `U` of diameter at most `d`, convex open `V`, `Φ` of class `C^{j+1}`
     on `V` with `‖DⁱΦ‖ ≤ C` for `i ≤ j + 1`, and `H` mapping `U` into `V` with
     `HolderJetBound j κ D H U`, `Φ ∘ H` satisfies
     `HolderJetBound j κ (holderJetCompBound j κ C D d) (Φ ∘ H) U` (and `∃ M` independent of `E`,
     `E'`, `W`, `U`, `V`, `Φ`, and `H`). Notice the `max C (...)` outer guard handles `D = 0`
     because `‖(Φ ∘ H) x‖ ≤ C` does not depend on `D`.
3. **Gradient coefficient fields `Φ ∘ ∇v` (Result 2):**
   - `HolderJetBound.comp_gradient_zero`, `HolderJetBound.comp_gradient`, and
     `exists_holderJetBound_comp_gradient.{uH, uW}`: on a real Hilbert space `H`, if
     `HolderJetBound (j + 1) κ D v U` and `gradient v` maps `U` into `V`, then `Φ ∘ gradient v`
     satisfies the same `C^{j,κ}` bound (derived directly via `HolderJetBound.gradient` from
     `JetBounds.lean`).
4. **Proposed bibliography entry:** Added `delaLlaveObaya1999` (R. de la Llave and R. Obaya,
   *Regularity of the composition operator in spaces of Hölder functions*, Discrete Contin. Dyn. Syst.
   5 (1999)) to `bibliography/proposed.bib`.

---

## 2. Where the setting was generalized and necessity of hypotheses

- **Arbitrary spaces and universes:** No `[FiniteDimensional ℝ E]` hypothesis is assumed anywhere.
  The general composition theorems hold for arbitrary real normed spaces `E : Type uE`,
  `E' : Type uE'`, `W : Type uW` across arbitrary universe levels (handled via `ULift` isometric
  equivalences in `HolderJetBound.comp`). The coefficient-field corollaries hold for any real
  Hilbert space `[NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]` (covering
  `EuclideanSpace ℝ (Fin n)`).
- **Exponent and domain hypotheses:**
  - Only `κ ≤ 1` is required in the higher-order theorems (`0 < κ` is not used).
  - At order `j = 0` (`comp_zero`, `comp_gradient_zero`), neither `κ ≤ 1` nor convexity / bounded
    diameter of `U` is needed.
  - Convexity of `V` is used in the mean-value inequality at `j = 0`; openness and convexity of
    `U` with diameter bound `d` are used in the inductive step (`j + 1`) to descend from `j + 1`
    to `j` (`HolderJetBound.of_succ`) and multiply derivatives (`HolderJetBound.bilinear`).

---

## 3. What Mathlib, TauCeti, and the library already had

- **`lean/AnalysisBase/Holder/JetBounds.lean`:** Provides `HolderJetBound`, `of_norm_le`,
  `norm_iteratedFDeriv_sub_le`, `mono_const`, `of_succ`, `fderiv`, `gradient`, `bilinear`,
  `comp_linearIsometry`, `norm_iteratedFDeriv_fderiv_sub`, and the `ULift` transport pattern used
  in `norm_iteratedFDeriv_sub_le_of_bilinear`.
- **Mathlib:**
  - `Convex.norm_image_sub_le_of_norm_fderiv_le` (`Mathlib/Analysis/Calculus/MeanValue.lean`) for
    the `j = 0` mean-value estimate on `V`.
  - `norm_iteratedFDerivWithin_comp_le` / `norm_iteratedFDeriv_comp_le`
    (`Mathlib/Analysis/Calculus/ContDiff/Bounds.lean`) give supremum bounds for higher derivatives
    of compositions, though here the inductive bilinear route via `D(Φ ∘ H) = (DΦ ∘ H) · DH`
    produces both supremum and Hölder bounds together.
  - `contDiffOn_succ_iff_fderiv_of_isOpen`, `ContDiffOn.fderiv_of_isOpen`,
    `Filter.EventuallyEq.iteratedFDeriv`, `fderiv_comp`, `ContinuousLinearMap.compL`,
    `ContinuousLinearMap.opNorm_comp_le`, `LinearIsometryEquiv.norm_iteratedFDeriv_comp_left`,
    `LinearIsometryEquiv.norm_iteratedFDeriv_comp_right`, and `Convex.linear_preimage`.
- **TauCeti:** Not imported or consulted (respecting layering and interface rules).

---

## 4. What is left

Nothing: both main results (plus zero-order and existential forms) are complete with zero `sorry`.

---

## 5. New definitions needing owner approval

- `AnalysisBase.Holder.holderJetCompBound` in `lean/AnalysisBase/Holder/JetComposition.lean` (not
  under `Spec/`).

---

## 6. Uncertainties / notes

- **Discrepancy note on `mfg.py check` vs `AGENTS.md`:** `TASK.md:51` mentions running
  `python3 tools/mfg.py check`, whereas `AGENTS.md:153` explicitly instructs not to run a full
  `mfg.py check` in a worktree/branch before landing ("Don't run a full `mfg.py check` on a branch
  before landing it on this machine... run `python3 tools/mfg.py preflight`, and build only the
  modules you changed, with `with-slot -- lake build <Module>`, or `with-slot --light`").
  Following `AGENTS.md:153`, we ran the slot-guarded light build, `check_axioms`, `fix`, and
  `preflight`, leaving full `mfg.py check` to `mfg.py land`.
- **Bibliography verification:** `delaLlaveObaya1999` in `bibliography/proposed.bib` uses the
  title, journal, volume, and year from `TASK.md:22`; author first names, issue number, pages, and
  DOI remain to be checked against the printed article before acceptance (no copy in `literature/`).
- **`_root_.fderiv` / `_root_.gradient` disambiguation:** Because `AnalysisBase.Holder.HolderJetBound`
  already has fields/lemmas `HolderJetBound.fderiv` and `HolderJetBound.gradient` (`JetBounds.lean`),
  declarations named `HolderJetBound.of_fderiv`, `HolderJetBound.comp_gradient_zero`, and
  `HolderJetBound.comp_gradient` explicitly qualify `_root_.fderiv` and `_root_.gradient` in their
  signatures so they remain unambiguous regardless of prefix resolution.

---

## 7. Verification summary

All checks below ran after the final edit (including `python3 tools/mfg.py fix`):

- `python3 tools/mfg.py seed-build` — succeeded.
- `python3 tools/mfg.py fix` — wrapped line 196 cleanly (`Nothing to fix` thereafter).
- `python3 tools/mfg.py with-slot --light --purpose "Build JetComposition after fix and check_axioms" -- sh -c 'lake build AnalysisBase.Holder.JetComposition check_axioms && lake exe check_axioms AnalysisBase.Holder.JetComposition'`:
  - `Build completed successfully (9054 jobs).`
  - Zero errors and zero warnings on `JetComposition.lean` (other than the repo-wide
    `consider adding module` notice).
  - `check_axioms: OK (73 declarations)`.
- `python3 tools/mfg.py preflight` — `Pre-flight: no problems found.`
- Static verification script on `docs/proposals/PHO-HOLDER-JET-COMPOSITION.md` and
  `lean/AnalysisBase/Holder/JetComposition.lean`: all 9 public declarations match verbatim character
  for character; 339 lines, max column 100, zero forbidden tokens (`sorry`, `axiom`, `native_decide`,
  `implemented_by`, `unsafe`, `extern`, metaprogramming, `TauCeti`, `vendor`), and exact required
  clean-room paragraph verified at the end of the module docstring.
