# Report: `LEGENDRE-HAMILTONIAN-IDENTITY`

## 1. What was stated and proved

All five results requested in `delegated/LEGENDRE-HAMILTONIAN-IDENTITY/TASK.md` (three core and two
optional) were proposed in `docs/proposals/LEGENDRE-HAMILTONIAN-IDENTITY.md` and proved (with zero
`sorry`) in `lean/AnalysisBase/Convex/LegendreGradient.lean` (`namespace AnalysisBase.Convex`),
matching the proposed signatures character for character and adding no new definitions:

1. **`isGreatest_neg_inner_sub_at_neg_gradient`** (core, result 1): For `H : E → ℝ` convex on
   `Set.univ` and differentiable at `p`, `q ↦ -inner ℝ q (-gradient H p) - H q` attains its global
   maximum at `q = p`, with maximum `inner ℝ (gradient H p) p - H p`, so the real `⨆` equals
   `inner ℝ (gradient H p) p - H p`.
2. **`legendre_neg_gradient_of_convexOn`** (core, result 2): Parametrized form for `legendre H x`
   at a fixed `x : E`, assuming only `ConvexOn ℝ Set.univ (H x)` and
   `DifferentiableAt ℝ (H x) p`, giving both the `IsGreatest` attainment witness and
   `legendre H x (-gradient (H x) p) = inner ℝ (gradient (H x) p) p - H x p`.
3. **`toDual_gradient_mem_subdifferential_and_conjugate_eq`** (core, result 3): For `H : E → ℝ`
   convex on `Set.univ` and differentiable at `p`,
   `InnerProductSpace.toDual ℝ E (gradient H p) ∈ subdifferential (fun q => (H q : EReal)) p`,
   and by `fenchel_equality` the `EReal` conjugate at that dual element equals
   `((inner ℝ (gradient H p) p - H p : ℝ) : EReal)`.
4. **`isGreatest_neg_inner_sub_iff_eq_neg_gradient`** (optional, result 4): For `H : E → ℝ`
   convex on `Set.univ` and differentiable at `p`, `-inner ℝ p v - H p` is the global maximum of
   `q ↦ -inner ℝ q v - H q` if and only if `v = -gradient H p`.
5. **`coe_iSup_neg_inner_sub_eq_conjugate`** (optional, result 5): Under only
   `BddAbove (Set.range fun q : E => -inner ℝ q v - H q)` (no convexity or differentiability
   assumed), the `EReal` coercion of `⨆ q : E, (-inner ℝ q v - H q)` equals
   `conjugate (fun q => (H q : EReal)) (InnerProductSpace.toDual ℝ E (-v))`.

---

## 2. Setting, generalizations, and necessity of hypotheses

- **Hilbert space setting vs. `ℝ^d`:** All five theorems are stated for an arbitrary real Hilbert
  space `{E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]`, matching
  the `Legendre` section of `EnvelopeTheorems.lean` and strictly generalizing `ℝ^d` in
  `gomesTimeDependentMeanFieldGames2015` and `gomesTimedependentMeanfieldGames2016a`.
- **Why each hypothesis is kept:**
  - `[CompleteSpace E]`: required by Mathlib's `gradient` and `InnerProductSpace.toDual`.
  - `ConvexOn ℝ Set.univ H` (in results 1–3, and the `←` direction of result 4): genuinely needed
    so the supporting tangent plane at `p` is a global minorant (counterexample without convexity:
    `H q = -q^2` on `ℝ` at `p = 0`, where `∇H(0) = 0` but `⨆ q, (-q * 0 - H q) = +∞ ≠ 0`). Note
    that the `→` direction of result 4 uses only `DifferentiableAt ℝ H p`, not convexity (though
    the `↔` statement naturally carries `hconv` for `←`). Result 5 does not assume convexity or
    differentiability.
  - `DifferentiableAt ℝ H p` (results 1–4): genuinely needed because `gradient` defaults to `0` at
    points where `H` is not differentiable.
  - `IsGreatest` (results 1, 2, 4) and `BddAbove` (result 5): genuinely needed so real `⨆`
    represents a true supremum rather than the junk value `0`.

---

## 3. What Mathlib, TauCeti, and the library already had

- **`lean/AnalysisBase/Convex/EnvelopeTheorems.lean`:** Already provides `legendre`,
  `tangent_inequality`, `gradient_eq_neg_of_isLocalMin`, and `legendre_neg_gradient`.
  - **Note for the owner:** `legendre_neg_gradient` (`EnvelopeTheorems.lean`, lines 201–211) is
    now a corollary of result 2 (`legendre_neg_gradient_of_convexOn`), which removes the superlinear
    lower bound `‖p‖ ^ q / C - C ≤ H x p` and global differentiability `∀ x, Differentiable ℝ (H x)`
    (requiring only `ConvexOn ℝ Set.univ (H x)` and `DifferentiableAt ℝ (H x) p` at the fixed `x`
    and `p`, plus `inner_neg_right`/`real_inner_comm` to rewrite `inner ℝ (gradient (H x) p) p` to
    `-inner ℝ p (-gradient (H x) p)`). Per `TASK.md`, `EnvelopeTheorems.lean` was not edited.
- **`lean/AnalysisBase/Spec/Convex/Basic.lean` and `lean/AnalysisBase/Convex/Conjugate.lean`:**
  Provide `IsProper`, `subdifferential`, `conjugate`, `conjugate_ne_bot`, and `fenchel_equality`.
- **`lean/AnalysisBase/Convex/Subgradients.lean`:** Provides `subdifferential_eq_singleton_of_hasFDerivAt`
  for general normed spaces `[NormedAddCommGroup E] [NormedSpace ℝ E]` at a Fréchet-differentiable
  interior point of an `EReal` convex function.
- **`lean/AnalysisBase/Convex/LegendreParameter.lean` and `lean/PDEBase/Control/Verification.lean`:**
  Contain the 1D strictly convex superlinear attainment version and the `PDEBase` abstract-`L`
  lemma `legendre_maximizer_eq_neg_gradient`, respectively; neither was duplicated or imported.
- **TauCeti:** Contains `StrongConvexOn.add_add_le_of_hasFDerivWithinAt` and
  `gradient_toReal_mem_subdifferential` (not imported, respecting layering and interface rules).
- **Mathlib:** Provides `InnerProductSpace.toDual`, `InnerProductSpace.toDual_apply_apply`,
  `IsGreatest.csSup_eq`, `ciSup_le`/`le_ciSup`, and `EReal` coercions/bounds (pinned Mathlib had
  no `EReal.coe_iSup` lemma, so result 5 proves it directly).

---

## 4. What is left

Nothing: all five results (three core and two optional) are complete and verified.

---

## 5. Uncertainties / notes for the reviewer

- `Ekeland` was cited by chapter and section only (Chapter I, Section 5) because it is not in
  `literature/`. Both `gomesTimeDependentMeanFieldGames2015` and
  `gomesTimedependentMeanfieldGames2016a` state the identity as standard without a printed proof.
- As noted above, `legendre_neg_gradient` in `EnvelopeTheorems.lean` is now an immediate corollary
  of `legendre_neg_gradient_of_convexOn` if the owner chooses to refactor `EnvelopeTheorems.lean`
  later.

---

## 6. Verification summary

All checks below ran after the final edit to `docs/proposals/LEGENDRE-HAMILTONIAN-IDENTITY.md` and
`lean/AnalysisBase/Convex/LegendreGradient.lean`:

- `python3 tools/mfg.py seed-build` — succeeded.
- `python3 tools/mfg.py with-slot --light --purpose "Build LegendreGradient and check_axioms" -- sh -c 'lake build AnalysisBase.Convex.LegendreGradient check_axioms && lake exe check_axioms AnalysisBase.Convex.LegendreGradient'`:
  - `Build completed successfully (9056 jobs).`
  - Zero errors and zero warnings on `LegendreGradient.lean` (other than the repo-wide
    `consider adding module` notice).
  - `check_axioms: OK (47 declarations)`.
- `python3 tools/mfg.py fix` — `Nothing to fix.`
- `python3 tools/mfg.py preflight` — `Pre-flight: no problems found.`
- Verbatim signature check: all 5 theorem signatures match between
  `docs/proposals/LEGENDRE-HAMILTONIAN-IDENTITY.md` and
  `lean/AnalysisBase/Convex/LegendreGradient.lean` character for character; 179 lines total, max
  column 100, zero forbidden tokens.
