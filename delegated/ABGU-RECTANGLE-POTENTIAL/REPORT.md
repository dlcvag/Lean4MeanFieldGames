# Report: `ABGU-RECTANGLE-POTENTIAL`

Date: 20 November 2026
Branch: `work/ABGU-RECTANGLE-POTENTIAL`
Status: **Implemented and checked locally** (compiles without `sorry`, passes `check_axioms` and `mfg.py check`; no challenges, notes, or reviews yet).

## 1. What Was Stated and Proved

All results are in `lean/AnalysisBase/Domains/RectanglePotential.lean` (`namespace AnalysisBase.Domains`) with matching character-for-character signatures in `docs/proposals/ABGU-RECTANGLE-POTENTIAL.md`:

1. **`rect_potential_c1_and_partials`** (`Rectangle-Potential-C1-And-Partials`):
   For `a < b`, `c < d`, and `P, Q : ℝ × ℝ → ℝ` of class `C¹` on `R = Icc a b ×ˢ Icc c d` with
   `P_t = Q_x` on `Ω = Ioo a b ×ˢ Ioo c d`, the explicit potential
   `φ (t, x) = (∫ y in c..x, P (t, y)) + ∫ s in a..t, Q (s, c)`
   is `C¹` on `R`, satisfies `φ (a, c) = 0`, has explicit `IntervalIntegrable` witnesses for both
   integrals at every `z ∈ R`, and satisfies `φ_x = P` and `φ_t = Q` on all of `R`.
2. **`rect_potential_contDiffOn_two`** (`Rectangle-Potential-C2`):
   Under the same hypotheses, the explicit potential `φ` is `ContDiffOn ℝ 2` on `R`, deduced
   directly from `rect_contDiffOn_two_of_partials`.
3. **`rect_potential_unique_up_to_const`** (`Rectangle-Potential-Uniqueness`):
   Any two `C¹` functions `φ₁, φ₂` on `R` whose partial derivatives agree on `Ω` differ by a
   constant on `R` (`∃ C, ∀ z ∈ R, φ₁ z = φ₂ z + C`), specifically
   `∀ z ∈ R, φ₁ z - φ₂ z = φ₁ (a, c) - φ₂ (a, c)`, proved from
   `rect_is_const_of_partials_eq_zero`.
4. **`rect_poincare_lemma`** (`Rectangle-Poincare-Lemma`):
   Bundled existence and uniqueness theorem matching Lemma 2.4 (`Linking Lemma`, `potential
   function`, lines 574–586 of `almadehRankingMeanFieldPlanning2026`): there exists a `C²`
   potential `φ` on `R` with `φ (a, c) = 0`, `φ_x = P` and `φ_t = Q` on all of `R`, unique on `R`
   among all `C¹` functions on `R` vanishing at `(a, c)` with `(ψ_x, ψ_t) = (P, Q)` on `Ω`.

## 2. What Mathlib and the Library Already Had

- **Mathlib** (`.lake/packages/mathlib/Mathlib/Analysis/Calculus/`) and **`lean/`**: searched for
  `poincare` and `potential` before starting. Only Poincaré inequalities (`interval_sobolev_poincare`,
  `TorusPoincare`, `ball_poincare_c1`, `CylinderPoincare`, etc.) exist; no Poincaré lemma /
  potential existence theorem on a rectangle was found.
- **Library (`AnalysisBase.Domains.RectangleCalculus`)**: already provided every calculus
  primitive needed and all were reused directly by name without reproving:
  - `rect_uniqueDiffOn`
  - `rect_continuousOn_partials`
  - `rect_hasDerivWithinAt_slices`
  - `rect_ftc_slice_snd`
  - `rect_c1_integral_snd`
  - `rect_c1_integral_fst`
  - `rect_is_const_of_partials_eq_zero`
  - `rect_contDiffOn_two_of_partials` (so the converse `C²` criterion mentioned in item (2) of
    `TASK.md` was already available and reused directly).

## 3. What Is Left

Nothing is left unproved from `TASK.md`. All three requested items plus the bundled existential
Poincaré lemma are proved without `sorry`.

## 4. New Public Definitions Needing Owner Approval

None. No new public definitions were introduced; all statements use standard Mathlib definitions
and write the explicit potential formula directly.

## 5. Places Where the Paper's Argument Needed More Precision

- **Boundary compatibility from interior compatibility.** The paper states
  $\operatorname{div}_{(t, x)}(m, -m D_p H(x, u_x)) = 0$ on $\Omega = (0, T) \times (0, 1)$ and
  concludes $\varphi \in C^2(\bar{\Omega})$ with $(\varphi_x, \varphi_t) = (P, Q)$ up to the
  boundary. To obtain $\varphi_t = Q$ on the boundary edges $t = a$ and $t = b$ as well as in the
  interior, we extend $P_t = Q_x$ from $\Omega$ to $R = \bar{\Omega}$ by continuity of partial
  derivatives (`rect_continuousOn_partials`) and density of $\Omega$ in $R$ (which requires
  $a < b$ and $c < d$).
- **Non-degeneracy.** The strict inequalities `a < b` and `c < d` are explicit hypotheses; without
  them, `Ioo a b ×ˢ Ioo c d` is empty and uniqueness/compatibility on `Ω` would be vacuous.
- **Explicit integrability.** Both interval integrals in the explicit potential are accompanied by
  explicit `IntervalIntegrable` proofs on `c..z.2` and `a..z.1` for every `z ∈ R`, ruling out
  Mathlib's junk integral value `0`.

## 6. Verification

Executed sequentially in `~/WorkLocal/lean4mfg/delegated/ABGU-RECTANGLE-POTENTIAL`:

- `lake build AnalysisBase.Domains.RectanglePotential check_axioms`: succeeded (0 errors; no
  deprecation or line-length warnings).
- `lake exe check_axioms AnalysisBase.Domains.RectanglePotential`:
  `check_axioms: OK (35 declarations)`.
- `python3 tools/mfg.py check`:
  `check_replay: OK (10814 declarations in 461 modules)`, `check_axioms: OK (9975 declarations)`,
  `coherence: 456 notes, 0 problems`.

## 7. Uncertainties

None.
