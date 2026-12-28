# Report for `FRIEDMAN-RIEMANN`

## 1. What was stated and proved

Both target theorems from Avner Friedman, *Foundations of Modern Analysis* (Dover, 1982), Chapter 2,
Section 2.11, printed p. 62 (PDF p. 35), were stated in `docs/proposals/FRIEDMAN-RIEMANN.md` and
proved without `sorry` or extra axioms in `lean/AnalysisBase/Lp/RiemannLebesgue.lean` (namespace
`AnalysisBase.Lp`):

1. **Theorem 2.11.2 (printed p. 62) — Consistency of Riemann and Lebesgue integrals**
   - Proposed note: `Riemann-Integral-Eq-Lebesgue-Integral`
   - Declaration: `AnalysisBase.Lp.integrableOn_and_integral_eq_of_riemannIntegrable`
   - Proves that for $a < b$ and $f : \mathbb{R} \to \mathbb{R}$, if $f$ is Riemann-integrable on
     $[a, b]$ (via `BoxIntegral.Integrable ⟨fun _ : Fin 1 => a, fun _ => b, fun _ => hab⟩
     BoxIntegral.IntegrationParams.Riemann (fun x => f (x 0))
     BoxIntegral.BoxAdditiveMap.volume`), then `IntegrableOn f (Icc a b) volume` holds and
     `BoxIntegral.integral ... = ∫ x in Icc a b, f x`.
   - Supporting box-level theorem: `AnalysisBase.Lp.integrableOn_and_boxIntegral_eq_of_riemannIntegrable`
     on an arbitrary finite-dimensional box `I : BoxIntegral.Box ι`.

2. **Theorem 2.11.1 (printed p. 62) — Lebesgue's criterion for Riemann integrability**
   - Proposed note: `Lebesgue-Criterion-Riemann-Integrability`
   - Declaration: `AnalysisBase.Lp.riemannIntegrable_iff_continuousWithinAt_ae`
   - Proves that for $a < b$ and $f : \mathbb{R} \to \mathbb{R}$ bounded on $[a, b]$
     (`Bornology.IsBounded (f '' Icc a b)`), $f$ is Riemann-integrable on $[a, b]$ if and only if
     `∀ᵐ x ∂volume.restrict (Icc a b), ContinuousWithinAt f (Icc a b) x`.
   - Supporting unconditional characterizations (without assuming boundedness up front):
     - `AnalysisBase.Lp.isBounded_image_Icc_of_boxIntegrable_riemann` (every Riemann-integrable
       function `f : (ι → ℝ) → E` on `I : Box ι` is bounded on `Box.Icc I`),
     - `AnalysisBase.Lp.continuousWithinAt_ae_of_boxIntegrable_riemann` (forward oscillation-set
       argument showing that every Riemann-integrable `f : (ι → ℝ) → ℝ` on `I` is continuous within
       `Box.Icc I` almost everywhere on `Box.Icc I`),
     - `AnalysisBase.Lp.boxIntegrable_riemann_iff_isBounded_and_continuousWithinAt_ae`, and
     - `AnalysisBase.Lp.riemannIntegrable_iff_isBounded_and_continuousWithinAt_ae`.

## 2. What Mathlib or the library already had

- **Library (`lean/`):** No Riemann-integrability or Lebesgue-criterion theorems existed in `lean/`.
- **Mathlib:**
  - `BoxIntegral.integrable_of_bounded_and_ae_continuousWithinAt`
    (`Mathlib/Analysis/BoxIntegral/Basic.lean`) already gave the *reverse* direction of Lebesgue's
    criterion on `BoxIntegral.Box ι` (boundedness on `Box.Icc I` plus almost-everywhere
    `ContinuousWithinAt f (Box.Icc I) x` on `μ.restrict (Box.Icc I)` implies box integrability).
  - `MeasureTheory.AEContinuous.hasBoxIntegral` (`Mathlib/Analysis/BoxIntegral/Integrability.lean`)
    proved that if `f` is bounded on `Box.Icc I` and globally `∀ᵐ x ∂μ, ContinuousAt f x`, then `f`
    has box integral equal to `∫ x in I, f x ∂μ`.
  - `OscillationWithin.eq_zero_iff_continuousWithinAt` (`Mathlib/Analysis/Oscillation.lean`) gave
    the characterization of subspace continuity via zero oscillation.
  - **Missing from Mathlib (proved here):**
    1. Boundedness of `f` on `Box.Icc I` from tagged-partition Riemann integrability
       (`IntegrationParams.Riemann`),
    2. The *forward* direction of Lebesgue's criterion (Riemann integrability implies almost-everywhere
       continuity within `Box.Icc I`),
    3. Deduction of `IntegrableOn f (Box.Icc I) volume` and equality of the Riemann and Lebesgue
       integrals from Riemann integrability alone (localized to `Box.Icc I` via `(Box.Icc I).indicator f`
       so values of `f` outside `Box.Icc I` play no role), and
    4. The one-dimensional interval statements on `Icc a b ⊆ ℝ` (`a < b`).

## 3. What is left out

Nothing from this task was left out. Both Theorem 2.11.2 and Theorem 2.11.1 are proved in full.

## 4. New definitions

**None.** No new `def`, `abbrev`, `structure`, or `class` was introduced; all statements use
Mathlib's `BoxIntegral.Integrable`, `BoxIntegral.integral`, `BoxIntegral.IntegrationParams.Riemann`,
`BoxIntegral.BoxAdditiveMap.volume`, `Bornology.IsBounded`, `MeasureTheory.IntegrableOn`, and
`ContinuousWithinAt` directly, so no new definition requires owner approval.

## 5. Notes on design choices / potential questions

- **Redundant boundedness in Theorem 2.11.2:** Friedman states "If a bounded function $f$ over a
  bounded interval $[a, b]$ is Riemann-integrable..." because Section 2.11 begins with Darboux sums,
  which require boundedness to define finite subinterval suprema and infima. Under tagged Riemann
  sums (`BoxIntegral.IntegrationParams.Riemann`), Riemann integrability already implies boundedness
  on $[a, b]$ (`isBounded_image_Icc_of_boxIntegrable_riemann`), so omitting the redundant
  boundedness hypothesis in `integrableOn_and_integral_eq_of_riemannIntegrable` gives an equivalent,
  cleaner statement matching `TASK.md`.
- **Subspace continuity (`ContinuousWithinAt f (Icc a b) x`) vs `ContinuousAt f x`:** Because Lean
  functions `f : ℝ → ℝ` are total whereas Friedman's $f$ is defined only on $[a, b]$, stating
  continuity as `∀ᵐ x ∂volume.restrict (Icc a b), ContinuousWithinAt f (Icc a b) x` ensures that
  the statement depends only on the values of $f$ on $[a, b]$. Since $(a, b)$ is open and $\{a, b\}$
  has Lebesgue measure zero, this is equivalent to `∀ᵐ x ∂volume.restrict (Icc a b), ContinuousAt f x`
  for any total $f : \mathbb{R} \to \mathbb{R}$.
