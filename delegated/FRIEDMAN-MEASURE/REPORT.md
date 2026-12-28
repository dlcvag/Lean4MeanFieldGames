# Report for `FRIEDMAN-MEASURE`

## Summary

All five requested measure and integration complements from Avner Friedman, *Foundations of Modern
Analysis* (Dover, 1982) have been stated in `docs/proposals/FRIEDMAN-MEASURE.md` and proved without
`sorry` or extra axioms in `lean/AnalysisBase/Lp/MeasureComplements.lean` (namespace
`AnalysisBase.Lp`).

## Results stated and proved

1. **Corollary 1.2.3 (printed p. 7)** — `AnalysisBase.Lp.tendsto_measure_of_liminf_eq_limsup`
   (proposed note: `Measure-Continuity-Set-Limit`):
   On any measure space $(\alpha, \mu)$, if $(E_n)$ is a sequence of measurable sets whose
   set-theoretic limit exists (`liminf E atTop = limsup E atTop`) and satisfies
   `μ (⋃ n, E n) < ∞`, then `Tendsto (fun n => μ (E n)) atTop (𝓝 (μ (limsup E atTop)))`.
2. **Corollary 2.4.4 (printed p. 39)** — `AnalysisBase.Lp.exists_tendstoInMeasure_of_cauchyInMeasure`
   (proposed note: `Completeness-Convergence-In-Measure`):
   On any measure space $(\alpha, \mu)$ (no finiteness, $\sigma$-finiteness, or completeness
   required), every sequence of measurable functions $f_n : \alpha \to \mathbb{R}$ that is Cauchy in
   measure converges in measure (`TendstoInMeasure μ f atTop g`) to a measurable function
   $g : \alpha \to \mathbb{R}$.
3. **Theorem 2.6.1 (printed p. 42)** — `AnalysisBase.Lp.integrable_tfae` and
   `AnalysisBase.Lp.exists_simpleFunc_cauchy_ae_iff_tendstoInMeasure`
   (proposed note: `Simple-Function-Integrability-Equivalence`):
   On any measure space $(\alpha, \mu)$ and for any $f : \alpha \to \mathbb{R}$, Mathlib's
   `Integrable f μ`, Friedman's first simple-function definition (existence of integrable simple
   functions `s : ℕ → SimpleFunc α ℝ` Cauchy in the mean and converging $\mu$-almost everywhere to
   $f$), and Friedman's second simple-function definition (existence of integrable simple functions
   Cauchy in the mean and converging in measure to $f$) are all equivalent (`List.TFAE`), with
   `exists_simpleFunc_cauchy_ae_iff_tendstoInMeasure` giving the direct equivalence between
   Friedman's two definitions.
4. **Corollary 2.8.5 (printed p. 53)** —
   `AnalysisBase.Lp.tendsto_setIntegral_zero_of_liminf_eq_limsup_of_measure_zero`
   (proposed note: `Set-Integral-Tendsto-Zero-Of-Set-Limit-Null`):
   On any measure space $(\alpha, \mu)$, for any real Banach space $F$, Bochner-integrable
   $f : \alpha \to F$, and measurable sets $(E_n)$ converging set-theoretically to $s$
   (`liminf E atTop = s` and `limsup E atTop = s`) with `μ s = 0`, the set integrals
   `∫ x in E n, f x ∂μ` tend to `0` as $n \to \infty$ (deduced from Corollary 1.2.3 applied to the
   finite measure `μ.withDensity (‖f ·‖ₑ)`, as in Friedman).
5. **Theorem 2.12.2 (printed p. 68)** — `AnalysisBase.Lp.exists_delta_of_absolutelyContinuous` and
   `AnalysisBase.Lp.exists_delta_totalVariation_of_absolutelyContinuous`
   (proposed note: `Absolute-Continuity-Epsilon-Delta`):
   - `exists_delta_of_absolutelyContinuous`: for general `μ ν : Measure α` satisfying
     `∀ E, MeasurableSet E → μ E < ∞ → ν E < ∞` and `ν ≪ μ`, every $\varepsilon > 0$ admits
     $\delta > 0$ such that `μ E < ENNReal.ofReal δ → ν E < ENNReal.ofReal ε` for measurable $E$.
     Because Friedman's signed measures (§1.10, pp. 25–28) allow one infinite Jordan part so their
     total variations are arbitrary `Measure α`, and because $\nu \ll \mu \iff |\nu| \ll |\mu|$ by
     Friedman's Lemma 2.12.1 (p. 68), this captures the full strength of Theorem 2.12.2 without
     making the finiteness hypothesis vacuous.
   - `exists_delta_totalVariation_of_absolutelyContinuous`: specialization to Mathlib's finite
     `SignedMeasure α`, assuming Friedman's Definition 2.12.1 (`∀ E, MeasurableSet E →
     μ.totalVariation E = 0 → ν E = 0`) and concluding the $\varepsilon$-$\delta$ bound on
     `ν.totalVariation` relative to `μ.totalVariation`.

## What Mathlib and the library already had

- **Library (`lean/`):** None of the five results were present in `lean/` (`Lp/Vitali.lean` covers
  Egorov, Riesz subsequence on finite measure spaces, and Vitali's convergence theorem, but not
  Cauchy-in-measure completeness, set-limit continuity, simple-function Cauchy equivalences,
  set-limit set-integral vanishing on general measure spaces, or the $\varepsilon$-$\delta$ lemma for
  absolute continuity).
- **Mathlib:**
  - For **1.2.3**: Mathlib has monotone/antitone measure continuity (`tendsto_measure_iUnion_atTop`,
    `tendsto_measure_iInter_atTop`), Borel–Cantelli (`measure_limsup_atTop_eq_zero`), and dominated
    convergence / Fatou for `lintegral` (`tendsto_lintegral_of_dominated_convergence`,
    `limsup_lintegral_le`), but no assembled set-limit measure continuity lemma.
  - For **2.4.4**: Mathlib's `MeasureTheory/Function/ConvergenceInMeasure.lean` has
    `TendstoInMeasure.exists_seq_tendsto_ae` and uniqueness/measurability of limits in measure, but
    no definition or completeness theorem for Cauchy sequences in measure.
  - For **2.6.1**: Mathlib defines Bochner integrability via `MemLp · 1 μ` / $L^1$ completion and
    provides `SimpleFunc.integrable_iff`, `SimpleFunc.approxOn`, `SimpleFunc.tendsto_approxOn`,
    `SimpleFunc.tendsto_approxOn_Lp_eLpNorm`, and `eLpNorm_le_of_tendstoInMeasure`, from which the
    three-way equivalence with Friedman's two definitions is assembled.
  - For **2.8.5**: Mathlib has `Integrable.tendsto_setIntegral_nhds_zero` (which requires
    `μ (E n) → 0` and therefore does not apply on infinite measure spaces when e.g.
    $E_n = [n, n + 1] \subset \mathbb{R}$) and `Antitone.tendsto_setIntegral` (for decreasing
    sequences only), but not the general set-limit null-set corollary.
  - For **2.12.2**: Despite the `name-only` inventory guess
    `MeasureTheory.Measure.tendsto_nhds_zero_of_absolutelyContinuous`, no such declaration exists in
    Mathlib at this pin; Mathlib provides `Measure.AbsolutelyContinuous`,
    `SignedMeasure.totalVariation`, and `SignedMeasure.absolutelyContinuous_ennreal_iff`, from which
    both forms of Theorem 2.12.2 are proved via Borel–Cantelli and reverse Fatou. Note also that
    Mathlib's `VectorMeasure.AbsolutelyContinuous` (`ν ≪ᵥ μ`, i.e., `∀ E, μ E = 0 → ν E = 0`) differs
    from Friedman's Definition 2.12.1 (`∀ E, |μ| E = 0 → ν E = 0`) when $\mu$ has canceling positive
    and negative parts, so Friedman's condition is used explicitly.

## What is left out

Nothing was left out; all five requested results are stated and proved.

## New public definitions

**None.** Only `private` helper lemmas and a `private` recursive subsequence index function
(`cauchyInMeasureSubseq`) are used in `lean/AnalysisBase/Lp/MeasureComplements.lean`, so no new
definitions require owner approval.

## Uncertainties / notes for review

- **Representation of extended real-valued functions in 2.4.4 and 2.6.1:** Friedman states §2.4 and
  §2.6 for extended real-valued measurable functions that are (by assumption in 2.4.4, or as an
  immediate consequence of mean-Cauchy simple-function approximation in 2.6.1) finite $\mu$-almost
  everywhere. Following `AnalysisBase.Lp.Vitali`, both are stated for `α → ℝ`, with full mathematical
  justification recorded in the docstrings and `docs/proposals/FRIEDMAN-MEASURE.md`.
- **Two complementary forms for 2.12.2:** Because Mathlib's `SignedMeasure α` is always finite while
  Friedman's signed measures allow one infinite Jordan part (making the hypothesis
  $|\mu|(E) < \infty \implies |\nu|(E) < \infty$ substantive), both the general measure form
  `exists_delta_of_absolutelyContinuous` and the `SignedMeasure α` specialization
  `exists_delta_totalVariation_of_absolutelyContinuous` are provided under the proposed note
  `Absolute-Continuity-Epsilon-Delta`.

## Verification

- `lake build AnalysisBase.Lp.MeasureComplements check_axioms`: passed.
- `lake exe check_axioms AnalysisBase.Lp.MeasureComplements`: `check_axioms: OK (23 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (6861 declarations in 273 modules)`,
  `check_axioms: OK (6861 declarations)`, `coherence: 430 notes, 0 problems`).
