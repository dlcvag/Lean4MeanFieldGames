# Report: `ET-INTEGRAL-CONJUGATE` — The Conjugate of an Integral Functional

- **Branch:** `work/ET-INTEGRAL-CONJUGATE`
- **Module:** `lean/AnalysisBase/Convex/IntegralConjugate.lean` (`AnalysisBase.Convex.IntegralConjugate`)
- **Proposal:** `docs/proposals/ET-INTEGRAL-CONJUGATE.md`

## 1. What Was Stated and Proved

Both proposed theorems in `docs/proposals/ET-INTEGRAL-CONJUGATE.md` are proved in full without
`sorry`, new axioms, or metaprogramming in `lean/AnalysisBase/Convex/IntegralConjugate.lean`
(752 lines, all lines $\le 100$ columns):

1. **`AnalysisBase.Convex.conjugate_integral`** (proposed note `Conjugate-Integral` — Ekeland and
   Témam, Chapter IV, §1.2, Proposition 1.2, printed p. 78, PDF p. 93):
   On any $\sigma$-finite measure space $(X, \mu)$, any separable real inner product space $E$
   (covering both `EuclideanSpace ℝ (Fin m)` and scalar `ℝ` directly), and any Hölder conjugate
   exponents $1 \le p, q \le \infty$ (`[Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]`,
   including $(p = 1, q = \infty)$ and $(p = \infty, q = 1)$), for any Carathéodory integrand
   $g : X \to E \to \mathbb{R}$ (`∀ ξ, AEStronglyMeasurable (fun x => g x ξ) μ` and
   `∀ᵐ x ∂μ, Continuous (g x)`) such that `Integrable (fun x => g x (u x)) μ` holds for every
   `u : Lp E p μ`, the Fenchel conjugate of
   $$u \mapsto \left(\int_X g(x, u(x)) \, d\mu(x) : \text{EReal}\right)$$
   at `(innerSL ℝ).lpPairing μ q p v` (`v : Lp E q μ`) equals the extended Lebesgue integral of the
   pointwise conjugate `x ↦ conjugate (fun ξ => (g x ξ : EReal)) (innerSL ℝ (v x))`, written as
   $$\left(\int_X^- (g^*(x, v(x))).\text{toENNReal} \, d\mu(x) : \text{EReal}\right) -
     \left(\int_X^- (-g^*(x, v(x))).\text{toENNReal} \, d\mu(x) : \text{EReal}\right).$$

2. **`AnalysisBase.Convex.conjugate_extended_integral`** (proposed note
   `Conjugate-Extended-Integral` — Ekeland and Témam, Chapter IX, §2.1, Proposition 2.1 and
   Remark 2.1, printed pp. 271–273, PDF pp. 286–288, Carathéodory case):
   Under the same Carathéodory hypotheses on $(X, \mu)$, $E$, and $1 \le p, q \le \infty$, weakening
   everywhere-$L^1$ mapping of $g$ to:
   - `(hneg : ∀ u : Lp E p μ, (∫⁻ x, ENNReal.ofReal (-g x (u x)) ∂μ) ≠ ⊤)` (finite negative-part
     integral along every $u \in L^p(\mu; E)$, covering $g \ge 0$ in Proposition IX.2.1 and
     $g(x, \xi) \ge a(x) - b \|\xi\|^p$ in Remark IX.2.1), and
   - `(hu₀ : ∃ u₀ : Lp E p μ, Integrable (fun x => g x (u₀ x)) μ)` (one finite-energy point in
     $L^p(\mu; E)$, generalizing Proposition IX.2.1's $u_0 \in L^\infty$),
   the Fenchel conjugate of the extended primal integral functional
   `u ↦ ((∫⁻ x, ENNReal.ofReal (g x (u x)) ∂μ : ℝ≥0∞) : EReal) - ((∫⁻ x, ENNReal.ofReal (-g x (u x)) ∂μ : ℝ≥0∞) : EReal)`
   at `(innerSL ℝ).lpPairing μ q p v` equals the extended Lebesgue integral of the pointwise
   conjugate $x \mapsto g^*(x, v(x))$. `conjugate_integral` is deduced as a short corollary by
   taking $u_0 = 0$.

### Proof summary and non-vacuity of integrals

- **Avoiding vacuous Bochner `∫ = 0`:** Even when $g(\cdot, u(\cdot)) \in L^1(\mu)$ for every
  $u \in L^p(\mu; E)$, $g^*(x, v(x))$ may equal $+\infty$ on a set of positive measure or be finite
  everywhere yet non-integrable (e.g., $X = (0, 1)$, $p = q = 2$, $g(x, \xi) = \frac{2}{3}|\xi|^{3/2}$,
  $v(x) = x^{-2/5} \in L^2(0, 1)$, where $g^*(x, v(x)) = \frac{1}{3} x^{-6/5} \notin L^1(0, 1)$ and
  $G^*(\ell_v) = +\infty$, whereas a Bochner integral would return `0`). Expressing the dual
  integral via positive-part and negative-part `lintegral` (`∫⁻`) avoids any junk value; moreover,
  $g^*(x, v(x)) \ge \langle v(x), u_0(x) \rangle - g(x, u_0(x)) \in L^1(\mu)$ guarantees that the
  negative-part `lintegral` is always `< ⊤`, ruling out `⊤ - ⊤`.
- **Constructive near-maximizers without Kuratowski–Ryll-Nardzewski selection:** Using a countable
  dense sequence `d : ℕ → E` (`TopologicalSpace.denseSeq E`) and `spanningSets μ N`, the proof
  recursively updates `u₀` via `Set.piecewise` across candidates `d 0, ..., d N` restricted to the
  finite-measure sets `spanningSets μ N ∩ {x | |g_mk j x| ≤ N}` where the candidate strictly
  improves the score. Each iterate belongs to `Lp E p μ` for all $1 \le p \le \infty$ (by
  `MemLp.piecewise` and `memLp_indicator_const`), has integrable composition `x ↦ g x (u_N x)` (by
  `Integrable.piecewise` and boundedness by `N` on a finite-measure set), and yields a pointwise
  monotone sequence to which `lintegral_iSup` applies after subtracting the integrable minorant
  $m_0(x) = \langle v(x), u_0(x) \rangle - g(x, u_0(x))$.

## 2. What Mathlib and the Library Already Had

- **Mathlib:** Had `ContinuousLinearMap.lpPairing`, `ContinuousLinearMap.lpPairing_eq_integral`,
  `ContinuousLinearMap.holder` (`Mathlib.MeasureTheory.Function.Holder`),
  `integral_eq_lintegral_pos_part_sub_lintegral_neg_part`, `integral_eq_lintegral_of_nonneg_ae`,
  `lintegral_iSup`, `MemLp.piecewise`, `Integrable.piecewise`, `memLp_indicator_const`,
  `spanningSets`, and `TopologicalSpace.denseSeq`, but **no** theorem interchanging Fenchel/Legendre
  conjugation with integration (Rockafellar / Ekeland–Témam integral conjugate theorem).
- **Library (`lean/AnalysisBase/`):**
  - `AnalysisBase.Spec.Convex.Basic`: `conjugate` on `StrongDual ℝ E`.
  - `AnalysisBase.Convex.Conjugate`, `PowerConjugate`, `ConjugateOptimizer`: pointwise Fenchel–Young
    inequality, power conjugates, and finite-dimensional compact maximizers, but no integral
    functional conjugate on $L^p$.
  - `AnalysisBase.Lp.Nemytskii`: `aestronglyMeasurable_nemytskii` (reused directly in the upper
    bound of `conjugate_extended_integral`).
  - `AnalysisBase.Lp.CaratheodoryFunctions`: joint measurability, Scorza–Dragoni, and compact-set
    measurable argmin selection on `EuclideanSpace ℝ (Fin m)` (not needed once countable density
    and piecewise truncation on `spanningSets μ` are used, which also avoids restricting $E$ to
    `EuclideanSpace ℝ (Fin m)`).
  - `AnalysisBase.Transport.NarrowConvergence`: already used the same inline extended Lebesgue
    integral pattern `((∫⁻ x, (f x).toENNReal ∂μ : ℝ≥0∞) : EReal) - ((∫⁻ x, (-f x).toENNReal ∂μ : ℝ≥0∞) : EReal)`.

## 3. What Is Left

Nothing from Proposition IV.1.2 is left unproved: the full spatially dependent Carathéodory case of
Proposition IV.1.2 (including endpoints $p = 1$ and $p = \infty$ and $\sigma$-finite measures) and
its extended-integral Carathéodory generalization (Proposition IX.2.1 / Remark IX.2.1 for
real-valued Carathéodory integrands) are completely proved.

For future tasks outside Proposition IV.1.2:
- Proposition IX.2.1 in full generality for $\overline{\mathbb{R}}$-valued normal integrands (where
  fibres $g(x, \cdot)$ are only lower semicontinuous rather than continuous, so countable density
  in $E$ no longer suffices) is not part of this task and would require normal-integrand measurable
  selection.
- Conjugation of integral functionals on $C(K, \mathbb{R}^n)$ against signed Radon measures with
  singular-part exclusion (`GR_VARIATIONAL_PLAN.md`, Group G8, Rockafellar 1971) is a separate
  result on `StrongDual ℝ C(K, E)`.

## 4. New Public Definitions

**None.** All helper lemmas in `lean/AnalysisBase/Convex/IntegralConjugate.lean` are `private`, and
both public theorem signatures use only `AnalysisBase.Convex.conjugate` (already in
`AnalysisBase.Spec.Convex.Basic`) and standard Mathlib definitions. No new definitions require the
owner's approval.

## 5. Points of Uncertainty / Design Notes for Review

1. **Inline extended integral vs. a `Spec/` definition:** Following
   `AnalysisBase.Transport.NarrowConvergence.lowerSemicontinuous_integral_narrow`, we wrote the
   extended Lebesgue integral inline as
   `((∫⁻ x, (...).toENNReal ∂μ : ℝ≥0∞) : EReal) - ((∫⁻ x, (-(...)).toENNReal ∂μ : ℝ≥0∞) : EReal)`
   rather than introducing a new public `erealIntegral` definition outside `Spec/` (which would
   require owner approval and a `Spec/` migration before notes/challenges land). If the project
   later adds `erealIntegral` to `Spec/` (as sketched in `docs/GR_VARIATIONAL_PLAN.md`), both
   theorems fold to it definitionally.
2. **Dual pairing representation:** Stating the conjugate at `(innerSL ℝ).lpPairing μ q p v`
   (`v : Lp E q μ`) matches Ekeland–Témam eq. (1.12) and (2.3) directly and makes a single statement
   valid across the entire range $1 \le p, q \le \infty$ (whereas at $p = \infty$,
   `StrongDual ℝ (Lp E ⊤ μ)` strictly contains $L^1(\mu; E)$). For $1 \le p < \infty$, combining
   `conjugate_integral` with $L^p$ Riesz representation (`AnalysisBase.Lp.DualitySigmaFinite`)
   immediately evaluates `conjugate G φ` for arbitrary `φ : StrongDual ℝ (Lp ℝ p μ)`.

## 6. Verification Run

Executed sequentially in `~/WorkLocal/lean4mfg/delegated/ET-INTEGRAL-CONJUGATE`:

1. `lake build AnalysisBase.Convex.IntegralConjugate check_axioms` — passed (`Build completed successfully`, 0 errors, 0 warnings on `IntegralConjugate.lean`).
2. `lake exe check_axioms AnalysisBase.Convex.IntegralConjugate` — passed (`check_axioms: OK (28 declarations)`).
3. `python3 tools/mfg.py check` — passed (`check_replay: OK (6853 declarations in 273 modules)`, `check_axioms: OK (6853 declarations)`, `coherence: 430 notes, 0 problems`).
