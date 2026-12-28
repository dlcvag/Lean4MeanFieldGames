# Report: `BREZIS-8-1`

## 1. Summary of What Was Stated and Proved

All assertions of Proposition 8.1 of Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial
Differential Equations* (2011), Section 8.2, printed p. 203 (PDF p. 218), together with the
closed-graph carrier and semantic bridges from Section 8.2 (pp. 202–204), were stated in
`docs/proposals/BREZIS-8-1.md` and proved in `lean/AnalysisBase/Sobolev/IntervalBanach.lean`
(namespace `AnalysisBase.Sobolev.Interval`) with zero `sorry`s, zero new axioms, and zero
metaprogramming:

1. **Interval Sobolev space `W^{1,p}(I)` (`Interval-Sobolev-Space`):**
   - `C1Test I` and `HasWeakDeriv I u g`: compactly supported $C^1$ test functions on $\mathbb{R}$
     with `tsupport φ ⊆ I`, and the non-vacuous weak-derivative relation requiring
     `LocallyIntegrableOn u I volume`, `LocallyIntegrableOn g I volume`, and
     $\int_I u\varphi' = -\int_I g\varphi$ for all $\varphi \in C_c^1(I)$.
   - `HasWeakDeriv.integrableOn_mul`: genuine Bochner integrability of $u\varphi'$ and $g\varphi$ on
     `volume.restrict I`.
   - `hasWeakDeriv_congr`: almost-everywhere invariance on `volume.restrict I`.
   - `hasWeakDeriv_Ioo_iff`: exact equivalence on bounded intervals `(a, b)` ($a \le b$) for
     `MemLp · p (volume.restrict (Set.Ioo a b))` ($1 \le p \le \infty$) with the inline interval
     integral relation `∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x` used across
     `AnalysisBase.Sobolev.Interval*`.
   - `HasWeakDeriv.unique` and `value_injective`: almost-everywhere uniqueness of the weak
     derivative and injectivity of `value : W1p I p →L[ℝ] Lp ℝ p (volume.restrict I)` whenever
     `IsOpen I` (hence on every bounded or unbounded open interval).
   - `Ambient I p`, `weakDerivGraph I p`, `W1p I p`, `value`, `weakDeriv`, `norm_eq`,
     `mem_weakDerivGraph_iff`, `hasWeakDeriv`, `ofWeakDeriv`, `value_ofWeakDeriv`,
     `weakDeriv_ofWeakDeriv`: closed-graph realization inside
     `WithLp 1 (Lp ℝ p (volume.restrict I) × Lp ℝ p (volume.restrict I))` with exact Brezis sum norm
     `‖u‖ = ‖value u‖ + ‖weakDeriv u‖`.

2. **Completeness / Banach space (`Interval-Sobolev-Completeness`, Proposition 8.1, p. 203):**
   - `weakDerivGraph_isClosed` and `instance w1p_complete`: `weakDerivGraph I p` is closed in
     `Ambient I p` and `CompleteSpace (W1p I p)` holds for all $1 \le p \le \infty$ and any
     $I \subseteq \mathbb{R}$ (bounded or unbounded).

3. **Reflexivity (`Interval-Sobolev-Reflexivity`, Proposition 8.1, p. 203):**
   - `reflexive`: `Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (W1p I p))` for
     $1 < p < \infty$ (`[Fact (1 ≤ p)]`, `hp : 1 < p`, `hp_top : p ≠ ⊤`) and any $I \subseteq
     \mathbb{R}$ (bounded or unbounded).

4. **Separability (`Interval-Sobolev-Separability`, Proposition 8.1, p. 203):**
   - `separableSpace`: `TopologicalSpace.SeparableSpace (W1p I p)` for $1 \le p < \infty$
     (`[Fact (1 ≤ p)]`, `hp_top : p ≠ ⊤`), including $p = 1$, for any $I \subseteq \mathbb{R}$
     (bounded or unbounded).

5. **Hilbert space `H¹(I)` (`Interval-H1-Hilbert-Space`, Section 8.2 & Proposition 8.1, p. 203):**
   - `H1Ambient I`, `h1Graph I`, `H1 I`, `H1.value`, `H1.weakDeriv`: weak-derivative graph inside
     `WithLp 2 (Lp ℝ 2 (volume.restrict I) × Lp ℝ 2 (volume.restrict I))`, inheriting
     `InnerProductSpace ℝ (H1 I)`.
   - `H1.equivW1p`, `H1.value_equivW1p`, `H1.weakDeriv_equivW1p`: continuous linear equivalence
     `H1 I ≃L[ℝ] W1p I 2` preserving function and weak-derivative classes.
   - `H1.norm_eq` and `H1.inner_eq`: Hilbert norm `‖u‖ = √(‖H1.value u‖ ^ 2 + ‖H1.weakDeriv u‖ ^ 2)`
     and genuine integrable inner product
     `inner ℝ u v = ∫ x in I, (H1.value u x * H1.value v x + H1.weakDeriv u x * H1.weakDeriv v x)`.
   - `h1Graph_isClosed`, `instance h1_complete`, and `h1_separableSpace`: `H1 I` is a separable real
     Hilbert space.

## 2. What Mathlib and the Library Already Had

- **Mathlib:**
  - `MeasureTheory.Lp`, `ContinuousLinearMap.lpPairing`, `Continuous.memLp_of_hasCompactSupport`
    (crucial on unbounded intervals where `volume.restrict I` is only $\sigma$-finite and finite on
    compacts, not a finite measure), `isSeparable_of_sigmaFinite`, `Lp.SecondCountableTopology`,
    `L2.innerProductSpace`, `L2.integrable_inner`, and `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`.
  - `WithLp 1` and `WithLp 2` on binary products (`Mathlib.Analysis.Normed.Lp.ProdLp`,
    `Mathlib.Analysis.InnerProductSpace.ProdL2`), providing `WithLp.prod_norm_eq_of_L1`,
    `WithLp.prod_norm_eq_of_L2`, `WithLp.prodContinuousLinearEquiv`, `WithLp.secondCountableTopology`,
    and `WithLp.instProdInnerProductSpace`.
  - Mathlib has no Sobolev spaces $W^{1,p}(I)$ or $H^1(I)$.
- **Lean4MFG (`lean/`):**
  - `AnalysisBase.FunctionalAnalysis.Reflexive`: `reflexive_prod` and `reflexive_of_isClosed`.
  - `AnalysisBase.Lp.DualitySigmaFinite`: `reflexive_lp_of_sigmaFinite` (essential for unbounded
    intervals $I$, since `AnalysisBase.Lp.reflexive_lp` requires `[IsFiniteMeasure μ]`).
  - `AnalysisBase.Sobolev.Torus` and `AnalysisBase.Sobolev.Cylinder`: closed-graph Sobolev spaces on
    the torus $\mathbb{T}^d$ and space-time cylinder $(0, T) \times \mathbb{T}^d$, but no interval
    or Euclidean open-set `W1p` type existed on `main`.
  - `AnalysisBase.Sobolev.Interval*` (`IntervalWeakDerivative`, `IntervalCharacterizations`,
    `IntervalEmbedding`, `IntervalExtension`, `IntervalCalculus`): 1D Sobolev theorems stated using
    inline `MemLp` and weak-derivative hypotheses on functions `u, g : ℝ → ℝ`, without a bundled
    normed space type.

## 3. What Is Left Out

Nothing from Proposition 8.1 is left out: completeness ($1 \le p \le \infty$), reflexivity
($1 < p < \infty$), separability ($1 \le p < \infty$), and the separable Hilbert space structure of
$H^1(I)$ are all proved for arbitrary (bounded or unbounded) intervals.

## 4. New Public Definitions Requiring Owner Approval

Per `TASK.md`, all new definitions were kept inside `lean/AnalysisBase/Sobolev/IntervalBanach.lean`
(never under `Spec/`). The following public types, definitions, abbreviations, and instances are new
and require the owner's approval before promotion to `Spec/` or challenges:

- `AnalysisBase.Sobolev.Interval.C1Test` (structure) and `instCoeFunC1Test` (instance)
- `AnalysisBase.Sobolev.Interval.HasWeakDeriv` (def)
- `AnalysisBase.Sobolev.Interval.testPairing` (def)
- `AnalysisBase.Sobolev.Interval.Ambient` (abbrev)
- `AnalysisBase.Sobolev.Interval.weakDerivGraph` (def)
- `AnalysisBase.Sobolev.Interval.W1p` (abbrev)
- `AnalysisBase.Sobolev.Interval.value` (def)
- `AnalysisBase.Sobolev.Interval.weakDeriv` (def)
- `AnalysisBase.Sobolev.Interval.ofWeakDeriv` (def)
- `AnalysisBase.Sobolev.Interval.w1p_complete` (`CompleteSpace` instance)
- `AnalysisBase.Sobolev.Interval.H1Ambient` (abbrev)
- `AnalysisBase.Sobolev.Interval.h1Graph` (def)
- `AnalysisBase.Sobolev.Interval.H1` (abbrev)
- `AnalysisBase.Sobolev.Interval.H1.value` (def)
- `AnalysisBase.Sobolev.Interval.H1.weakDeriv` (def)
- `AnalysisBase.Sobolev.Interval.H1.equivW1p` (def)
- `AnalysisBase.Sobolev.Interval.h1_complete` (`CompleteSpace` instance)

## 5. Design Choices and Potential Points for Review

- **Unbundled `I : Set ℝ` vs. bundled `Opens ℝ`:** Following `IntervalWeakDerivative` /
  `IntervalEmbedding` (which pass `Set.Ioo a b` and `Set.Ioi a` directly as `Set ℝ`) and
  `Cylinder.SobolevGraph` (which allows arbitrary `T : ℝ` at the carrier level), `W1p I p` and
  `H1 I` take `(I : Set ℝ)` directly, while `HasWeakDeriv.unique` and `value_injective` take
  `(hI : IsOpen I)`. If the owner later adopts `docs/proposals/SOBOLEV-DOMAIN-CANON.md` (`Opens
  (EuclideanSpace ℝ (Fin d))` with the TauCeti `WithLp 2` jet norm), `W1p I p` can either remain as
  the 1D Brezis sum-norm interface or bridge to `Domain.W1p` via a continuous linear equivalence in
  dimension $1$.
- **Separate `H1 I` carrier vs. type synonym on `W1p I 2`:** Because `W1p I p` uses `WithLp 1` to
  match Brezis's exact sum norm $\|u\|_{L^p} + \|u'\|_{L^p}$ on p. 203, `W1p I 2` already carries
  that `NormedAddCommGroup` instance; `H1 I` is therefore defined as the corresponding closed
  submodule of `WithLp 2 (Lp ℝ 2 (volume.restrict I) × Lp ℝ 2 (volume.restrict I))` so it inherits
  Mathlib's canonical `InnerProductSpace ℝ` instance directly, with `H1.equivW1p I : H1 I ≃L[ℝ]
  W1p I 2` providing the continuous linear isomorphism.
