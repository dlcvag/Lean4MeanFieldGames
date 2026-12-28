# Ferreira–Gomes–Üçer T3 proof roadmap

Date: 10 December 2026. Task: `FGU-MAIN-WEAK`, planning stage. **Approved by the owner the
same day; see [Owner's decisions](#owners-decisions).** Planning only: no proof,
challenge change, `Spec/` change, audit or landing is delivered here. The packets below are
drafted as `tasks/FGU-WG-*.toml`, open and unowned, and nothing is delegated or dispatched.

Prove T3 the way the paper does: regularize `H` in the momentum by infimal convolution with
`K(q) = |q| + |q|^α`, show that the regularized Hamiltonian satisfies the hypotheses of the
**simple-power** theorem (not the congestion theorem) with constants that blow up as `ε → 0`
only in the upper bounds, solve the `ε`-regularized variational inequality with the package's
existing T1 machinery, bound the solutions uniformly in `ε` from the two bounds that do not
blow up, and pass to the limit against fixed bounded tests by Minty's argument, using the
paper's observation that `H^ε = H` at any bounded test once `ε` is small.

The main finding of this survey is that **almost all of the operator theory already exists**.
T1's `SimplePower` layer applies to `H^ε` as it stands: `exists_regularized_vi`,
`isMonotoneOperator_regularized`, `A_apply`, `solutionRegularity_representatives`. What is
missing is (a) the infimal-convolution analysis that proves `H^ε` meets T1's hypotheses,
(b) a version of T1's uniform estimate whose constant depends only on the lower and
zero-momentum bounds, and (c) the test-pair adapter and the limit passage. The estimate below
is **3,600–7,100 new lines**, against about 39,900 in the sibling's
`Theorems/InfimalConvolution/`.

## Snapshot and scope

- Planning base: `7edd94ce1904f7e2894823a85e2dad8e03db24d1` (`main`, 10 December 2026),
  branch `claude/fgu-t3-roadmap-1abb1c`, clean when started.
- Target: `StationaryMFGChallenge.Theorems.InfimalConvolution.thm_main_weak_power_growth_paper`
  in [the challenge](../examples/FerreiraGomesUcer2025/Challenges/Papers/FerreiraGomesUcer2025/MainTheorems.lean),
  lines 288–296. Its hypotheses are `[Fact (0 < d)]`, `HypothesisMonotone H DpH`,
  `HypothesisWeakGrowth H DpH` (one continuous majorant `f` of `‖DpH‖`, uniform in `x`), and a
  periodic `V ∈ L^{β̄'}`. The conclusion is `IsWeakSolution V H DpH Du m u ∧
  SolutionRegularity α β m u Du`. Note `FGU-Theorem-Weak-Growth`; task `FGU-MAIN-WEAK`.
- Source: `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`
  (SHA-256 `681a3083…3b133293`, as in the registry). Line numbers below are of this file.
  The sibling's `Source/FGU-monotone_revised.tex` was used for cross-reference only.
  - Statement: 327–336. Weak solution: `def:weak`, 286–312. Assumption (A4)
    `onH.weakgrowth`: 477–485. Convexity and antitonicity from (A1): `rmk:cxty`, 432–444.
  - The proof: Section 6, `sec:proof-weak-growth`, **1612–1991**: the kernel and `H^ε`
    1617–1634; `lem:inf-conv-props` 1636–1693; `lem:H.delta.monotone` 1754–1778;
    `prop:boundsHepsilon` 1781–1818; the remark on extensions 1821; the operator
    `defAepsi.delta` 1823–1836; `thm:strongAepsi.delta` 1838–1854;
    `lem:strong.is.strong.delta` 1858–1879; `thm:apriori-weak.power.growth` 1881–1899;
    the stabilization remark `observation` 1923–1941; the proof of the theorem 1945–1986;
    the closing remark on why only a weak solution 1988–1991.
  - Reused from Section 4 (T1): coercivity `prop:coercAepsi` 939–988, hemicontinuity
    `lem:hemicont` 990–1044, existence `thm:strongAepsi` 1046–1095, uniform estimates
    `thm:apriori-simple.power.growth` 1190–1275, the abstract theorem
    `thm:monotone.abstract-weak` 801–830 and `rmk:hemicontinuous-upgrade` 832–844.
- Lean and Mathlib: unchanged pin. No build was run for this document.
- Sibling, read only: `../stationary MFG/StationaryMFG/Theorems/InfimalConvolution/`, HEAD
  `11bb00dae9bba8e4481b465e955c503f12598084`, endpoint
  `PaperMain.lean:26`, `thm_main_weak_power_growth_faithful`.

## The paper's proof, step by step

**P0. Kernel and definition (1617–1634).** `K(q) = |q| + |q|^α` is strictly convex, with the
paper's Euclidean norm. `H^ε(x,p,m) = inf_q {H(x,p−q,m) + K(q)/ε}` for a.e. `x`. The lower
bound (A4.3) makes the infimand coercive in `q`, so the infimum is attained; convexity of
`H(x,·,m)` (`rmk:cxty`) and strict convexity of `K` make the minimizer `q^ε(x,p,m)` unique.

**P1. `lem:inf-conv-props` (1636–1693).** (i) `(p,m) ↦ q^ε` is continuous, by a
compactness-and-uniqueness argument. (ii) The optimality conditions
`D_pH(x,p−q*,m) ∈ ε⁻¹∂K(q*)` and `D_pH(x,p−q*,m) ∈ ∂_pH^ε(x,p,m)`
(`inf-conv.diff-relation1`); inverting `s ↦ s + D\hat K(ε D_pH(x,s,m))` gives a
"semi-explicit" formula for `q^ε`, from which the paper asserts measurability of `q^ε` and
`H^ε`. (iii) The second inclusion is an equality because the left side is continuous:
`D_pH^ε(x,p,m) = D_pH(x,p−q^ε,m)` (`DpH-epsilon-formula`), so `H^ε` satisfies (H1).

**P2. `lem:H.delta.monotone` (1754–1778).** Substitute the formulas for `H^ε` and
`D_pH^ε`; the expression splits into the (A1) expression for `H` at `(p_i−q_i, m_i)`, which
is nonnegative, plus `m_1(…) + m_2(…)`, each nonnegative by convexity of `K` and the first
inclusion.

**P3. `prop:boundsHepsilon` (1781–1818).** For `0 < ε ≤ 1`:
`H^ε ≤ C_ε|p|^α − m^β/C + C` (test `q = p`); `|D_pH^ε| ≤ C_ε(1 + |p|^{α−1} + m^{β−β/α})`
(via `|q^ε| ≤ C_ε|p| + Cm^{β/α} + C` and the first inclusion); the **uniform** lower bound
`H^ε ≥ |p|^α/C − C(m^β+1)` (from `K(q) ≥ |q|^α`, `ε ≤ 1`, and
`max(|q*|,|p−q*|) ≥ |p|/2`); and the **uniform** `D_pH^ε·p − H^ε ≥ m^β/C − C` (convexity and
the upper bound at `p = 0`). So `H^ε` satisfies the simple-power assumption (A2) with an
`ε`-dependent constant, and its lower and zero-momentum bounds are uniform in `ε`.

**P4. Regularized existence (1823–1879).** With `A_ε` built from `H^ε` and the
`ε(|Du|^{γ̄−2}Du·Dν + |u|^{γ̄−2}uν)` regularizer, monotonicity, coercivity and
hemicontinuity follow "as in" Section 4, so a VI solution `(m_ε, u_ε)` exists and is a strong
solution of the `H^ε` problem. This is T1's Section 4 applied to `H^ε`.

**P5. Uniform estimates (1881–1899).** T1's estimate "line by line", using only the two
uniform bounds of P3: `‖m_ε‖^{β̄} + ‖u_ε‖_{W^{1,γ̄}}^{γ̄} ≤ C` independent of `ε`.

**P6. Stabilization (1923–1941).** `∂K(0)` is the unit ball. If `|D_pH(x,p,m)| < M` and
`ε < ε₀(M)`, then `q = 0` satisfies the first inclusion, so by uniqueness `q^ε = 0`, and
`H^ε = H`, `D_pH^ε = D_pH` at `(x,p,m)`.

**P7. Limit (1945–1986).** By monotonicity, the VI at `(m_{ε_k}, u_{ε_k})` gives the Minty
form `⟨A_{ε_k}[μ,υ], (μ,υ) − (m_{ε_k},u_{ε_k})⟩ ≥ 0`. For a bounded test with
`ess inf μ > 0`, (A4.2) bounds `D_pH(x,Dυ,μ)`, so by P6 the `H^ε` terms equal the `H` terms
for large `k`. Extract a weakly convergent subsequence by P5 and reflexivity, and pass to the
limit with Hölder; the `ε_k` regularizer term vanishes.

**Why weak only (1988–1991).** (A4) gives no quantitative bound on `D_pH`, so
`m_ε D_pH(x,Du_ε,m_ε)` has no uniform integrability, and transport can't be passed to the limit.
The roadmap doesn't try to do better than the paper.

## Foundations and overlap

All names below were read with `mfg.py outline` and `search`, without building.

### What T1 gives, applied to `H^ε` (the main reuse point)

The regularized Hamiltonian is fed to **T1, not T2**. The paper's P3 lands exactly in (A2),
and T1's layer is parametric in any `(hmon, hpow)`. To use it, the packets must build

```text
hmonε : HypothesisMonotone Hε DpHε        -- RegularityH (5 fields) + LL monotonicity
hpowε : HypothesisPowerGrowth Hε DpHε     -- C := C_ε, α := hweak.α, β := hweak.β
```

with these exact fields, from `Spec/Definitions.lean` (= challenge lines 91–132):

| Field | Exact requirement for `Hε`, `DpHε` | Where it comes from |
|---|---|---|
| `periodic_H` | `∀ p m, 0 < m → IsPeriodic (fun x => Hε x p m)`, **everywhere** in `x` | `H` is periodic everywhere; inherited if `Hε` is defined everywhere by the same formula |
| `measurable_H` | `Measurable` jointly on `Point d × Point d × {m // 0 < m}`, **everywhere** (Borel) | P1(ii); see the measurability question below |
| `continuous_H_pm` | a.e. `x`, continuous on `{m > 0}` | P1(i) and the min formula |
| `hasFDerivAt_H_p` | a.e. `x`, `∀ p, ∀ m > 0`, derivative is `dotFunctional (DpHε x p m)` | P1(iii) |
| `continuous_DpH_pm` | a.e. `x`, continuous on `{m > 0}` | P1(i),(iii) |
| `monotone` | a.e. `x`, (A1) for `Hε`, `DpHε` | P2 |
| `hC, hα, hβ` | `0 < C_ε`, `1 < α`, `0 < β` | `α`, `β` are `hweak`'s, so the spaces don't change |
| `H_zero_momentum_upper` | `Hε x 0 m ≤ −m^β/C_ε + C_ε` | P3; in fact `Hε(x,0,m) ≤ H(x,0,m)` (test `q = 0`, `K(0) = 0`) |
| `DpH_upper` | `‖DpHε‖ ≤ C_ε(‖p‖^{α−1} + m^{β−β/α} + 1)` | P3 |
| `H_lower` | `Hε ≥ ‖p‖^α/C_ε − C_ε(m^β+1)` | P3 |

`DpH` has no measurability field in `RegularityH`; T1 derives the measurability it needs
from difference quotients of `H` (`SimplePower.aestronglyMeasurable_momentum_derivative`),
so `DpHε` may be a choice-defined function. Since `hpowε.α = hweak.α` and
`hpowε.β = hweak.β` by construction, `X hpowε` is the same type
`Lp ℝ (ofReal β̄) (torusMeasure d) × W1p d (ofReal γ̄)` for every `ε`, by `rfl`.

Once `hmonε`, `hpowε` exist, the package already proves, for each `ε > 0`:

| Package declaration (`Papers.FerreiraGomesUcer2025.SimplePower`) | Use in T3 |
|---|---|
| `exists_regularized_vi hmonε hpowε hV hε` (`Regularized.lean:157`) | P4: `w_ε ∈ K` with `0 ≤ regularizedOperator … ε w_ε (v − w_ε)` for all `v ∈ K` |
| `isMonotoneOperator_regularized` (`Regularized.lean:122`) and `AnalysisBase.Monotone.weak_vi_of_strong_vi` | P7: the Minty form |
| `A_apply` (`Operator.lean:113`) | the integral formula of `A` at `v ∈ K`, with `Hfin` and `JsimpleExt`, which equal `Hε` and `μ • DpHε` where `μ > 0` |
| `regularizedOperator = A + ε • valueRegularizer` (`Regularized.lean:115`) | the `ε` term of P7, a fixed dual element at a fixed test |
| `X`, `K` (closed convex cone), `reflexive_X`, `convex_K`, `isClosed_K` (`Space.lean`) | P7: extraction and closedness of the cone |
| `densityRep`, `valueRep`, `gradientRep`, `solutionRegularity_representatives` (`Space.lean:82–161`) | the returned `m, u, Du` and the `SolutionRegularity` conjunct |
| `hamiltonian_convex`, `hamiltonian_supporting`, `hamiltonian_antitone` (`Convexity.lean`) | convexity of `H(x,·,m)` for P0–P2, from `hmon` alone |
| `exists_bounded_regularized_vi_sequence` (`Apriori.lean:156`) | **not usable as is**: see the next paragraph |

**The constant problem.** `SimplePower.uniform_estimates` (`Apriori.lean:115`, wrapping
`MFG.Weak.PowerGrowth.uniform_estimates`, library `PowerGrowthApriori.lean:527`) bounds
solutions uniformly over all `hpow` with `hpow.C = C`. One `C` governs all three bounds of
(A2), and `DpH_upper` for `Hε` needs `C_ε → ∞`. But the proof reads only `H_lower` and
`H_zero_momentum_upper` quantitatively (`mean_lower_of_vi_of_regularizer`,
`mean_upper_of_vi_of_regularizer`, `gradient_pointwise_of_vi_of_regularizer`, and
`hamiltonian_fin_lower`; checked by grep, `PowerGrowthApriori.lean:163–445`), which is
exactly the paper's P5 remark. So T3 needs the same estimate with a **separate constant `c`**
for those two bounds and any `hpow.C`. That is packet `FGU-WG-APRIORI`, a restatement, not
new mathematics.

T2 (`Congestion/`) is not on this route. Its correction and transport machinery isn't needed,
because T3 concludes a weak solution and the regularized problems are simple-power ones.

### What the library gives

| Library | Declarations | Use |
|---|---|---|
| Sobolev on the torus | `AnalysisBase.Sobolev.Torus.exists_w1p_of_cube` (`TorusCube.lean:67`), `hasWeakDeriv_cubeToTorus_iff` | realize a test pair's `υ, Dυ` (cube functions with the challenge's `HasWeakDerivPer`) as an element of `W1p d (ofReal γ̄)`; it takes exactly the challenge's periodic smooth-test identity |
| Monotone operators | `AnalysisBase.Monotone.weak_vi_of_strong_vi`, `weak_vi_on_testSet_of_regularized_weak_vi`, `weak_vi_of_regularized_weak_vi` (`Monotone/VanishingRegularization.lean`) | Minty form, and the template for the limit; the existing lemmas fix the operator, and T3's operator changes with `k` but is **eventually constant at each test**, so a short variant is needed |
| Weak compactness | `FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive`, used through `SimplePower.reflexive_X` | P7 extraction |
| Convex calculus | `AnalysisBase.Convex.infConvolution` (`Spec/Convex/Basic.lean`, `EReal`-valued), `infConvolution_eq_iInf`, `infConvolution_subgradient_at_minimizer` (`Convex/Calculus.lean:327`), `Convex/FrechetTouching.lean` (touching test functions give Fréchet super/subdifferentials) | P1(iii) optimality conditions and differentiability; usable on fixed `(x, m)` slices |
| Mathlib | `strictConvexOn_rpow`, `StrictConvexSpace` for `EuclideanSpace`, `Measurable.iInf` over a countable index, `ConvexOn` differentiability lemmas, Hölder and finite-measure inclusions | kernel, measurability, integrability |

As the T2 roadmap found, the library's infimal-convolution calculus gives **neither the
measurability of `H^ε` in `x` nor the estimates of P3**: it works on one function at a time,
`EReal`-valued, with no parameters. Its subgradient-at-minimizer theorem is still the right
tool for the two inclusions of P1(ii) on each `(x, m)` slice.

## New pieces

Each is stated in words; the formal statements are fixed by each packet's proposal.

1. **The kernel.** `K(q) = ‖q‖₂ + ‖q‖₂^α`, with the Euclidean norm of `q` read through
   `WithLp.toLp 2`. Continuity, `K(0) = 0`, `K ≥ 0`, strict convexity, `K(q) ≥ ‖q‖_∞^α`,
   every `g` with `‖g‖₂ ≤ 1` (or `‖g‖₁ ≤ 1` in sup-norm duality) is a subgradient at `0`, and
   every subgradient at `q` has size at most `1 + α‖q‖₂^{α−1}`. Paper 1617–1622, 1803–1808,
   1925. The paper's `|q|` is Euclidean; the challenge's `‖·‖` on `Point d` is the sup norm,
   under which `‖q‖ + ‖q‖^α` is **not** strictly convex. The sibling met the same point and
   uses a Euclidean kernel (`Kernel.lean:591`, `K_euclidean`).
2. **Existence, uniqueness and continuity of the minimizer** on a full-measure good set `G` of
   `x` (where (A1), (H1) and (A4) hold): coercivity of `q ↦ H(x,p−q,m) + K(q)/ε`, attainment,
   uniqueness, continuity of `(p,m) ↦ q^ε` on `m > 0` (P1(i)), and
   `|q^ε| ≤ C_ε|p| + Cm^{β/α} + C` (P3). Paper 1627–1660, 1798–1806.
3. **Definition and measurability of `H^ε`.** `H^ε` must be defined for **every** `x`, so
   that `periodic_H` and `measurable_H` hold everywhere, and equal the true infimum on `G`.
   The paper's argument, P1(ii), goes through the inverse of
   `s ↦ s + D\hat K(ε D_pH(x,s,m))` and is a sketch; the sibling spent about 7,700 lines
   (`Properties.lean`) on it. The proposed route is to define `H^ε` as an infimum over
   `q ∈ ℚ^d`: it is jointly Borel by `Measurable.iInf`, periodic everywhere, and on `G` equals
   the infimum over `ℝ^d` because `H(x,·,m)` is continuous there. **This changes the proof of
   one sub-step, not the strategy, and the owner chose it on 10 December 2026 (decision 1).** `DpHε` is then
   `DpH(x, p − q^ε(x,p,m), m)` with a chosen minimizer, needing no measurability.
4. **Derivative formula and (H1) for `H^ε`.** Both inclusions of
   `inf-conv.diff-relation1`, and `HasFDerivAt (Hε x · m) (dotFunctional (DpHε x p m)) p` on
   `G`: `Hε(x,·,m)` is convex and touched from above at `p` by the differentiable
   `p' ↦ H(x,p'−q*,m) + K(q*)/ε`, so it is differentiable there with that gradient.
   Continuity of `Hε` and `DpHε` in `(p,m)` from item 2. Assembles `RegularityH Hε DpHε`.
   Paper 1662–1693.
5. **Monotonicity of `H^ε`** (`lem:H.delta.monotone`, 1754–1778), giving
   `HypothesisMonotone Hε DpHε`. The algebra is as in P2; the two extra terms use the first
   inclusion and the subgradient inequality for `K`.
6. **Growth of `H^ε`** (`prop:boundsHepsilon`, 1781–1818): `HypothesisPowerGrowth Hε DpHε`
   with constant `C_ε`, and the two uniform bounds with a constant `c` independent of
   `0 < ε ≤ 1`: `Hε(x,0,m) ≤ −m^β/c + c` and `Hε ≥ ‖p‖^α/c − c(m^β+1)`, both with the sup norm.
   Norm-equivalence constants (`√d`) enter here.
7. **Uniform estimate with split constants.** For any `hmon`, `hpow` whose `H` also satisfies
   the zero-momentum and lower bounds with constant `c`, the bound on
   `‖w.1‖^{β̄} + ‖w.2‖^{γ̄}` and `‖w‖` for every solution of the `ε`-regularized VI depends on
   `c, α, β, d` and `‖V‖_{β̄'}` only. A restatement of `MFG.Weak.PowerGrowth` lines 163–564.
   Paper 1881–1899 with 1190–1275.
8. **Stabilization** (P6, 1923–1941). On `G`, if `‖D_pH(x,p,m)‖ ≤ M` and `ε < ε₀(M, d)`, then
   `q^ε(x,p,m) = 0`, `Hε(x,p,m) = H(x,p,m)` and `DpHε(x,p,m) = DpH(x,p,m)`. The paper writes
   `δK(0) = B_1(0)`; for the Euclidean kernel the subdifferential at `0` is the closed unit
   ball, and the strict inequality `|D_pH| < M` makes the open-or-closed reading immaterial.
9. **Test pairs.** For `IsWeakSolutionTestPair Dυ μ υ`: an element `v ∈ K` of `X` whose
   representatives are `μ, υ, Dυ` a.e. (`exists_w1p_of_cube` at exponent `γ̄`, `L^∞ ⊂ L^p` on
   the cube); `‖DpH(x,Dυ x,μ x)‖ ≤ M` a.e. because `f` is continuous on the compact set
   `{‖p‖ ≤ ‖Dυ‖_∞, c ≤ m ≤ ‖μ‖_∞}` (this uses the **uniform** `f`); `H(x,Dυ,μ)` is essentially
   bounded, above by `H(x,0,μ) + DpH(x,Dυ,μ)·Dυ` (convexity) and below by (A4.3). So one
   `ε₀` serves almost every `x`.
10. **Limit passage and assembly.** With `ε_n = 1/(n+1)` and `w_n` from P4: the Minty form;
    the eventual equality `A_{ε_n}(v) = A_{ε_{n₀}}(v)` of dual elements for `n ≥ n₀(v)` (equal
    integrands a.e. by items 8–9, then `A_apply`); a short variant of
    `weak_vi_on_testSet_of_regularized_weak_vi` for operators eventually constant at each
    test; extraction; and `0 ≤ A_{ε_{n₀}}(v)(v − w)`, rewritten by `A_apply` as the integral of
    the challenge's weak integrand at `m = densityRep w`, `u = valueRep w`,
    `Du = gradientRep w`. Integrability of that integrand comes from `A_apply`'s own
    integrability lemma for `H^{ε_{n₀}}` and the pointwise equality. Then
    `solutionRegularity_representatives` gives the second conjunct, and the solution module
    `Papers/FerreiraGomesUcer2025/MainTheorems.lean` gains the third theorem. Paper 1945–1986.

Nothing here strengthens a hypothesis: (A4)'s bounds, the (A1) monotonicity and the Borel
measurability of `H` are all that is used, and `H` is never modified at `m = 0`. The weak
solution only tests positive densities, and `H^ε`'s boundary values are handled inside T1
by `SimplePower.Hfin`.

## The sibling as a guide

`../stationary MFG/StationaryMFG/Theorems/InfimalConvolution/` proves this theorem in 39,911
lines (`PaperMain.lean:26`), on that project's own congestion and Banach machinery. Measured
by file:

| Sibling file | Lines | Content | Here |
|---|---|---|---|
| `Kernel.lean` | 1,883 | Euclidean kernel, strict convexity, `\hat K`, `D\hat K` | item 1; `\hat K` not needed (decision 1) |
| `InfConv.lean` | 2,308 | `Hdelta` as `⨅ q`, attainment, `qStar` | items 2–3 |
| `Properties.lean` | 7,665 | the semi-explicit measurability through `M^ε` and its inverse | replaced by the countable infimum (decision 1) |
| `Envelope.lean` | 230 | a continuous subgradient field is the Fréchet derivative | item 4, worth reading first |
| `Monotone.lean` | 418 | `lem:H.delta.monotone` | item 5 |
| `Stabilization.lean` | 428 | remark `observation`, `eps0` | item 8 |
| `Apriori.lean`, `AprioriDrain.lean` | 189 + 9,388 | the uniform estimate on its own VI predicate | item 7, a restatement here |
| `CoercivityAE.lean`, `Existence.lean`, `Aepsilon.lean`, `BanachBridge.lean` | 1,132 + 4,301 + 132 + 4,280 | operator, coercivity, Banach carrier | T1's `SimplePower` layer, already proved |
| `Compactness.lean`, `LimitPassage.lean`, `Main.lean` | 1,931 + 2,532 + 2,464 | extraction, limit, assembly | items 9–10 |
| `PaperBoundary.lean`, `PaperRepresentative.lean`, `PaperGrowth.lean`, `PaperMain.lean` | 379 | the sibling replaces `H` at zero and `DpH` by a measurable representative | not needed: no `DpH` measurability field here, and `Hfin` handles zero |

The hard steps it shows are the ones above: strict convexity forces the Euclidean kernel;
measurability is the most expensive part if done the paper's way; the uniform estimate needs
constants split from `C_ε` (its `CoercivityAE.lean` header says so); and the limit needs one
`ε₀` for almost every `x`, which is where the uniform majorant enters. As for T1 and T2
(`docs/PORT_PILOT.md`), this roadmap proposes to **reprove, not port**: the sibling's 33,000
lines of operator, Banach and drain code duplicate what `SimplePower` already proves on the
current API.

## Size estimate

New physical Lean lines after reuse, including helpers, docstrings and the adapter, as in the
T2 roadmap. Engineering ranges, not measurements. Files of 400–800 lines, under the
1,000-line cap.

| Packet | New pieces | New lines |
|---|---|---|
| `FGU-WG-KERNEL` | 1 | 250–500 |
| `FGU-WG-MINIMIZER` | 2 | 600–1,100 |
| `FGU-WG-REGULARITY` | 3, 4 | 600–1,200 |
| `FGU-WG-MONOTONE` | 5 | 250–500 |
| `FGU-WG-BOUNDS` | 6 | 400–800 |
| `FGU-WG-APRIORI` | 7 | 300–700 |
| `FGU-WG-STABILIZE` | 8 | 150–350 |
| `FGU-WG-TESTS` | 9 | 400–800 |
| `FGU-WG-LIMIT` | 10 | 650–1,150 |
| **Total** | | **3,600–7,100** |

For scale: this package is 7,339 lines with its challenge and `Spec/`; `SimplePower/` is
about 1,900 lines over the library's `MFG.Weak.PowerGrowth` (about 2,600 lines in
`lean/MFG/Weak/PowerGrowth*.lean`). Decision 1 avoids the paper's measurability argument, which would have added 2,000–5,000
lines to `FGU-WG-REGULARITY`.

## Fidelity points

From the note's Fidelity section and the registry's 11 open findings. None is resolved here.

| Point | Affects the route? |
|---|---|
| `FGU-UNIFORM-BOUND` (`f` uniform in `x`) | **Yes, essentially.** Item 9 uses one compact-set bound on `f` for almost every `x`, giving one `ε₀` and `L^∞` bounds on `H`, `DpH` at a test. With an `x`-dependent `f` this step would need a different argument. The challenge has the uniform reading, so the route is sound for the target as stated. |
| `FGU-SUP-NORM` | **Yes.** The kernel must use the Euclidean norm (item 1), and items 1, 6 and 8 carry `√d` factors between norms. No statement changes. |
| `FGU-BOREL` | **Yes, favourably.** `measurable_H` asks for joint Borel measurability everywhere; the countable infimum of item 3 gives exactly that. The Lebesgue case stays with `FGU-LEBESGUE-COROLLARY`, which now depends on this task too. |
| `FGU-WEAK-INTEGRABILITY` | **Yes.** The weak integrand's integrability is part of the conclusion and is proved in item 10, not assumed. |
| `FGU-TEST-PAIR-REPRESENTATIVE` | Mildly. The pointwise lower bound `c ≤ μ x` makes `μ > 0` everywhere, which simplifies item 9; nothing depends on the essential-infimum reading. |
| `FGU-PERIODIC-POTENTIAL`, `FGU-CUBE-MODEL` | Only in that `H^ε` must be periodic everywhere, which it inherits; `V` periodic is passed through to T1. |
| `FGU-DIMENSION` | No: `[Fact (0 < d)]` is in the target; no `d = 0` case is needed. |
| `FGU-EXTENSION-AT-ZERO` | No: the original `H` is never evaluated at `m = 0`; `H^ε`'s finite extension is T1's `Hfin`. |
| `FGU-FLUX`, `FGU-WEAK-DERIVATIVE-DOMAIN` | No: T3 has no flux, and the returned `u` is in `L^{γ̄}`. |

## Packets, in dependency order

Module paths are under `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/`,
namespace `Papers.FerreiraGomesUcer2025.WeakGrowth`, except `FGU-WG-APRIORI`, which is the new library file
`lean/MFG/Weak/PowerGrowthAprioriSplit.lean` (decision 2). Claude runs every packet (decision 4). Effort follows `AGENTS.md`: the highest effort for the
hard proofs, high effort for the rest.

| # | ID | Statement in words | Paper | Depends on | Size | Effort (Claude) |
|---|---|---|---|---|---|---|
| 1 | `FGU-WG-KERNEL` | The Euclidean kernel `K`: continuity, strict convexity, comparison with the sup norm, subgradients at `0` and their bound elsewhere | 1617–1622, 1806, 1925 | none | 250–500 | high |
| 2 | `FGU-WG-MINIMIZER` | On a full-measure good set: attainment and uniqueness of the minimizer `q^ε`, its continuity in `(p,m)`, and its size bound | 1627–1660, 1798–1806 | 1 | 600–1,100 | highest |
| 3 | `FGU-WG-REGULARITY` | `H^ε` defined everywhere as a countable infimum: Borel, periodic, equal to the true minimum on the good set; the two inclusions; the derivative formula; `RegularityH Hε DpHε` | 1662–1693 | 2 | 600–1,200 | highest |
| 4 | `FGU-WG-MONOTONE` | Lasry–Lions monotonicity of `(Hε, DpHε)`, hence `HypothesisMonotone Hε DpHε` | 1754–1778 | 3 | 250–500 | high |
| 5 | `FGU-WG-BOUNDS` | `HypothesisPowerGrowth Hε DpHε` with constant `C_ε`, and the zero-momentum and lower bounds with one constant for all `0 < ε ≤ 1` | 1781–1818 | 3 | 400–800 | high |
| 6 | `FGU-WG-APRIORI` | T1's uniform estimate with the constant of the lower and zero-momentum bounds split from `hpow.C` | 1881–1899, 1190–1275 | none | 300–700 | high |
| 7 | `FGU-WG-STABILIZE` | If `‖DpH‖ ≤ M` and `ε < ε₀(M)` then `q^ε = 0`, `Hε = H`, `DpHε = DpH` | 1923–1941 | 1, 2 | 150–350 | high |
| 8 | `FGU-WG-TESTS` | A weak test pair is an element of `K`, with `L^∞` bounds on `H` and `DpH` along it, and one `ε₀` for almost every `x` | 286–312, 1963–1967 | 7 | 400–800 | highest |
| 9 | `FGU-WG-LIMIT` | The regularized solutions, their uniform bound, the Minty form, the eventually constant limit, the weak integrand and its integrability, and the target theorem in the solution module | 1838–1854, 1945–1986 | 4, 5, 6, 8 | 650–1,150 | highest |

Packets 1 and 6 can start at once and in parallel. Then 2, then 3; after 3, packets 4, 5 and
7 are independent of each other; 8 after 7; 9 last. The suggested first milestone is
packets 1–5 with `hmonε` and `hpowε` built, and `exists_regularized_vi` instantiated for
`H^ε`: that proves P4 and is the measured point for re-estimating the rest.

Each packet, when delegated, needs its own `packet.toml` with an allowlist, and its proposal
fixes the exact Lean statements. A packet that adds a library file also adds its notes.
`FGU-WG-LIMIT` alone touches `MainTheorems.lean` (the solution module), and nothing touches
`Spec/` or the challenge.

## Questions put to the owner

Answered on 10 December 2026; see [Owner's decisions](#owners-decisions).

1. **Measurability of `H^ε` (deviation in one sub-step).** The paper proves measurability
   through the semi-explicit formula and the inverse of `M^ε` (1668–1686), as the sibling did
   in about 7,700 lines. The proposal is to define `H^ε` as the infimum over `q ∈ ℚ^d` and
   show it equals the infimum over `ℝ^d` where `H(x,·,m)` is continuous. Everything else in
   P1 follows the paper. Accept the countable infimum, or follow the paper's formula?
2. **Library or package.** The generic parts are reusable: the kernel and the parametric
   minimizer facts (items 1–2), and the split-constant estimate (item 7), which extends
   `MFG.Weak.PowerGrowth`. The rule says reusable mathematics goes to the library, but each
   library theorem then needs a note and audits, and editing `PowerGrowthApriori.lean`
   would touch the proofs of approved results. Proposed: item 7 as a **new** library file
   `lean/MFG/Weak/PowerGrowthAprioriSplit.lean`, leaving the approved statements and proofs
   unchanged; items 1–2 in the paper package. Agree, or put items 1–2 in
   `AnalysisBase/Convex` too?
3. **Same `ε` in both regularizations.** The paper uses one `ε` for the infimal convolution
   and for the operator's `ε|u|^{γ̄−2}u` term. The plan follows it, with `ε_n = 1/(n+1)` and
   `ε ≤ 1`. An alternative uses T1's already-unregularized VI
   (`SimplePower.exists_unregularized_vi`) for each `H^ε`, which removes one limit term but
   departs from the paper's P4. Keep the paper's single `ε`? (Recommended.)
4. **Who runs the packets.** Codex, an Opus subagent, or Antigravity, and in what order? The
   standing rule is that agents run only when you ask; nothing has been delegated.
5. **Audit families for new notes.** If anything goes in the library, its notes need
   audits from every family but the author's. Which systems should be queued?

## Owner's decisions

Recorded 10 December 2026, as relayed by the parent session: "Accept 1–3, Claude".

1. **Measurability by the rational infimum.** `H^ε` is defined for every `x` as the infimum
   over `q ∈ ℚ^d`, which is jointly Borel and periodic everywhere, and is shown to equal the
   infimum over `ℝ^d` where `H(x,·,m)` is continuous. This is a deviation from the paper in
   **how measurability is proved** (the paper's semi-explicit formula, lines 1668–1686), not in
   the strategy or the statement. The owner chose it. `FGU-WG-REGULARITY` follows it, and the
   Fidelity section of `FGU-Theorem-Weak-Growth`, when the proof lands, must say that the
   rational-infimum route was the owner's choice.
2. **Library placement.** The split-constant uniform estimate (`FGU-WG-APRIORI`) goes in the
   new library file `lean/MFG/Weak/PowerGrowthAprioriSplit.lean`, leaving the approved
   statements and proofs of `PowerGrowthApriori.lean` unchanged. The kernel and minimizer
   (`FGU-WG-KERNEL`, `FGU-WG-MINIMIZER`) stay in the paper package.
3. **One `ε`.** One `ε` drives both the infimal convolution and the operator's regularizer,
   as in the paper, with `ε_n = 1/(n+1)` and `ε ≤ 1`.
4. **Claude runs all packets.** No Codex dispatch; the packets' effort column applies to Claude.

Question 5, on audit families for the library notes, wasn't answered and stays open.

## Not done here

No Lean was written or built, no signature appendix was compiled (unlike the T2 roadmap),
and no packet was delegated. The sizes are estimates against this package's T1 and T2,
not measurements.
