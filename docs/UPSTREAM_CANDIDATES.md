# Mathlib Upstream Candidates in `lean/AnalysisBase/`

**Task:** `UPSTREAM-CANDIDATES`
**Baseline checked:**
- Pinned Mathlib `v4.35.0` (`56a005855ea17e0b0958f73ec801ae140b0a1679` in `work/UPSTREAM-CANDIDATES`; `074063781836922cb02701cd12943c9f51731afa` on current `main`),
- Current upstream `leanprover-community/mathlib4` (`master` / `mathlib4_docs`), and
- `TauCeti` (`v4.35.0`), noted where a parallel proof exists in `TauCeti` so upstreaming PRs can be coordinated rather than duplicated.
- Scope audited: all `lean/AnalysisBase/` modules on `main` (marking `[main-base]` for modules already on `7abfea2` and `[main]` for modules landed on `main` since `7abfea2`) plus all unlanded branches with commits reported by `python3 tools/mfg.py watch` (`[unlanded: work/<ID>]`).

---

## Summary Ranking Table

| Rank | Candidate | Branch Status | Source File(s) & Current Size | Est. Mathlib PR Size |
|---:|---|---|---|---|
| **1** | **Milman–Pettis theorem & sequential Eberlein–Šmulian** (fills `#1 TODO` in `Mathlib/Analysis/Convex/Uniform.lean`) | `[main-base]` | `FunctionalAnalysis/ReflexiveGeneral.lean` (406L), `Reflexive.lean` (194L) | 2 PRs (~280L + ~260L) |
| **2** | **Clarkson's 1st & 2nd inequalities + `UniformConvexSpace (Lp ℝ p μ)` (`1 < p < ∞`)** | `[main-base]` | `Lp/Clarkson.lean` (400L), `Lp/ClarksonSecond.lean` (625L) | 2 PRs (~350L + ~550L) |
| **3** | **Radon–Riesz (Kadec–Klee) property of uniformly convex spaces** | `[main]` | `FunctionalAnalysis/RadonRiesz.lean` (104L) | 1 PR (~95L) |
| **4** | **Littlewood–Lyapunov log-convexity of `eLpNorm`** | `[main-base]` | `Lp/Lyapunov.lean` (73L) | 1 PR (~70L) |
| **5** | **Continuous subgradient field implies Fréchet differentiability & $C^1$** | `[main-base]` | `Convex/Subgradient.lean` (72L) | 1 PR (~75L) |
| **6** | **Ekeland's variational principle & Caristi's fixed-point theorem** | `[main]` | `Convex/Ekeland.lean` (360L) | 1 PR (~310L) |
| **7** | **De la Vallée Poussin superlinear criterion for uniform integrability** | `[main]` | `Lp/ValleePoussin.lean` (250L) | 1 PR (~240L) |
| **8** | **Stampacchia variational inequality on Hilbert spaces** | `[main-base]` | `Monotone/Stampacchia.lean` (200L) | 1 PR (~185L) |
| **9** | **Brezis–Lieb lemma & norm-convergence refinement on $L^p$** | `[main]` | `Lp/AeLimits.lean` (574L; core ~240L) | 1 PR (~230L) |
| **10** | **Minkowski's integral inequality (`lintegral` & `eLpNorm`, `1 ≤ p ≤ ∞`)** | `[main-base]` / `[main]` | `Lp/MinkowskiIntegral.lean` (161L), `Lp/MinkowskiIntegralTop.lean` (100L) | 1 PR (~220L) |
| **11** | **Young's convolution inequality (`1 + r⁻¹ = p⁻¹ + q⁻¹`)** | `[main-base]` | `Lp/Young.lean` (363L) | 1 PR (~320L) |
| **12** | **Schauder's compact-adjoint theorem & Riesz–Fredholm spectrum** | `[unlanded: work/FA-COMPACT-OPERATORS]` | `FunctionalAnalysis/CompactOperators.lean` (668L) | 2 PRs (~220L + ~340L) |
| **13** | **Infinite-dimensional spectral theorem (`HilbertBasis` of eigenvectors) for compact self-adjoint operators** | `[unlanded: work/FA-SPECTRAL-COMPACT]` | `FunctionalAnalysis/SpectralCompact.lean` (589L) | 1–2 PRs (~280L + ~220L) |
| **14** | **Bounded Banach Closed Range Theorem & adjoint surjectivity criteria** | `[unlanded: work/FA-CLOSED-RANGE]` | `FunctionalAnalysis/ClosedRange.lean` (635L) | 2 PRs (~280L + ~320L) |
| **15** | **Kakutani's theorem & Banach–Dieudonné–Krein–Šmulian theorem** | `[unlanded: work/FA-KAKUTANI]`, `[work/FA-KREIN-SMULIAN]` | `FunctionalAnalysis/Kakutani.lean` (300L), `KreinSmulian.lean` (433L) | 2 PRs (~270L + ~390L) |
| **16** | **Quotient/subspace dual isometries, reflexivity & `UniformConvexSpace (E ⧸ M)`** | `[unlanded: work/FA-QUOTIENTS]` | `FunctionalAnalysis/Quotients.lean` (307L) | 1–2 PRs (~290L) |
| **17** | **Measurable essential suprema (`L⁰` order completeness, Bogachev Thm. 4.7.1)** | `[unlanded: work/LP-ESSENTIAL-ENVELOPE]` | `Lp/EssentialEnvelope.lean` (296L) | 1 PR (~260L) |
| **18** | **Disintegration of finite signed measures** | `[main]` | `BoundedVariation/SignedDisintegration.lean` (174L) | 1 PR (~175L) |
| **19** | **Finite-codimensional & finite-defect complemented subspaces (Brezis §11.1)** | `[unlanded: work/FA-FINITE-CODIMENSION]` | `FunctionalAnalysis/FiniteCodimension.lean` (319L) | 1 PR (~280L) |
| **20** | **$L^p$ duality `(Lp ℝ p μ)* ≃ₗᵢ Lp ℝ q μ` (`1 ≤ p < ∞`, `σ`-finite `μ`) & Dunford–Pettis** | `[main-base]` / `[main]` | `Lp/Duality*.lean` (5 files, 1,222L), `Lp/DunfordPettis.lean` (540L) | 3–4 PRs (~300–450L each) |
| **21** | **Carathéodory joint measurability, Scorza–Dragoni, & Krasnosel'skii Nemytskii operators** | `[main]` / `[main-base]` | `Lp/CaratheodoryFunctions.lean` (383L), `Lp/Nemytskii.lean` (291L) | 2 PRs (~320L + ~260L) |
| **22** | **Weak-gradient characterization of Lipschitz functions ($W^{1,\infty}(\mathbb{R}^n) \leftrightarrow C^{0,1}$)** | `[unlanded: work/LIPSCHITZ-WEAK-DERIVATIVES]` | `Sobolev/LipschitzWeak.lean` (653L) | 2 PRs (~250L + ~350L) |
| **23** | **Fenchel–Moreau biconjugation & Fenchel–Rockafellar convex duality** | `[main-base]` / `[main]` | `Convex/Duality.lean` (318L), `Biconjugation.lean` (394L), `FenchelRockafellar.lean` (807L) | 3–4 PRs (~300–400L each) |
| **24** | **Layer-cake $L^p$ norm, Marcinkiewicz interpolation, & Riesz–Thorin interpolation** | `[unlanded: work/LP-MARCINKIEWICZ]`, `[work/LP-RIESZ-THORIN]` | `Lp/Marcinkiewicz.lean` (996L), `Lp/RieszThorin.lean` (1,164L) | 3–4 PRs (~350–450L each) |

---

## Tier 1: Immediate, High-ROI, Standalone Mathlib PRs (Ranks 1–9)

These candidates are already on `main`, have zero (or 1-line inlineable) project-specific dependencies, require minimal API negotiation, and fill conspicuous gaps in Mathlib.

### 1. Milman–Pettis Theorem & Sequential Eberlein–Šmulian
- **Declarations:**
  - `AnalysisBase.FunctionalAnalysis.reflexive_of_uniformConvexSpace` (Milman–Pettis)
  - `AnalysisBase.FunctionalAnalysis.separableSpace_of_separableSpace_strongDual` (Brezis Thm. 3.26)
  - `AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive` (sequential Eberlein–Šmulian without separability)
  - Supporting permanence lemmas: `reflexive_prod`, `reflexive_pi`, `reflexive_of_isClosed`, `exists_subseq_weakly_tendsto`
- **Files & status:** `lean/AnalysisBase/FunctionalAnalysis/ReflexiveGeneral.lean` (406 lines) and `lean/AnalysisBase/FunctionalAnalysis/Reflexive.lean` (194 lines) — **`[main-base]`**, zero `Spec` imports.
- **What Mathlib has nearby:** `Mathlib/Analysis/Convex/Uniform.lean` defines `UniformConvexSpace E` and **explicitly lists `* Milman-Pettis` as the first item under `## TODO` (line 24)**! `Mathlib/Analysis/Normed/Module/DoubleDual.lean` defines `NormedSpace.inclusionInDoubleDual`, and `Mathlib/Analysis/Normed/Module/WeakDual.lean` proves Banach–Alaoglu (`WeakDual.isCompact_polar`), stopping short of reflexivity permanence, Milman–Pettis, and Eberlein–Šmulian. (Also absent from `TauCeti`.)
- **Needed for Mathlib style:**
  1. Coordinate on Zulip whether Mathlib wants a lightweight `Prop` class `IsReflexive 𝕜 E` (wrapping `Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)`) or direct lemmas about `Surjective (inclusionInDoubleDual 𝕜 E)`.
  2. Generalize `reflexive_prod`, `reflexive_pi`, `reflexive_of_isClosed`, and `separableSpace_of_separableSpace_strongDual` from `ℝ` to `[RCLike 𝕜]` (`UniformConvexSpace` in Mathlib is already over `ℝ`, so `reflexive_of_uniformConvexSpace` needs no scalar change).
  3. Express weak convergence in `exists_subseq_weakly_tendsto_of_reflexive` using `Tendsto (toWeakSpace 𝕜 E ∘ u ∘ φ) atTop (𝓝 (toWeakSpace 𝕜 E x))` alongside the pointwise `StrongDual` iff.
- **Size estimate:** Split into 2 clean PRs: **~280 lines** (reflexivity permanence + Milman–Pettis in `Analysis/Convex/Uniform.lean` or `Analysis/Normed/Module/Reflexive.lean`) and **~260 lines** (dual separability + sequential Eberlein–Šmulian).

### 2. Clarkson's First & Second Inequalities and `UniformConvexSpace (Lp ℝ p μ)` (`1 < p < ∞`)
- **Declarations:**
  - `AnalysisBase.Lp.scalar_clarkson_p_ge_two`, `eLpNorm_add_pow_add_eLpNorm_sub_pow_le`, `norm_add_rpow_add_norm_sub_rpow_le`, `uniformConvexSpace_of_two_le`
  - `AnalysisBase.Lp.scalar_clarkson_second`, `clarkson_second`, `uniformConvexSpace_lp`
- **Files & status:** `lean/AnalysisBase/Lp/Clarkson.lean` (400 lines) and `lean/AnalysisBase/Lp/ClarksonSecond.lean` (625 lines) — **`[main-base]`**, zero `Spec` imports.
- **What Mathlib has nearby:** `Mathlib/Analysis/Convex/Uniform.lean` (`UniformConvexSpace`), `Mathlib/Analysis/InnerProductSpace/Convex.lean` (`InnerProductSpace.toUniformConvexSpace`, which covers only `p = 2`), and `Mathlib/MeasureTheory/Function/LpSpace/Basic.lean`. Neither Clarkson's inequalities nor `UniformConvexSpace (Lp ...)` for `p ≠ 2` is in Mathlib (`v4.35.0` or `master`) or `TauCeti` (which only proves strict convexity of `Lp`).Combined with Rank #1, this immediately gives reflexivity of `Lp ℝ p μ` for arbitrary (even non-`σ`-finite!) measures `μ` and `1 < p < ∞`!
- **Needed for Mathlib style:**
  1. Expose `uniformConvexSpace_lp` as a typeclass `instance` under `[Fact (1 < p)] [Fact (p < ∞)]` (matching `[Fact (1 ≤ p)]` in `MeasureTheory/Function/LpSpace/Basic.lean`), while keeping the explicit-hypothesis theorem `uniformConvexSpace_of_one_lt`.
  2. Move the two scalar inequalities (`scalar_clarkson_p_ge_two`, `scalar_clarkson_second`) to `Mathlib/Analysis/MeanInequalitiesPow.lean` (extending to `ℂ` / `[RCLike 𝕜]` via `RCLike.norm_conj` if desired, or `ℝ` first).
- **Size estimate:** 2 PRs: **~350 lines** (`Clarkson` for `2 ≤ p < ∞`) and **~550 lines** (`ClarksonSecond` for `1 < p ≤ 2` + `UniformConvexSpace (Lp ℝ p μ)` instance).

### 3. Radon–Riesz (Kadec–Klee) Property of Uniformly Convex Spaces
- **Declarations:**
  - `AnalysisBase.FunctionalAnalysis.tendsto_of_weakly_tendsto_of_norm_le`
  - `AnalysisBase.FunctionalAnalysis.Lp_tendsto_of_weakly_tendsto_of_norm_tendsto`
- **File & status:** `lean/AnalysisBase/FunctionalAnalysis/RadonRiesz.lean` (104 lines) — **`[main]`**, zero `Spec` imports.
- **What Mathlib has nearby:** `Mathlib/Analysis/Convex/Uniform.lean` (`UniformConvexSpace`) and `Mathlib/Topology/Algebra/Module/WeakBilin.lean` (`WeakSpace`). Absent from Mathlib and `TauCeti`.
- **Needed for Mathlib style:** Generalize the index filter from `ℕ` (`atTop`) to any `[NeBot l]` (`l : Filter ι`), state weak convergence via `WeakSpace ℝ E` (plus a convenience wrapper for `∀ f : StrongDual ℝ E, Tendsto (f ∘ u) l (𝓝 (f x))`), and drop the `Lp` corollary into `MeasureTheory/Function/LpSpace/` once Rank #2 lands.
- **Size estimate:** Single PR of **~95 lines** into `Mathlib/Analysis/Convex/Uniform.lean`.

### 4. Littlewood–Lyapunov Log-Convexity / Interpolation of `eLpNorm`
- **Declaration:** `AnalysisBase.Lp.eLpNorm_lyapunov`
- **File & status:** `lean/AnalysisBase/Lp/Lyapunov.lean` (73 lines) — **`[main-base]`**, zero `Spec` imports.
- **What Mathlib has nearby:** `Mathlib/MeasureTheory/Function/LpSeminorm/Basic.lean` and `Mathlib/MeasureTheory/Integral/MeanInequalities.lean` (`ENNReal.lintegral_mul_le_one_top`, `lintegral_Lp_mul_le_Lq_mul_Lr`). Already proved in full Bochner generality (`[NormedAddCommGroup F]`, arbitrary `Measure α`, `0 < p₀, p₁ ≤ ∞`, including the `p₁ = ∞` endpoint!).
- **Needed for Mathlib style:** Rename to `MeasureTheory.eLpNorm_interp_le` or `eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow` in `MeasureTheory/Function/LpSeminorm/CompareExp.lean` and add a `MemLp` corollary (`MemLp.of_exponent_between`).
- **Size estimate:** Single micro-PR of **~70 lines** — ready almost verbatim.

### 5. Continuous Subgradient Selection Implies Fréchet Differentiability and $C^1$
- **Declarations:**
  - `AnalysisBase.Convex.hasFDerivAt_of_continuous_subgradient`
  - `AnalysisBase.Convex.contDiff_of_continuous_subgradient`
- **File & status:** `lean/AnalysisBase/Convex/Subgradient.lean` (72 lines) — **`[main-base]`**, zero `Spec` imports.
- **What Mathlib has nearby:** `Mathlib/Analysis/Convex/Deriv.lean` (one-dimensional left/right derivatives of convex functions) and `Mathlib/Analysis/Calculus/FDeriv/Basic.lean`. Absent from Mathlib.
- **Needed for Mathlib style:** Generalize immediately from `[InnerProductSpace ℝ E]` with `g : E → E` (`⟪g x, y - x⟫`) to arbitrary `[NormedAddCommGroup E] [NormedSpace ℝ E]` with `g : E → StrongDual ℝ E` (`g x (y - x)` and `‖g y - g x‖ * ‖y - x‖` via `le_opNorm` — the exact same 25-line proof works verbatim!), plus an `InnerProductSpace` specialization.
- **Size estimate:** Single micro-PR of **~75 lines** in `Mathlib/Analysis/Convex/Deriv.lean` or `FDeriv.lean`.

### 6. Ekeland's Variational Principle & Caristi's Fixed-Point Theorem
- **Declarations:**
  - `AnalysisBase.Convex.ekeland_variational_principle_real`
  - `AnalysisBase.Convex.ekeland_variational_principle`
  - `AnalysisBase.Convex.caristi_fixed_point`
  - `AnalysisBase.Convex.almost_critical_minimizing_sequence`
- **File & status:** `lean/AnalysisBase/Convex/Ekeland.lean` (360 lines) — **`[main]`**.
- **What Mathlib has nearby:** `Mathlib/Topology/MetricSpace/Contracting.lean` (Banach contraction theorem) and `Mathlib/Topology/Semicontinuity/Basic.lean` (`LowerSemicontinuous`). Neither Ekeland's variational principle nor Caristi's fixed-point theorem is in Mathlib (`v4.35.0` or `master`) or `TauCeti`.
- **Needed for Mathlib style:**
  1. Remove the `import AnalysisBase.Spec.Convex.Basic` dependency (`IsProper f`) by stating the `EReal` version directly under `(∃ x, f x < ⊤)` and `(∀ x, f x ≠ ⊥)` (which is redundant anyway given `∃ m : ℝ, ∀ x, (m : EReal) ≤ f x`!).
  2. Generalize `[MetricSpace X]` to `[PseudoMetricSpace X]` (or `[EMetricSpace X]`) where clean, and place `ekeland_variational_principle_real` + `caristi_fixed_point` in a new file `Mathlib/Topology/MetricSpace/Ekeland.lean`, with `almost_critical_minimizing_sequence` in `Mathlib/Analysis/Normed/Module/`.
- **Size estimate:** Single self-contained PR of **~310 lines**.

### 7. De la Vallée Poussin Criterion for Uniform Integrability
- **Declarations:**
  - `AnalysisBase.Lp.uniformIntegrable_of_lintegral_superlinear_le`
  - `AnalysisBase.Lp.exists_superlinear_of_uniformIntegrable`
- **File & status:** `lean/AnalysisBase/Lp/ValleePoussin.lean` (250 lines) — **`[main]`**, zero `Spec` imports.
- **What Mathlib has nearby:** `Mathlib/MeasureTheory/Function/UniformIntegrable.lean` defines `UnifIntegrable` and `UniformIntegrable` and proves `L^p` (`p > 1`) boundedness implies uniform integrability, but lacks the de la Vallée Poussin iff characterization via a convex/increasing superlinear function $G$. Absent from `TauCeti` as well.
- **Needed for Mathlib style:** Generalize the codomain of `f : ι → α → ℝ` to `[NormedAddCommGroup E]` (`f : ι → α → E`, replacing `|f i x|` by `‖f i x‖`, since the dyadic tail-summation proof uses only norms and Markov's inequality) and add the combined `iff` theorem `MeasureTheory.uniformIntegrable_iff_exists_superlinear`.
- **Size estimate:** Single PR of **~240 lines** into `Mathlib/MeasureTheory/Function/UniformIntegrable.lean` (or `ValleePoussin.lean`).

### 8. Stampacchia's Variational Inequality on Hilbert Spaces
- **Declaration:** `AnalysisBase.Monotone.existsUnique_stampacchia`
- **File & status:** `lean/AnalysisBase/Monotone/Stampacchia.lean` (200 lines) — **`[main-base]`**, zero `Spec` imports!
- **What Mathlib has nearby:** `Mathlib/Analysis/InnerProductSpace/LaxMilgram.lean` (`IsCoercive`, `IsCoercive.continuousLinearEquivOfBilin`) and `Mathlib/Analysis/InnerProductSpace/Projection/Minimal.lean` (`exists_norm_eq_iInf_of_complete_convex`, `norm_eq_iInf_iff_real_inner_le_zero`). `Stampacchia.lean` already uses Mathlib's own `IsCoercive a` and generalizes `LaxMilgram.lean` from `K = ⊤` to any nonempty closed convex subset `K : Set H` via Banach contraction with metric projection!
- **Needed for Mathlib style:** Package the nonlinear metric-projection map `hilbertConvexProj` (`Mathlib/Analysis/InnerProductSpace/Projection/Minimal.lean` currently states existence `exists_norm_eq_iInf_of_complete_convex` without bundling the 1-Lipschitz map `K.convexProjection : H → H` — bundling that 1-Lipschitz projection is itself a great reusable Mathlib API addition!), then place `IsCoercive.existsUnique_stampacchia` alongside `LaxMilgram.lean`.
- **Size estimate:** Single PR of **~185 lines**.

### 9. Brezis–Lieb Lemma and Norm-Convergence Refinement in $L^p$
- **Declarations:**
  - `AnalysisBase.Lp.brezisLieb`
  - `AnalysisBase.Lp.tendsto_eLpNorm_sub_of_ae_tendsto_of_eLpNorm_tendsto`
  - (Plus `memLp_and_weakly_tendsto_of_ae_tendsto`, `memLp_and_weakly_tendsto_of_tendsto_L1` once $L^p$ duality lands)
- **File & status:** `lean/AnalysisBase/Lp/AeLimits.lean` (574 lines total; the `brezisLieb` half is ~240 lines and independent of $L^p$ duality) — **`[main]`**, zero `Spec` imports.
- **What Mathlib has nearby:** `Mathlib/MeasureTheory/Function/LpSeminorm/Basic.lean` and `Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean`. Absent from both Mathlib and `TauCeti`.
- **Needed for Mathlib style:** Extract `brezisLieb` and `tendsto_eLpNorm_sub_of_ae_tendsto_of_eLpNorm_tendsto` into a standalone file `Mathlib/MeasureTheory/Function/LpSeminorm/BrezisLieb.lean`, generalize from `f : ℕ → α → ℝ` (`1 < p`) to `f : ι → α → E` along a filter `l` for `[NormedAddCommGroup E]` and `0 < p < ∞` (using the elementary inequality $\big|\|a + b\|^p - \|a\|^p\big| \le \varepsilon \|a\|^p + C_\varepsilon \|b\|^p$, which depends only on the triangle inequality for `‖·‖`!).
- **Size estimate:** Single PR of **~230 lines**.

---

## Tier 2: Core Measure-Theoretic & Functional-Analytic Pillars (Ranks 10–19)

### 10. Minkowski's Integral Inequality (`1 ≤ p ≤ ∞`)
- **Declarations:** `AnalysisBase.Lp.lintegral_Lp_lintegral_le`, `AnalysisBase.Lp.eLpNorm_lintegral_le`
- **Files & status:** `lean/AnalysisBase/Lp/MinkowskiIntegral.lean` (161 lines, `[main-base]`) and `lean/AnalysisBase/Lp/MinkowskiIntegralTop.lean` (100 lines, `[main]`), zero `Spec` imports.
- **What Mathlib has nearby:** `Mathlib/MeasureTheory/Integral/MeanInequalities.lean` (`lintegral_Lp_add_le`, binary Minkowski) and `MeasureTheory/Integral/Prod.lean` (Tonelli/Fubini). *(Coordination note: `TauCeti` also has `MeasureTheory/Integral/MinkowskiIntegral.lean`.)*
- **Needed for Mathlib style:** Relax `[SigmaFinite μ] [SigmaFinite ν]` to `[SFinite μ] [SFinite ν]` (matching `MeasureTheory.lintegral_lintegral_swap` in Mathlib), and add a Bochner-norm corollary `eLpNorm (fun x => ∫ y, F x y ∂ν) p μ ≤ ∫⁻ y, eLpNorm (F · y) p μ ∂ν`.
- **Size estimate:** Single PR of **~220 lines**.

### 11. Young's Convolution Inequality on Abelian Measure Groups & $\mathbb{R}^d$
- **Declarations:** `AnalysisBase.Lp.young_convolution`, `AnalysisBase.Lp.young_convolution_euclidean`
- **File & status:** `lean/AnalysisBase/Lp/Young.lean` (363 lines) — **`[main-base]`**, zero `Spec` imports.
- **What Mathlib has nearby:** `Mathlib/Analysis/Convolution.lean` — notably, line 537 **already proves the key integrand step `eLpNorm_convolution_integrand_le`** for `[hpq : p.HolderTriple q r]`, stopping right before integrating/applying Minkowski's integral inequality to obtain full Young's inequality for `f ⋆[L] g`! *(Coordination note: `TauCeti` also has `MeasureTheory/Function/Lp/Convolution.lean`.)*
- **Needed for Mathlib style:** State for Mathlib's general continuous bilinear map `L : E →L[𝕜] E' →L[𝕜] F` and `[p.HolderTriple q r]` (instead of `ContinuousLinearMap.lsmul ℝ ℝ` and explicit `1 + r⁻¹ = p⁻¹ + q⁻¹`), building directly on `eLpNorm_convolution_integrand_le` in `Mathlib/Analysis/Convolution.lean`.
- **Size estimate:** Single PR of **~320 lines** (after or alongside Rank #10).

### 12. Schauder's Compact Adjoint Theorem & Full Riesz–Fredholm Spectrum
- **Declarations:**
  - `AnalysisBase.FunctionalAnalysis.schauder_compact_adjoint` ($T$ compact $\iff T^*$ compact)
  - `AnalysisBase.FunctionalAnalysis.fredholm_alternative` ($\dim \ker(I - T) = \operatorname{codim} \operatorname{ran}(I - T) < \infty$, index 0)
  - `AnalysisBase.FunctionalAnalysis.compact_operator_spectrum` ($0 \in \sigma(T)$ when $\dim E = \infty$, nonzero $\sigma(T)$ consists of eigenvalues and is finite or a null sequence)
- **File & status:** `lean/AnalysisBase/FunctionalAnalysis/CompactOperators.lean` (668 lines) — **`[unlanded: work/FA-COMPACT-OPERATORS]`**, zero `Spec` imports.
- **What Mathlib has nearby:** `Mathlib/Analysis/Normed/Operator/Compact/Basic.lean` and `Mathlib/Analysis/Normed/Operator/Compact/FredholmAlternative.lean` (which currently has **only** 3 declarations proving injectivity $\implies$ bijectivity of $I - \mu^{-1} T$, without Schauder's theorem, index equality $\dim \ker = \operatorname{codim} \operatorname{ran}$, or countability/accumulation at $0$ of `spectrum 𝕜 T`). *(Note: `TauCeti` has `Compact/RieszTheory.lean`, check before PR 2.)*
- **Needed for Mathlib style:** Generalize scalar field from `ℝ` to `[RCLike 𝕜]` (crucial for `spectrum 𝕜 T` over `ℂ`!), reuse `Compact/FredholmAlternative.lean`'s `hasEigenvalue_iff_mem_spectrum` instead of reproving it, and split into 2 PRs: **PR 1 (`IsCompactOperator.precomp_iff` — Schauder's theorem via Arzelà–Ascoli, ~220 lines)** and **PR 2 (Fredholm index 0 + countable null-sequence spectrum, ~340 lines)**.

### 13. Infinite-Dimensional Spectral Theorem for Compact Self-Adjoint Operators (`HilbertBasis` of Eigenvectors) & Hilbert–Schmidt Integral Operators
- **Declarations:**
  - `AnalysisBase.FunctionalAnalysis.compact_selfAdjoint_has_hilbertBasis_of_eigenvectors`
  - `AnalysisBase.FunctionalAnalysis.isCompactOperator_of_summable_norm_sq_hilbertBasis`
  - `AnalysisBase.FunctionalAnalysis.hilbertSchmidt_integralOperator_isCompactOperator`
- **File & status:** `lean/AnalysisBase/FunctionalAnalysis/SpectralCompact.lean` (589 lines) — **`[unlanded: work/FA-SPECTRAL-COMPACT]`**, zero `Spec` imports.
- **What Mathlib has nearby:** `Mathlib/Analysis/InnerProductSpace/Spectrum.lean` already proves `orthogonalComplement_iSup_eigenspaces_eq_bot` and `finite_dimensional_eigenspace` for compact symmetric operators on general `[RCLike 𝕜] [InnerProductSpace 𝕜 E]`, plus finite-dimensional `eigenvectorBasis` — stopping **one step short** of assembling a global `HilbertBasis ι 𝕜 E` of eigenvectors!
- **Needed for Mathlib style:** Generalize from `[InnerProductSpace ℝ H] [SeparableSpace H]` to arbitrary (not necessarily separable!) `[RCLike 𝕜] [InnerProductSpace 𝕜 H] [CompleteSpace H]` by gluing finite-dimensional `eigenvectorBasis` on each eigenspace (plus an arbitrary `HilbertBasis` on `ker T`) using `orthogonalComplement_iSup_eigenspaces_eq_bot`. Split `hilbertSchmidt_integralOperator_isCompactOperator` into a second PR in `MeasureTheory/Function/L2Space.lean`.
- **Size estimate:** 2 PRs (**~280 lines** for `HilbertBasis` diagonalization; **~220 lines** for Hilbert–Schmidt compactness).

### 14. Bounded Banach Closed Range Theorem & Adjoint Surjectivity Criteria
- **Declarations:**
  - `AnalysisBase.FunctionalAnalysis.closed_sum_distance_estimate` (Brezis Cor. 2.11)
  - `AnalysisBase.FunctionalAnalysis.ker_precomp_eq_orthogonalBilin_range`, `orthogonalBilin_ker_precomp_eq_topologicalClosure_range`
  - `AnalysisBase.FunctionalAnalysis.closed_range_theorem` (Brezis Thm. 2.19, bounded)
  - `AnalysisBase.FunctionalAnalysis.surjective_iff_adjoint_bounded_below` (Brezis Thm. 2.20, bounded)
  - `AnalysisBase.FunctionalAnalysis.adjoint_surjective_iff_bounded_below` (Brezis Thm. 2.21, bounded)
- **File & status:** `lean/AnalysisBase/FunctionalAnalysis/ClosedRange.lean` (635 lines) — **`[unlanded: work/FA-CLOSED-RANGE]`**, zero `Spec` imports.
- **What Mathlib has nearby:** `Mathlib/Analysis/Normed/Operator/Banach.lean` (Open Mapping & Closed Graph Theorems) and `Mathlib/LinearAlgebra/SesquilinearForm/Basic.lean` (`Submodule.orthogonalBilin`).
- **Needed for Mathlib style:** Generalize from `ℝ` to `[RCLike 𝕜]` (using `ContinuousLinearMap.precomp 𝕜` or `Submodule.dualAnnihilator` / `dualCoannihilator`), and split into 2 PRs (`closed_sum_distance_estimate` + basic annihilator identities ~280L; `ContinuousLinearMap.isClosed_range_iff_isClosed_range_precomp` + surjectivity equivalences ~320L).
- **Size estimate:** 2 PRs (**~280 lines** + **~320 lines**).

### 15. Kakutani's Theorem & Banach–Dieudonné–Krein–Šmulian Theorem
- **Declarations:**
  - `AnalysisBase.FunctionalAnalysis.kakutani_reflexive_iff_weakly_compact_ball`, `closed_convex_bounded_weakly_compact`, `convex_coercive_minimizer_exists` (`Kakutani.lean`)
  - `AnalysisBase.FunctionalAnalysis.banach_dieudonne_krein_smulian`, `weak_strong_continuity_linear` (`KreinSmulian.lean`)
- **Files & status:** `FunctionalAnalysis/Kakutani.lean` (300L, **`[unlanded: work/FA-KAKUTANI]`**) and `FunctionalAnalysis/KreinSmulian.lean` (433L, **`[unlanded: work/FA-KREIN-SMULIAN]`**), zero `Spec` imports.
- **What Mathlib has nearby:** `Mathlib/Analysis/Normed/Module/WeakDual.lean` (`WeakDual.isCompact_polar` — Banach–Alaoglu) and `Mathlib/Topology/Algebra/Module/WeakBilin.lean`. Neither Kakutani's weak-ball characterization of reflexivity nor Krein–Šmulian is in Mathlib or `TauCeti`.
- **Needed for Mathlib style:** Generalize linear/topological lemmas from `ℝ` to `[RCLike 𝕜]` (keeping convex coercivity over `ℝ`), align reflexivity hypothesis with Rank #1, and submit as 2 separate PRs (`WeakDual/KreinSmulian.lean` and `WeakDual/Kakutani.lean`).
- **Size estimate:** 2 PRs (**~270 lines** and **~390 lines**).

### 16. Quotient & Subspace Dual Isometries, Reflexivity of Quotients, and `UniformConvexSpace (E ⧸ M)`
- **Declarations:**
  - `AnalysisBase.FunctionalAnalysis.quotient_dual_annihilator_isometry` (`(E ⧸ M)* ≃ₗᵢ M^⊥`)
  - `AnalysisBase.FunctionalAnalysis.subspace_dual_quotient_isometry` (`M* ≃ₗᵢ E* ⧸ M^⊥`)
  - `AnalysisBase.FunctionalAnalysis.reflexive_quotient`
  - `AnalysisBase.FunctionalAnalysis.uniformConvexSpace_quotient`
- **File & status:** `lean/AnalysisBase/FunctionalAnalysis/Quotients.lean` (307 lines) — **`[unlanded: work/FA-QUOTIENTS]`**, zero `Spec` imports.
- **What Mathlib has nearby:** `Mathlib/Analysis/Normed/Module/Quotient.lean` (`Submodule.normedMk`, quotient norm) and `Mathlib/Analysis/Convex/Uniform.lean`.
- **Needed for Mathlib style:** Bundle the two norm-preserving equivalences as `LinearIsometryEquiv` declarations over `[RCLike 𝕜]` (`Submodule.quotientStrongDualEquivAnnihilator`, `Submodule.strongDualEquivQuotientAnnihilator`), and add `uniformConvexSpace_quotient` to `Mathlib/Analysis/Convex/Uniform.lean` (under `[Fact (IsClosed (M : Set E))]` as an instance, plus explicit theorem).
- **Size estimate:** 1–2 PRs totaling **~290 lines**.

### 17. Measurable Essential Suprema of Arbitrary Families (`L⁰` Complete Lattice, Bogachev Thm. 4.7.1)
- **Declarations:**
  - `AnalysisBase.Lp.exists_essential_supremum_ereal`
  - `AnalysisBase.Lp.exists_countable_subfamily_essential_supremum_ereal`
  - `AnalysisBase.Lp.exists_monotone_seq_essential_supremum_ereal`
  - `AnalysisBase.Lp.exists_countable_subfamily_essential_supremum_real`
- **File & status:** `lean/AnalysisBase/Lp/EssentialEnvelope.lean` (296 lines) — **`[unlanded: work/LP-ESSENTIAL-ENVELOPE]`**, zero `Spec` imports.
- **What Mathlib has nearby:** `Mathlib/MeasureTheory/Function/AEEqFun.lean` (`α →ₘ[μ] β` defines binary `sup`/`inf`, not arbitrary `sSup`/`iSup` — i.e., `CompleteLattice (α →ₘ[μ] EReal)` for `[SigmaFinite μ]` is missing!).
- **Needed for Mathlib style:** Connect directly to `AEEqFun` to provide a `CompleteLattice (α →ₘ[μ] EReal)` (or `ENNReal`) instance under `[SigmaFinite μ]`, alongside the countable-subfamily extraction theorem (vital throughout probability theory, optimal stopping, and risk measures).
- **Size estimate:** Single PR of **~260 lines**.

### 18. Disintegration of Finite Signed Measures
- **Declaration:** `AnalysisBase.BoundedVariation.exists_signed_disintegration`
- **File & status:** `lean/AnalysisBase/BoundedVariation/SignedDisintegration.lean` (174 lines) — **`[main]`**, zero `Spec` imports! (Despite living in `BoundedVariation/`, the file imports only `Mathlib` and states a completely general measure-theory theorem on `SignedMeasure (T × X)` for `[StandardBorelSpace T]`.)
- **What Mathlib has nearby:** `Mathlib/Probability/Kernel/Disintegration/Basic.lean` (`Measure.condKernel` for positive finite measures) and `Mathlib/MeasureTheory/Measure/VectorMeasure/Decomposition/Jordan.lean` (`SignedMeasure.totalVariation`). Absent from Mathlib and `TauCeti`.
- **Needed for Mathlib style:** Move namespace from `AnalysisBase.BoundedVariation` to `MeasureTheory.SignedMeasure` in `Mathlib/Probability/Kernel/Disintegration/Signed.lean` and follow Mathlib's `StandardBorelSpace` / `CountablyGenerated` conventions from `CondCDF.lean`.
- **Size estimate:** Single PR of **~175 lines**.

### 19. Finite-Codimensional & Finite-Defect Complemented Subspaces (Brezis §11.1)
- **Declarations:**
  - `AnalysisBase.FunctionalAnalysis.finiteDimensional_dual_iff`
  - `AnalysisBase.FunctionalAnalysis.finiteDimensional_subspace_complemented`
  - `AnalysisBase.FunctionalAnalysis.finite_codimensional_closed_complemented` (complement chosen inside any dense subspace `D`!)
  - `AnalysisBase.FunctionalAnalysis.finite_defect_complement_criterion` (Brezis Prop. 11.7)
- **File & status:** `lean/AnalysisBase/FunctionalAnalysis/FiniteCodimension.lean` (319 lines) — **`[unlanded: work/FA-FINITE-CODIMENSION]`**, zero `Spec` imports.
- **What Mathlib has nearby:** `Mathlib/Topology/Algebra/Module/FiniteDimension.lean` and `Mathlib/Analysis/Normed/Module/Complemented.lean` (`Submodule.ClosedComplemented` — Mathlib already has `Submodule.FiniteDimensional.closedComplemented`, so check partial overlap on Prop. 11.4(a), while dense-subspace selection Prop. 11.6 and Neubauer/Brezis finite-defect criterion Prop. 11.7 are new).
- **Needed for Mathlib style:** Deduplicate the `FiniteDimensional` complement half against `Mathlib/Analysis/Normed/Module/Complemented.lean`, generalize from `ℝ` to `[RCLike 𝕜]`, and formulate using Mathlib's `Submodule.ClosedComplemented`.
- **Size estimate:** Single PR of **~280 lines**.

---

## Tier 3: Larger Multi-PR Suites Requiring API Design Coordination (Ranks 20–24)

These are major, completely general results not in Mathlib, ranked in Tier 3 only because they span 650–1,500+ lines or require upfront Zulip design agreement on new Mathlib definitions.

### 20. $L^p$ Duality `(Lp ℝ p μ)* ≃ₗᵢ[ℝ] Lp ℝ q μ` (`1 ≤ p < ∞`, `σ`-Finite `μ`) & Sequential Dunford–Pettis Compactness
- **Declarations:** `exists_representer_of_finiteMeasure`, `representer_memLp_and_norm_le`, `exists_representer_l1_of_finiteMeasure`, `exists_representer_of_sigmaFinite` (`Lp/Duality*.lean`), and `exists_subseq_weakL1_tendsto`, `tendsto_integral_abs_sub_of_weakL1_of_ae` (`Lp/DunfordPettis.lean`).
- **Files & status:** `lean/AnalysisBase/Lp/{Duality,DualityConstruction,DualitySaturation,DualityL1,DualitySigmaFinite}.lean` (1,222 lines total, **`[main-base]`**) and `lean/AnalysisBase/Lp/DunfordPettis.lean` (540 lines, **`[main]`**), zero `Spec` imports.
- **What Mathlib has nearby:** `Mathlib/MeasureTheory/Function/LpSpace/Basic.lean`, `MeasureTheory/Function/L2Space.lean` (only `p = 2` via Hilbert Riesz representation!), and `MeasureTheory/Measure/Decomposition/SignedHahn.lean` (`SignedMeasure.rnDeriv`). *(Coordination note: `TauCeti` also has `MeasureTheory/Function/Lp/Duality.lean`.)*
- **Needed for Mathlib style:** Bundle as `MeasureTheory.Lp.dualLinearIsometryEquiv : (Lp 𝕜 q μ) ≃ₗᵢ[𝕜] StrongDual 𝕜 (Lp 𝕜 p μ)` over `[RCLike 𝕜]` (currently scalar `ℝ` existential statements), then submit `DunfordPettis.lean` into `MeasureTheory/Function/UniformIntegrable.lean` once `(L¹)* ≃ L^∞` and Rank #1 (Eberlein–Šmulian) land.
- **Size estimate:** 3 PRs for $L^p$ duality (**~350L + ~350L + ~400L**) + 1 PR for Dunford–Pettis (**~450L**).

### 21. Carathéodory Integrands, Scorza–Dragoni Theorem, & Krasnosel'skii Nemytskii Operators
- **Declarations:**
  - `caratheodory_jointly_measurable`, `scorza_dragoni`, `caratheodory_infimum_measurable` (`Lp/CaratheodoryFunctions.lean`)
  - `aestronglyMeasurable_nemytskii`, `memLp_nemytskii`, `tendsto_nemytskii` (`Lp/Nemytskii.lean`)
- **Files & status:** `Lp/CaratheodoryFunctions.lean` (383L, **`[main]`**) and `Lp/Nemytskii.lean` (291L, **`[main-base]`**), zero `Spec` imports.
- **What Mathlib has nearby:** `Mathlib/MeasureTheory/Constructions/BorelSpace/Metrizable.lean` and `MeasureTheory/Function/SimpleFuncDenseLp.lean`. *(Note: `TauCeti` has `StronglyMeasurable/Caratheodory.lean` for joint measurability, not Scorza–Dragoni or Krasnosel'skii $L^p \to L^q$ continuity.)*
- **Needed for Mathlib style:** Generalize parameter space `EuclideanSpace ℝ (Fin m)` to `[TopologicalSpace Y] [SecondCountableTopology Y] [MetrizableSpace Y]`, domain of Scorza–Dragoni to `[TopologicalSpace X] [LocallyCompactSpace X]` with `[InnerRegularCompactLTTop μ]`, and output space `ℝ` to `[NormedAddCommGroup F]`.
- **Size estimate:** 2 PRs (**~320 lines** + **~260 lines**).

### 22. Weak-Gradient Characterization of Lipschitz Functions on $\mathbb{R}^n$ ($W^{1,\infty} \leftrightarrow C^{0,1}$)
- **Declarations:** `lipschitz_weak_gradient`, `bounded_weak_gradient_lipschitz`, `local_lipschitz_iff_local_bounded_weak_gradient`
- **File & status:** `lean/AnalysisBase/Sobolev/LipschitzWeak.lean` (653 lines) — **`[unlanded: work/LIPSCHITZ-WEAK-DERIVATIVES]`**, zero `Spec` imports!
- **What Mathlib has nearby:** `Mathlib/Analysis/Calculus/Rademacher.lean` already proves `LipschitzWith.ae_differentiableAt` (which `LipschitzWeak.lean` calls on line 89!), while the **integration-by-parts identity for Lipschitz functions** and the **converse mollification theorem** (locally integrable weak gradient bounded by `L` a.e. $\implies$ agrees a.e. with an `L`-Lipschitz function) are missing from Mathlib.
- **Needed for Mathlib style:** Split into 2 PRs extending `Mathlib/Analysis/Calculus/Rademacher.lean` and `BumpFunction/Convolution.lean`: PR 1 (`LipschitzWith` integration by parts against `ContDiff ℝ 1` compactly supported test functions, ~250L) and PR 2 (converse `lipschitzWith_ae_of_weak_fderiv_le`, ~350L).
- **Size estimate:** 2 PRs (**~250 lines** + **~350 lines**).

### 23. Convex Conjugation Suite: Fenchel–Moreau & Fenchel–Rockafellar Duality
- **Declarations:**
  - `exists_subgradient_of_continuousAt`, `eq_iSup_affine_minorants` (`Convex/Duality.lean`, 318L, `[main-base]`, zero `Spec` imports)
  - `fenchel_moreau`, `biconjugate_greatest_minorant`, `inverse_subgradient` (`Convex/Biconjugation.lean`, 394L, `[main]`)
  - `weak_duality`, `continuity_qualification_iff`, `fenchel_rockafellar` (`Convex/FenchelRockafellar.lean`, 807L, `[main]`)
- **What Mathlib has nearby:** `Mathlib/Analysis/Convex/{Basic,Function,Gauge}.lean` and `Mathlib/Analysis/Normed/Module/HahnBanach.lean`. Mathlib has **no** Legendre–Fenchel conjugate or subdifferential yet! *(Note: `TauCeti` has `Convex/Conjugate.lean` and `FenchelMoreau.lean`, but not Banach-space `fenchel_rockafellar`.)*
- **Needed for Mathlib style:** Requires an RFC / Zulip thread to settle Mathlib's foundational definitions for `fenchelConjugate` / `subdifferential` (dual pairing `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ` vs `StrongDual ℝ E`, codomain `EReal`), replacing the 45-line `AnalysisBase/Spec/Convex/Basic.lean`. Once defined, `Duality.lean`, `Biconjugation.lean`, and `FenchelRockafellar.lean` split cleanly into 3–4 PRs.
- **Size estimate:** 3–4 PRs (**~300–400 lines** each).

### 24. Layer-Cake $L^p$ Identity, Marcinkiewicz Interpolation, & Riesz–Thorin Interpolation
- **Declarations:** `lp_subset_weak_lp`, `lp_norm_distribution_function`, `marcinkiewicz_interpolation` (`Lp/Marcinkiewicz.lean`, 996L, **`[unlanded: work/LP-MARCINKIEWICZ]`**), and `riesz_thorin_interpolation` (`Lp/RieszThorin.lean`, 1,164L, **`[unlanded: work/LP-RIESZ-THORIN]`**), zero `Spec` imports.
- **What Mathlib has nearby:** `Mathlib/MeasureTheory/Integral/LayerCake.lean` (`lintegral_comp_eq_lintegral_meas_lt_mul`).
- **Needed for Mathlib style:** **Check coordination with the `Carleson` project and `TauCeti` first**, as both maintain active Weak-$L^p$ / Marcinkiewicz / Riesz–Thorin upstreaming pipelines. Notably, `lp_norm_distribution_function` (`eLpNorm f p μ ^ p = p * ∫⁻ t in Ioi 0, t ^ (p - 1) * μ {‖f ·‖ > t}`) is a crisp standalone ~180-line PR into `LayerCake.lean`; Riesz–Thorin would also need complex-scalar (`ℂ`) phrasing via Mathlib's `DiffContOnCl` / Phragmén–Lindelöf (`Analysis/Complex/PhragmenLindelof.lean`).
- **Size estimate:** 3–4 PRs (**~180L + ~400L + ~450L**).

---

## Appendix: Audited `lean/AnalysisBase/` Modules Excluded from This List

1. **Excluded because already in Mathlib (`v4.35.0` or `master`):**
   - `Transport/NarrowConvergence.lean` (`work/MEASURES-PROKHOROV`): Prokhorov's theorem (`isCompact_closure_of_isTightMeasureSet`, `isTightMeasureSet_of_isCompact_closure`) and `CompactSpace (ProbabilityMeasure E)` are already in `Mathlib/MeasureTheory/Measure/Prokhorov.lean`.
   - `Convex/Minimax.lean` (`main`): Sion's minimax theorem is already in `Mathlib/Topology/Sion.lean` (`Sion.exists_isSaddlePointOn`).
   - `Lp/Vitali.lean` (`main`): thin textbook-signature wrappers around Mathlib's `tendstoUniformlyOn_of_ae_tendsto` (`Egorov.lean`), `TendstoInMeasure.exists_seq_tendsto_ae`, and `tendsto_Lp_finite_of_tendstoInMeasure` (`UniformIntegrable.lean`).
   - `FunctionalAnalysis/HilbertProjection.lean` (`work/HILBERT-PROJECTION`): covered by `InnerProductSpace.toUniformConvexSpace`, `exists_norm_eq_iInf_of_complete_convex`, and `LaxMilgram.lean`.
   - `TimeSpaces/CauchyLipschitz.lean` (`work/ODE-PICARD`), `Lp/Lusin.lean` (`work/LP-LUSIN`), `Lp/MaximalFunction.lean` (`work/LP-MAXIMAL-FUNCTION`), `FunctionalAnalysis/OpenMappingCorollaries.lean` (`work/FA-OPEN-MAPPING`): substantial overlap with `Analysis/ODE/{Gronwall,PicardLindelof}.lean`, `MeasureTheory/Function/StronglyMeasurable/InnerRegular.lean`, `MeasureTheory/Covering/{Vitali,Differentiation}.lean`, and `Analysis/Normed/Operator/{Banach,BanachSteinhaus}.lean` (though `Lusin.lean`'s variable-dominator DCT `dominated_convergence_variable_dominators` and `MaximalFunction.lean`'s explicit $L^p(\mathbb{R}^d)$ strong-type maximal inequality could be extracted as ~100–200L incremental PRs after checking `Carleson`).
2. **Excluded because tied to Lean4MFG's domain/model specifications (`Spec/`):**
   - Periodic torus and space-time cylinder infrastructure (`Domains/Torus*`, `Domains/CubeTorus.lean`, `Sobolev/Torus*`, `Sobolev/Cylinder*`), box/interval $C^1$ or custom weak-derivative Sobolev packages (`Domains/Box*`, `Sobolev/Box*`, `Sobolev/Interval*`, `Sobolev/MorreyC1.lean`, `Sobolev/SobolevInequalitiesC1.lean`, `Sobolev/SobolevLines.lean` — Mathlib does not yet have a Sobolev space definition, so Sobolev theorems would require a full Mathlib distribution/Sobolev RFC first), `BoundedVariation/*` (except the pure-Mathlib `SignedDisintegration.lean`, Rank #18), and MFG-tailored growth/coupling helpers (`Lp/GrowthExponents.lean`, `Lp/Tails*.lean`, `Convex/CouplingPrimitive.lean`, `Convex/ConjugateOptimizer.lean`, `Convex/PowerConjugate.lean`).
