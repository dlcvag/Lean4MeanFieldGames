# Report: `ABGU-RECTANGLE-SOBOLEV`

Date: 20 November 2026. Branch: `work/ABGU-RECTANGLE-SOBOLEV`.

## 1. What Was Stated and Proved

All five requested results from `TASK.md`, plus norm equivalence with the paper's $q$-power norm,
dual separability, and weak sequential compactness, are implemented without `sorry`, `axiom`, or
metaprogramming in two modules under `namespace AnalysisBase.Sobolev`:

- **`lean/AnalysisBase/Sobolev/RectangleZero.lean`**:
  - `rectMeasure`, `RectLp`, `RectJet`, `rectMeasure_isFiniteMeasure`, `rectMeasure_isSeparable`.
  - `rectC1Jet`, `rectC1ZeroSubmodule`, `rectW1p0Submodule`, `RectW1p0`.
  - Embeddings `RectW1p0.ofC1Zero` ($C^1_0(\bar{\Omega}) \to W^{1,q}_0(\Omega)$) and
    `RectW1p0.ofCompactSupport` ($C_c^\infty(\Omega) \to W^{1,q}_0(\Omega)$).
  - Bounded linear coordinate maps `RectW1p0.valueMap`, `RectW1p0.derivFstMap`,
    `RectW1p0.derivSndMap` with norm bounds `≤ ‖u‖`.
  - Equivalent $q$-power norm `RectW1p0.qNorm` with two-sided bounds `RectW1p0.norm_le_qNorm` and
    `RectW1p0.qNorm_le_mul_norm` for $1 \le q < \infty$.
  - Zero-trace integration by parts `RectW1p0.ibp_fst` and `RectW1p0.ibp_snd` against arbitrary
    $\zeta \in C^1([a, b] \times [c, d])$ (with explicit `IntegrableOn` witnesses), proved by
    density from `AnalysisBase.Domains.rect_ibp_zero_boundary_fst` and `rect_ibp_zero_boundary_snd`.
  - Injectivity of the value map `RectW1p0.valueMap_injective` for $1 \le q \le \infty$, proved via
    `RectW1p0.ibp_fst`/`ibp_snd` and Mathlib's `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`.
  - Vanishing self-pairing `RectW1p0.integral_derivSnd_mul_value_eq_zero` and
    `RectW1p0.integral_derivFst_mul_value_eq_zero` for $2 \le q \le \infty$ (with explicit
    `IntegrableOn` witnesses), proved by density from `AnalysisBase.Domains.rect_ibp_self_snd` and
    `rect_ibp_self_fst` using continuity of the $L^2$ inner product on $L^q(\Omega)$.
- **`lean/AnalysisBase/Sobolev/RectangleZeroReflexive.lean`**:
  - `rectW1p0Submodule_isClosed` and `instance RectW1p0.instCompleteSpace` ($1 \le q \le \infty$).
  - `RectW1p0.reflexive` ($1 < q < \infty$), stated as surjectivity of
    `NormedSpace.inclusionInDoubleDual ℝ (RectW1p0 hab hcd q)` for direct use with
    `AnalysisBase.Monotone.exists_strong_vi`.
  - `RectW1p0.separableSpace` ($1 \le q < \infty$), `RectW1p0.separableSpace_dual`
    ($1 < q < \infty$), and `RectW1p0.exists_subseq_weakly_tendsto` ($1 < q < \infty$).
- **`docs/proposals/ABGU-RECTANGLE-SOBOLEV.md`**:
  - Proposed note names, readable statements, source citations, and exact Lean signatures matching
    the proved declarations character for character.

## 2. What Mathlib and the Library Already Had

- **Library (`ABGU-RECTANGLE-PARTS`, `AnalysisBase.Domains.RectangleParts`):**
  `rect_frontier_eq`, `rect_ibp_zero_boundary_fst`, `rect_ibp_zero_boundary_snd`,
  `rect_ibp_self_fst`, `rect_ibp_self_snd`, and `rect_continuousOn_partials` (from
  `AnalysisBase.Domains.RectangleCalculus`) were reused directly by name.
- **Library (`AnalysisBase.FunctionalAnalysis.Reflexive`, `AnalysisBase.Lp.Reflexive`):**
  `reflexive_of_isClosed`, `reflexive_prod`, `exists_subseq_weakly_tendsto`, `reflexive_lp`, and
  `separableSpace_dual_lp` were reused directly.
- **Mathlib:** `Lp`, `Lp.SecondCountableTopology`, `L2.inner_def`, `continuous_inner`,
  `ContinuousLinearMap.lpPairing`, `eLpNorm_le_eLpNorm_mul_rpow_measure_univ`,
  `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `Submodule.topologicalClosure`,
  `exists_extension_norm_eq`.

## 3. What Is Left and Why

- **Equality of the $C^1_0(\bar{\Omega})$ closure and the $C_c^\infty(\Omega)$ closure for
  $1 \le q < \infty$.** We proved the inclusion $C_c^\infty(\Omega) \subseteq W^{1,q}_0(\Omega)$
  (`RectW1p0.ofCompactSupport`). The reverse inclusion (approximating $w \in C^1_0(\bar{\Omega})$ by
  $C_c^\infty(\Omega)$ in $W^{1,q}(\Omega)$ via radial shrinking into the interior followed by
  mollification on $\mathbb{R}^2$) was left out because: (i) the library's mollification tools
  (`AnalysisBase.Lp.Mollification`, `ConvolutionDerivatives`) are stated on `EuclideanSpace ℝ (Fin d)`
  rather than `ℝ × ℝ`, requiring coordinate-equivalence and dilation bookkeeping; (ii) the paper
  never needs $C_c^\infty(\Omega)$ density (only $C^1_0(\bar{\Omega})$ density for zero-trace IBP
  and self-pairing); and (iii) TauCeti already proves the general vanishing-boundary inclusion
  `W1p.mem_w1p0Submodule_of_continuousOn_closure` (listed below).

## 4. New Definitions Requiring Owner Approval

All new public definitions live in `lean/AnalysisBase/Sobolev/RectangleZero.lean` (never under
`Spec/`):

- `AnalysisBase.Sobolev.rectMeasure`
- `AnalysisBase.Sobolev.RectLp`
- `AnalysisBase.Sobolev.RectJet`
- `AnalysisBase.Sobolev.rectC1Jet`
- `AnalysisBase.Sobolev.rectC1ZeroSubmodule`
- `AnalysisBase.Sobolev.rectW1p0Submodule`
- `AnalysisBase.Sobolev.RectW1p0`
- `AnalysisBase.Sobolev.RectW1p0.ofC1Zero`
- `AnalysisBase.Sobolev.RectW1p0.ofCompactSupport`
- `AnalysisBase.Sobolev.RectW1p0.valueMap`
- `AnalysisBase.Sobolev.RectW1p0.derivFstMap`
- `AnalysisBase.Sobolev.RectW1p0.derivSndMap`
- `AnalysisBase.Sobolev.RectW1p0.qNorm`

## 5. Results Already in Pinned TauCeti (Interface Restatements Owed)

If the owner decides to unify `W^{1,q}_0` on the rectangle with TauCeti's Euclidean `W1p0` via
`lean/AnalysisBase/Interface/`, the pinned TauCeti package already provides:

- `TauCeti/Analysis/Sobolev/W1p/Zero.lean`:
  - `W1p.ofTestFunctionₗ`, `W1p.value_ofTestFunctionₗ`, `W1p.gradient_ofTestFunctionₗ`,
    `W1p.ofTestFunctionₗ_injective`
  - `w1p0Submodule`, `W1p0` (closure of test functions $\mathcal{D}(\Omega, \mathbb{R})$ in
    `W1p mu Omega p`)
  - `W1p0.valueL`, `W1p0.valueL_apply`, `W1p0.denseRange_valueL_two`
  - `CompleteSpace (W1p0 mu Omega p)`
- `TauCeti/Analysis/Sobolev/W1p/VanishingBoundary.lean`:
  - `W1p.mem_w1p0Submodule_of_continuousOn_closure` (for $p \ne \infty$, membership of functions
    continuous on $\bar{\Omega}$ vanishing on $\partial\Omega$ in `w1p0Submodule`)
- `TauCeti/Analysis/Sobolev/Poincare/W1p0.lean` and `Poincare/Slab.lean`:
  - `W1p.norm_value_le_mul_norm_gradient_of_subset_slab` (Poincaré inequality on a slab, directly
    covering bounded rectangles, including $q = 1$ as needed in Corollary 3.20)
  - `W1p.norm_value_le_mul_norm_gradient_of_subset_ball`

TauCeti does **not** have reflexivity of `W1p` or `W1p0`, nor the zero-trace IBP / self-pairing
identities against $C^1(\bar{\Omega})$ functions proved here.

## 6. Places Where the Paper's Argument Needed More Than It Says

1. **Exponent condition $q \ge 2$ for the self-pairing $\int_\Omega w_x w = 0$ (Proposition 3.14,
   lines 1136–1142).** The paper writes
   $\frac{1}{2} \int_\Omega \partial_x (w^1 - w^2)^2\,d\Omega = 0$ citing only
   $w^1 - w^2 \in W^{1,q}_0(\Omega)$ and zero trace. In general $W^{1,q}_0(\Omega)$ for $1 < q < 2$
   on a 2D domain, $w_x w$ is not a priori in $L^1(\Omega)$ from $L^q$ alone (though by Sobolev
   embedding $W^{1,q}(\Omega) \hookrightarrow L^{2q/(2-q)}(\Omega)$, one needs $q \ge 4/3$ for
   $w_x w \in L^1$). In the paper $l > 1$ and $q \ge l + 1 > 2$, so $q \ge 2$ holds automatically,
   which makes $w, w_x \in L^2(\Omega)$ immediately without Sobolev embedding. Our theorem states
   `2 ≤ q` explicitly.
2. **Coordinate $q$-norm vs. Euclidean gradient norm (Proposition 3.15, lines 1159–1160).** The
   paper switches without comment to the equivalent norm
   $(\|w\|_q^q + \|Dw\|_q^q)^{1/q}$. We provide the explicit two-sided equivalence between the
   product max norm and $(\|w\|_q^q + \|w_t\|_q^q + \|w_x\|_q^q)^{1/q}$.
3. **Non-degeneracy $a < b, c < d$.** Needed for `UniqueDiffOn` on $[a, b] \times [c, d]$ so that
   within-rectangle partial derivatives are well-defined and continuous up to the boundary.

## 7. Open Questions / Uncertainties

- **Pending owner decision (noted in `TASK.md`):** Whether `W^{1,q}_0` on the rectangle should stay
  as this library graph space (`RectW1p0`, parallel to `Cylinder.lean`) or be bridged to TauCeti's
  `W1p0` through `lean/AnalysisBase/Interface/`. If bridged later, `RectW1p0` on `ℝ × ℝ` will
  correspond to TauCeti's `W1p0` on `EuclideanSpace ℝ (Fin 2)` via the standard linear isometry
  `ℝ × ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` (with `mem_w1p0Submodule_of_continuousOn_closure` giving
  the equality of the $C^1_0(\bar{\Omega})$ and $C_c^\infty(\Omega)$ closures).

## 8. Verification

- `lake build AnalysisBase.Sobolev.RectangleZero AnalysisBase.Sobolev.RectangleZeroReflexive check_axioms`:
  passed (9061 jobs, zero errors, zero `sorry`).
- `lake exe check_axioms AnalysisBase.Sobolev.RectangleZero AnalysisBase.Sobolev.RectangleZeroReflexive`:
  `check_axioms: OK (187 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (10923 declarations in 463 modules)`,
  `check_axioms: OK (10084 declarations)`, `coherence: 456 notes, 0 problems`).
