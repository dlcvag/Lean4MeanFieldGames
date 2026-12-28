# Plan: Sobolev, Morrey, Poincaré–Wirtinger, and Gagliardo–Nirenberg Embeddings on the Torus

This document plans the torus embedding and interpolation layer in Part IA (`AnalysisBase/Sobolev`
and its interface with `AnalysisBase/Holder`), building on `AnalysisBase.Sobolev.Torus` and
`AnalysisBase.Sobolev.TorusPoincare` over the hybrid normalized torus `UnitAddTorus (Fin d)` with
probability Haar measure `torusMeasure d`. Primary textbook references follow L. C. Evans,
*Partial Differential Equations*, 2nd ed. (`evansPartialDifferentialEquations2010`, Section 5.6,
pp. 275–286; Section 5.7, pp. 286–289; Section 5.8, pp. 289–298; Section 5.10 Problems 9–10 and
20, pp. 307–309) and H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations* (Chapter 9, pp. 263–315).

---

## 1. What the Papers Need

Line numbers refer to the canonical `.tex` sources in `literature/papers/`, cross-checked against
`paper_registry/ROADMAP.md` and `paper_registry/analysis/`.

### 1.1 `GomesPimentelSanchezMorgado2016` (`super-April2015.tex`, superquadratic time-dependent MFG)

This is the highest-priority consumer of the critical $H^1(\mathbb{T}^d) \hookrightarrow L^{2^*}(\mathbb{T}^d)$
and two-dimensional $H^1(\mathbb{T}^2) \hookrightarrow L^q(\mathbb{T}^2)$ embeddings:

- **Second-order estimate (`elsoe1`, lines 560–590):** line 587 bounds
  $\int_0^T \|\eta_\epsilon * m^\epsilon\|_{L^{\frac{2^*}{2}(\alpha+1)}(\mathbb{T}^d)}^{\alpha+1}\,dt \le C$
  from spatial gradient control of $(\eta_\epsilon * m^\epsilon)^{(\alpha+1)/2} \in H^1(\mathbb{T}^d)$
  via $H^1(\mathbb{T}^d) \hookrightarrow L^{2^*}(\mathbb{T}^d)$.
- **Fokker–Planck $L^\infty_t L^r_x$ iteration in dimension $d > 2$ (`emsupere`, lines 641–691):**
  line 648 sets $2^* = \frac{2d}{d-2}$ and $q_n = \frac{2^*}{2}(\beta_{n+1}+1)$; lines 680–682
  (`igm-eq3ae`) apply
  $$\|m^{(\beta_{n+1}+1)/2}\|_{L^{2^*}(\mathbb{T}^d)}^2
    \le C \left(\int_{\mathbb{T}^d} |D_x m^{(\beta_{n+1}+1)/2}|^2\,dx
      + \int_{\mathbb{T}^d} m^{\beta_{n+1}+1}\,dx\right)$$
  on almost every time slice (using unit mass $\int_{\mathbb{T}^d} m = 1$ at the base step).
- **Borderline dimension $d = 2$ (`emsupere`, lines 702–735):** line 730 uses the finite-exponent
  borderline embedding $H^1(\mathbb{T}^2) \hookrightarrow L^q(\mathbb{T}^2)$ at
  $q = \frac{2p}{1 + \mu - \mu p} \in (2, \infty)$.
- **Polynomial spatial moment estimate (`ppi1`, lines 795–815):** line 806 applies
  $H^1(\mathbb{T}^d) \hookrightarrow L^{2^*}(\mathbb{T}^d)$ to $m^{(\beta_{n+1}+1)/2}$.
- **Adjoint-method Lipschitz bound (`uReg1`, lines 1192–1214):** lines 1206–1207 apply
  $H^1(\mathbb{T}^d) \hookrightarrow L^{2^*}(\mathbb{T}^d)$ to $\rho^{\nu/2}$ (with unit mass
  $\int_{\mathbb{T}^d} \rho(t,x)\,dx = 1$) to control
  $\left(\int_{\mathbb{T}^d} \rho^{\frac{2^*\nu}{2}}\,dx\right)^{2/2^*}$ by
  $C + C \int_{\mathbb{T}^d} |D\rho^{\nu/2}|^2\,dx$.

### 1.2 `GomesPimentelSanchezMorgado2015` (`cpde_final.tex`, subquadratic time-dependent MFG)

Uses every first-order regime ($p = 2$, general $1 \le p < d$, and $p > d$ Morrey) plus an
endpoint second-order Gagliardo–Nirenberg interpolation on $\mathbb{T}^d$:

- **$H^1(\mathbb{T}^d) \hookrightarrow L^{2^*}(\mathbb{T}^d)$ ($d > 2$):** used in `ctpt`
  (lines 971–982), `em` (lines 1062–1147), `ppp2` (lines 1260–1294), `teo1sec9` / `c92` chain
  (lines 1690–1704, 2022–2035), and the vanishing-viscosity section (lines 2498–2505).
- **General $W^{1,p}(\mathbb{T}^d) \hookrightarrow L^{p^*}(\mathbb{T}^d)$ ($1 \le p < d$):**
  lines 2250–2255 iterate $\beta_n^* = \frac{d\beta_n}{d - \beta_n}$ via Sobolev's inequality on
  $W^{1,\beta_n}(\mathbb{T}^d)$ until $\beta_n$ exceeds the dimension threshold.
- **Endpoint Gagliardo–Nirenberg interpolation on $\mathbb{T}^d$:** Lemma `c91` (lines 1580–1596,
  equation `eq:e91a`; see also commented `l91`/`l92` at lines 1560–1579 and the summary at line 330,
  reused at line 1934) uses, for smooth periodic $u$ and $p > 1$, $1 < \gamma < 2$,
  $$\|Du\|_{L^{\gamma p}(\mathbb{T}^d)}
    \le \|Du\|_{L^{2p}(\mathbb{T}^d)}
    \le C \|D^2 u\|_{L^p(\mathbb{T}^d)}^{1/2} \|u\|_{L^\infty(\mathbb{T}^d)}^{1/2}.$$
  This is the periodic counterpart of Evans, §5.10, Problem 10(b), p. 307 (with $u$ replaced by
  $u - \bar{u}$ or $\|u\|_{L^\infty}$ directly, since $\int_{\mathbb{T}^d} \operatorname{div}(|Du|^{2p-2}Du) = 0$).
- **Morrey's inequality ($p > d$):** invoked at lines 2272 (`mholder`) and 2616 (`lemma01sec17`) to
  pass from high-$L^p$ gradient bounds to Hölder continuity (see Section 5.4 below regarding the
  spatial vs. space-time dimension in `mholder`).

### 1.3 `FerreiraGomesTada2021` (`FGT_Jan2020.tex`, high-order elliptic-regularized time-dependent MFG)

Uses first-order slicewise Poincaré–Wirtinger on $\mathbb{T}^d$ and higher-order Hilbertian
Morrey, Gagliardo–Nirenberg, and Rellich embeddings on $\Omega_T = (0, T) \times \mathbb{T}^d$
(under $2k > \frac{d+1}{2} + 3$, line 494):

- **Slicewise Poincaré–Wirtinger on $W^{1,\gamma}(\mathbb{T}^d)$:** lines 1916–1925 (`WCWS1`) and
  line 2981 (`frtm1`) subtract the spatial mean $\bar{u}_\epsilon(t) = \int_{\mathbb{T}^d} u_\epsilon(t,x)\,dx$
  so $\tilde{u}_\epsilon(t,\cdot) = u_\epsilon(t,\cdot) - \bar{u}_\epsilon(t)$ has zero mean and
  satisfies $\|\tilde{u}_\epsilon(t,\cdot)\|_{W^{1,\gamma}(\mathbb{T}^d)} \le C \|D_x u_\epsilon(t,\cdot)\|_{L^\gamma(\mathbb{T}^d)}$.
  The torus estimate itself is already proved in `TorusPoincare.poincare`.
- **Higher-order Morrey and compact Hölder embeddings on $\Omega_T$:** lines 1152–1169 (`eq:MorreyET`:
  $H^{2k-3}(\Omega_T) \hookrightarrow C^{0,l}(\overline{\Omega}_T)$, hence $m_1 \in C^{1,l}(\overline{\Omega}_T)$
  and $u_1 \in C^{2,l}(\overline{\Omega}_T)$), line 1193 ($H^{2k}(\Omega_T) \hookrightarrow\hookrightarrow C^{2,l}(\overline{\Omega}_T)$),
  and lines 1360–1375, 1523–1568 (`ACC`), 1686, 1740, 2362, 2873 (including $H^{2k} \hookrightarrow\hookrightarrow H^{2k-1}$
  for Schaefer's fixed-point compactness).
- **Higher-order $L^2$ Gagliardo–Nirenberg interpolation on $\Omega_T$:** lines 1184–1190 (`eqvp-4`)
  bound intermediate derivatives $|\beta| \le 2k$ by
  $\|\partial_{t,x}^\beta w\|_{L^2(\Omega_T)}^2 \le C\big(\|w\|_{L^2(\Omega_T)}^2 + \|D_{t,x}^{2k} w\|_{L^2(\Omega_T)}^2\big)$
  (and similarly at lines 1099 and 1538). Note that $\Omega_T = (0,T) \times \mathbb{T}^d$ has a
  boundary at $t \in \{0, T\}$, so cylinder higher-order results combine time-reflection extension
  across $\{0, T\}$ with pure periodic/torus $H^m(\mathbb{T}^{d+1})$ theory.

### 1.4 `GomesUcer2026` (`main.tex`, first-order time-dependent monotone MFG)

- **Main existence chain (`weak.exists`, `weak.is.strong`, `strong.exists`):** uses **no** Sobolev
  or Morrey embedding beyond slicewise Poincaré–Wirtinger on $\mathbb{T}^d$ (`TorusPoincare.poincare`)
  and cylinder traces/Green formulas.
- **Optional Section "Additional Estimates" (lines 1952, 1999–2038):** lines 2003–2007 recall the
  critical/borderline torus Sobolev exponent $\alpha^* = \frac{d\alpha}{d-\alpha}$ for $\alpha < d$
  and any finite exponent at $\alpha = d$, and line 2021 applies the mean-zero Sobolev–Poincaré
  inequality
  $$\|u_\epsilon(s,\cdot) - \bar{u}_\epsilon(s)\|_{L^{\alpha^*}(\mathbb{T}^d)}
    \le C \|Du_\epsilon(s,\cdot)\|_{L^\alpha(\mathbb{T}^d)}.$$

### 1.5 Stationary Papers (`FerreiraGomesUcer2025` and `WeakStrongUniqueness`)

- **`FerreiraGomesUcer2025` (`FGU-monotone_revised.tex`, lines 1244–1269):** uses only
  Poincaré–Wirtinger on $W^{1,\bar{\gamma}}(\mathbb{T}^d)$ (`TorusPoincare.poincare`), no critical
  Sobolev, Rellich, or Morrey embeddings.
- **`WeakStrongUniqueness` (`paper/main.tex`, lines 498–505, 1357–1380):** uses
  $H^1(\mathbb{T}^d) \hookrightarrow L^{2^*}(\mathbb{T}^d)$ for $d > 2$ and
  $H^1(\mathbb{T}^d) \hookrightarrow L^q(\mathbb{T}^d)$ ($1 \le q < \infty$) for $d \le 2$.

---

## 2. Existing Declarations and Port vs. Reproof Assessment

### 2.1 Pinned Mathlib (`v4.35.0-56a005855ea1`)

Verified in `.lake/packages/mathlib`:

- `Mathlib/Analysis/FunctionalSpaces/SobolevInequality.lean`:
  - `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq` and `SNormLESNormFDerivOfEqConst`:
    compactly supported $C^1$ Gagliardo–Nirenberg–Sobolev inequality on a finite-dimensional real
    normed space $E$ with $1 \le p < \operatorname{finrank} \mathbb{R} E$ and
    $(p')^{-1} = p^{-1} - (\operatorname{finrank} \mathbb{R} E)^{-1}$.
  - `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_le` and `eLpNormLESNormFDerivOfLeConst`:
    compactly supported $C^1$ inequality on bounded-support domains for $q \le p^*$.
- `Mathlib/MeasureTheory/Function/LpSeminorm/CompareExp.lean`:
  - `MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le` and `MeasureTheory.MemLp.mono_exponent`:
    monotonicity of $L^p$ norms on finite/probability measure spaces (`torusMeasure d`).
- `Mathlib/Topology/MetricSpace/Holder.lean` and `HolderNorm.lean`:
  - `HolderWith`, `HolderOnWith`, and `MemHolder` for Hölder continuity with exponent $r \in \mathbb{R}_{\ge 0}$.
- **Not in Mathlib:** Sobolev spaces $W^{k,p}$, torus/periodic Sobolev embeddings, Morrey's
  inequality, Rellich–Kondrachov compactness, or higher-order Gagliardo–Nirenberg interpolation.

### 2.2 Project `lean/` (Current Clone and `main`)

In the `TORUS-EMBEDDING-PLAN` clone (`lean/AnalysisBase/Sobolev/`):

- `Torus.lean` (public definitions extracted to `Spec/Sobolev/Torus.lean` on `main` with identical
  namespace `AnalysisBase.Sobolev.Torus` and signatures):
  - `Torus.Ambient`, `Torus.weakGradientGraph`, `Torus.W1p`, `Torus.value`, `Torus.gradient`,
    `Torus.ofWeakGradient`, `Torus.ofSmooth`, `Torus.value_ofSmooth`, `Torus.gradient_ofSmooth`,
    `Torus.gradientField`, `Torus.gradientLp`, `Torus.const`, `Torus.reflexive`,
    `Torus.separableSpace`.
- `TorusDensity.lean`:
  - `TorusDensity.denseRange_ofSmooth`: `SmoothPeriodic d` is norm-dense in `Torus.W1p d p` for all
    $1 \le p < \infty$ (`p ≠ ⊤`).
- `TorusPoincare.lean` (**Poincaré–Wirtinger is already proved for $1 \le p < \infty$**):
  - `TorusPoincare.smooth_poincare_one` ($d = 1$, $1 \le p \le \infty$),
    `TorusPoincare.smooth_poincare_power`, `TorusPoincare.smooth_poincare`,
    `TorusPoincare.mean`, `TorusPoincare.centeredValue`, `TorusPoincare.centeredValue_ae_eq`,
    `TorusPoincare.poincare`, `TorusPoincare.poincare_gradientLp`,
    `TorusPoincare.poincare_eLpNorm`.
- `TorusLattice.lean`:
  - `TorusLattice.posPart`, `TorusLattice.negPart`, `TorusLattice.abs`.

Additional modules already landed on `main` (`lean/AnalysisBase/Sobolev/` and `Lp/`):

- `SobolevInequalitiesC1.lean`:
  - `AnalysisBase.Sobolev.gagliardo_nirenberg_sobolev_c1` (Evans §5.6.1 Theorem 1, p. 277),
    `sobolev_bounded_support_c1` (Evans §5.6.1 Theorem 3, p. 279),
    `sobolev_interpolated_c1` (Brezis Corollary 9.10, p. 281),
    `poincare_bounded_support_c1` (Brezis Corollary 9.19, p. 290) on `EuclideanSpace ℝ (Fin n)`.
- `MorreyC1.lean`:
  - `AnalysisBase.Sobolev.ball_average_potential_estimate_c1` (Evans §5.6.2, p. 281),
    `morrey_inequality_c1` (Evans §5.6.2 Theorem 4, p. 280, for $n < p < \infty$,
    $\gamma = 1 - n/p$), `ball_poincare_c1` (Evans §5.8.1 Theorem 2, p. 291).
- `TorusLipschitz.lean` (**endpoint $p = \infty$ Lipschitz representative & compactness already proved**):
  - `TorusLipschitz.exists_lipschitz_representative`,
    `norm_torusTranslate_value_sub_le_top`, `torus_rellich_compact_top`,
    `torus_rellich_subsequence_top`.
- `TorusRellich.lean` (in `Challenges/AnalysisBase/Sobolev/TorusRellich.lean` and worker
  `TORUS-RELLICH`):
  - `norm_torusTranslate_value_sub_le`, `torus_rellich_compact` ($W^{1,p}(\mathbb{T}^d) \hookrightarrow\hookrightarrow L^p(\mathbb{T}^d)$
    for $1 \le p < \infty$), `torus_rellich_subsequence`, `torus_rellich_subsequence_weak_gradient`.
- `TorusFourier.lean`:
  - `torus_mFourierCoeff_gradient`, `torus_poincare_sharp_l2` (constant $(2\pi)^{-1}$ on $H^1(\mathbb{T}^d)$).
- `Lp/Lyapunov.lean`:
  - `AnalysisBase.Lp.eLpNorm_lyapunov` ($L^p$ interpolation $\|f\|_{L^q} \le \|f\|_{L^{p_0}}^{1-\theta} \|f\|_{L^{p_1}}^\theta$).

### 2.3 Read-Only Siblings and Port vs. Reproof Judgment

1. **`WeakStrongUniqueness/WeakStrongMFG/Quadratic/SobolevEmbedding.lean` (1,059 lines):**
   - Contains `cut1`, `cutPer`, `cutBox`, `eLpNorm_restrict_cutBox_le`,
     `exists_const_eLpNormPer_le` (for `SmoothPeriodic d` on `Fin d → ℝ`, $1 \le p < d$),
     `sobolev_embedding_per_of_two_lt`, `sobolev_embedding_per_two_star`,
     `sobolev_embedding_per_dim_two`, `sobolev_embedding_per_dim_one`,
     `sobolev_embedding_per_dim_zero`, and `sobolev_embedding_per_dim_le_two`.
   - **Judgment — Reprove cleanly on `Torus.W1p` by adapting the cutoff-and-cell-folding proof
     idea; do not verbatim-port the file.**
     - *Why not port verbatim:* The sibling works exclusively with smooth functions on `Fin d → ℝ`
       and custom `lpNormPer`/`sobolevNormPer` seminorms, proves the top-level theorems only at
       $p = 2$, and spends ~450 lines bridging `Fin d → ℝ`, `EuclideanSpace ℝ (Fin d)`, and cube
       decompositions that `AnalysisBase.Domains.Torus` and `SobolevInequalitiesC1.lean` already
       encapsulate cleanly.
     - *What to reuse conceptually:* Multiplying `φ : SmoothPeriodic d` on `EuclideanSpace ℝ (Fin d)`
       by a smooth cutoff $\chi \in C_c^\infty((-1, 2)^d)$ equal to $1$ on $[0, 1]^d$, applying
       `SobolevInequalitiesC1.sobolev_bounded_support_c1` (or `gagliardo_nirenberg_sobolev_c1`), and
       bounding the integral over $[-1, 2]^d$ by $3^d$ (or $4^d$) unit-cube translates via
       `torusQuotient_measurePreserving` yields the smooth periodic estimate for **all** $1 \le p < d$
       in ~120 lines. Passing from `SmoothPeriodic d` to `Torus.W1p d p` then takes ~35 lines via
       `TorusDensity.denseRange_ofSmooth` and completeness of `Lp ℝ q (torusMeasure d)` — no
       subsequence or Fatou extraction needed. Total estimated size for all of Group E1: ~300 lines
       (down from 1,059 lines, while generalizing $p = 2$ to all $1 \le p \le \infty$).
2. **`EllipticPDE` (`EllipticPdes/Embedding/Morrey.lean`, `RayIntegral.lean`):**
   - Already ported and refactored onto `main` as `AnalysisBase.Sobolev.MorreyC1`! To obtain the
     torus Morrey embedding (Group E2), apply `morrey_inequality_c1` to $\chi \cdot \varphi$ for
     `φ : SmoothPeriodic d`: for $x, y \in [0, 1]^d$, $\chi(x) = \chi(y) = 1$, giving a uniform
     `HolderWith` bound on `SmoothPeriodic d`, which extends uniquely across
     `TorusDensity.denseRange_ofSmooth` to `Torus.W1p d p` ($d < p < \infty$).

---

## 3. Proposed Exact Lean 4 Statements for Group E1 (First Useful Group)

### 3.1 Setting and Specification Choices (`plan.md` §14)

- **Domain and space:** `UnitAddTorus (Fin d)` with `torusMeasure d` and `Torus.W1p d p` from
  `AnalysisBase.Spec.Sobolev.Torus` (`AnalysisBase.Sobolev.Torus` in this task clone).
- **New `Spec/` definitions required for Group E1:** **None (0 new definitions).** Every statement
  uses only `Mathlib` and `AnalysisBase.Spec.Sobolev.Torus` (`W1p`, `value`, `gradient`, and
  `torusMeasure`), so `Challenges/AnalysisBase/Sobolev/TorusEmbedding.lean` satisfies the challenge
  import rule without modifying `Spec/` or logging in `docs/SPEC_CHANGES.md`.
  - In particular, the Sobolev–Poincaré statements write the Haar mean inline as
    `∫ y, Torus.value u y ∂torusMeasure d` (matching `Challenges/AnalysisBase/Sobolev/TorusPoincare.lean`
    and `TorusFourier.lean`), which is never vacuous because `[Fact (1 ≤ p)]` and
    `IsProbabilityMeasure (torusMeasure d)` guarantee integrability of `Torus.value u`.
  - Every `eLpNorm (...).toReal` bound is paired with an explicit `MemLp (...) q (torusMeasure d)`
    conjunct, preventing `.toReal` truncation of `⊤` to `0`.
  - In the borderline $p = d$ theorems, taking `{p : ℝ≥0∞} [Fact (1 ≤ p)] (hpd : p = d)` rather than
    substituting `Torus.W1p d d` avoids dependent-type casts when specializing `Torus.W1p d 2` under
    `hd : d = 2`, and automatically enforces $1 \le d$.

### 3.2 Compiled Statements (`TorusEmbeddingScratch.lean`)

All six statements below were compiled with `sorry` against the pinned Mathlib (`v4.35.0`) and
`AnalysisBase.Sobolev.Torus` in the external scratch file
`~/.gemini/antigravity/brain/0ae2f498-b6e6-4cff-95ae-7ec0c03cf204/scratch/TorusEmbeddingScratch.lean`
via `lake env lean` (0 errors, 6 expected `sorry` warnings). Note: when placed in
`Challenges/AnalysisBase/Sobolev/TorusEmbedding.lean` on `main`, replace
`import AnalysisBase.Sobolev.Torus` with `import AnalysisBase.Spec.Sobolev.Torus`.

```lean
import Mathlib
import AnalysisBase.Spec.Sobolev.Torus

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

/-- Subcritical and critical Gagliardo–Nirenberg–Sobolev embedding on the normalized torus
(periodic analogue of Evans, §5.6.1, Theorem 2, p. 279, and §5.6.3, Theorem 6(i), p. 284):
for `1 ≤ p < d` and `1 ≤ q ≤ d * p / (d - p)`, `W^{1,p}(𝕋^d)` embeds continuously into
`L^q(𝕋^d)`. -/
theorem torus_sobolev_embedding_lt {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpd : p < d) (hq1 : 1 ≤ q) (hq : q ≤ d * p / (d - p)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Torus.W1p d p,
      MemLp (Torus.value u) q (torusMeasure d) ∧
        (eLpNorm (Torus.value u) q (torusMeasure d)).toReal ≤
          C * (‖Torus.value u‖ + ∑ i : Fin d, ‖Torus.gradient i u‖) := by
  sorry

/-- Mean-zero Sobolev–Poincaré inequality on the normalized torus for `1 ≤ p < d` and
`1 ≤ q ≤ d * p / (d - p)` (periodic analogue of Evans, §5.8.1, Theorem 1, p. 290, combined
with §5.6.1, Theorem 2, p. 279). -/
theorem torus_sobolev_poincare_lt {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpd : p < d) (hq1 : 1 ≤ q) (hq : q ≤ d * p / (d - p)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Torus.W1p d p,
      MemLp (fun x => Torus.value u x - ∫ y, Torus.value u y ∂torusMeasure d)
        q (torusMeasure d) ∧
      (eLpNorm (fun x => Torus.value u x - ∫ y, Torus.value u y ∂torusMeasure d)
        q (torusMeasure d)).toReal ≤ C * ∑ i : Fin d, ‖Torus.gradient i u‖ := by
  sorry

/-- Borderline Sobolev embedding on the normalized torus (`p = d`, periodic analogue of
Brezis, Corollary 9.11, p. 281, and Evans, §5.6.3, Theorem 6(ii), Step 3, pp. 285–286):
`W^{1,d}(𝕋^d)` embeds continuously into `L^q(𝕋^d)` for every finite `1 ≤ q < ∞`. -/
theorem torus_sobolev_embedding_eq_dim {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpd : p = d) (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Torus.W1p d p,
      MemLp (Torus.value u) q (torusMeasure d) ∧
        (eLpNorm (Torus.value u) q (torusMeasure d)).toReal ≤
          C * (‖Torus.value u‖ + ∑ i : Fin d, ‖Torus.gradient i u‖) := by
  sorry

/-- Borderline mean-zero Sobolev–Poincaré inequality on the normalized torus (`p = d`,
`1 ≤ q < ∞`). -/
theorem torus_sobolev_poincare_eq_dim {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpd : p = d) (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Torus.W1p d p,
      MemLp (fun x => Torus.value u x - ∫ y, Torus.value u y ∂torusMeasure d)
        q (torusMeasure d) ∧
      (eLpNorm (fun x => Torus.value u x - ∫ y, Torus.value u y ∂torusMeasure d)
        q (torusMeasure d)).toReal ≤ C * ∑ i : Fin d, ‖Torus.gradient i u‖ := by
  sorry

/-- Critical `H¹(𝕋^d) ↪ L^{2*}(𝕋^d)` Sobolev embedding in dimension `d > 2`, with
`2* = 2d / (d - 2)`. -/
theorem torus_h1_embedding_two_star {d : ℕ} (hd : 2 < d) :
    let twoStar : ℝ≥0∞ := 2 * (d : ℝ≥0∞) / ((d : ℝ≥0∞) - 2)
    ∃ C : ℝ, 0 < C ∧ ∀ u : Torus.W1p d 2,
      MemLp (Torus.value u) twoStar (torusMeasure d) ∧
        (eLpNorm (Torus.value u) twoStar (torusMeasure d)).toReal ≤
          C * (‖Torus.value u‖ + ∑ i : Fin d, ‖Torus.gradient i u‖) := by
  sorry

/-- Unified continuous linear embedding `W^{1,p}(𝕋^d) →L[ℝ] L^q(𝕋^d)` for finite `1 ≤ q < ∞`
across the subcritical/critical (`p < d`, `q ≤ dp/(d-p)`), borderline (`p = d`), and
supercritical (`p > d`, including `d ≤ 2` for `H¹`) regimes. -/
theorem torus_sobolev_embedding_clm {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hq_top : q ≠ ⊤)
    (hqp : (d : ℝ≥0∞) < p ∨ p = d ∨ (p < d ∧ q ≤ d * p / (d - p))) :
    ∃ E : Torus.W1p d p →L[ℝ] Lp ℝ q (torusMeasure d),
      ∀ u : Torus.W1p d p,
        (E u : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] Torus.value u := by
  sorry

end AnalysisBase.Sobolev
```

---

## 4. Deliverable Groups (2–6 Results Each, Mapped to `book/structure.toml`)

All chapters below refer to `book/structure.toml` under Part IA (`library = "AnalysisBase"`).

### Group E1 — First-Order Torus Sobolev and Sobolev–Poincaré Embeddings (6 results)

- **Chapter:** `AnalysisBase/Sobolev` (`lean/AnalysisBase/Sobolev/TorusEmbedding.lean`).
- **New `Spec/` definitions:** None.
- **Results:**
  1. `torus_sobolev_embedding_lt` ($1 \le p < d$, $1 \le q \le \frac{dp}{d-p}$; Evans §5.6.1 Thm. 2).
  2. `torus_sobolev_poincare_lt` (mean-zero gradient-only bound for $1 \le p < d$, $1 \le q \le p^*$).
  3. `torus_sobolev_embedding_eq_dim` ($p = d$, $1 \le q < \infty$; Brezis Cor. 9.11, Evans §5.6.3).
  4. `torus_sobolev_poincare_eq_dim` (mean-zero gradient-only bound for $p = d$, $1 \le q < \infty$).
  5. `torus_h1_embedding_two_star` ($d > 2$, $H^1(\mathbb{T}^d) \hookrightarrow L^{2^*}(\mathbb{T}^d)$).
  6. `torus_sobolev_embedding_clm` (unified `W1p d p →L[ℝ] Lp ℝ q (torusMeasure d)` across $p < d$,
     $p = d$, and $p > d$).
- **Immediate paper payoff:** Fully unblocks `GomesPimentelSanchezMorgado2016` (both $d > 2$ and
  $d = 2$), the first-order Sobolev iterations of `GomesPimentelSanchezMorgado2015`, the optional
  Additional Estimates in `GomesUcer2026`, and `WeakStrongUniqueness`.

### Group E2 — Morrey's Embedding, Subcritical Rellich–Kondrachov, and Endpoint Poincaré (5 results)

- **Chapter:** `AnalysisBase/Sobolev` (`lean/AnalysisBase/Sobolev/TorusMorrey.lean`).
- **New `Spec/` definitions:** None (uses Mathlib's `HolderWith` on the Euclidean lift
  `fun x => f (torusQuotient d x)`, matching `TorusLipschitz.exists_lipschitz_representative`).
- **Results:**
  1. `torus_morrey_representative` (Evans §5.6.2 Theorem 5, p. 284): for $d < p < \infty$ and
     $\gamma = 1 - d / p$, existence of a unique continuous representative $U : \mathbb{T}^d \to \mathbb{R}$
     of `Torus.value u` (`u : Torus.W1p d p`) satisfying `HolderWith C_H (fun x => U (torusQuotient d x))`
     at exponent $\gamma$ with $C_H \le C \sum_i \|\partial_i u\|_{L^p}$ and
     $\sup_x |U(x)| \le C (\|u\|_{L^p} + \sum_i \|\partial_i u\|_{L^p})$ (proved from
     `MorreyC1.morrey_inequality_c1` + cutoff + `TorusDensity.denseRange_ofSmooth`).
  2. `torus_morrey_poincare` ($d < p < \infty$): uniform centered bound
     $\sup_x |U(x) - \int_{\mathbb{T}^d} u| \le C \sum_i \|\partial_i u\|_{L^p(\mathbb{T}^d)}$.
  3. `torus_poincare_top` ($p = \infty$ endpoint of `TorusPoincare.poincare`):
     $\|u - \int_{\mathbb{T}^d} u\|_{L^\infty(\mathbb{T}^d)} \le d \sum_i \|\partial_i u\|_{L^\infty(\mathbb{T}^d)}$,
     proved in ~25 lines from `TorusLipschitz.exists_lipschitz_representative`.
  4. `torus_morrey_compact_continuous` ($d < p < \infty$): compact embedding of bounded sets in
     `Torus.W1p d p` into $C(\mathbb{T}^d, \mathbb{R})$ (and into $\gamma'$-Hölder functions for
     $0 < \gamma' < 1 - d/p$) via Arzelà–Ascoli.
  5. `torus_rellich_compact_lt` (Evans §5.7 Theorem 1, p. 286): subcritical Rellich–Kondrachov
     compactness $W^{1,p}(\mathbb{T}^d) \hookrightarrow\hookrightarrow L^q(\mathbb{T}^d)$ for
     $1 \le q < \frac{dp}{d-p}$ when $1 \le p < d$, and for all $1 \le q < \infty$ when $p \ge d$
     (proved in ~60 lines by interpolating `torus_rellich_compact` in $L^p$ against Group E1's
     $L^{q_1}$ bound via `AnalysisBase.Lp.eLpNorm_lyapunov`).

### Group E3 — Second-Order Gagliardo–Nirenberg Interpolation on the Torus (4 results)

- **Chapter:** `AnalysisBase/Sobolev` (`lean/AnalysisBase/Sobolev/TorusGagliardoNirenberg.lean`).
- **New `Spec/` definitions:** None if stated first on `SmoothPeriodic d` and on pairs
  `(u : Torus.W1p d p)` whose coordinate gradients belong to `Torus.W1p d p` (avoiding premature
  commitment to a higher-order `Wkp` type while already serving smooth PDE estimates in
  `GomesPimentelSanchezMorgado2015` Lemma `c91`).
- **Results:**
  1. `smooth_gagliardo_nirenberg_l2` (Evans §5.10 Problem 9, p. 307): for `φ : SmoothPeriodic d`,
     $\sum_i \|\partial_i \varphi\|_{L^2(\mathbb{T}^d)}^2 \le \|\varphi - \bar{\varphi}\|_{L^2(\mathbb{T}^d)} \left(\sum_{i,j} \|\partial_i \partial_j \varphi\|_{L^2(\mathbb{T}^d)}^2\right)^{1/2}$.
  2. `smooth_gagliardo_nirenberg_lp` (Evans §5.10 Problem 10(a), p. 307): for $2 \le p < \infty$ and
     `φ : SmoothPeriodic d`,
     $\|D\varphi\|_{L^p(\mathbb{T}^d)} \le C \|\varphi - \bar{\varphi}\|_{L^p(\mathbb{T}^d)}^{1/2} \|D^2 \varphi\|_{L^p(\mathbb{T}^d)}^{1/2}$.
  3. `smooth_gagliardo_nirenberg_top` (Evans §5.10 Problem 10(b), p. 307; `GPS2015` Lemma `c91`,
     `cpde_final.tex` lines 1580–1596): for $1 \le p < \infty$ and `φ : SmoothPeriodic d`,
     $\|D\varphi\|_{L^{2p}(\mathbb{T}^d)} \le C \|\varphi - \bar{\varphi}\|_{L^\infty(\mathbb{T}^d)}^{1/2} \|D^2 \varphi\|_{L^p(\mathbb{T}^d)}^{1/2}$
     (hence $\|D\varphi\|_{L^{\gamma p}(\mathbb{T}^d)} \le C \|\varphi\|_{L^\infty(\mathbb{T}^d)}^{1/2} \|D^2 \varphi\|_{L^p(\mathbb{T}^d)}^{1/2}$
     for $1 \le \gamma \le 2$). Proved directly by periodic integration by parts on
     $\int_{\mathbb{T}^d} |D\varphi|^{2p-2} D\varphi \cdot D\varphi\,dx$ without Calderón–Zygmund.
  4. `w2p_gagliardo_nirenberg_top`: density extension of (3) to `u : Torus.W1p d p` ($1 \le p < \infty$)
     with `MemLp (Torus.value u) ⊤ (torusMeasure d)` and weak second derivatives
     `v : Fin d → Torus.W1p d p` satisfying `Torus.value (v i) = Torus.gradient i u`.

### Group E4 — Higher-Order Torus Sobolev Spaces $W^{k,p}(\mathbb{T}^d)$ and General Sobolev/Morrey/GN (5 results; Deferred Until Needed by `FerreiraGomesTada2021` or Evans §5.6.3 Coverage)

- **Chapters:** `AnalysisBase/Sobolev` (higher-order spaces, iterated Sobolev/GN) and
  `AnalysisBase/Holder` (normed $C^{m,\gamma}$ spaces when $C^{2,l}$ Banach topologies are needed).
- **Proposed new `Spec/` definitions (explicitly require owner approval before creation):**
  1. `AnalysisBase.Sobolev.Torus.Wkp (d k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]` in a future
     `lean/AnalysisBase/Spec/Sobolev/TorusHigher.lean`: inductive or multi-index (`Fin d →₀ ℕ` /
     `Fin m → Fin d`) closed weak-derivative graph in $\prod_{|\alpha| \le k} L^p(\mathbb{T}^d)$
     (plus Fourier characterization for $p = 2$, extending `TorusFourier.lean`).
  2. Normed periodic Hölder space $C^{m,\gamma}(\mathbb{T}^d)$ in `lean/AnalysisBase/Spec/Holder/`
     (only when `FerreiraGomesTada2021`'s Schaefer fixed-point argument requires $C^{2,l}$ as a
     normed space rather than a `HolderWith` predicate).
- **Results:**
  1. Equivalence of `Torus.Wkp d 1 p` with `Torus.W1p d p` and smooth periodic density in `Wkp d k p`
     ($1 \le p < \infty$).
  2. General Sobolev inequality on $\mathbb{T}^d$ when $kp < d$ (Evans §5.6.3 Theorem 6(i), p. 284):
     $W^{k,p}(\mathbb{T}^d) \hookrightarrow L^q(\mathbb{T}^d)$ for $1 \le q \le \frac{dp}{d - kp}$,
     proved by $k$-fold induction on Group E1.
  3. General Morrey embedding on $\mathbb{T}^d$ when $kp > d$ (Evans §5.6.3 Theorem 6(ii),
     pp. 284–286; see also §5.10 Problem 20, p. 309 for the elementary Cauchy–Schwarz Fourier proof
     of $H^s(\mathbb{T}^d) \hookrightarrow C^{m,\gamma}(\mathbb{T}^d)$ when $s > d/2 + m$):
     continuous embedding into $C^{m,\gamma}(\mathbb{T}^d)$ and compact embedding into
     $C^{m,l}(\mathbb{T}^d)$ for $0 < l < \gamma$.
  4. Hilbertian higher-order Gagliardo–Nirenberg interpolation on $H^m(\mathbb{T}^d)$:
     $\|\partial^\beta w\|_{L^2(\mathbb{T}^d)}^2 \le C (\|w\|_{L^2(\mathbb{T}^d)}^2 + \|D^m w\|_{L^2(\mathbb{T}^d)}^2)$
     for $|\beta| \le m$ (trivial in Fourier space via Young's inequality on $|n|^{2|\beta|} \le 1 + |n|^{2m}$).
  5. Cylinder time-extension operator $E_m : H^m((0,T) \times \mathbb{T}^d) \to L^2_{\text{loc}}$ /
     $H^m(\mathbb{T}^{d+1})$ (Hestenes/Lions finite-order reflection across $t = 0$ and $t = T$),
     transferring (3)–(4) directly to $\Omega_T = (0,T) \times \mathbb{T}^d$ for
     `FerreiraGomesTada2021` (`eq:MorreyET`, `eqvp-4`, and `ACC`).

---

## 5. Imprecisions in the Sources (Noted Neutrally for the Owner)

1. **Evans, §5.6.2, Theorem 4, pp. 280–283 (Morrey's inequality on $\mathbb{R}^n$):**
   - Theorem 4 states the exponent range as $n < p \le \infty$ and quantifies over "all
     $u \in C^1(\mathbb{R}^n)$" without assuming $u \in W^{1,p}(\mathbb{R}^n)$. For $u \in C^1(\mathbb{R}^n) \setminus W^{1,p}(\mathbb{R}^n)$,
     the right-hand side $\|u\|_{W^{1,p}(\mathbb{R}^n)}$ is infinite unless interpreted in
     `ℝ≥0∞` (as `MorreyC1.morrey_inequality_c1` on `main` carefully does) or restricted to
     $C^1(\mathbb{R}^n) \cap W^{1,p}(\mathbb{R}^n)$.
   - Moreover, Step 2 of Evans's proof (p. 282) applies Hölder's inequality with dual exponent
     $\frac{p}{p-1}$ and integrates $|x - y|^{\frac{1-n}{p-1} \cdot p}$ (using
     $\frac{p(1-n)}{p-1} + n - 1 = \frac{p-n}{p-1} > 0$), which requires $p < \infty$ when $n \ge 2$
     (at $p = \infty$ the exponent is $\gamma = 1$, which holds directly by segment FTC with no
     Riesz-potential blowup, and Theorem 5 on p. 284 restricts to $n < p < \infty$ when deducing
     differentiability a.e.).
2. **Evans, §5.6.3, Theorem 6(ii), Step 3, pp. 285–286 (borderline integer ratio $n / p \in \mathbb{Z}$):**
   - When $k - \frac{n}{p} - 1 = m \ge 0$ has $\frac{n}{p} \in \mathbb{Z}$, Step 3 reaches
     $D^\alpha u \in W^{1,n}(U)$ ($r = n$) and states: "Thus the Gagliardo–Nirenberg–Sobolev
     inequality shows $D^\alpha u \in L^q(U)$ for all $n \le q < \infty$." However, §5.6.1
     Theorem 2 is stated and proved only for $1 \le p < n$.
   - For $n \ge 2$, the conclusion holds on bounded $U$ (and on $\mathbb{T}^n$) by first lowering
     $n$ to $s = \frac{nq}{n + q} \in [1, n)$ via bounded-measure $L^n \hookrightarrow L^s$ so that
     $s^* = q$, and then applying Theorem 2 at exponent $s < n$. For $n = 1$ (so $p = 1$), no $s \in [1, 1)$
     exists, and $W^{1,1}$ embeds directly into $C(\bar{U}) \subset L^\infty(U)$ by the
     one-dimensional fundamental theorem of calculus (`torus_sobolev_embedding_eq_dim` handles
     $d = 1$ separately for this reason).
3. **`GomesPimentelSanchezMorgado2016` (`super-April2015.tex`, lines 680–682 and 1193–1207):**
   - Assumption A1 does not state a dimension restriction, whereas `uReg1` (lines 1193–1207) and
     `techlemma` use $2^* = \frac{2d}{d-2}$, which requires $d > 2$ (unlike `emsupere`, which splits
     $d > 2$ at line 648 and $d = 2$ at line 702).
   - At lines 682 and 1207, the displayed bounds write $\le C + C \int_{\mathbb{T}^d} |Df|^2\,dx$
     rather than $\le C \|f\|_{L^2}^2 + C \|Df\|_{L^2}^2$; those additive constants rely on unit
     mass ($\int_{\mathbb{T}^d} m = 1$ / $\int_{\mathbb{T}^d} \rho = 1$) together with interpolation
     or Poincaré–Wirtinger, rather than holding as a pure Sobolev inequality for arbitrary $f \in H^1(\mathbb{T}^d)$.
4. **`GomesPimentelSanchezMorgado2015` (`cpde_final.tex`, line 2272, Lemma `mholder`):**
   - Line 2272 invokes Morrey's embedding on $[0, T] \times \mathbb{T}^d$ with spatial threshold
     $\bar{r} > d$ and Hölder exponent $1 - d / \bar{r}$, whereas isotropic Morrey on the
     $(d+1)$-dimensional space-time cylinder $(0, T) \times \mathbb{T}^d$ requires $\bar{r} > d + 1$
     and gives exponent $1 - (d + 1) / \bar{r}$ (attainable by running the preceding $\beta_n$
     iteration until $\beta_n$ clears the higher threshold, or by an anisotropic parabolic Morrey
     estimate).
5. **`FerreiraGomesTada2021` (`FGT_Jan2020.tex`, lines 1152–1166 and 1193):**
   - Lines 1152–1153 state that "By Morrey's embedding theorem, $H^{2k-3}(\Omega_T)$ is compactly
     embedded in $C^{0,l}(\overline{\Omega}_T)$ for some $l \in (0, 1)$", and line 1193 similarly
     cites Morrey's theorem for weak-to-strong convergence $H^{2k}(\Omega_T) \rightharpoonup m \implies w_n \to m$
     in $C^{2,l}(\overline{\Omega}_T)$. Mathematically both compact embeddings hold under
     $2k > \frac{d+1}{2} + 3$ (line 494), because $2k - 3 > \frac{d+1}{2}$ gives **continuous**
     Morrey embedding into $C^{0,\gamma}(\overline{\Omega}_T)$ for an exponent $\gamma \in (0, 1)$,
     and choosing a strictly smaller exponent $0 < l < \gamma$ upgrades continuity to
     **compactness** via Arzelà–Ascoli on the compact set $\overline{\Omega}_T = [0, T] \times \mathbb{T}^d$.
     In Lean, the continuous Morrey step and the strict-exponent Arzelà–Ascoli compactness step
     should be stated as distinct lemmas.
