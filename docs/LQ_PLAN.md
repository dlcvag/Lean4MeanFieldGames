# Linear-Quadratic Mean-Field Games Plan (`MFG/LinearQuadratic`)

Date: 12 November 2026. Agent: Antigravity. Task: `LQ-PLAN`.
Baseline: `c3214cef05f95b570b71ef05a185d123cf3b9c0a`, branch `work/LQ-PLAN`.
Lean `v4.35.0`; Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

This is a planning proposal for review, not an approved specification or a proof contribution.
All proposed Lean 4 declarations in Section 3 (together with two API checks for later matrix Riccati
and multivariate Gaussian groups) were elaborated with `sorry` **outside the repository** against the
pinned Mathlib `v4.35.0`. No production module, challenge, vault note, review record, or ledger file
was changed.

---

## Executive Assessment: First Complete MFG Theorems and Effort Sizes

Linear-quadratic (LQ) and explicit quadratic-Gibbs mean-field games bypass the PDE bottlenecks that
dominate the general existence papers (`paper_registry/ROADMAP.md` §1–§3): weak derivatives, Sobolev
and BV spaces, heat-kernel $L^q$ estimates, Calderón–Zygmund regularity, compact embeddings, and
Schauder/Kakutani fixed-point theorems. Because the value function $u$ is an explicit polynomial (or
smooth periodic potential) and the agent density $m$ is an explicit Gaussian (or Gibbs exponential),
both equations of the coupled Hamilton–Jacobi–Bellman / Fokker–Planck system hold **classically
pointwise** (`ContDiff ℝ ∞`), and mean-field consistency reduces to finite-dimensional algebra or
ordinary differential equations.

### Comparison of Candidates for the Project's First Complete MFG Theorems

| Candidate Theorem | Chapter (`book/structure.toml`) | Existence + Uniqueness? | Unbuilt Prerequisites | Estimated Size (LoC / Notes) | Assessment |
|---|---|---|---|---|---|
| **1. Stationary isotropic LQG MFG in $\mathbb{R}^d$** (`BP`, `MR2928378`) + **GPV §2.3 Gaussian-quadratic MFG in $\mathbb{R}^d$** (`Group LQ1`) | II `MFG/LinearQuadratic` | **Both** (closed-form equilibrium + sharp $\beta < 0$ and $q + \kappa > 0$ characterizations + $q = 0$ non-uniqueness family) | **None** (`import Mathlib` only; uses `integral_rexp_neg_mul_sq_norm`) | **320–450 lines** / 6 notes | **Best immediate continuous-space MFG target.** Proves genuine $d$-dimensional second-order PDE MFG existence and uniqueness today with zero `Spec/` additions |
| **2. Stationary periodic quadratic-Gibbs & Hopf–Cole MFGs on $\mathbb{T}^d$** (`GPV` §2.1–§2.2, `Group LQ2`) | II `MFG/LinearQuadratic` | **Both** (explicit periodic solution for gradient drift + Lasry–Lions uniqueness on $\mathbb{T}^d$) | Torus `Spec/` / `Interface/` export of `TorusModel.lean` | **250–400 lines** / 4 notes | **Best immediate torus MFG target** once the torus interface is exported to `Challenges/` |
| **3. Stationary finite-state MFG** (for comparison; `LeanForMFG`) | II `MFG/FiniteState` | Uniqueness is ~120 lines; **existence** needs Brouwer/Kakutani on the simplex | `AnalysisBase/FixedPoints` (Brouwer/Kakutani not in Mathlib) | ~120 lines (uniqueness) + ~500–800 lines (Brouwer + existence) | Uniqueness is tiny, but **existence** is more expensive than `Group LQ1` because LQ solves its fixed point algebraically |
| **4. Anisotropic $d$-dimensional matrix stationary LQG MFG in $\mathbb{R}^d$** (`BP`, `Group LQ5`) | II `MFG/LinearQuadratic` | **Both** (matrix CARE via `CFC.sqrt` + Lyapunov covariance + linear mean fixed point) | `Group LQ3` (multivariate Gaussian PDF) + `Group LQ4` (matrix CARE) | **800–1,200 lines** cumulative across `LQ3`–`LQ5` / 10–12 notes | Full multidimensional matrix LQG theorem without needing non-symmetric Schur/Hamiltonian eigensolvers when $A = 0$ |
| **5. Time-dependent finite-horizon LQG MFG on $[0, T] \times \mathbb{R}^d$** (`BSYY`, `bensoussan`, `Group LQ6`) | II `MFG/LinearQuadratic` | **Both** (global Riccati ODE + Lasry–Lions shooting for all $T > 0$ when $\bar{Q} \succeq 0$, or small-$T$ contraction) | `Group LQ3` + `Group LQ4` (matrix Riccati & Lyapunov ODEs) | **1,100–1,700 lines** cumulative / 14–16 notes (~450–650 lines in scalar/isotropic form) | **Cheapest complete time-dependent second-order MFG existence + uniqueness theorem** (compared with ~5,000–15,000+ lines for general parabolic MFG) |

### Geometric Distinction Between $\mathbb{R}^d$ and $\mathbb{T}^d$

A central structural fact shapes the plan across Euclidean space and the torus:
- **In $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`):** Non-trivial quadratic value functions
  $u(t, x) = \frac{1}{2}\langle x, P(t) x\rangle + \langle q(t), x\rangle + r(t)$ are globally
  $C^\infty$, their gradients $\nabla u(t, x) = P(t)x + q(t)$ generate linear Ornstein–Uhlenbeck
  drifts, and Gaussian laws $\mathcal{N}(\bar{x}(t), \Sigma(t))$ are genuine probability measures on
  $\mathbb{R}^d$ closed under linear Fokker–Planck evolution. Both stationary (`BP`, `MR2928378`,
  `GPV` §2.3) and finite-horizon (`BSYY`, `bensoussan`) Riccati reductions live naturally in $\mathbb{R}^d$.
- **On the torus $\mathbb{T}^d$ (`UnitAddTorus (Fin d)` with periodic lifts on `EuclideanSpace ℝ (Fin d)`):**
  A non-zero quadratic polynomial $\frac{1}{2}\langle x, P x\rangle + \langle q, x\rangle$ is **not
  $\mathbb{Z}^d$-periodic**, and a Gaussian on $\mathbb{R}^d$ must be periodized (wrapped normal /
  heat kernel) to live on $\mathbb{T}^d$, breaking finite-dimensional moment closure under spatial
  potentials $x^2$. On $\mathbb{T}^d$, explicit quadratic-Hamiltonian MFGs instead take three
  periodic forms:
  1. **Periodic quadratic-Gibbs stationary games** (`GPV` §2.1 eq. `(2.1)`, §2.2 eq. `(2.4)`), where
     $H(x, p) = \frac{1}{2}\|p + b(x)\|^2 + V(x)$ with periodic gradient drift $b = \nabla\psi$ and
     logarithmic coupling $\ln m$ yields closed-form periodic solutions;
  2. **Hopf–Cole reductions** (`GPV` §2.2 eq. `(2.5)`–`(2.7)`, §5.7), converting quadratic HJB +
     Fokker–Planck systems on $\mathbb{T}^d$ into coupled linear/semilinear equations;
  3. **Translation-invariant / nonlocal velocity-alignment or affine-momentum cell games on
     $[0, T] \times \mathbb{T}^d$**, where the Hamiltonian $\frac{1}{2}\|P(t) + \nabla u\|^2$ couples
     through the population mean velocity $\int_{\mathbb{T}^d} (P(t) + \nabla u)\,dm$ or a periodic
     convolution kernel $K * m$, reducing spatially homogeneous or single-mode equilibria to ODEs.

---

## 1. What the Sources and Papers Need (with Line Citations)

None of the six core Part III PDE papers (`FerreiraGomesUcer2025`, `GomesUcer2026`,
`GomesRicciardi2026`, `FerreiraGomesTada2021`, `GomesPimentelSanchezMorgado2015`,
`GomesPimentelSanchezMorgado2016`; see `paper_registry/ROADMAP.md` §2, lines 21–38) requires matrix
Riccati equations in its main proof chain. Instead, `MFG/LinearQuadratic` is a standalone Part II
chapter (`book/structure.toml` lines 127–129; `book.md` line 66; `docs/ESTIMATES.md` line 72)
grounded in the registered monograph `GomesPimentelVoskanyan2016` (`GPV`), explicit benchmark models
inside the registered papers, a price-formation sibling formalization, and canonical LQ MFG papers in
`bibliography/mfgv10_nn.bib`.

| Source / File | Exact Lines / Pages & Labels | Linear-Quadratic / Explicit Quadratic Content Needed |
|---|---|---|
| **Gomes–Pimentel–Voskanyan (2016)** (`literature/books/GomesPimentelVoskanyan2016.pdf`, `paper_registry/GomesPimentelVoskanyan2016.toml`, citekey `GPV`) | **§1.1.5 Theorem 1.3** (PDF p. 13, eq. `(1.22)`–`(1.24)`); **§2.1** (PDF p. 15, eq. `(2.1)`–`(2.3)`); **§2.2** (PDF p. 16, eq. `(2.4)`–`(2.7)`); **§2.3** (PDF p. 16, eq. `(2.8)`); **§2.5** (PDF p. 17); **§11.3–§11.4** (PDF pp. 98, 100, eq. `(11.5)`, `(11.9)`) | **Theorem 1.3** proves classical Lasry–Lions uniqueness for the quadratic Hamiltonian $\frac{1}{2}\|Du\|^2$ via the exact pointwise identity $\frac{\tilde{m}}{2}(\|Du_1\|^2 - \|Du_2\|^2) - D\tilde{u}\cdot(m_1 Du_1 - m_2 Du_2) = -\frac{m_1 + m_2}{2}\|Du_1 - Du_2\|^2$. **§2.1** solves the periodic first-order quadratic MFG $\frac{1}{2}\|Du\|^2 + b(x)\cdot Du + V(x) = \ln m + \overline{H}$, $-\operatorname{div}(m(Du + b)) = 0$ explicitly when $b = D\psi$ ($u = -\psi$, $m = Z^{-1} e^{V - \|D\psi\|^2/2}$, $\overline{H} = \ln Z$). **§2.2** introduces the quadratic Hopf–Cole transform $m = e^{(v-u)/2}$ for $-\Delta u + \frac{1}{2}\|P + Du\|^2 + V(x) = \ln m$. **§2.3** constructs the explicit **Gaussian-quadratic stationary solution in $\mathbb{R}^d$** ($u(x) = \alpha\|x\|^2$, $m(x) = \mu e^{-\alpha\|x\|^2}$) to $-\Delta u + \frac{1}{2}\|Du\|^2 + \beta\|x\|^2 = \ln m + \overline{H}$, $-\Delta m - \operatorname{div}(m Du) = 0$ via the scalar algebraic Riccati equation $2\alpha^2 + \alpha + \beta = 0$ ($\beta < 0$). **§11.3–§11.4** use the trivial spatially homogeneous solution $(0, 1, -g(1))$ on $\mathbb{T}^d$ as the $\lambda = 0$ anchor for continuation. |
| **Gomes–Pimentel–Sánchez-Morgado (2015, 2016)** (`cpde_final.tex`, `super-April2015.tex`; `paper_registry/analysis/GomesPimentelSanchezMorgado2015-2016.md` lines 128–129, 200) | `cpde_final.tex` lines 247–256, 609–685 (`plb`), 2336–2374 (`eq:laxw`, `lhw`); `super-April2015.tex` lines 243–255 | Contrasts subquadratic and superquadratic regimes with the quadratic Hamiltonian $\frac{1}{2}\|Du\|^2$ (where Hopf–Cole reduces HJB to the heat equation), needs Gaussian integral/heat-kernel bounds (`GomesPimentelSanchezMorgado2015-2016.md` lines 128–129), and in `cpde_final.tex` lines 2336–2374 applies Lax–Hopf duality to $w = \ln m$ with the explicit quadratic Lagrangian $\tilde{L}(x, v, t) = \frac{1}{4}\|v - D_p H\|^2 + \operatorname{div}(D_p H)$. |
| **Ferreira–Gomes–Tada (2021)** (`FGT_Jan2020.tex`; `paper_registry/analysis/TimeDependent-GomesUcer2026-FerreiraGomesTada2021.md`) | `FGT_Jan2020.tex` lines 536–556 (`exaHg`), lines 2655–2689 (`Pwsu1`) | Uses the separable quadratic Hamiltonian $H(x, p) = \frac{1}{2}\|p\|^2 + V(x)$ on $(0, T) \times \mathbb{T}^d$ with double-convolution nonlocal coupling $\zeta * (\zeta * m)$ as its primary concrete model problem. |
| **Gomes–Üçer (2026)** (`literature/papers/GomesUcer2026/main.tex`; `paper_registry/analysis/GomesUcer2026-graph.md` lines 94, 484) | `main.tex` lines 1033–1059 (`sym-jac-positive`, `radial-eigenvalue`) | Verifies coupled operator monotonicity on `exm:nonsep` by proving positive semidefiniteness of the symmetric Jacobian block matrix via its Schur complement (`Matrix.PosDef.fromBlocks₁₁` / `fromBlocks₂₂` noted at `GomesUcer2026-graph.md` line 484). |
| **Aljadhai–Almarhoumi–Gomes–Üçer (2024)** (`gomes2023priceagent`, `plan.md` §10 line 736; sibling `priceMajidMelihKhaled/PriceMFG/`) | `PriceMFG/Aggregates.lean` lines 1–71; `Fundamental.lean` lines 1–90; `Variance.lean` lines 1–120; `Calibration.lean` lines 1–80 | Linear-quadratic price-formation MFG where agents minimize $\int_0^T [\frac{1}{2}\dot{x}^2 + \frac{\lambda(t)}{2}(x - g(t))^2 + \varpi(t)\dot{x}]\,dt$: Euler–Lagrange + market clearing $\dot{\Xi} = Q$ reduce the PDE system to closed linear/Riccati-type ODEs for the population mean $\Xi(t)$ and variance $\Sigma(t)$. |
| **Canonical LQG MFG Bibliography (`bibliography/mfgv10_nn.bib`)** | **Bardi (2012)** `MR2928378`; **Bardi–Priuli (2014)** `BP` & `BP2`; **Priuli (2015)** `MR3377926`; **Bensoussan–Sung–Yam–Yung (2016)** `BSYY`; **Bensoussan–Frehse–Yam (2013)** `bensoussan`; **Bardi–Fischer (2017)** `BardiFischer`; **Huang–Caines–Malhamé (2007, 2012)** `Caines2`, `MR2945936` | Standard Part II theory for `MFG/LinearQuadratic`: (i) **Ergodic (stationary) LQG MFG in $\mathbb{R}^d$** (`MR2928378`, `BP`), reducing $(u, m, \lambda)$ to an algebraic Riccati equation for $P \succ 0$, a linear fixed-point system for $(q, \bar{x})$, and a Lyapunov equation for the Gaussian covariance $\Sigma \succ 0$, with explicit uniqueness/multiplicity thresholds; (ii) **Finite-horizon LQG MFG on $[0, T] \times \mathbb{R}^d$** (`BSYY`, `bensoussan`), reducing $(u, m)$ to a backward matrix Riccati ODE, a coupled forward-backward linear ODE system for $(q(t), \bar{x}(t))$, and a forward Lyapunov ODE for $\Sigma(t)$. *(Note: all 7 citekeys above are already present in `bibliography/mfgv10_nn.bib`.)* |

---

## 2. What Mathlib, `lean/`, and Read-Only Siblings Already Have

All module paths and declaration names below were verified directly against `.lake/packages/mathlib`
(`v4.35.0`, commit `56a005855ea17e0b0958f73ec801ae140b0a1679`), `lean/` in this repository, and the
read-only sibling repositories (`stationary MFG`, `WeakStrongUniqueness`, `LpSpaces`, `DeGiorgi`,
`LeanForMFG`, `priceMajidMelihKhaled`).

### 2.1 Gaussian Measures and Gaussian Integrals in Pinned Mathlib (`v4.35.0`)

Mathlib `v4.35.0` has a remarkably strong probability-theoretic Gaussian library (added in 2025–2026),
together with 1D and isotropic Euclidean Gaussian integrals, **with one specific PDE gap**:

1. **One-dimensional Gaussian PDF and measure (`Mathlib/Probability/Distributions/Gaussian/Real.lean`):**
   - `ProbabilityTheory.gaussianPDFReal (μ : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ` and `gaussianPDF : ℝ → ℝ≥0 → ℝ → ℝ≥0∞`
   - `ProbabilityTheory.gaussianPDFReal_pos`, `integrable_gaussianPDFReal`, `integral_gaussianPDFReal_eq_one`
   - `ProbabilityTheory.gaussianReal (μ : ℝ) (v : ℝ≥0) : Measure ℝ` (equals `Measure.dirac μ` at `v = 0`)
   - `ProbabilityTheory.instIsProbabilityMeasureGaussianReal`, `rnDeriv_gaussianReal`, `charFun_gaussianReal`, `gaussianReal_conv_gaussianReal`
2. **Banach/Hilbert Gaussian laws & characteristic functions (`Mathlib/Probability/Distributions/Gaussian/Basic.lean`, `CharFun.lean`, `Fernique.lean`):**
   - `ProbabilityTheory.IsGaussian (μ : Measure E) : Prop` (`Basic.lean`, class asserting every `L : StrongDual ℝ E` pushes `μ` to `gaussianReal`)
   - `ProbabilityTheory.IsGaussian.toIsProbabilityMeasure`, `IsGaussian.memLp_dual`, `IsGaussian.integrable_dual`
   - Pushforward & convolution closure: `ProbabilityTheory.isGaussian_map` (`L : E →L[ℝ] F`), `isGaussian_map_equiv`, `isGaussian_conv` (`μ ∗ ν`)
   - Uniqueness by mean & covariance: `ProbabilityTheory.IsGaussian.ext` and `IsGaussian.ext_iff` (`CharFun.lean`: `μ = ν ↔ μ[id] = ν[id] ∧ covarianceBilin μ = covarianceBilin ν`)
   - Exponential integrability: `ProbabilityTheory.IsGaussian.integrable_exp_sq` (`Fernique.lean`, Fernique's theorem!)
3. **Multivariate Gaussian measures on `EuclideanSpace ℝ ι` (`Mathlib/Probability/Distributions/Gaussian/Multivariate.lean`):**
   - `ProbabilityTheory.stdGaussian (E : Type*) : Measure E` (`integral_id_stdGaussian`, `covarianceBilin_stdGaussian`, `charFun_stdGaussian`, `isProbabilityMeasure_stdGaussian`)
   - `ProbabilityTheory.multivariateGaussian (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) : Measure (EuclideanSpace ℝ ι)`, defined as `(stdGaussian (EuclideanSpace ℝ ι)).map (fun x ↦ μ + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x)`
   - `ProbabilityTheory.isGaussian_multivariateGaussian` (and hence `IsProbabilityMeasure`)
   - `ProbabilityTheory.integral_id_multivariateGaussian : ∫ x, x ∂(multivariateGaussian μ S) = μ`
   - `ProbabilityTheory.covarianceBilin_multivariateGaussian (hS : S.PosSemidef) : covarianceBilin (multivariateGaussian μ S) x y = x ⬝ᵥ S *ᵥ y`
   - `ProbabilityTheory.covariance_eval_multivariateGaussian`, `variance_eval_multivariateGaussian`
   - `ProbabilityTheory.charFun_multivariateGaussian (hS : S.PosSemidef) (x : EuclideanSpace ℝ ι) : charFun (multivariateGaussian μ S) x = exp (⟪x, μ⟫ * I - x ⬝ᵥ S *ᵥ x / 2)`
4. **Gaussian integrals & periodized Gaussian sums (`Mathlib/Analysis/SpecialFunctions/Gaussian/`):**
   - `integral_gaussian (b : ℝ) : ∫ x : ℝ, exp (-b * x ^ 2) = √(π / b)` (`GaussianIntegral.lean`)
   - `integrable_exp_neg_mul_sq`, `integrable_exp_neg_mul_sq_iff`, `integrable_rpow_mul_exp_neg_mul_sq` (`GaussianIntegral.lean`)
   - `integral_rexp_neg_mul_sq_norm {b : ℝ} (hb : 0 < b) : ∫ x : V, Real.exp (-b * ‖x‖ ^ 2) = (π / b) ^ ((Module.finrank ℝ V : ℝ) / 2)` (`FourierTransform.lean`, line 330 — directly normalizes isotropic Gaussians on `EuclideanSpace ℝ (Fin d)`!)
   - `fourier_gaussian_innerProductSpace` (`FourierTransform.lean`)
   - `Real.tsum_exp_neg_mul_int_sq`, `Complex.tsum_exp_neg_quadratic` (`PoissonSummation.lean`, Poisson summation for periodized Gaussians on $\mathbb{T}^1$)
5. **Confirmed Gap in Mathlib's Multivariate Gaussian Library:**
   - `multivariateGaussian` is referenced in only two files in Mathlib (`Multivariate.lean` and `BrownianMotion/GaussianProjectiveFamily.lean`). Mathlib **does not yet prove** the explicit Lebesgue density representation
     $$\operatorname{multivariateGaussian}\,\mu\,S = \operatorname{volume.withDensity}\Bigl(x \mapsto (2\pi)^{-d/2}(\det S)^{-1/2}\exp\bigl(-\tfrac{1}{2}(x-\mu)^\top S^{-1}(x-\mu)\bigr)\Bigr)$$
     for `hS : S.PosDef`, nor the spatial gradient/Laplacian identities showing that this density solves the linear Ornstein–Uhlenbeck Fokker–Planck PDE. However, Mathlib has all ingredients to prove it cleanly in ~150–200 lines (`MeasureTheory.Measure.addHaar_preimage_linearEquiv` in `MeasureTheory/Measure/Lebesgue/EqHaar.lean`, `Matrix.det_sqrt` in `Analysis/Matrix/Order.lean`, and `stdGaussian_eq_map_pi_orthonormalBasis`). This forms **Group LQ3** below, while **Group LQ1** needs only `integral_rexp_neg_mul_sq_norm`!

### 2.2 Matrix Riccati Equations, Symmetric Positive-Definite Matrices, and ODEs in Mathlib

1. **Matrix Riccati / Lyapunov / Sylvester status — Zero existing declarations:**
   - Searching all of `.lake/packages/mathlib` for `riccati`, `care`, `dare`, `lyapunov`, and `sylvester` confirms **zero** algebraic or differential Riccati, matrix Lyapunov ($A^\top P + P A = -Q$), or Sylvester ($A X + X B = C$) declarations. *(Note: `Polynomial.sylvester` in `Mathlib/RingTheory/Polynomial/Resultant/Basic.lean` is the resultant Sylvester matrix of two univariate polynomials, unrelated to matrix equations.)*
2. **Symmetric, Positive-Semidefinite, and Positive-Definite Matrix API (`Mathlib/LinearAlgebra/Matrix/PosDef.lean`, `Mathlib/Analysis/Matrix/`):**
   - `Matrix.IsSymm`, `Matrix.IsHermitian`, `Matrix.PosSemidef`, `Matrix.PosDef` (`LinearAlgebra/Matrix/PosDef.lean`)
   - Quadratic-form & inverse preservation: `Matrix.posSemidef_iff_dotProduct_mulVec`, `Matrix.PosSemidef.conjTranspose_mul_mul_same`, `Matrix.PosDef.isUnit`, `Matrix.PosDef.det_pos`, `Matrix.PosDef.inv`, `Matrix.PosSemidef.inv`, `Matrix.PosDef.trace_pos`
   - Schur complements: `Matrix.PosDef.fromBlocks₁₁`, `Matrix.PosDef.fromBlocks₂₂` (`LinearAlgebra/Matrix/PosDef.lean`, lines 637, 656)
   - Loewner partial order & closed cone (`Mathlib/Analysis/Matrix/Order.lean`): `Matrix.Order` (`A ≤ B ↔ (B - A).PosSemidef`), `Matrix.posSemidef_is_closed`, `OrderClosedTopology (Matrix n n 𝕜)`
   - **Continuous Functional Calculus Matrix Square Root (`CFC.sqrt` in `Analysis/Matrix/Order.lean`):**
     - `CFC.sqrt (A : Matrix n n ℝ) : Matrix n n ℝ` with `CFC.sqrt_mul_sqrt_self` (`S.PosSemidef → CFC.sqrt S * CFC.sqrt S = S`), `Matrix.det_sqrt` (`(CFC.sqrt A).det = √A.det`), and `Matrix.inv_sqrt` (`(CFC.sqrt A)⁻¹ = CFC.sqrt A⁻¹`).
     - **Key consequence for `LQ4`/`LQ5`:** In the symmetric $A = 0$ stationary LQG case (`MR2928378`, `BP`), the matrix algebraic Riccati equation $P M P = Q$ ($M, Q \succ 0$) is solved **explicitly in closed form** by
       $$P = M^{-1/2}\bigl(M^{1/2} Q M^{1/2}\bigr)^{1/2} M^{-1/2}$$
       using `CFC.sqrt`, completely avoiding non-symmetric Hamiltonian Schur decompositions!
   - Spectral theorem (`Mathlib/Analysis/Matrix/Spectrum.lean`): `Matrix.IsHermitian.eigenvalues`, `eigenvectorBasis`, `eigenvectorUnitary`, `spectral_theorem`, `det_eq_prod_eigenvalues`, `trace_eq_sum_eigenvalues`.
   - Matrix exponential (`Mathlib/Analysis/Normed/Algebra/MatrixExponential.lean`, `Analysis/SpecialFunctions/Exponential.lean`): `NormedSpace.exp`, `Matrix.exp_add_of_commute`, `Matrix.IsSymm.exp`, `Matrix.isUnit_exp`, `hasDerivAt_exp_smul_const`. *(Note: Jacobi's formula / Liouville's trace identity `Matrix.det (NormedSpace.exp A) = NormedSpace.exp (Matrix.trace A)` is listed as an open `TODO` at `MatrixExponential.lean` line 57; for symmetric positive-definite curves $\Sigma(t) \succ 0$, $\frac{d}{dt}\ln\det\Sigma(t) = \operatorname{tr}(\Sigma(t)^{-1}\dot{\Sigma}(t))$ can be proved directly in ~60 lines via `HasFDerivAt` of `Matrix.det` / Laplace cofactor expansion.)*
3. **ODE Existence, Uniqueness, and Gronwall Bounds (`Mathlib/Analysis/ODE/`):**
   - `IsPicardLindelof`, `IsPicardLindelof.exists_eq_forall_mem_Icc_eq_picard` (`PicardLindelof.lean`, works on any Banach space `[NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]`, hence on `Matrix (Fin d) (Fin d) ℝ` under `Matrix.linftyOpNormedAddCommGroup` or `Matrix.frobeniusNormedAddCommGroup`)
   - `ODE_solution_unique`, `ODE_solution_unique_of_Eventually`, `gronwallBound`, `norm_le_gronwallBound_of_norm_deriv_right_le`, `dist_le_of_trajectories_ODE` (`Gronwall.lean`)
   - **What needs building for `LQ4`:** Mathlib has local Picard–Lindelöf on fixed balls, not a global continuation-until-boundary theorem. For the backward matrix Riccati ODE $-\dot{P} = Q + A^\top P + P A - P M P$ on $[0, T]$ with $Q(t), Q_T, M(t) \succeq 0$, proving the a priori Loewner bound $0 \preceq P(t) \preceq R_{\mathrm{lin}}(t)$ (where $-\dot{R}_{\mathrm{lin}} = Q + A^\top R_{\mathrm{lin}} + R_{\mathrm{lin}} A$) bounds $\|P(t)\|$ uniformly on $[0, T]$, allowing finite-step patching of `IsPicardLindelof` across $[0, T]$ with a uniform step size $\delta > 0$.
4. **Euclidean Differential Operators (`Mathlib/Analysis/Calculus/Gradient/Basic.lean`, `LinearAlgebra/Trace.lean`):**
   - `gradient (u : E → ℝ) (x : E) : E` (`HasGradientAt`, `toDual_gradient`)
   - `LinearMap.trace ℝ E (fderiv ℝ V x).toLinearMap` expresses $\operatorname{div} V(x)$ (and for $V = \operatorname{gradient} u$, $\Delta u(x) = \operatorname{div}(\nabla u)(x)$), matching `LinearMap.trace_eq_sum_inner` used in `PDEBase.Elliptic` (`WeakMaximumPrinciple.lean`).

### 2.3 This Repository (`lean/`) and Read-Only Siblings

1. **This Repository (`lean/`):**
   - `lean/AnalysisBase/Domains/TorusModel.lean`: `AnalysisBase.Domains.torusMeasure`, `IsPeriodic`, `periodic_ibp_1d`, `periodic_ibp_line`, `partialDeriv`, `Cell`, `cellEquiv_measurePreserving` (experimental module on `main`; not yet re-exported via `Spec/` or `Interface/`).
   - `lean/AnalysisBase/Domains/PeriodicConvolution.lean`, `TorusSmoothing.lean`, `TorusWeakDerivative.lean`: `SmoothPeriodic`, `periodic_cell_integration_by_parts`, `cellKernel_smoothing`.
   - `lean/AnalysisBase/Spec/Convex/Basic.lean`: `AnalysisBase.Convex.conjugate`, `subdifferential`, `infConvolution`.
   - `lean/MFG/`: Currently empty placeholder (`.gitkeep`).
2. **Read-Only Siblings:**
   - `LeanForMFG` (`<sibling folders>/LeanForMFG`): Has `LeanForMFG/Spec/FiniteState.lean` (46 lines) and `LeanForMFG/Models/FiniteState/LasryLions.lean` (71 lines: `lasryLions_uniqueness` for stationary finite-state games). No LQ or Riccati files.
   - `priceMajidMelihKhaled` (`<sibling folders>/priceMajidMelihKhaled/PriceMFG`): 11 modules (2,966 lines total) formalizing the 1D price-formation LQ model `gomes2023priceagent`: `PriceMFG.Average` (abstract expectation + discriminant Cauchy–Schwarz), `PriceMFG.Aggregates` (mean $\Xi$, demand $Q$, variance $\Sigma$), `PriceMFG.EulerLagrange` (fundamental lemma of calculus of variations + quadratic action stationarity), `PriceMFG.Fundamental` (mean ODE), `PriceMFG.Variance` (centered oscillator $\ddot{y} - \lambda y = 0$ and third-order variance ODE $\dddot{\Sigma} - 4\lambda\dot{\Sigma} - 2\dot{\lambda}\Sigma = 0$), `PriceMFG.Examples`, `PriceMFG.Calibration`. *(Governance note: `plan.md` §10 line 736 marks `gomes2023priceagent` as "To be checked before recording", and `plan.md` §14 line 980 does not yet list `priceMajidMelihKhaled` among cleared Apache-2.0 port sources; treat as reference only unless cleared by the owner.)*
   - `stationary MFG`, `WeakStrongUniqueness`, `LpSpaces`, `DeGiorgi`: Searched for `Riccati`, `multivariateGaussian`, `LinearQuadratic`, `Lyapunov` (matrix): **zero matches**.

---

## 3. Proposed Exact Lean 4 Statements for Group LQ1 (`MFG/LinearQuadratic`)

### 3.1 Setting Choice (`plan.md` §14) and Definitions Policy

- **Setting (`plan.md` §14):** Consistent with the concrete PDE convention of Section 14, all six
  results of **Group LQ1** are stated on `EuclideanSpace ℝ (Fin d)` with Lebesgue `volume`, real
  scalars, classical derivatives (`ContDiff ℝ 2` / `ContDiff ℝ ∞`, `gradient`, `fderiv`), and
  explicit `Integrable` clauses so no integral, derivative, division, or logarithm can evaluate at a
  junk value (`AGENTS.md`).
- **Definitions Policy — Zero Unavoidable New Definitions in Group LQ1:**
  - Every equation in Group LQ1 is written directly with Mathlib's `gradient u x` for $\nabla u(x)$,
    `LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ V x).toLinearMap` for $\operatorname{div} V(x)$,
    and `LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap` for
    $\Delta u(x) = \operatorname{div}(\nabla u)(x)$.
  - **No `Spec/` definition is required to state or prove Group LQ1.** *(Optional owner choice: if
    desired across `PDEBase` and `MFG` for shorter display, transparent abbreviations
    `abbrev divergence (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ := LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ V x).toLinearMap`
    and `abbrev laplacian (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := divergence (gradient u) x`
    can be placed in `PDEBase/Spec/`, unfolding definitionally to the exact terms below.)*
  - Where **later** groups (`LQ3`, `LQ4`, `LQ6`) genuinely benefit from new `Spec/` definitions (such
    as `gaussianPDFMultivariate` or bundled `LQGData` / `IsMatrixRiccatiSolution`), Section 4 flags
    them explicitly for owner approval before those groups enter `statement` stage.

### 3.2 Mathematical Statements for Group LQ1

1. **`gaussian_boltzmann_stationary_fp` (Gibbs–Boltzmann Stationary Fokker–Planck Equilibrium):**
   Let $d \ge 0$, $\nu > 0$, $c \in \mathbb{R}$, and $u \in C^2(\mathbb{R}^d; \mathbb{R})$. Define
   $m(x) = c \exp(-u(x)/\nu)$. Then $m \in C^2(\mathbb{R}^d; \mathbb{R})$, satisfies the zero-flux
   relation $\nu \nabla m(x) + m(x)\nabla u(x) = 0$ for all $x \in \mathbb{R}^d$, and solves the
   stationary Fokker–Planck equation $-\nu \Delta m(x) - \operatorname{div}(m \nabla u)(x) = 0$
   pointwise on $\mathbb{R}^d$.
2. **`stationary_gaussian_quadratic_mfg_exists` (`GPV` §2.3, eq. `(2.8)` Existence):**
   Let $d \ge 1$, $\nu > 0$, $\sigma > 0$, and $\beta < 0$. Set
   $$\alpha = \frac{-\sigma + \sqrt{\sigma^2 - 8\nu^2\beta}}{4\nu}, \qquad
     \mu = \left(\frac{\alpha}{\pi\nu}\right)^{d/2}, \qquad
     \overline{H} = -2\nu d\alpha - \sigma \ln \mu,$$
   and define $u(x) = \alpha \|x\|^2$ and $m(x) = \mu \exp(-(\alpha/\nu)\|x\|^2)$ on $\mathbb{R}^d$.
   Then $\alpha > 0$ solves the algebraic Riccati equation $2\alpha^2 + (\sigma/\nu)\alpha + \beta = 0$,
   $u, m \in C^\infty(\mathbb{R}^d)$, $m > 0$, $\int_{\mathbb{R}^d} m(x)\,dx = 1$, and $(u, m, \overline{H})$
   solves the stationary second-order MFG system
   $$-\nu \Delta u(x) + \frac{1}{2}\|\nabla u(x)\|^2 + \beta\|x\|^2 = \sigma \ln m(x) + \overline{H},
     \qquad -\nu \Delta m(x) - \operatorname{div}(m\nabla u)(x) = 0$$
   for all $x \in \mathbb{R}^d$. *(At $\nu = 1, \sigma = 1$, this is literally `GPV` eq. `(2.8)`.)*
3. **`stationary_gaussian_quadratic_mfg_iff` (`GPV` §2.3 Sharp Threshold and Uniqueness):**
   Let $d \ge 1$, $\nu > 0$, $\sigma > 0$, and $\beta \in \mathbb{R}$. A normalized positive
   Gaussian-quadratic pair $u(x) = \alpha\|x\|^2$, $m(x) = \mu \exp(-(\alpha/\nu)\|x\|^2)$ solving
   the stationary HJB equation above for some $\overline{H} \in \mathbb{R}$ exists **if and only if**
   $\beta < 0$; moreover, any such $(\alpha, \mu, \overline{H})$ is uniquely given by the formulas
   in `stationary_gaussian_quadratic_mfg_exists`. *(Note: $d \ge 1$ is strictly needed here because
   at $d = 0$, $\|x\|^2 \equiv 0$ admits solutions for every $\beta \in \mathbb{R}$.)*
4. **`ergodic_lqg_mfg_isotropic_exists` (`MR2928378`, `BP` Stationary Isotropic LQG Existence):**
   Let $d \ge 1$, $\nu > 0$, $x_0 \in \mathbb{R}^d$, and $q, \kappa \in \mathbb{R}$ with
   $q + \kappa > 0$. Set $p = \sqrt{q + \kappa}$, $\lambda = \nu d p$, and
   $\mu = \bigl(\frac{p}{2\pi\nu}\bigr)^{d/2}$. Then $u(x) = \frac{p}{2}\|x - x_0\|^2$ and
   $m(x) = \mu \exp\bigl(-\frac{p}{2\nu}\|x - x_0\|^2\bigr)$ are smooth, positive, normalized
   ($\int_{\mathbb{R}^d} m = 1$), have integrable first moment with empirical mean
   $\int_{\mathbb{R}^d} x\,m(x)\,dx = x_0$, and solve the nonlocal ergodic LQG MFG system
   $$-\nu \Delta u(x) + \frac{1}{2}\|\nabla u(x)\|^2 + \lambda
       = \frac{q}{2}\|x - x_0\|^2 + \frac{\kappa}{2}\left\|x - \int_{\mathbb{R}^d} y\,m(y)\,dy\right\|^2,
     \qquad -\nu \Delta m(x) - \operatorname{div}(m\nabla u)(x) = 0$$
   for all $x \in \mathbb{R}^d$. *(Covers both herding $\kappa > 0$ and crowd repulsion $-q < \kappa < 0$.)*
5. **`mean_quadratic_coupling_lasry_lions_identity` (Lasry–Lions Pairing for Empirical-Mean Coupling):**
   Let $\kappa \in \mathbb{R}$ and let $m_1, m_2 \in L^1(\mathbb{R}^d)$ satisfy
   $\int_{\mathbb{R}^d} m_i = 1$ and $x m_i \in L^1(\mathbb{R}^d; \mathbb{R}^d)$, with means
   $\bar{m}_i = \int_{\mathbb{R}^d} x\,m_i(x)\,dx$. Then the Lasry–Lions difference product
   $\bigl(\frac{\kappa}{2}\|x - \bar{m}_1\|^2 - \frac{\kappa}{2}\|x - \bar{m}_2\|^2\bigr)(m_1(x) - m_2(x))$
   is integrable on $\mathbb{R}^d$ *(without assuming finite second moments, since $\|x\|^2$ cancels
   pointwise)*, and
   $$\int_{\mathbb{R}^d} \left(\frac{\kappa}{2}\|x - \bar{m}_1\|^2 - \frac{\kappa}{2}\|x - \bar{m}_2\|^2\right)
       \bigl(m_1(x) - m_2(x)\bigr)\,dx = -\kappa \|\bar{m}_1 - \bar{m}_2\|^2.$$
   Thus the coupling is Lasry–Lions monotone on means when $\kappa \le 0$ and anti-monotone when $\kappa \ge 0$.
6. **`ergodic_lqg_mfg_equilibrium_iff` (`MR2928378` §3 Complete Classification & Bifurcation):**
   Let $d \ge 1$, $\nu > 0$, $x_0, c \in \mathbb{R}^d$, $q, \kappa, \lambda \in \mathbb{R}$, and
   $p > 0$. For $u(x) = \frac{p}{2}\|x - c\|^2$ and
   $m(x) = \bigl(\frac{p}{2\pi\nu}\bigr)^{d/2}\exp\bigl(-\frac{p}{2\nu}\|x - c\|^2\bigr)$, the
   ergodic LQG HJB equation holds for all $x \in \mathbb{R}^d$ **if and only if**
   $$q + \kappa > 0, \qquad p = \sqrt{q + \kappa}, \qquad q(c - x_0) = 0, \qquad \lambda = \nu d p.$$
   *(Directly captures uniqueness $c = x_0$ when $q \ne 0$ and $q + \kappa > 0$, the $d$-parameter
   continuum of translation-shifted equilibria $c \in \mathbb{R}^d$ at $q = 0, \kappa > 0$, and
   non-existence when $q + \kappa \le 0$.)*

### 3.3 Compiled Exact Lean 4 Signatures (`MFG.LinearQuadratic.StationaryIsotropic`)

Every declaration below compiled cleanly with `sorry` (exit code `0`, zero errors) against the
pinned Mathlib `v4.35.0` via `lake env lean` in a scratch file outside the repository:

```lean
import Mathlib

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace MFG.LinearQuadratic

/-- **LQ1.1 (`gaussian_boltzmann_stationary_fp`):** Pointwise zero-flux and classical stationary
Fokker–Planck identity `-ν Δm - div(m ∇u) = 0` on `ℝᵈ` for any `C²` potential `u` and its
Gibbs–Boltzmann density `m(x) = c exp(-u(x) / ν)`. -/
theorem gaussian_boltzmann_stationary_fp {d : ℕ} {ν : ℝ} (hν : 0 < ν) (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) :
    let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x => c * Real.exp (-u x / ν)
    ContDiff ℝ 2 m ∧
      (∀ x, ν • gradient m x + m x • gradient u x = 0) ∧
      (∀ x,
        -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient m) x).toLinearMap -
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ (fun y => m y • gradient u y) x).toLinearMap = 0) := by
  sorry

/-- **LQ1.2 (`stationary_gaussian_quadratic_mfg_exists`):** Explicit classical Gaussian-quadratic
solution `(u, m, H̄)` in `ℝᵈ` (`d ≥ 1`) to the stationary second-order MFG system with quadratic
Hamiltonian, quadratic potential `β ‖x‖²` (`β < 0`), and logarithmic coupling `σ log m`
(Gomes–Pimentel–Voskanyan 2016, §2.3, eq. (2.8)). -/
theorem stationary_gaussian_quadratic_mfg_exists {d : ℕ} (hd : 0 < d) {ν σ β : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hβ : β < 0) :
    let α : ℝ := (-σ + Real.sqrt (σ ^ 2 - 8 * ν ^ 2 * β)) / (4 * ν)
    let μ : ℝ := (α / (Real.pi * ν)) ^ ((d : ℝ) / 2)
    let Hbar : ℝ := -2 * ν * (d : ℝ) * α - σ * Real.log μ
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x => α * ‖x‖ ^ 2
    let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x => μ * Real.exp (-(α / ν) * ‖x‖ ^ 2)
    0 < α ∧
      2 * α ^ 2 + (σ / ν) * α + β = 0 ∧
      ContDiff ℝ ∞ u ∧
      ContDiff ℝ ∞ m ∧
      (∀ x, 0 < m x) ∧
      Integrable m ∧
      (∫ x, m x) = 1 ∧
      (∀ x,
        -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
          (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + β * ‖x‖ ^ 2 = σ * Real.log (m x) + Hbar) ∧
      (∀ x,
        -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient m) x).toLinearMap -
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ (fun y => m y • gradient u y) x).toLinearMap = 0) := by
  sorry

/-- **LQ1.3 (`stationary_gaussian_quadratic_mfg_iff`):** Necessary and sufficient condition (`β < 0`)
and parameter uniqueness for Gaussian-quadratic solutions of GPV §2.3 eq. (2.8) in `ℝᵈ` (`d ≥ 1`). -/
theorem stationary_gaussian_quadratic_mfg_iff {d : ℕ} (hd : 0 < d) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (β : ℝ) :
    ((∃ α μ Hbar : ℝ,
      let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x => α * ‖x‖ ^ 2
      let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x => μ * Real.exp (-(α / ν) * ‖x‖ ^ 2)
      (∀ x, 0 < m x) ∧
        Integrable m ∧
        (∫ x, m x) = 1 ∧
        (∀ x,
          -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
            (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + β * ‖x‖ ^ 2 = σ * Real.log (m x) + Hbar)) ↔
      β < 0) ∧
    (∀ α μ Hbar : ℝ,
      let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x => α * ‖x‖ ^ 2
      let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x => μ * Real.exp (-(α / ν) * ‖x‖ ^ 2)
      (∀ x, 0 < m x) →
        Integrable m →
        (∫ x, m x) = 1 →
        (∀ x,
          -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
            (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + β * ‖x‖ ^ 2 = σ * Real.log (m x) + Hbar) →
        α = (-σ + Real.sqrt (σ ^ 2 - 8 * ν ^ 2 * β)) / (4 * ν) ∧
          μ = (α / (Real.pi * ν)) ^ ((d : ℝ) / 2) ∧
          Hbar = -2 * ν * (d : ℝ) * α - σ * Real.log μ) := by
  sorry

/-- **LQ1.4 (`ergodic_lqg_mfg_isotropic_exists`):** Explicit stationary (ergodic) isotropic LQG
mean-field game equilibrium `(u, m, λ)` in `ℝᵈ` (`d ≥ 1`) with nonlocal empirical-mean coupling
(Bardi 2012; Bardi–Priuli 2014). -/
theorem ergodic_lqg_mfg_isotropic_exists {d : ℕ} (hd : 0 < d) {ν q κ : ℝ}
    (hν : 0 < ν) (hqκ : 0 < q + κ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    let p : ℝ := Real.sqrt (q + κ)
    let lam : ℝ := ν * (d : ℝ) * p
    let μ : ℝ := (p / (2 * Real.pi * ν)) ^ ((d : ℝ) / 2)
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x => (p / 2) * ‖x - x₀‖ ^ 2
    let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x => μ * Real.exp (-(p / (2 * ν)) * ‖x - x₀‖ ^ 2)
    ContDiff ℝ ∞ u ∧
      ContDiff ℝ ∞ m ∧
      (∀ x, 0 < m x) ∧
      Integrable m ∧
      (∫ x, m x) = 1 ∧
      Integrable (fun x => m x • x) ∧
      (∫ x, m x • x) = x₀ ∧
      (∀ x,
        -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
          (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + lam =
          (q / 2) * ‖x - x₀‖ ^ 2 + (κ / 2) * ‖x - ∫ y, m y • y‖ ^ 2) ∧
      (∀ x,
        -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient m) x).toLinearMap -
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ (fun y => m y • gradient u y) x).toLinearMap = 0) := by
  sorry

/-- **LQ1.5 (`mean_quadratic_coupling_lasry_lions_identity`):** Exact Lasry–Lions pairing identity
for the quadratic empirical-mean coupling `(κ / 2) ‖x - m̄‖²` on `ℝᵈ`, showing Lasry–Lions
monotonicity for `κ ≤ 0` (crowd aversion) and anti-monotonicity for `κ ≥ 0` (herding). -/
theorem mean_quadratic_coupling_lasry_lions_identity {d : ℕ} (κ : ℝ)
    {m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm₁ : Integrable m₁) (hm₂ : Integrable m₂)
    (h1₁ : (∫ x, m₁ x) = 1) (h1₂ : (∫ x, m₂ x) = 1)
    (hxm₁ : Integrable (fun x => m₁ x • x)) (hxm₂ : Integrable (fun x => m₂ x • x)) :
    let bar_m₁ : EuclideanSpace ℝ (Fin d) := ∫ x, m₁ x • x
    let bar_m₂ : EuclideanSpace ℝ (Fin d) := ∫ x, m₂ x • x
    Integrable (fun x =>
      ((κ / 2) * ‖x - bar_m₁‖ ^ 2 - (κ / 2) * ‖x - bar_m₂‖ ^ 2) * (m₁ x - m₂ x)) ∧
    (∫ x, ((κ / 2) * ‖x - bar_m₁‖ ^ 2 - (κ / 2) * ‖x - bar_m₂‖ ^ 2) * (m₁ x - m₂ x)) =
      -κ * ‖bar_m₁ - bar_m₂‖ ^ 2 := by
  sorry

/-- **LQ1.6 (`ergodic_lqg_mfg_equilibrium_iff`):** Complete classification of isotropic
quadratic-Gaussian equilibria for the ergodic LQG mean-field game in `ℝᵈ` (`d ≥ 1`), capturing
uniqueness for `q ≠ 0, q + κ > 0`, the `d`-parameter translation family at `q = 0, κ > 0`,
and non-existence for `q + κ ≤ 0`. -/
theorem ergodic_lqg_mfg_equilibrium_iff {d : ℕ} (hd : 0 < d) {ν : ℝ} (hν : 0 < ν)
    (q κ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) {p : ℝ} (hp : 0 < p)
    (c : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    (let μ : ℝ := (p / (2 * Real.pi * ν)) ^ ((d : ℝ) / 2)
     let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x => (p / 2) * ‖x - c‖ ^ 2
     let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x => μ * Real.exp (-(p / (2 * ν)) * ‖x - c‖ ^ 2)
     ∀ x,
       -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
         (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + lam =
         (q / 2) * ‖x - x₀‖ ^ 2 + (κ / 2) * ‖x - ∫ y, m y • y‖ ^ 2) ↔
      (0 < q + κ ∧ p = Real.sqrt (q + κ) ∧ q • (c - x₀) = 0 ∧ lam = ν * (d : ℝ) * p) := by
  sorry

end MFG.LinearQuadratic
```

---

## 4. Deliverable Groups (Two to Six Results Each, Smallest Useful First)

Each group maps to a single chapter in `book/structure.toml` and contains 3 to 6 public results.

### Group LQ1: Stationary Isotropic Gaussian-Quadratic & Ergodic LQG MFGs in $\mathbb{R}^d$
- **Part / Chapter:** Part II, `MFG/LinearQuadratic` (`Linear-quadratic games`).
- **Module:** `MFG.LinearQuadratic.StationaryIsotropic`.
- **Prerequisites:** None (`import Mathlib` only). **New `Spec/` definitions:** None.
- **Results (6):**
  1. `gaussian_boltzmann_stationary_fp` — Gibbs–Boltzmann zero-flux and stationary Fokker–Planck identity on $\mathbb{R}^d$.
  2. `stationary_gaussian_quadratic_mfg_exists` — Explicit Gaussian-quadratic stationary solution for logarithmic coupling (`GPV` §2.3, eq. `(2.8)`).
  3. `stationary_gaussian_quadratic_mfg_iff` — Necessary and sufficient condition $\beta < 0$ and parameter uniqueness for `GPV` eq. `(2.8)`.
  4. `ergodic_lqg_mfg_isotropic_exists` — Explicit stationary ergodic LQG equilibrium in $\mathbb{R}^d$ for $q + \kappa > 0$ (`MR2928378`, `BP`).
  5. `mean_quadratic_coupling_lasry_lions_identity` — Exact Lasry–Lions integral identity $-\kappa\|\bar{m}_1 - \bar{m}_2\|^2$ for empirical-mean quadratic coupling.
  6. `ergodic_lqg_mfg_equilibrium_iff` — Complete classification of quadratic-Gaussian equilibria (uniqueness for $q \ne 0, q + \kappa > 0$; continuum non-uniqueness at $q = 0, \kappa > 0$; non-existence for $q + \kappa \le 0$).
- **Estimated size:** ~320–450 lines of Lean.

### Group LQ2: Explicit Stationary Quadratic-Gibbs & Hopf–Cole MFGs on the Torus $\mathbb{T}^d$
- **Part / Chapter:** Part II, `MFG/LinearQuadratic` (`Linear-quadratic games`).
- **Module:** `MFG.LinearQuadratic.TorusExplicit`.
- **Prerequisites:** Export of the torus measure and periodicity bridge (`IsPeriodic`, `torusMeasure`, periodic cell integration by parts from `AnalysisBase.Domains.TorusModel`) through `AnalysisBase/Spec/Domains/` and `AnalysisBase/Interface/Domains.lean`. **New `Spec/` definitions:** None beyond the shared torus `Spec/` interface.
- **Results (4):**
  1. `torus_first_order_quadratic_gibbs_exists` — `GPV` §2.1 eq. `(2.1)` generalized to $\mathbb{T}^d$: for smooth $\mathbb{Z}^d$-periodic $V, \psi$ and gradient drift $b = \nabla\psi$, $u = -\psi + \int_{\mathbb{T}^d}\psi$, $m = Z^{-1}\exp(V - \frac{1}{2}\|\nabla\psi\|^2)$, and $\overline{H} = \ln Z$ solve $\frac{1}{2}\|\nabla u\|^2 + \langle b, \nabla u\rangle + V = \ln m + \overline{H}$ and $-\operatorname{div}(m(\nabla u + b)) = 0$ with $\int_{\mathbb{T}^d} m = 1$ and $\int_{\mathbb{T}^d} u = 0$.
  2. `torus_second_order_quadratic_gibbs_exists` — Reversible second-order stationary quadratic MFG on $\mathbb{T}^d$: $-\nu \Delta u + \frac{1}{2}\|\nabla u\|^2 + V(x) = \sigma \ln m + \overline{H}$, $-\nu \Delta m - \operatorname{div}(m\nabla u) = 0$ solved explicitly for matched periodic potential/Gibbs pairs.
  3. `torus_quadratic_hopf_cole_fp_reduction` — `GPV` §2.2 eq. `(2.4)`–`(2.7)`: if smooth periodic $(u, v)$ solve the coupled semilinear pair `(2.6)` with drift $P \in \mathbb{R}^d$, then $m = \exp((v - u)/2)$ solves $-\Delta m - \operatorname{div}((P + \nabla u)m) = 0$ and $(u, m)$ solves `(2.4)`.
  4. `torus_quadratic_mfg_uniqueness` — Classical stationary Lasry–Lions uniqueness on $\mathbb{T}^d$ for quadratic Hamiltonians $\frac{1}{2}\|P + \nabla u\|^2 + V(x)$ under strict coupling monotonicity ($m_1 = m_2$ everywhere, and $\nabla u_1 = \nabla u_2$ where $m > 0$, hence $u_1 = u_2$ among zero-mean periodic $C^2$ solutions when $m > 0$).
- **Estimated size:** ~250–400 lines of Lean.

### Group LQ3: Multivariate Gaussian Lebesgue Density & Fokker–Planck Toolkit
- **Part / Chapter:** Part IA, `AnalysisBase/Transport` (`Probability measures and optimal transport`). *(Placed in IA `Transport` by `book.md` because multivariate Gaussian densities and moments are pure measure/probability results with no PDE coupling, except item 5 which can either sit at the end of `Transport` as a calculus identity on Gaussian densities or in `PDEBase/FokkerPlanck`.)*
- **Module:** `AnalysisBase.Transport.GaussianDensity` (with optional Fokker–Planck bridge in `PDEBase.FokkerPlanck.GaussianOrnsteinUhlenbeck`).
- **Prerequisites:** Mathlib's `ProbabilityTheory.multivariateGaussian`, `CFC.sqrt`, `Measure.addHaar_preimage_linearEquiv`.
- **Proposed `Spec/` definition requiring owner approval:** `AnalysisBase.Transport.gaussianPDFMultivariate (μ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ` (explicit formula $(2\pi)^{-d/2}(\det S)^{-1/2}\exp(-\frac{1}{2}(x-\mu) \cdot S^{-1}(x-\mu))$ when `S.PosDef`, or `0` otherwise, mirroring Mathlib's `gaussianPDFReal`). *(Compiled check `multivariateGaussian_density_check` verified against pinned Mathlib.)*
- **Results (5):**
  1. `multivariateGaussian_eq_withDensity` — For `hS : S.PosDef`, `multivariateGaussian μ S = volume.withDensity (fun x => ENNReal.ofReal (gaussianPDFMultivariate μ S x))` and `∫ x, gaussianPDFMultivariate μ S x = 1`.
  2. `contDiff_gaussianPDFMultivariate_and_pos` — Smoothness (`ContDiff ℝ ∞`), strict positivity, and `Integrable` of $x \mapsto \|x\|^k \,\mathrm{pdf}(x)$ for all $k \in \mathbb{N}$ when `S.PosDef`.
  3. `integral_quadratic_gaussianPDFMultivariate` — Mean $\int x\,p(x)\,dx = \mu$ and quadratic moment identity $\int \langle x - \mu, Q(x - \mu)\rangle\,p(x)\,dx = \operatorname{tr}(Q S)$ for any matrix $Q$.
  4. `gradient_and_laplacian_gaussianPDFMultivariate` — Exact score and Laplacian formulas $\nabla p(x) = -p(x)\,S^{-1}(x - \mu)$ and $\Delta p(x) = p(x)\bigl(\|S^{-1}(x - \mu)\|^2 - \operatorname{tr}(S^{-1})\bigr)$ (where $S^{-1}$ acts via `Matrix.toEuclideanCLM`).
  5. `gaussian_density_solves_ornstein_uhlenbeck_fp` — If $t \mapsto \mu(t) \in \mathbb{R}^d$ and $t \mapsto \Sigma(t) \succ 0$ solve $\dot{\mu}(t) = F(t)\mu(t) + g(t)$ and the matrix Lyapunov ODE $\dot{\Sigma}(t) = F(t)\Sigma(t) + \Sigma(t)F(t)^\top + 2\nu I$ on $[0, T]$, then $m(t, x) = \mathrm{gaussianPDFMultivariate}\,\mu(t)\,\Sigma(t)\,x$ solves $\partial_t m + \operatorname{div}_x((F(t)x + g(t))m) = \nu \Delta_x m$ classically on $(0, T) \times \mathbb{R}^d$.
- **Estimated size:** ~380–520 lines of Lean.

### Group LQ4: Matrix Algebraic & Differential Riccati Equations and LQ Verification
- **Part / Chapter:** Part IB, `PDEBase/Control` (`Control and calculus of variations`). *(No mean-field coupling; provides the single-agent LQR and Riccati foundation.)*
- **Module:** `PDEBase.Control.Riccati`.
- **Prerequisites:** Mathlib's `CFC.sqrt`, `Matrix.PosDef`, `IsPicardLindelof`, `ODE_solution_unique`, `gronwallBound`.
- **Proposed `Spec/` definitions requiring owner approval:** None if Riccati equations are written inline as matrix algebra/ODE hypotheses, or one thin predicate `PDEBase.Control.SolvesMatrixRiccatiODE` on `Set.Icc 0 T` if preferred for book readability. *(Compiled check `symmetric_care_sqrt_check` verified against pinned Mathlib.)*
- **Results (5):**
  1. `symmetric_care_posDef_unique` — Explicit existence and uniqueness of a `PosDef` solution $P = M^{-1/2}(M^{1/2} Q M^{1/2})^{1/2} M^{-1/2}$ to the symmetric algebraic Riccati equation $P M P = Q$ for `M.PosDef` and `Q.PosDef` (via `CFC.sqrt`).
  2. `symmetric_lyapunov_posDef_solution` — Explicit `PosDef` solution and uniqueness for the stationary covariance Lyapunov equation $F \Sigma + \Sigma F^\top + 2\nu I = 0$ when $F$ is symmetric negative-definite (`(-F).PosDef`, giving $\Sigma = \nu (-F)^{-1}$ when $F$ commutes, or $\Sigma = 2\nu \int_0^\infty e^{tF} e^{tF^\top}\,dt$ for Hurwitz $F$).
  3. `matrix_riccati_ode_symm_and_posSemidef_bound` — Any $C^1$ solution $P : [0, T] \to \mathrm{Matrix}\,(\mathrm{Fin}\,d)\,(\mathrm{Fin}\,d)\,\mathbb{R}$ to $-\dot{P}(t) = Q(t) + A(t)^\top P(t) + P(t)A(t) - P(t)M(t)P(t)$, $P(T) = Q_T$ with symmetric $Q(t), Q_T \succeq 0$ and $M(t) \succeq 0$ remains symmetric and satisfies the Loewner a priori bound $0 \preceq P(t) \preceq R_{\mathrm{lin}}(t)$ on $[0, T]$.
  4. `matrix_riccati_ode_global_exists_unique` — Global existence and uniqueness on $[0, T]$ for the backward matrix differential Riccati equation under continuous $A, M, Q$ with $Q(t), Q_T, M(t) \succeq 0$ (patching `IsPicardLindelof` via the uniform norm bound from `matrix_riccati_ode_symm_and_posSemidef_bound`).
  5. `lqr_quadratic_hjb_verification` — Classical HJB PDE verification on $[0, T] \times \mathbb{R}^d$: when $P(t), q(t), r(t)$ solve the backward Riccati, adjoint vector, and scalar trace ODEs, $V(t, x) = \frac{1}{2}\langle x, P(t)x\rangle + \langle q(t), x\rangle + r(t)$ solves $-\partial_t V - \nu\Delta V + \frac{1}{2}\langle \nabla V, M(t)\nabla V\rangle - \langle A(t)x + b(t), \nabla V\rangle = \frac{1}{2}\langle x, Q(t)x\rangle + \langle \ell(t), x\rangle + c(t)$ with $V(T, x) = \frac{1}{2}\langle x, Q_T x\rangle + \langle q_T, x\rangle + c_T$, and optimal feedback drift $A(t)x + b(t) - M(t)(P(t)x + q(t))$.
- **Estimated size:** ~480–680 lines of Lean.

### Group LQ5: Anisotropic $d$-Dimensional Stationary Ergodic LQG MFGs in $\mathbb{R}^d$
- **Part / Chapter:** Part II, `MFG/LinearQuadratic` (`Linear-quadratic games`).
- **Module:** `MFG.LinearQuadratic.StationaryMatrix`.
- **Prerequisites:** `Group LQ3` + `Group LQ4`. **New `Spec/` definitions:** Optional `StationaryLQGData` record if desired by owner; otherwise explicit matrix parameters `(R Q Qbar : Matrix (Fin d) (Fin d) ℝ)`.
- **Results (4):**
  1. `ergodic_matrix_lqg_reduction` — Algebraic reduction theorem (`BP` §3): if $P \succ 0$ solves $P R^{-1} P = Q + \bar{Q}$, $(q, \bar{x})$ solves the linear equilibrium system, and $\Sigma \succ 0$ solves $(R^{-1}P)\Sigma + \Sigma(P R^{-1}) = 2\nu I$, then $u(x) = \frac{1}{2}\langle x, P x\rangle + \langle q, x\rangle$, $\lambda = \nu\operatorname{tr} P - \frac{1}{2}\langle q, R^{-1}q\rangle + c(\bar{x})$, and $m = \mathrm{gaussianPDFMultivariate}\,\bar{x}\,\Sigma$ solve the anisotropic ergodic LQG PDE system on $\mathbb{R}^d$ with empirical mean $\bar{x}$ and covariance $\Sigma$.
  2. `ergodic_matrix_lqg_exists` — Existence of a smooth classical Gaussian-quadratic equilibrium in $\mathbb{R}^d$ whenever $R \succ 0$, $Q + \bar{Q} \succ 0$, and $Q \succ 0$ (or $\det Q \ne 0$, which makes the mean fixed-point equation uniquely solvable even when $\bar{Q}$ is indefinite).
  3. `matrix_mean_coupling_lasry_lions_iff` — Matrix empirical-mean coupling $F(x, m) = \frac{1}{2}\langle x - \bar{m}, \bar{Q}(x - \bar{m})\rangle$ satisfies $\int (F(x, m_1) - F(x, m_2))(m_1 - m_2)\,dx = -\langle \bar{m}_1 - \bar{m}_2, \bar{Q}(\bar{m}_1 - \bar{m}_2)\rangle$, so it is Lasry–Lions monotone iff $(-\bar{Q}).\mathrm{PosSemidef}$.
  4. `ergodic_matrix_lqg_parameter_uniqueness` — Necessary and sufficient matrix condition ($Q + \bar{Q} \succ 0$ and $\ker Q = \{0\}$) for existence and uniqueness within the anisotropic quadratic-Gaussian equilibrium class (`BP` Theorem 3.1 / §4).
- **Estimated size:** ~400–580 lines of Lean.

### Group LQ6: Time-Dependent Finite-Horizon LQG MFGs in $\mathbb{R}^d$
- **Part / Chapter:** Part II, `MFG/LinearQuadratic` (`Linear-quadratic games`).
- **Module:** `MFG.LinearQuadratic.TimeDependent`.
- **Prerequisites:** `Group LQ3` + `Group LQ4`. **Proposed `Spec/` definition requiring owner approval:** `MFG.LinearQuadratic.TimeDependentLQGData` (bundling continuous matrix coefficients on $[0, T]$ so theorem headers remain under 30 lines and readable).
- **Results (5):**
  1. `time_dependent_lqg_riccati_reduction` — Full PDE verification theorem (`BSYY` Theorem 3.1, `bensoussan` §6): given $P(t)$ solving the backward matrix Riccati ODE, $(q(t), \bar{x}(t))$ solving the coupled forward-backward linear mean-field ODE BVP, $r(t)$ solving the scalar offset ODE, and $\Sigma(t) \succ 0$ solving the forward Lyapunov ODE from Gaussian initial data $\mathcal{N}(\bar{x}_0, \Sigma_0)$ ($\Sigma_0 \succ 0$), $(u, m)$ solves the coupled time-dependent HJB–Fokker–Planck system classically on $[0, T] \times \mathbb{R}^d$.
  2. `forward_backward_mean_ode_unique_monotone` — Arbitrary-horizon ($T > 0$) existence and uniqueness for the linear forward-backward ODE BVP of $(q(t), \bar{x}(t))$ under the Lasry–Lions monotonicity sign $(-\bar{Q}(t)).\mathrm{PosSemidef}$, $(-\bar{Q}_T).\mathrm{PosSemidef}$ (proved via $\frac{d}{dt}\langle q_1 - q_2, \bar{x}_1 - \bar{x}_2\rangle \ge 0$, which makes the linear shooting map $\mathbb{R}^d \to \mathbb{R}^d$ injective and hence surjective by `LinearMap.injective_iff_surjective`).
  3. `time_dependent_lqg_mfg_exists_monotone` — Complete arbitrary-horizon ($T > 0$) classical existence for time-dependent LQG MFGs on $[0, T] \times \mathbb{R}^d$ under $Q(t) + \bar{Q}(t) \succeq 0$, $Q_T + \bar{Q}_T \succeq 0$, $M(t) \succeq 0$, $(-\bar{Q}(t)) \succeq 0$, $(-\bar{Q}_T) \succeq 0$, and $\Sigma_0 \succ 0$.
  4. `time_dependent_lqg_mfg_exists_small_horizon` — Contraction-mapping existence and uniqueness for $(q(t), \bar{x}(t))$ (and hence for the PDE system) on small horizons $T < T^*$ for **arbitrary signed** herding/repulsion matrices $\bar{Q}, \bar{Q}_T$ whenever $Q + \bar{Q} \succeq 0$ and $Q_T + \bar{Q}_T \succeq 0$.
  5. `time_dependent_lqg_finite_escape_counterexample` — Explicit 1D time-dependent counterexample (`BardiFischer`, `toumi_tractable_2020`) exhibiting either Riccati blow-up when $q + \kappa < 0$ at $T = T^*$ or forward-backward shooting non-uniqueness when $\kappa > 0$ at a resonant horizon, demonstrating sharpness of the existence/uniqueness hypotheses.
- **Estimated size:** ~580–850 lines of Lean.

### Group LQ7: Time-Dependent Velocity-Coupled & Spatially Homogeneous Quadratic MFGs on $[0, T] \times \mathbb{T}^d$
- **Part / Chapter:** Part II, `MFG/LinearQuadratic` (`Linear-quadratic games`).
- **Module:** `MFG.LinearQuadratic.TorusTimeDependent`.
- **Prerequisites:** `Group LQ2` + periodic heat-equation evolution on $[0, T] \times \mathbb{T}^d$ (`PDEBase/Parabolic`, `ROADMAP.md` §3 line 59). **New `Spec/` definitions:** None beyond the cylinder/torus `Spec/` layer.
- **Results (3):**
  1. `torus_velocity_coupled_quadratic_mfg_reduction` — On $[0, T] \times \mathbb{T}^d$, for Hamiltonian $H(p, J) = \frac{1}{2}\|p\|^2 + \gamma \langle p, J\rangle$ coupled to mean flux $J(t) = -\int_{\mathbb{T}^d} (\nabla u + \gamma J(t))\,m(t, x)\,dx$ and spatially homogeneous terminal cost, the PDE system reduces to an algebraic/ODE equation for $J(t)$ ($J(t) = 0$ for $1 + \gamma \ne 0$) and the linear heat equation $\partial_t m = \nu \Delta m$ on $\mathbb{T}^d$.
  2. `torus_convolution_quadratic_stationary_stability` — Explicit spatially homogeneous time-dependent solution $(u(t, x), m(t, x)) = (r(t), 1)$ on $[0, T] \times \mathbb{T}^d$ for quadratic Hamiltonians with translation-invariant kernel coupling $K * m$ (`FGT_Jan2020.tex` lines 536–556, `GPV` §11.4), anchoring continuation methods.
  3. `torus_time_dependent_quadratic_uniqueness` — Classical time-dependent Lasry–Lions uniqueness on $[0, T] \times \mathbb{T}^d$ for quadratic Hamiltonians (`GPV` §1.1.5 Theorem 1.3, corrected to state $\mathbb{T}^d$ uniformly throughout).
- **Estimated size:** ~320–480 lines of Lean.

---

## 5. Imprecisions and Conventions Observed in the Sources (Stated Neutrally for the Owner)

Per `plan.md` §10, these items are recorded neutrally for the owner's judgement; none prevents
stating faithful Lean theorems once the intended convention is chosen.

1. **`GomesPimentelVoskanyan2016` (`GPV`) §2.3, eq. `(2.8)` (PDF p. 16, lines 191–205) — Integration domain typo and sign of $\beta$:**
   - **Integration domain:** Line 191 sets dimension $d \ge 1$ and poses `(2.8)` in $\mathbb{R}^d$,
     while lines 203–204 print the normalization condition as $\int_{\mathbb{R}} m\,dx = 1$ rather
     than $\int_{\mathbb{R}^d} m\,dx = 1$. (`stationary_gaussian_quadratic_mfg_exists` uses
     Lebesgue measure on `EuclideanSpace ℝ (Fin d)`.)
   - **Sign of $\beta$ and root selection:** Equation `(2.8)` places $+\beta|x|^2$ on the
     **left-hand side** ($-\Delta u + \frac{1}{2}|Du|^2 + \beta|x|^2 = \ln m + \overline{H}$), so a
     confining potential corresponds to $\beta < 0$. Line 201 states: *"If $\beta < 0$, the
     preceding equation [$2\alpha^2 + \alpha + \beta = 0$] has a solution, $\alpha > 0$."* Note that
     for $0 < \beta \le \frac{1}{8}$, $2\alpha^2 + \alpha + \beta = 0$ also has real roots, but both
     are **strictly negative** ($\alpha = \frac{-1 \pm \sqrt{1 - 8\beta}}{4} < 0$), for which
     $e^{-\alpha|x|^2}$ is not integrable on $\mathbb{R}^d$ ($d \ge 1$); and at $\beta < 0$ there is
     one positive root and one negative root, so selecting the positive root $\alpha > 0$ is
     essential for $\int_{\mathbb{R}^d} m = 1$. `stationary_gaussian_quadratic_mfg_iff` makes both
     the $\beta < 0$ threshold and the unique positive root explicit.
2. **`GomesPimentelVoskanyan2016` (`GPV`) §1.1.5, Theorem 1.3 (PDF p. 13, eq. `(1.22)`–`(1.24)`) — Mixed $\mathbb{R}^d$ and $\mathbb{T}^d$ domains:**
   - Equation `(1.22)` states the Lasry–Lions monotonicity condition as an integral over
     $\mathbb{R}^d$ for $F : \mathbb{R}^d \times \mathcal{P}(\mathbb{R}^d) \to \mathbb{R}$; equation
     `(1.23)` integrates by parts over $\mathbb{T}^d$ with no boundary terms; and the final display
     at the bottom of p. 13 adds an integral over $\mathbb{T}^d$ to an integral over $\mathbb{R}^d$.
     On $\mathbb{T}^d$ periodicity justifies the integration by parts with no extra hypotheses; on
     $\mathbb{R}^d$ with quadratic growth $u(t, x) \sim \frac{1}{2}\langle x, P x\rangle$,
     integration by parts against $\tilde{u} = u_1 - u_2$ requires moment/tail decay of $m_1, m_2$
     (automatically satisfied by Gaussian densities, since polynomials times Gaussians are in $W^{2,1}(\mathbb{R}^d)$).
3. **`GomesPimentelVoskanyan2016` (`GPV`) §2.1, eq. `(2.1)` (PDF p. 15, lines 97–137) — 1D vs. $d$-dimensional drift condition:**
   - Equation `(2.1)` is written in 1D notation ($u_x$, $-(m(Du + b(x)))_x = 0$, $u, m : \mathbb{T} \to \mathbb{R}$)
     where any zero-mean periodic $b : \mathbb{T} \to \mathbb{R}$ has a periodic primitive
     $\psi(x) = \int_0^x b(y)\,dy$. Line 117 then switches to $\psi : \mathbb{T}^d \to \mathbb{R}$
     while keeping $\int_{\mathbb{T}} \psi\,dx = 0$ and $b(x) = \psi_x(x)$. In dimension $d \ge 2$,
     requiring $b = \nabla\psi$ for a smooth $\mathbb{Z}^d$-periodic $\psi$ (conservative/gradient
     drift) is strictly stronger than $\int_{\mathbb{T}^d} b = 0$; `Group LQ2` states the hypothesis
     cleanly in terms of a periodic potential $\psi$ on $\mathbb{T}^d$ for all $d \ge 1$.
4. **Sign convention between cost convexity and Lasry–Lions monotonicity in LQG literature (`MR2928378`, `BP`, `BSYY`, `bensoussan`):**
   - A quadratic mean-tracking running cost $+\frac{\kappa}{2}\|x - \bar{m}\|^2$ with $\kappa > 0$ is
     convex in the individual state $x$ (hence helps single-agent HJB coercivity $q + \kappa > 0$),
     yet its Lasry–Lions coupling integral is $-\kappa\|\bar{m}_1 - \bar{m}_2\|^2 \le 0$
     (**anti-monotone** in $m$). Conversely, crowd aversion $\kappa < 0$ is Lasry–Lions monotone in
     $m$ (`-κ > 0`) but destroys single-agent coercivity when $\kappa \le -q$. Keeping $\kappa \in \mathbb{R}$
     signed and stating `0 < q + κ` separately from the monotonicity sign `κ ≤ 0` (`Group LQ1`
     theorems `LQ1.4`–`LQ1.6` and `Group LQ6` theorems `LQ6.2`–`LQ6.4`) avoids conflating the two
     conditions.
