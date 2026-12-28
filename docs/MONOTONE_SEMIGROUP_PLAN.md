# Maximal monotone operators, Yosida approximation, and Hille–Yosida: coverage and statement plan

Prepared for delegated task `MONOTONE-SEMIGROUP-PLAN`. **Planning only:** nothing below is a proved project result, an approved `Spec/` definition, or an approved challenge. Every Lean 4 declaration in Section 3 (and the preview signatures for later groups) was elaborated with `sorry` against the pinned Mathlib in a scratch file outside the repository.

## Provenance and inputs

All source checks below were performed against local files at these exact revisions and SHA-256 digests:

| Input | Version / SHA-256 |
|---|---|
| Clone baseline (`work/MONOTONE-SEMIGROUP-PLAN`) | Git `bfe81fa2d2d88d558a8f952a07160e655c637634` |
| Lean toolchain | `leanprover/lean4:v4.35.0` |
| Mathlib pin (`.lake/packages/mathlib`) | Git `56a005855ea17e0b0958f73ec801ae140b0a1679` (`v4.35.0`) |
| Brezis, *Functional Analysis, Sobolev Spaces and PDEs* (`brezisFunctionalAnalysisSobolev2011`) | `literature/books/foundations/Brezis2011.pdf`, SHA-256 `1575d1bf37916451e25dcec1d683ba20818466b93bec56ec751eb7dbc647e21f` (Ch. 7, printed pp. 181–200 / PDF pp. 196–215) |
| Evans, *Partial Differential Equations*, 2nd ed. (`evansPartialDifferentialEquations2010`) | `literature/books/foundations/Evans2010.pdf`, SHA-256 `88d510234ece42191db68d3c78dfe3a2b98b247366bfbb09c549403b7a53d652` (§7.4 printed pp. 434–445 / PDF pp. 448–459; §9.1 printed pp. 527–533 / PDF pp. 539–545; §9.6 printed pp. 560–570 / PDF pp. 572–582; verified from rendered page images) |
| Ferreira–Gomes–Üçer (`FerreiraGomesUcer2025`) | `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, SHA-256 `681a30839b410a8c270d2bc9432d93d8818253fc52ab70bdb92657c58b133293` |
| Gomes–Üçer (`GomesUcer2026`) | `literature/papers/GomesUcer2026/main.tex` (`892a464d8a4cdec8c0ae3ceca7525d2c4b1777f50d2343d520b5d117277e1f12`) and `appendices.tex` (`f844ad999eb98f4671f1b8d02ae7d18643addc7ff2cde22b7f68f000406cffac`) |
| Ferreira–Gomes–Tada (`FerreiraGomesTada2021`) | `literature/papers/FerreiraGomesTada2021/FGT_Jan2020.tex`, SHA-256 `efde4e289f2892bc7c20d59b406a3417d85cd44a6aa2e378d046f17e75266d12` |
| Gomes–Pimentel–Sánchez-Morgado (`GomesPimentelSanchezMorgado2016`) | `literature/papers/GomesPimentelSanchezMorgado2016/super-April2015.tex`, SHA-256 `0e38ea1a400aede6b5f95868b1a29fb696491c1d9c001abb29c596dc58b345fa` |
| Gomes–Pimentel–Sánchez-Morgado (`GomesPimentelSanchezMorgado2015`) | `literature/papers/GomesPimentelSanchezMorgado2015/cpde_final.tex`, SHA-256 `1d3a05fe183ffbbf91cf6dd1075aeb1a48363e535f016a8296d4944e26ecf8c8` |
| Gomes–Ricciardi (`GomesRicciardi2026`) | `literature/papers/GomesRicciardi2026/final_version.tex`, SHA-256 `5d1479733b76680bd2354ad31c2a21e0c0503564368cdde5d8942eb0ce7fdba3` |

---

## 1. What the project's papers need

**None of the registered MFG papers require Hille–Yosida, unbounded-operator resolvents $J_\lambda = (I + \lambda A)^{-1}$, Yosida approximations $A_\lambda$, or abstract $C_0$-semigroup generation.** Across every paper mapped in `paper_registry/ROADMAP.md` and `paper_registry/analysis/*.md`, time-dependent and monotone arguments bypass operator semigroups as follows:

1. **Stationary and time-dependent monotone MFG variational inequalities (`FerreiraGomesUcer2025`, and `GomesUcer2026`):**
   - `FGU-monotone_revised.tex` sets up single-valued nonlinear monotone, coercive, hemicontinuous operators $A : D \subset X \to X^*$ on reflexive Banach spaces (`\label{subs:monotone}` L363, monotonicity hypothesis `\label{onH.monotone}` L421–436, abstract weak VI theorem `\label{thm:monotone.abstract-weak}` and Minty strong-to-weak equivalence, plus $\bar\gamma$-Laplacian regularization at L912).
   - `GomesUcer2026/main.tex` uses the exact same Banach-space Minty variational inequality framework on a space-time cylinder $\Omega_T = (0,T) \times \mathbb{T}^d$ (`\label{prob.vi}` L322, `\label{onH.monotone}` L540, `\label{sec:monotone}` L1126–1184, `\label{def:prelim}` L1130, `\label{thm:monotone.abstract-weak}` L1168, elliptic-in-time/space regularization L1445, Minty limit passage `\label{sec:minty}` L2042–2071). Time derivatives enter as part of the single space-time operator on cylinder Sobolev/BV spaces rather than via an abstract evolution semigroup; L235 and L470 explicitly contrast this Banach-space VI method with Hilbert-space approaches.
2. **Degenerate parabolic MFG via high-order elliptic regularization (`FerreiraGomesTada2021`):**
   - `FGT_Jan2020.tex` treats time-dependent degenerate parabolic systems using $L^2(\mathbb{T}^d \times [0,T])$ Minty monotonicity of the MFG operator (L781, L878–881, L1974–2074, L2835–2837) combined with high-order space-time Hilbert regularization in $H^{2k}$ and Schaefer's fixed-point theorem (L436, L1396, L1605), with no Yosida approximation or semigroup generation.
3. **Classical parabolic MFG on the torus (`GomesPimentelSanchezMorgado2015`, `GomesPimentelSanchezMorgado2016`):**
   - Both papers represent solutions of heat and Fokker–Planck equations via the **explicit periodic heat kernel** $\theta_t$ on $\mathbb{T}^d$ and the classical Duhamel convolution integral (`super-April2015.tex` L950; `cpde_final.tex` L1464, L1488, L1529, L2384; `paper_registry/ROADMAP.md` L176–177). Notably, `super-April2015.tex` L253 explicitly remarks that abstract Crandall–Amann semigroup/interpolation techniques do not apply in its superquadratic regime.
4. **Variational first-order MFG (`GomesRicciardi2026`):**
   - `final_version.tex` uses convex duality on $\mathbb{R}^d$ and $W^{1,p}(\Omega)$; monotonicity appears only for finite-dimensional Legendre transforms $\nabla\Phi^{-1}$ (L594–598) and strictly monotone local couplings $f(x,m)$ (L627).

**Where Brezis Chapter 7 and Evans §§7.4, 9.1, 9.6 are used in Lean4MFG:**
- **Foundational book coverage (`plan.md` §14, `paper_registry/ROADMAP.md` §5 L96, `paper_registry/Brezis2011.toml`, `paper_registry/Evans2010.toml`):** Under `plan.md` §14 (*"what the registered papers and books use counts as an identified use"*), Brezis Chapter 7 (`Proposition 7.1`–`Theorem 7.10` in `paper_registry/inventory/Brezis2011-classified.csv`) and Evans Sections 7.4 and 9.1 are target chapters of Part IA and Part IB of the monograph.
- **Downstream PDE library connections (`PDEBase/Elliptic`, `PDEBase/Parabolic`, `PDEBase/FokkerPlanck`):** Evans §9.1 provides the divergence-form quasilinear elliptic PDE realization of `AnalysisBase/Monotone/`, while Evans §7.4.3 (Theorems 5–6) connects Lax–Milgram / Stampacchia (`AnalysisBase/Monotone/Stampacchia.lean`) to abstract linear parabolic generation $u_t + Lu = 0$ on $L^2(U)$. Because no active paper in Part III depends on Hille–Yosida, **this track is off the critical path of current MFG paper formalizations** and can be scheduled as independent Part IA/IB foundational batches.

---

## 2. What Mathlib, `lean/`, and sibling repositories already have

### 2.1 Pinned Mathlib (`56a005855ea17e0b0958f73ec801ae140b0a1679`)

1. **Unbounded / partially defined linear operators (`E →ₗ.[ℝ] F`):**
   - `Mathlib/LinearAlgebra/LinearPMap.lean`: `LinearPMap` (`domain : Submodule R E`, `toFun : domain →ₛₗ[σ] F`), `LinearPMap.ker`, `LinearPMap.graph`, `LinearPMap.mem_graph_iff`, `LinearPMap.eq_of_eq_graph`, `LinearPMap.domRestrict`, `LinearPMap.codRestrict`, `LinearPMap.comp`, `LinearPMap.inverse` (`f.inverse : F →ₗ.[R] E` defined from the swapped graph), `LinearPMap.inverse_graph`, `LinearMap.toPMap`, `LinearMap.compPMap`, plus `Zero`, `Add` (on `f.domain ⊓ g.domain`), `Neg`, and `SMul`.
   - `Mathlib/Topology/Algebra/Module/LinearPMap.lean`: `LinearPMap.IsClosed` (`_root_.IsClosed (f.graph : Set (E × F))`), `LinearPMap.IsClosable`, `LinearPMap.IsClosed.isClosable`, `LinearPMap.closure`, `LinearPMap.IsClosable.closure_isClosed`, `LinearPMap.isClosable_iff_exists_closed_extension`, `LinearPMap.HasCore`, `LinearPMap.closureHasCore`, `LinearPMap.inverse_closed_iff`, `LinearPMap.inverse_closure`.
   - `Mathlib/Analysis/InnerProductSpace/LinearPMap.lean`: `LinearPMap.IsFormalAdjoint` (`∀ (x : T.domain) (y : S.domain), ⟪T x, y⟫ = ⟪(x : E), S y⟫` — so **`A.IsFormalAdjoint A` is already Brezis's exact definition of a symmetric unbounded operator**, needing no new definition), `LinearPMap.adjoint` (`T†`, with `Star` instance giving `IsSelfAdjoint A ↔ A† = A` via `LinearPMap.isSelfAdjoint_def`), `LinearPMap.mem_adjoint_domain_iff`, `LinearPMap.mem_adjoint_domain_of_exists`, `LinearPMap.adjoint_isFormalAdjoint`, `LinearPMap.IsFormalAdjoint.le_adjoint`, `IsSelfAdjoint.dense_domain`, `LinearPMap.adjoint_isClosed`, `IsSelfAdjoint.isClosed`.
2. **`ContinuousLinearMap` semigroup, exponential, and bounded-resolvent material:**
   - **Confirmed absent at this pin:** Searches across `.lake/packages/mathlib/Mathlib` for `HilleYosida`, `hille_yosida`, `yosida`, `C0Semigroup`, `ContractionSemigroup`, `infinitesimalGenerator`, `dissipative`, `accretive`, `mAccretive`, and `MaximalMonotone` return **no** unbounded-generator or strongly continuous ($C_0$) semigroup definitions or theorems.
   - **Norm-continuous semigroups of bounded operators (`E →L[ℝ] E`):** `Mathlib/Analysis/Normed/Algebra/Exponential.lean` and `Mathlib/Analysis/SpecialFunctions/Exponential.lean` provide `NormedSpace.exp ℝ (t • B)` for any `B : E →L[ℝ] E` on `[CompleteSpace E]`, together with:
     - `NormedSpace.exp_zero` ($\exp(0) = I$),
     - `NormedSpace.exp_add_of_commute` ($\exp((t+s)B) = \exp(tB)\exp(sB)$ from `( Commute.refl B ).smul_left t |>.smul_right s`),
     - `NormedSpace.norm_exp_le_exp_norm` ($\|\exp(tB)\| \le e^{\|tB\|}$), and
     - `hasDerivAt_exp_smul_const` / `hasDerivAt_exp_smul_const'` ($\frac{d}{dt}\exp(tB) = \exp(tB)B = B\exp(tB)$).
     - **Direct payoff for Hille–Yosida:** For every linear Yosida approximation $A_\lambda : E \toL[\mathbb{R}] E$, the approximate evolution $u_\lambda(t) := \exp(-t A_\lambda) u_0$ solves $u_\lambda' + A_\lambda u_\lambda = 0$ immediately via `hasDerivAt_exp_smul_const`, and rewriting $-t A_\lambda = -\frac{t}{\lambda} I + \frac{t}{\lambda} J_\lambda$ with $\|J_\lambda\| \le 1$ gives $\|\exp(-t A_\lambda)\| \le e^{-t/\lambda} e^{(t/\lambda)\|J_\lambda\|} \le 1$ (matching Evans §7.4 Theorem 4 Step 4 eqs. (14)–(15) without needing Picard–Lindelöf Theorem 7.3 as a prerequisite).
   - **Bounded Banach-algebra resolvents:** `Mathlib/Analysis/Normed/Algebra/Spectrum.lean` and `GelfandFormula.lean` define `spectrum.resolventSet`, `spectrum.resolvent`, `spectrum.resolvent_sub_resolvent`, and `hasDerivAt_resolvent` **only** for elements of a unital normed ring (such as bounded `E →L[𝕜] E`), not for `LinearPMap`.
3. **ODEs, contractions, Lax–Milgram, and Bochner calculus:**
   - `Mathlib/Topology/MetricSpace/Contracting.lean`: `ContractingWith`, `ContractingWith.fixedPoint` (drives both the resolvent continuation step in Brezis Prop. 7.1(c) and Brezis's $e^{-kt}$-weighted Banach-space proof of Theorem 7.3).
   - `Mathlib/Analysis/ODE/PicardLindelof.lean` & `Gronwall.lean`: `IsPicardLindelof.exists_eq_forall_mem_Icc_eq_picard`, `exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith`, `ODE_solution_unique_of_mem_Icc`, `ODE_solution_unique_of_mem_Icc_right`, `norm_le_gronwallBound_of_norm_deriv_right_le`. (Mathlib has local Picard–Lindelöf and global uniqueness on compact intervals `[a, b]`, but no single packaged global `C¹([0, ∞); E)` existence theorem for globally Lipschitz `F : E → E`.)
   - `Mathlib/Analysis/InnerProductSpace/LaxMilgram.lean`: `IsCoercive`, `IsCoercive.continuousLinearEquivOfBilin` (supplies $(I + \lambda A)^{-1}$ on $L^2(U)$ from coercivity on $H_0^1(U)$ in Evans §7.4.3 Theorem 5).
   - `Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean`: `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le` and `intervalIntegral.integral_hasStrictDerivAt_right` (needed for integrated semigroup identities in Evans §7.4 Theorem 1(ii)/Theorem 3 and Duhamel's formula in Brezis Theorem 7.10).

### 2.2 Project `lean/` and read-only sibling repositories

- **Clone baseline (`lean/AnalysisBase/Monotone/` and `Convex/`):**
  - `AnalysisBase.Monotone.IsMonotoneOperator`, `IsCoerciveOperator`, `IsHemicontinuousOperator` (`lean/AnalysisBase/Spec/Monotone/Basic.lean`): single-valued nonlinear operators `A : X → StrongDual ℝ X` on a subset `D : Set X`.
  - `AnalysisBase.Monotone.existsUnique_stampacchia` (`lean/AnalysisBase/Monotone/Stampacchia.lean`): Brezis Theorem 5.6.
  - `AnalysisBase.Monotone.exists_weak_vi_convexHull`, `exists_weak_vi`, `strong_vi_of_weak_vi`, `exists_strong_vi` (`lean/AnalysisBase/Monotone/VariationalInequality.lean`): Minty's lemma and FGU's finite-dimensional-hull to reflexive-Banach monotone VI existence.
  - `AnalysisBase.Convex.hasFDerivAt_of_continuous_subgradient`, `contDiff_of_continuous_subgradient` (`lean/AnalysisBase/Convex/Subgradient.lean`).
- **Additional `AnalysisBase/Monotone/` modules already landed on `main` after clone baseline `bfe81fa2`:**
  - `BrowderMinty.lean` (`browder_minty_surjective`, `strictly_monotone_injective`, `strongly_monotone_inverse_lipschitz` — Brezis Theorem 5.16, directly covering the abstract nonlinear surjectivity/uniqueness core of Evans §9.1!), `OperatorCalculus.lean`, `AffineVariationalInequality.lean`, `VanishingRegularization.lean`, `Pullback.lean`, and `PowerMap.lean`. None of these define unbounded `LinearPMap` operators, resolvents, Yosida approximations, or semigroups.
- **Read-only sibling repositories (`stationary MFG`, `WeakStrongUniqueness`, `LpSpaces`, `DeGiorgi`, `LeanForMFG`, `NavierStokesAndEuler`):**
  - Exhaustive searches across all six sibling repositories found **zero** declarations for maximal monotone operators, Yosida approximations, $C_0$-semigroups, or Hille–Yosida (`NavierStokes/ParametricODE.lean` in `NavierStokesAndEuler` has an unrelated finite-dimensional Volterra integral `resolvent`; `DeGiorgi/Stampacchia.lean` in `DeGiorgi` is Stampacchia's scalar level-set iteration lemma).

### 2.3 Architectural relationship to `lean/AnalysisBase/Monotone/`

Three distinct mathematical representations appear across Brezis Ch. 5/7 and Evans §§7.4, 9.1, 9.6, and keeping them distinct avoids awkward adapters:

1. **Dual-valued nonlinear operators `A : X → StrongDual ℝ X` (`AnalysisBase/Monotone/`):** Total maps constrained on `D : Set X`, pairing `X*` against `X`. This directly models monotone variational inequalities in FGU/GU and quasilinear divergence-form elliptic operators $A : H_0^1(U) \to H^{-1}(U)$ in **Evans §9.1** (Theorems 1–4). On a Hilbert space `H`, composing with `InnerProductSpace.toDual ℝ H` identifies continuous monotone maps `F : H → H` with `H → StrongDual ℝ H`; `browder_minty_surjective` applied to `u ↦ InnerProductSpace.toDual ℝ H u + lam • F u` immediately yields surjectivity of $I + \lambda F$ when $D(F) = H$.
2. **Unbounded densely defined linear operators `A : H →ₗ.[ℝ] H` / `A : E →ₗ.[ℝ] E` (Brezis Ch. 7, Evans §7.4):** Defined on a proper dense submodule `A.domain ≤ ⊤` with values in the **same** space `H` (not `StrongDual ℝ H`). In PDE applications (Evans §7.4.3 Theorems 5–6), an elliptic form $B : H_0^1(U) \times H_0^1(U) \to \mathbb{R}$ defines a bounded operator $H_0^1(U) \to H^{-1}(U)$, whose **part in $L^2(U)$** has domain $D(A) = \{u \in H_0^1(U) : B(u, \cdot) \text{ extends continuously to } L^2(U)\}$; Lax–Milgram (`IsCoercive.continuousLinearEquivOfBilin` or `existsUnique_stampacchia` on `Set.univ`) proves $\operatorname{ran}(I + \lambda(A + \gamma I)) = L^2(U)$, feeding directly into Hilbert Hille–Yosida.
3. **Multivalued subdifferentials `∂I : H → Set H` (Evans §9.6):** For proper convex lower-semicontinuous `I : H → EReal` (planned in `docs/CONVEX_DUALITY_PLAN.md`), $\partial I(u)$ is set-valued, while its variational resolvent $J_\lambda v = \operatorname{argmin}_{w \in H} (\frac{1}{2}\|w - v\|^2 + \lambda I(w))$ and Yosida approximation $A_\lambda = \frac{1}{\lambda}(I - J_\lambda)$ become single-valued everywhere-defined nonlinear maps $H \to H$ (Evans §9.6.1 Theorems 1–2).

### 2.4 Coverage summary of Brezis `7.1`–`7.10` and Evans `§7.4`, `§9.1`, `§9.6`

| Brezis Ch. 7 item | CSV status | Evans counterpart | Reusable Mathlib / project ingredients |
|---|---|---|---|
| `Proposition 7.1` (dense $D(A)$, closed graph, $(I+\lambda A)^{-1}$ contraction) | `missing` | §7.4.2 Thm 4 converse (pp. 441–442) | `LinearPMap.IsClosed`, `Submodule.eq_top_iff'`, `exists_Point_orthogonal` / `InnerProductSpace.toDual`, `ContractingWith.fixedPoint` |
| `Proposition 7.2` ($J_\lambda$, $A_\lambda$ properties `(a1)`–`(f)`) | `missing` | §7.4.2 Lemmas in Thm 4 Steps 1–2 (pp. 439–440); §9.6.1 Thm 2 (pp. 563–565, nonlinear) | `ContinuousLinearMap.opNorm_le_bound`, density approximation from Prop. 7.1(a) |
| `Theorem 7.3` (global Cauchy–Lipschitz–Picard on `[0, +∞)`) | `partly-mathlib` | Used implicitly in §9.6.2 Thm 3 Step 1 eq. (16) (p. 566) | `ContractingWith.fixedPoint` on weighted `BoundedContinuousFunction`, or gluing `IsPicardLindelof.exists_eq_forall_mem_Icc_eq_picard` + `ODE_solution_unique_of_mem_Icc` |
| `Theorem 7.4` (Hilbert Hille–Yosida on `[0, +∞)` + Lemmas 7.1–7.2 + Remark 5 semigroup) | `missing` | §7.4.1 Thm 1 (pp. 435–436) & §7.4.2 Thm 4 (pp. 439–442, Banach) | `NormedSpace.exp`, `hasDerivAt_exp_smul_const`, `ODE_solution_unique_of_mem_Icc_right`, Prop. 7.1–7.2 |
| `Theorem 7.5` ($C^{k-j}([0,\infty); D(A^j))$ regularity for $u_0 \in D(A^k)$) | `missing` | Iterated generator application via §7.4.1 Thm 1(iii)–(iv) | Induction on $k$ using Thm 7.4 |
| `Proposition 7.6` (maximal monotone + symmetric $\implies$ self-adjoint) | `missing` | Used in self-adjoint elliptic examples (§7.4.3 when $b^i \equiv 0$) | `LinearPMap.IsFormalAdjoint`, `LinearPMap.adjoint`, `LinearPMap.adjoint_isFormalAdjoint`, `LinearPMap.IsFormalAdjoint.le_adjoint`, `LinearPMap.isSelfAdjoint_def` |
| `Theorem 7.7` (self-adjoint smoothing for $u_0 \in H$: $\|Au(t)\| \le \frac{1}{t}\|u_0\|$, $C^\infty$ for $t > 0$) | `missing` | Parabolic smoothing counterpart of energy decay | Prop. 7.6, Thm 7.4–7.5, log-convexity / monotonicity of $t \mapsto \|A_\lambda u_\lambda(t)\|^2$ |
| `Theorem 7.8` (Banach $m$-accretive Hille–Yosida $\leftrightarrow$ $C_0$-contraction semigroups) | `missing` | §7.4.1 Thms 1–3 (pp. 435–439) + §7.4.2 Thm 4 & Remark eq. (23) (pp. 439–443) | `NormedSpace.exp`, `hasDerivAt_exp_smul_const`, `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le` |
| `Theorem 7.9` (exponential formula $\lim_{n\to\infty}(I + \frac{t}{n}A)^{-n} u_0 = S_A(t)u_0$) | `missing` | Discrete backward-Euler counterpart of Yosida limit | Thm 7.8, telescopic contraction estimate (Chernoff / Pazy §1.8) |
| `Theorem 7.10` (inhomogeneous evolution & Duhamel formula for $f \in C^1([0,T]; E)$) | `missing` | Classical Duhamel counterpart of §7.4 | Bochner `intervalIntegral`, `HasDerivWithinAt` differentiation under integral via $f' \in C^0$ |

*(Evans §7.4.3 Theorems 5–6 provide the concrete $L^2(U)$ elliptic-to-parabolic application of Theorem 7.8/Remark (23); Evans §9.1 Lemma and Theorems 1–4 provide the quasilinear divergence-form elliptic application of `AnalysisBase/Monotone/BrowderMinty.lean`; Evans §9.6 Theorems 1–3 provide the Hilbert subdifferential gradient-flow analogue of Propositions 7.1–7.2 and Theorem 7.4.)*

---

## 3. Proposed exact Lean 4 statements for the first useful group (Group G1)

### 3.1 Setting and convention choices (`plan.md` §14)

- **Ambient space:** Complete real inner product space `{H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]`. No domain geometry enters Brezis Propositions 7.1, 7.2, or 7.6, and both Brezis and Evans §9.6 state and apply them in an abstract real Hilbert space (most importantly $H = L^2(U)$ or $L^2(\mathbb{T}^d)$).
- **Sign convention (Brezis / Evans §9.6 monotone convention $u' + Au = 0$, $J_\lambda = (I + \lambda A)^{-1}$, $\lambda \to 0^+$):** Brezis Ch. 7 and Evans §9.6 use $u' + Au = 0$ with $\langle Av, v\rangle \ge 0$, whereas Evans §7.4 writes $u' = A_{\text{Ev}} u$ with $A_{\text{Ev}} = -A$ dissipative and $R_\mu = (\mu I - A_{\text{Ev}})^{-1} = \mu^{-1} J_{\mu^{-1}}$ as $\mu \to +\infty$. Adopting Brezis's monotone sign convention aligns with `AnalysisBase.Monotone.IsMonotoneOperator` ($\langle Au - Av, u - v\rangle \ge 0$), with convex subdifferentials $\partial I$ in Evans §9.6, and with PDE elliptic operators $L = -\Delta + \cdots$ written positively. A thin translation lemma covers Evans §7.4's resolvent $R_\mu = \mu^{-1} J_{\mu^{-1}}$.
- **Minimizing new `Spec/` definitions (owner approval required):**
  - Mathlib **already** supplies unbounded operators (`H →ₗ.[ℝ] H`), closedness (`LinearPMap.IsClosed`), symmetry (`A.IsFormalAdjoint A`), adjoints (`A.adjoint`), and self-adjointness (`IsSelfAdjoint A`). **Do not redefine any of these.**
  - Only **three small `Prop` definitions** are proposed for `Spec/` (no `Classical.choose` junk values and no embedded proof obligations in `Spec/`):
    1. `IsMonotoneLinear A`: `∀ v : A.domain, 0 ≤ ⟪A v, (v : H)⟫`.
    2. `IsMaximalMonotoneLinear A`: `IsMonotoneLinear A ∧ ∀ f : H, ∃ u : A.domain, (u : H) + A u = f`.
    3. `IsResolventLinear A lam J`: characterizes `J : H →L[ℝ] H` as the two-sided inverse of `u ↦ (u : H) + lam • A u : A.domain → H`. Once Group G1 proves `maximalMonotoneLinear_resolvent_existsUnique`, the library implementation file can define `IsMaximalMonotoneLinear.resolventCLM` and `yosidaCLM : H →L[ℝ] H` and re-export them through `Interface/` for Groups G3–G5.

### 3.2 Mathematical statements of Group G1 (6 declarations)

Let $H$ be a real Hilbert space and $A : D(A) \subset H \to H$ a linear operator.

1. **`maximalMonotoneLinear_dense_domain` (Brezis Prop. 7.1(a)):** If $A$ is maximal monotone, then $\overline{D(A)} = H$.
2. **`maximalMonotoneLinear_isClosed` (Brezis Prop. 7.1(b)):** If $A$ is maximal monotone, then the graph $G(A) \subset H \times H$ is closed.
3. **`maximalMonotoneLinear_resolvent_existsUnique` (Brezis Prop. 7.1(c)):** If $A$ is maximal monotone and $\lambda > 0$, there exists a unique continuous linear operator $J_\lambda \in \mathcal{L}(H)$ inverting $I + \lambda A : D(A) \to H$, and $\|J_\lambda\|_{\mathcal{L}(H)} \le 1$.
4. **`maximalMonotoneLinear_yosida_properties` (Brezis Prop. 7.2(a1), (a2), (b), (e), (f) & eq. (3)):** For $\lambda > 0$, resolvent $J_\lambda = (I + \lambda A)^{-1}$, and Yosida approximation $A_\lambda = \lambda^{-1}(I - J_\lambda) \in \mathcal{L}(H)$:
   - $J_\lambda v \in D(A)$ and $A_\lambda v = A(J_\lambda v)$ for all $v \in H$;
   - $A_\lambda v = J_\lambda(Av)$ and $\|A_\lambda v\| \le \|Av\|$ for all $v \in D(A)$;
   - $\lambda \|A_\lambda v\|^2 \le \langle A_\lambda v, v\rangle$ (hence $0 \le \langle A_\lambda v, v\rangle$) for all $v \in H$;
   - $\|A_\lambda\|_{\mathcal{L}(H)} \le \lambda^{-1}$.
5. **`maximalMonotoneLinear_yosida_tendsto` (Brezis Prop. 7.2(c), (d)):** As $\lambda \to 0^+$, $J_\lambda v \to v$ in $H$ for every $v \in H$, and $A_\lambda v \to Av$ in $H$ for every $v \in D(A)$.
6. **`maximalMonotoneLinear_isSelfAdjoint_of_isFormalAdjoint` (Brezis Prop. 7.6):** If $A$ is maximal monotone and symmetric ($\langle Au, v\rangle = \langle u, Av\rangle$ on $D(A)$), then $A$ is self-adjoint ($A^* = A$, including $D(A^*) = D(A)$).

### 3.3 Compiled Lean 4 signatures for Group G1

The exact file below (together with preview signatures for `IsContractionSemigroup`, Brezis Theorem 7.3, and Brezis Theorem 7.4) was compiled with `lake env lean` against pinned Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`:

```lean
import Mathlib

set_option autoImplicit false

open Filter Topology Set
open scoped RealInnerProductSpace

namespace MonotoneSemigroupPlan

/-! ### Group G1 proposed `Spec/` definitions (require owner approval) -/

/-- A partially defined linear operator `A : H →ₗ.[ℝ] H` on a real inner product space is
*monotone* if `0 ≤ ⟪A v, v⟫` for every `v ∈ D(A)` (Brezis §7.1, p. 181). -/
def IsMonotoneLinear {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →ₗ.[ℝ] H) : Prop :=
  ∀ v : A.domain, 0 ≤ ⟪A v, (v : H)⟫

/-- A partially defined linear operator `A : H →ₗ.[ℝ] H` on a real inner product space is
*maximal monotone* if it is monotone and `I + A : D(A) → H` is surjective, i.e.,
`∀ f : H, ∃ u : A.domain, u + A u = f` (Brezis §7.1, p. 181). -/
def IsMaximalMonotoneLinear {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →ₗ.[ℝ] H) : Prop :=
  IsMonotoneLinear A ∧ ∀ f : H, ∃ u : A.domain, (u : H) + A u = f

/-- A continuous linear operator `J : H →L[ℝ] H` is the *resolvent* `(I + lam • A)⁻¹` of
`A : H →ₗ.[ℝ] H` at parameter `lam : ℝ` if `J` is a left inverse to `u ↦ u + lam • A u` on `D(A)`
and a right inverse with range in `D(A)` on all of `H` (Brezis §7.1, p. 182). -/
def IsResolventLinear {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : H →ₗ.[ℝ] H) (lam : ℝ) (J : H →L[ℝ] H) : Prop :=
  (∀ u : A.domain, J ((u : H) + lam • A u) = u) ∧
    ∀ v : H, ∃ u : A.domain, (u : H) = J v ∧ (u : H) + lam • A u = v

/-! ### Group G1 proposed theorem statements (Brezis Prop. 7.1, Prop. 7.2, Prop. 7.6) -/

/-- Brezis Proposition 7.1(a): if `A` is maximal monotone on a real Hilbert space `H`, then
`D(A)` is dense in `H`. -/
theorem maximalMonotoneLinear_dense_domain
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} (hA : IsMaximalMonotoneLinear A) :
    Dense (A.domain : Set H) := by
  sorry

/-- Brezis Proposition 7.1(b): if `A` is maximal monotone on a real Hilbert space `H`, then
`A` is a closed operator (its graph is closed in `H × H`). -/
theorem maximalMonotoneLinear_isClosed
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} (hA : IsMaximalMonotoneLinear A) :
    A.IsClosed := by
  sorry

/-- Brezis Proposition 7.1(c): if `A` is maximal monotone on a real Hilbert space `H` and
`0 < lam`, then `(I + lam • A)⁻¹` exists as a unique continuous linear operator `J : H →L[ℝ] H`,
and `‖J‖ ≤ 1`. -/
theorem maximalMonotoneLinear_resolvent_existsUnique
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} (hA : IsMaximalMonotoneLinear A) {lam : ℝ} (hlam : 0 < lam) :
    (∃! J : H →L[ℝ] H, IsResolventLinear A lam J) ∧
      ∀ J : H →L[ℝ] H, IsResolventLinear A lam J → ‖J‖ ≤ 1 := by
  sorry

/-- Brezis Proposition 7.2(a1), (a2), (b), (e), (f) and eq. (3): algebraic and norm properties
of the resolvent `J = (I + lam • A)⁻¹` and the Yosida approximation
`A_lam = lam⁻¹ • (I - J)` for `0 < lam`. -/
theorem maximalMonotoneLinear_yosida_properties
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} (hA : IsMaximalMonotoneLinear A)
    {lam : ℝ} (hlam : 0 < lam) {J : H →L[ℝ] H} (hJ : IsResolventLinear A lam J) :
    let A_lam : H →L[ℝ] H := lam⁻¹ • (ContinuousLinearMap.id ℝ H - J)
    (∀ v : H, ∃ hv : J v ∈ A.domain, A_lam v = A ⟨J v, hv⟩) ∧
      (∀ v : A.domain, A_lam v = J (A v)) ∧
      (∀ v : A.domain, ‖A_lam v‖ ≤ ‖A v‖) ∧
      (∀ v : H, lam * ‖A_lam v‖ ^ 2 ≤ ⟪A_lam v, v⟫ ∧ 0 ≤ ⟪A_lam v, v⟫) ∧
      ‖A_lam‖ ≤ lam⁻¹ := by
  sorry

/-- Brezis Proposition 7.2(c), (d): as `lam → 0⁺`, `J_lam v → v` for all `v ∈ H` and
`A_lam v → A v` for all `v ∈ D(A)`. -/
theorem maximalMonotoneLinear_yosida_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} (hA : IsMaximalMonotoneLinear A)
    {J : ℝ → H →L[ℝ] H} (hJ : ∀ᶠ lam in 𝓝[>] (0 : ℝ), IsResolventLinear A lam (J lam)) :
    (∀ v : H, Tendsto (fun lam : ℝ => J lam v) (𝓝[>] (0 : ℝ)) (𝓝 v)) ∧
      ∀ v : A.domain,
        Tendsto (fun lam : ℝ => (lam⁻¹ • (ContinuousLinearMap.id ℝ H - J lam)) v)
          (𝓝[>] (0 : ℝ)) (𝓝 (A v)) := by
  sorry

/-- Brezis Proposition 7.6: a maximal monotone linear operator on a real Hilbert space that is
symmetric (`A.IsFormalAdjoint A`) is self-adjoint (`IsSelfAdjoint A`, i.e. `A.adjoint = A`). -/
theorem maximalMonotoneLinear_isSelfAdjoint_of_isFormalAdjoint
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} (hA : IsMaximalMonotoneLinear A) (hsym : A.IsFormalAdjoint A) :
    IsSelfAdjoint A := by
  sorry

/-! ### Preview signatures for later groups (validated against pinned Mathlib) -/

section LaterGroupsPreview

/-- Strongly continuous (`C₀`) contraction semigroup on `[0, +∞)` on a real normed space `E`
(Brezis §7.2 Remark 5, p. 190; Evans §7.4.1 Definition, p. 435). -/
def IsContractionSemigroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : ℝ → E →L[ℝ] E) : Prop :=
  S 0 = ContinuousLinearMap.id ℝ E ∧
    (∀ t s : ℝ, 0 ≤ t → 0 ≤ s → S (t + s) = (S t).comp (S s)) ∧
    (∀ t : ℝ, 0 ≤ t → ‖S t‖ ≤ 1) ∧
    ∀ u : E, ContinuousOn (fun t : ℝ => S t u) (Ici 0)

/-- Brezis Theorem 7.3 (Cauchy–Lipschitz–Picard on `[0, +∞)`): for globally Lipschitz `F : E → E`
on a Banach space `E` and `u₀ : E`, there is a unique `C¹` curve on `[0, +∞)` solving
`u'(t) = F(u(t))` with `u(0) = u₀`. -/
theorem existsUnique_ode_global_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {K : NNReal} (hF : LipschitzWith K F) (u₀ : E) :
    ∃ u : ℝ → E,
      ContDiffOn ℝ 1 u (Ici 0) ∧
      u 0 = u₀ ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u (F (u t)) (Ici 0) t) ∧
      ∀ v : ℝ → E, v 0 = u₀ →
        (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt v (F (v t)) (Ici 0) t) →
        EqOn v u (Ici 0) := by
  sorry

/-- Brezis Theorem 7.4 (Hilbert Hille–Yosida): for maximal monotone `A : H →ₗ.[ℝ] H` and
`u₀ : A.domain`, there exists a unique solution `u` on `[0, +∞)` in `C¹([0, +∞); H)` with
`u(t) ∈ D(A)`, `t ↦ A(u(t))` continuous on `[0, +∞)`, `u'(t) + A(u(t)) = 0`, `u(0) = u₀`,
`‖u(t)‖ ≤ ‖u₀‖`, and `‖A(u(t))‖ ≤ ‖A u₀‖`. -/
theorem hille_yosida_hilbert
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} (hA : IsMaximalMonotoneLinear A) (u₀ : A.domain) :
    ∃ u : ℝ → H,
      ContDiffOn ℝ 1 u (Ici 0) ∧
      u 0 = u₀ ∧
      (∃ hu : ∀ t : ℝ, 0 ≤ t → u t ∈ A.domain,
        ContinuousOn (fun t : ℝ => if ht : 0 ≤ t then A ⟨u t, hu t ht⟩ else 0) (Ici 0) ∧
        (∀ (t : ℝ) (ht : 0 ≤ t), HasDerivWithinAt u (-A ⟨u t, hu t ht⟩) (Ici 0) t) ∧
        ∀ (t : ℝ) (ht : 0 ≤ t), ‖u t‖ ≤ ‖(u₀ : H)‖ ∧ ‖A ⟨u t, hu t ht⟩‖ ≤ ‖A u₀‖) ∧
      ∀ (v : ℝ → H) (hv : ∀ t : ℝ, 0 ≤ t → v t ∈ A.domain),
        v 0 = u₀ →
        (∀ (t : ℝ) (ht : 0 ≤ t), HasDerivWithinAt v (-A ⟨v t, hv t ht⟩) (Ici 0) t) →
        EqOn v u (Ici 0) := by
  sorry

end LaterGroupsPreview

end MonotoneSemigroupPlan
```

---

## 4. Deliverable groups (2–6 results each, smallest useful first)

### Note on chapter placement (`book.md` vs `Brezis2011-classified.csv`)

There is an existing discrepancy to flag for the owner before creating notes:
- `book.md` (L29) and `paper_registry/ROADMAP.md` (L96) explicitly assign **"semigroups and Hille–Yosida"** to **`AnalysisBase` / `FunctionalAnalysis`**, reserving **`AnalysisBase` / `Monotone`** (L37) for *"monotone, coercive and hemicontinuous operators; Minty's trick; Stampacchia; variational inequalities; regularization"*.
- `paper_registry/inventory/Brezis2011-classified.csv` provisionally tagged `Proposition 7.1`–`7.2` and `Theorem 7.4`–`7.10` as `Monotone` (and `Theorem 7.3` as `TimeSpaces`).

Because `book.md` defines chapter boundaries, the groups below assign linear unbounded operators and linear $C_0$-semigroups / Hille–Yosida (Brezis 7.1–7.2, 7.4–7.10, Evans §7.4.1–7.4.2) to **`FunctionalAnalysis`**, global Banach ODEs (Brezis 7.3) to **`TimeSpaces`**, concrete elliptic/parabolic PDE realizations (Evans §7.4.3 & §9.1) to **`Elliptic`** and **`Parabolic`** (`PDEBase`), and nonlinear subdifferential gradient flows (Evans §9.6) to **`Convex`** / **`Monotone`**.

| Group | Library / Chapter (`book/structure.toml`) | Count | Results included | Dependencies & notes |
|---|---|---|---|---|
| **G1** | `AnalysisBase` / `FunctionalAnalysis` | **6** | Brezis **Prop. 7.1(a)** (`dense_domain`), **Prop. 7.1(b)** (`isClosed`), **Prop. 7.1(c)** (`resolvent_existsUnique`), **Prop. 7.2(a1,a2,b,e,f)** (`yosida_properties`), **Prop. 7.2(c,d)** (`yosida_tendsto`), and **Prop. 7.6** (`isSelfAdjoint_of_isFormalAdjoint`); plus `Interface/` export of `resolventCLM` and `yosidaCLM`. | None beyond Mathlib. Smallest self-contained foundation (~300–400 LOC). |
| **G2** | `AnalysisBase` / `TimeSpaces` | **3** | Brezis **Thm 7.3** global Cauchy–Lipschitz–Picard on `[0, +∞)` (`existsUnique_ode_global_lipschitz`: existence in `ContDiffOn ℝ 1 u (Ici 0)` via Brezis's $e^{-kt}$-weighted `ContractingWith.fixedPoint`), uniqueness on `[0, T]` / `[0, +∞)`, and Gronwall initial-data stability $\|u(t)-v(t)\| \le e^{Lt}\|u_0-v_0\|$. | Independent of G1. Needed for nonlinear Yosida ODEs (G7, Evans §9.6); **not** required before G3 if G3 uses `NormedSpace.exp`. |
| **G3** | `AnalysisBase` / `FunctionalAnalysis` | **4** | Brezis **Lemma 7.2** (graph-norm density of $D(A^2)$ in $D(A)$), **Thm 7.4** (Hilbert Hille–Yosida existence, uniqueness, and contraction estimates on `[0, +∞)` for $u_0 \in D(A)$), **§7.2 Remark 5 + Evans §7.4.1 Thm 1** (unique extension to a $C_0$-contraction semigroup `IsContractionSemigroup S` commuting with $A$ on $D(A)$), and **Thm 7.5** ($C^{k-j}([0,\infty); D(A^j))$ regularity for $u_0 \in D(A^k)$). | Depends on G1 (`Interface/` `resolventCLM`/`yosidaCLM`) + Mathlib's `NormedSpace.exp` (`hasDerivAt_exp_smul_const`). Needs 1 new `Spec/` `Prop`: `IsContractionSemigroup`. |
| **G4** | `AnalysisBase` / `FunctionalAnalysis` | **3** | Brezis **Thm 7.7(a)** (self-adjoint parabolic smoothing for arbitrary $u_0 \in H$: unique $u \in C([0,\infty); H) \cap C^1((0,\infty); H)$ with $u(t) \in D(A)$ and $\|u'(t)\| = \|Au(t)\| \le \frac{1}{t}\|u_0\|$ for $t > 0$), **Thm 7.7(b)** ($C^k((0,\infty); D(A^\ell))$ smoothing eq. (26) for all $k, \ell \in \mathbb{N}$), and **§7.4 Remark 8** ($A$ maximal monotone $\iff A^\dagger$ maximal monotone). | Depends on G1 + G3. |
| **G5** | `AnalysisBase` / `FunctionalAnalysis` | **5** | Banach-space semigroup theory: **Evans §7.4.1 Thms 2–3** (uniqueness of generator `IsGeneratorOf` and resolvent as improper Laplace transform $\int_0^\infty e^{-\lambda t} S(t)u\,dt$, including Hille's closed-operator Bochner integral lemma), **Evans §7.4.2 Thm 4 / Brezis Thm 7.8** ($m$-accretive Hille–Yosida correspondence on real Banach spaces + Evans §7.4.2 Remark eq. (23) $\omega$-quasi-contractive shift), **Brezis Thm 7.9** (implicit-Euler exponential formula $\lim_{n\to\infty}(I + \frac{t}{n}A)^{-n} u_0 = S_A(t)u_0$ on all of $E$), and **Brezis Thm 7.10** (inhomogeneous evolution and Duhamel formula for $u_0 \in D(A)$, $f \in C^1([0,T]; E)$). | Depends on G3 (`IsContractionSemigroup`). Needs 2 `Spec/` `Prop`s: `IsMAccretiveLinear` (on Banach `E`) and `IsGeneratorOf`. |
| **G6** | `PDEBase` / `Elliptic` & `Parabolic` | **4** | Concrete PDE bridges on bounded open $U \subset \mathbb{R}^d$ (or $\mathbb{T}^d$): **Evans §9.1 Thms 1–4** (divergence-form quasilinear elliptic weak existence and uniqueness in $H_0^1(U)$ via `browder_minty_surjective` / `VariationalInequality.lean`, bypassing separate finite-dimensional Galerkin approximation) and **Evans §7.4.3 Thms 5–6** ($L^2(U)$ $\omega$-maximal-monotonicity of second-order elliptic $L + \gamma I$ via Gårding + Lax–Milgram, and semigroup generation for $u_t + Lu = 0$). | Depends on G3 (or G5 for $\gamma$-shift) + `AnalysisBase/Sobolev` + `AnalysisBase/Monotone/BrowderMinty.lean`. |
| **G7** *(optional)* | `AnalysisBase` / `Convex` & `Monotone` | **3** | Nonlinear Hilbert gradient flows (**Evans §9.6**): **§9.6.1 Thm 1** (variational resolvent $J_\lambda = (I + \lambda \partial I)^{-1}$ and maximal monotonicity of $\partial I$ for proper convex LSC $I : H \to \text{EReal}$), **§9.6.1 Thm 2** (Moreau–Yosida regularization $I_\lambda$ and $1/\lambda$-Lipschitz Yosida approximation $A_\lambda$), and **§9.6.2 Thm 3** (Komura nonlinear contraction semigroup for $\mathbf{u}' + \partial I[\mathbf{u}] \ni 0$). | Depends on `docs/CONVEX_DUALITY_PLAN.md` (`IsProper`, `subdifferential`) + G2. |

---

## 5. Imprecisions, convention clashes, and formalization traps in the sources

The following points in Brezis Ch. 7 and Evans §§7.4, 9.1, 9.6 are stated neutrally for the owner's review before freezing specifications:

1. **Opposite sign and parameter scaling between Brezis Ch. 7, Evans §7.4, and Evans §9.6:**
   - **Brezis Ch. 7 (pp. 181–200)** writes $u' + Au = 0$ with $\langle Au, u\rangle \ge 0$, $J_\lambda = (I + \lambda A)^{-1}$ ($\|J_\lambda\| \le 1$, $\lambda \to 0^+$), and $A_\lambda = \lambda^{-1}(I - J_\lambda)$.
   - **Evans §7.4 (pp. 434–445)** writes $\mathbf{u}' = A_{\text{Ev}} \mathbf{u}$ ($A_{\text{Ev}} = -A_{\text{Brezis}}$ dissipative), $R_\mu = (\mu I - A_{\text{Ev}})^{-1}$ ($\|R_\mu\| \le \mu^{-1}$, $\mu \to +\infty$, so $\mu R_\mu = J_{1/\mu}$), and $A_\mu^{\text{Ev}} = -\mu I + \mu^2 R_\mu = -A_{1/\mu}^{\text{Brezis}}$.
   - **Evans §9.6 (pp. 560–570)** reverts to Brezis's sign and parameter convention: $\mathbf{u}' + \partial I[\mathbf{u}] \ni 0$, $J_\lambda = (I + \lambda \partial I)^{-1}$, $A_\lambda = \lambda^{-1}(I - J_\lambda)$ with $\lambda \to 0^+$.
2. **Dense-domain hypothesis built into Brezis's Banach "$m$-accretive" definition (Brezis §7.4, p. 197):**
   - Brezis p. 197 defines a linear operator $A : D(A) \subset E \to E$ on a general Banach space $E$ to be *$m$-accretive* if **$\overline{D(A)} = E$**, $\|u\| \le \|u + \lambda Au\|$ for $\lambda > 0$, and $\operatorname{ran}(I + \lambda A) = E$ for $\lambda > 0$. On Hilbert spaces (Prop. 7.1(a)) and reflexive Banach spaces, $\overline{D(A)} = E$ is a *theorem*, whereas on non-reflexive Banach spaces (e.g., $E = C([0,1])$ with homogeneous Dirichlet boundary values) standard $m$-accretive operators need not be densely defined (cf. Kato, Pazy, Barbu). In Lean, keeping `Dense (A.domain : Set E)` as an explicit field or hypothesis of `IsMAccretiveLinear` (or stating Hille–Yosida for densely defined $m$-accretive operators) avoids confusion with standard terminology.
3. **Domain restriction in Brezis Theorem 7.9 (p. 197):**
   - Brezis states the exponential formula $\lim_{n\to\infty} (I + \frac{t}{n}A)^{-n} u_0 = S_A(t) u_0$ only for $u_0 \in D(A)$ (citing a $2t\|Au_0\|/\sqrt{n}$ quantitative rate on $D(A)$). Because $\|(I + \frac{t}{n}A)^{-n}\| \le 1$ and $\overline{D(A)} = E$, convergence in fact holds for **all** $u_0 \in E$ (locally uniformly in $t \ge 0$), while the $O(n^{-1/2})$ rate requires $u_0 \in D(A)$ (or $D(A^2)$ for $O(n^{-1})$). Both the quantitative $D(A)$ bound and the full-$E$ limit can be recorded cleanly.
4. **Right-derivative at $t = 0$ omitted in Evans §7.4.1 Theorem 1(iii)–(iv) (pp. 435–436):**
   - For $u \in D(A)$, Evans Theorem 1(iii)–(iv) asserts $\frac{d}{dt} S(t)u = A S(t)u = S(t)Au$ only for $t > 0$, whereas the right-hand derivative at $t = 0$ holds directly from the definition of $D(A)$, giving $t \mapsto S(t)u \in C^1([0,\infty); X)$ as stated in Brezis Theorems 7.4 and 7.8.
5. **Unproved Bochner–Hille closed-operator interchange in Evans §7.4.1 Theorem 3(ii) (pp. 438–439):**
   - Step 2 of Evans Theorem 3(ii) pulls the unbounded closed operator $A$ inside the improper Riemann/Bochner integral $R(\lambda)u = \int_0^\infty e^{-\lambda t} S(t)u\,dt$ by citing Problem 13 (Hille's theorem for closed operators and vector-valued integrals). Pinned Mathlib does not yet have Hille's theorem for `LinearPMap.IsClosed` and Bochner `integral`, so Group G5 must include this helper lemma explicitly.
6. **Three minor points in Evans §9.1 (pp. 530–533):**
   - **Unused Rellich step in Theorem 3 Step 1 (eq. (14), p. 531):** When $a^0 \equiv 0$, $\mathbf{a}(Du)$ depends only on $Du$, so the strong $L^2(U)$ convergence $u_{m_j} \to u$ extracted in eq. (14) is never used in Steps 1–4 (it is only needed in Theorem 1 when lower-order $a^0(Du, u)$ is present). Furthermore, Theorems 1 and 3 follow directly in Lean from `AnalysisBase.Monotone.browder_minty_surjective` on $X = H_0^1(U)$ once continuity/hemicontinuity of the Nemytskii map $u \mapsto \mathbf{a}(Du)$ from $H_0^1(U)$ to $H^{-1}(U)$ is proved, avoiding the separable orthonormal Galerkin basis construction in §9.1.2.
   - **Implicit Nemytskii dominated-convergence step in Theorem 3 Step 4 (p. 532):** Passing $\lambda \to 0$ in $\int_U (\xi - \mathbf{a}(Du - \lambda Dv))\cdot Dv\,dx \ge \lambda \int_U f v\,dx$ requires continuity of $\mathbf{a}$ plus linear growth $|\mathbf{a}(p)| \le C(1 + |p|)$ (eq. (4)) via $L^2$ dominated convergence.
   - **Terminology in §9.1.3 eq. (20) (pp. 532–533):** Evans calls $(\mathbf{a}(p)-\mathbf{a}(q))\cdot(p-q) \ge \theta |p-q|^2$ ($\theta > 0$) *strict monotonicity*, whereas standard usage (and `BrowderMinty.lean`) calls $> 0$ for $p \ne q$ *strict monotonicity* and $\ge \theta |p-q|^2$ *strong/uniform monotonicity*. Uniqueness in Theorem 4 needs only strict monotonicity, whereas the $H^2_{\mathrm{loc}}$ difference-quotient remark following Theorem 4 genuinely uses $\theta > 0$.
7. **Three points in Evans §9.6 (pp. 563, 567, 569):**
   - **Suboptimal Lipschitz constant in §9.6.1 Theorem 2(ii) (pp. 563–564):** Evans proves $\|A_\lambda u - A_\lambda \hat u\| \le \frac{2}{\lambda}\|u - \hat u\|$ using only nonexpansiveness $\|J_\lambda u - J_\lambda \hat u\| \le \|u - \hat u\|$. Using monotonicity of $\partial I$ gives firm nonexpansiveness $\|J_\lambda u - J_\lambda \hat u\|^2 + \lambda^2 \|A_\lambda u - A_\lambda \hat u\|^2 \le \|u - \hat u\|^2$ and the sharp constant $\frac{1}{\lambda}$ (matching Brezis Prop. 7.2(f)).
   - **Typo in §9.6.2 Theorem 3 Step 2 (p. 567, line below eq. (19)):** Printed $\|\mathbf{u}_\lambda(t+h) - \mathbf{u}_\lambda(t)\| \le \|\mathbf{u}(h) - u\|$ omits the subscript $\lambda$ on $\mathbf{u}_\lambda(h)$.
   - **Measurability / null-set quantifier order in §9.6.2 Theorem 3 Step 4 (p. 569):** Differentiating $\int_s^t I[\mathbf{u}(\tau)]\,d\tau$ a.e. requires first showing $t \mapsto I[\mathbf{u}(t)]$ is locally integrable on $[0, T]$ (obtained from eq. (25) tested at a single $w_0 \in D(I)$ together with the affine lower bound $I(v) \ge -C(1 + \|v\|)$ from Theorem 1 Step 1), and obtaining a single null set independent of $w \in H$ requires Bochner Lebesgue differentiation of $\mathbf{u}' \in L^\infty(0,T; H)$ rather than applying scalar Lebesgue differentiation separately for each $w \in H$ (which would require separability of $H$).
8. **Lean / Mathlib non-vacuity pitfalls to guard against in challenge statements:**
   - **Junk value of `LinearPMap.adjoint`:** In Mathlib, `T.adjoint` returns `0` when `¬ Dense (T.domain : Set H)` (`LinearPMap.adjoint_apply_of_not_dense`). In Proposition 7.6 (`maximalMonotoneLinear_isSelfAdjoint_of_isFormalAdjoint`), `IsMaximalMonotoneLinear A` implies `Dense (A.domain : Set H)` by Proposition 7.1(a) (and `IsSelfAdjoint.dense_domain` independently forces density), so `IsSelfAdjoint A` is non-vacuous; however, any standalone statement mentioning `A.adjoint` without maximal monotonicity or self-adjointness **must** include `Dense (A.domain : Set H)`.
   - **Subspace topology vs graph norm on `A.domain`:** In Mathlib, `A.domain : Submodule ℝ H` inherits the subspace norm from $H$, **not** Brezis's graph norm $\|u\| + \|Au\|$. Brezis's notation "$u \in C([0,\infty); D(A))$" (p. 185 footnote) means continuity for the graph norm, which in Lean should be stated explicitly as `ContinuousOn u (Ici 0)` together with `ContinuousOn (fun t => if ht : 0 ≤ t then A ⟨u t, hu t ht⟩ else 0) (Ici 0)` (not `ContinuousOn (u_dom : ℝ → A.domain) (Ici 0)`).
   - **One-sided derivatives on `[0, +∞)`:** Never state evolution equations on `[0, +∞)` with bare `deriv u t`, which at `t = 0` depends on values of `u` for `t < 0` and defaults to `0` if `u` is extended poorly; always use `HasDerivWithinAt u (v t) (Ici 0) t` and `ContDiffOn ℝ k u (Ici 0)`.
