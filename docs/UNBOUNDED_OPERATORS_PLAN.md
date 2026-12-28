# Plan: Closed Unbounded Operators, Banach Adjoints, and Unbounded Closed Range Theorems

**Task:** `UNBOUNDED-OPERATORS-PLAN`
**Primary chapters (`book/structure.toml`):** Part IA — `AnalysisBase/FunctionalAnalysis` (*"Functional analysis"*), with downstream Hilbert/semigroup consumer Group 5 in `AnalysisBase/Monotone` (*"Monotone operators"*)
**Target inventory rows (`paper_registry/inventory/Brezis2011-classified.csv`):**
- Row 30: **Theorem 2.16** (`brezisFunctionalAnalysisSobolev2010`, §2.5, p. 41) — closedness of the sum $G + L$ of two closed subspaces vs $G^\perp + L^\perp$
- Row 31: **Proposition 2.17** (§2.6, p. 45) — $A^*$ is closed in $F^* \times E^*$ for any densely defined $A$
- Row 32: **Corollary 2.18** (§2.6, p. 45) — four kernel/range orthogonality relations between $A$ and $A^*$
- Row 33: **Theorem 2.19** (§2.7, p. 46) — Banach Closed Range Theorem in unbounded form
- Row 34: **Theorem 2.20** (§2.7, p. 47) — unbounded surjectivity criterion ($R(A) = F \iff \|v\|_{F^*} \le C \|A^* v\|_{E^*}$ on $D(A^*)$)
- Row 35: **Theorem 2.21** (§2.7, pp. 47–48) — unbounded adjoint surjectivity criterion ($R(A^*) = E^* \iff \|u\|_E \le C \|Au\|_F$ on $D(A)$)
- Row 59: **Theorem 3.24** (§3.6, p. 72) — density of $D(A^*)$ in $F^*$ and $A^{**} = A$ on reflexive Banach spaces
- Downstream consumer Row 138: **Proposition 7.6** (§7.4, p. 193) — maximal monotone symmetric unbounded operators on Hilbert spaces are self-adjoint

---

## 1. What the Papers and Project Chapters Need (and Unbounded vs `FA-CLOSED-RANGE` Bounded Form)

### 1.1 How the registered MFG papers handle differential operators and duality

In `paper_registry/inventory/Brezis2011-classified.csv`, rows 30–35 (Theorem 2.16, Proposition 2.17, Corollary 2.18, Theorems 2.19–2.21), row 59 (Theorem 3.24), and row 138 (Proposition 7.6) currently have empty `used_by` columns: none of the sixteen registered papers (`paper_registry/ROADMAP.md`) invokes Brezis §§2.6–2.7 or Theorem 3.24 explicitly by theorem number. Inspecting the registered paper sources (`literature/papers/`) and dependency graphs (`paper_registry/analysis/`) clarifies how each paper treats unbounded differential operators and adjoint pairings:

1. **`GomesRicciardi2026` (`literature/papers/GomesRicciardi2026/final_version.tex`, mapped in `paper_registry/analysis/GomesRicciardi2026-graph.md`):**
   - **Section 4 (`dualityA`, lines 1138–1254 — bounded Fenchel–Rockafellar formulation):** Sets $E_1 = C^1(\overline{Q}_T)$ with its full $C^1$ norm $\|v\|_{E_1} = \|v\|_\infty + \|v_t\|_\infty + \|\nabla v\|_\infty$ (lines 1147–1150), $E_0 = C(\overline{Q}_T) \times C(\overline{Q}_T; \mathbb{R}^N)$, and defines the linear space-time gradient operator $\mathbf{D} : E_1 \to E_0$, $\mathbf{D}v = (v_t, \nabla v)$ (lines 1152–1155). Because $E_1$ carries the $C^1$ Banach norm rather than the $C^0$ norm, $\mathbf{D}$ is a **bounded** continuous linear map (`E₁ →L[ℝ] E₀`), its adjoint is the bounded transpose $\mathbf{D}^* = \mathbf{D}.\mathrm{precomp}\;\mathbb{R} : E_0^* \to E_1^*$, and Section 4 invokes Ekeland–Temam Theorem III.4.1 (`AnalysisBase.Convex.FenchelRockafellar`, lines 1168–1215) directly without unbounded operator theory.
   - **Sections 2–3 (`either`, lines 489–492; `pro33`, lines 974–996 — implicit unbounded adjoint):** Viewed on $E = C(\overline{Q}_T)$ with dense domain $D(\mathbf{D}) = C^1(\overline{Q}_T)$, $\mathbf{D}$ is a closable unbounded operator whose Banach adjoint domain $D(\mathbf{D}^*)$ consists of measure pairs $(\mu, \mathbf{j})$ whose distributional space-time divergence $\partial_t \mu + \operatorname{div} \mathbf{j}$ belongs to $\mathcal{M}(\overline{Q}_T) = C(\overline{Q}_T)^*$ (the weak Fokker–Planck / continuity-equation pairing, line 490). In `GomesRicciardi2026`, the required duality identities are proved directly by cutoff and convolution estimates (`pro33`, lines 974–996) rather than abstract closed-range theorems.

2. **`FerreiraGomesTada2021` (`literature/papers/FerreiraGomesTada2021/FGT_Jan2020.tex`, mapped in `FerreiraGomesTada2021-graph.md`):**
   - **High-order regularized monotone operator (`Highd1o`, line 272; `DOPWS1`, lines 374–410; Galerkin proof, lines 411–490):** Regularizes the stationary MFG operator by $\varepsilon((-\Delta)^{2k}\theta + \theta, (-\Delta)^{2k}\eta + \eta)$ on the test space $\hat{\mathcal{A}} \subset H^{2k}(\Omega_T) \times H^{2k}(\Omega_T)$. Because $\hat{\mathcal{A}}$ is endowed directly with its Hilbert $H^{2k}$ norm, the regularized operator maps $\hat{\mathcal{A}} \to \hat{\mathcal{A}}'$ continuously and is solved via finite-dimensional Galerkin approximation and Browder–Minty monotonicity, not as an unbounded operator on $L^2$.

3. **`FerreiraGomesUcer2025` (`FGU-monotone_revised.tex`, `def:weak` line 286, `thm:monotone.abstract-weak` lines 480–560) and `GomesUcer2026` (`main.tex`, `def.weak.sol` line 331, `ext:FGU-VI` lines 1167–1184):**
   - Formulate weak MFG solutions directly via nonlinear Minty–Browder variational inequalities (`AnalysisBase.Monotone.exists_strong_vi`) over convex subsets of $L^p$ / Sobolev / $BV$ spaces; neither paper uses linear unbounded adjoints.

4. **`GomesPimentelSanchezMorgado2015` (`cpde_final.tex`, lines 292, 1962, 2405), `GomesPimentelSanchezMorgado2016` (`super-April2015.tex`, lines 425, 1046), and `Evans2010Adjoint` (`paper_registry/ROADMAP.md` Tier 1):**
   - Use the **nonlinear Evans adjoint method**: linearizing the Hamilton–Jacobi equation along an optimal drift $b = -D_p H(x, Du)$ gives the linear parabolic operator $\mathcal{L}\psi = \psi_t + \Delta \psi + b \cdot \nabla \psi$ and its formal $L^2$/$L^1$ PDE adjoint $\mathcal{L}^*\rho = -\rho_t + \Delta \rho + \operatorname{div}(b\,\rho)$ (`ADJ1`, `cpde_final.tex` line 1962; `ADJ2`, `super-April2015.tex` line 1046). Existence and regularity for the parabolic equations rest on heat-equation theory and $L^p$ parabolic estimates — in `Brezis2011-classified.csv`, **rows 202–203 (Theorems 10.1–10.2)** and **rows 212–213 (Theorems 10.11–10.12)** explicitly list `GomesPimentelSanchezMorgado2015; GomesPimentelSanchezMorgado2016` in `used_by`.

### 1.2 Which project results need the UNBOUNDED form vs `FA-CLOSED-RANGE`'s bounded form

Delegated task `FA-CLOSED-RANGE` formalizes Brezis Corollary 2.11 (`closed_sum_distance_estimate`) together with **Theorems 2.19–2.21 restricted to bounded operators `A : E →L[ℝ] F`** using `A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E` (`docs/proposals/FA-CLOSED-RANGE.md`). That bounded version is the right tool whenever the operator already acts between spaces carrying their full graph/Sobolev norms:

| Setting / Downstream Consumer | Bounded (`FA-CLOSED-RANGE`) or Unbounded (`UNBOUNDED-OPERATORS-PLAN`)? | Why |
|---|---|---|
| Bounded duality (`GomesRicciardi2026` §4 $\mathbf{D} : C^1 \to C^0 \times C^0$; Lax–Milgram $H^1_0 \to H^{-1}$) | **Bounded (`FA-CLOSED-RANGE`)** | Domain carries the full $C^1$ or $H^1_0$ Banach norm, so $A : E \toL[\mathbb{R}] F$ is continuous and $A^* = A.\mathrm{precomp}\;\mathbb{R}$. |
| Fredholm alternative for compact perturbations $I - K : E \toL[\mathbb{R}] E$ (Brezis Theorem 6.6 row 116; elliptic Fredholm Theorem 9.23 row 188) | **Bounded (`FA-CLOSED-RANGE`)** | $I - K$ is a bounded operator on $E$ with closed range. |
| Closed subspace sum quantitative estimate (Brezis Corollary 2.11 row 25) | **Bounded (`FA-CLOSED-RANGE`)** | Already proved as `closed_sum_distance_estimate` in `FA-CLOSED-RANGE`, and reused directly here to prove Brezis Theorem 2.16! |
| **Brezis Proposition 2.17** (row 31) & **Theorem 3.24** (row 59) (`AnalysisBase/FunctionalAnalysis`) | **Unbounded ONLY** | Have **no nontrivial bounded analogue**: for $A \in \mathcal{L}(E, F)$, $D(A^*) = F^*$ is trivially all of $F^*$, $A^*$ is bounded hence closed, and $A^{**} = A$ on reflexive spaces reduces to `ContinuousLinearMap` biduality. Their entire mathematical content ($G(A^*)$ closed even for unclosable $A$; $D(A^*)$ norm-dense in $F^*$ when $A$ is closed and $F$ reflexive; $J_E(D(A)) = D(A^{**})$ and $A^{**}(J_E u) = J_F(Au)$) exists only for `LinearPMap`. |
| **Brezis Theorem 2.16** (row 30) & **Corollary 2.18** (row 32) (`AnalysisBase/FunctionalAnalysis`) | **Unbounded (`UNBOUNDED-OPERATORS-PLAN`)** | `FA-CLOSED-RANGE` skips Theorem 2.16 and proves Corollary 2.18 only for `A.precomp ℝ`. Theorem 2.16 is the closed-subspace duality engine (`G + L` closed $\iff G^\perp + L^\perp$ closed) from which unbounded Theorem 2.19 follows in a few lines on $E \times F$, and Corollary 2.18(i) ($N(A) = R(A^*)^\perp$) genuinely requires `A.IsClosed`. |
| **PDE "method of a priori estimates" on $L^p$ ($1 < p < \infty$, $p \ne 2$)** via **Unbounded Theorems 2.19–2.21** (Brezis Remark 19, p. 47; `PDEBase/Elliptic`, `PDEBase/Parabolic`, `PDEBase/FokkerPlanck`) | **Unbounded REQUIRED** | **Why the graph-norm trick to `FA-CLOSED-RANGE` fails in PDE applications:** Given a closed operator $A : D(A) \subset E \to F$ (e.g., $A = -\Delta + c$ or $\partial_t - \Delta - b \cdot \nabla$ on $E = F = L^p$ with $D(A) = W^{2,p} \cap W^{1,p}_0$), equipping $X_A = D(A)$ with the graph norm $\|u\|_E + \|Au\|_F$ makes $\tilde{A} : X_A \toL[\mathbb{R}] F$ bounded, **but** its bounded transpose $\tilde{A}' : F^* \to X_A^*$ lands in the dual of the Sobolev/graph space $X_A^*$ (a space of distributions!), **not** in $E^* = L^{p'}$! Applying bounded Theorem 2.20 to $\tilde{A}$ asks for $\|v\|_{L^{p'}} \le C \|\tilde{A}' v\|_{X_A^*}$ (a negative-Sobolev dual estimate that is just as hard as solving $Au = f$), whereas **unbounded Theorem 2.20** asks only for the classical **$L^{p'}$ a priori estimate** $\|v\|_{L^{p'}} \le C \|A^* v\|_{L^{p'}}$ restricted to regular functions $v \in D(A^*)$! Moreover, for $p \ne 2$, $L^p$ is not a Hilbert space, so Mathlib's Hilbert `LinearPMap.adjoint` does not apply. |
| **Brezis Proposition 7.6** (row 138) $\to$ **Theorem 7.7** (row 139) $\to$ **Heat equation Theorems 10.1–10.2** (rows 202–203, `used_by: GPS2015; GPS2016`) (`AnalysisBase/Monotone`, `PDEBase/Parabolic`) | **Unbounded REQUIRED** | Proposition 7.6 states that every maximal monotone symmetric unbounded operator $A : D(A) \subset H \to H$ is self-adjoint ($D(A^*) = D(A)$ and $A^* = A$). For bounded operators, symmetry and self-adjointness are identical (Brezis Remark 7, p. 193), so Proposition 7.6 is 100% an unbounded operator theorem. Proposition 7.6 feeds directly into Theorem 7.7 ($t$-regularization $\|du/dt(t)\| = \|Au(t)\| \le \|u_0\|/t$ for $u_0 \in H \setminus D(A)$), which is Brezis's proof route for Theorems 10.1–10.2 (`GPS2015`, `GPS2016`). |
| **Maximal monotone / accretive duality on reflexive Banach spaces** (Brezis Chapter 7 Remark 8, p. 194 & Problem 16; `AnalysisBase/Monotone`) | **Unbounded REQUIRED** | Showing $A$ maximal monotone $\iff A^*$ maximal monotone on reflexive Banach spaces uses both `banachAdjoint` and **Theorem 3.24** ($D(A^*)$ dense and $A^{**} = A$). |

---

## 2. What Mathlib, `lean/`, Read-Only Siblings, and `TauCeti` Already Have

All declaration names below were verified directly against the pinned Mathlib `v4.35.0` (`56a005855ea17e0b0958f73ec801ae140b0a1679`), `lean/`, the read-only sibling repositories under `<sibling folders>/`, and `TauCeti` (`v4.35.0` pinned on `main`, plus `v4.36.0-rc2` inspected for forward awareness).

### 2.1 Pinned Mathlib (`v4.35.0`)

1. **Algebraic partial linear maps (`Mathlib/LinearAlgebra/LinearPMap.lean`):**
   - `LinearPMap` (`E →ₛₗ.[σ] F` and `E →ₗ.[R] F`), with fields `LinearPMap.domain : Submodule R E` and `LinearPMap.toFun : A.domain →ₛₗ[σ] F` (plus `CoeFun` coercion `(A : A.domain → F)`).
   - Kernel, graph, and range:
     - `LinearPMap.ker : Submodule R E` (`A.toFun.ker.map A.domain.subtype`), `LinearPMap.mem_ker_iff`
     - `LinearPMap.graph : Submodule R (E × F)` (`A.toFun.graph.map (A.domain.subtype.prodMap LinearMap.id)`), `LinearPMap.mem_graph_iff`, `LinearPMap.graph_fst_eq_zero_snd`, `LinearPMap.eq_of_eq_graph`
     - **Important Mathlib quirk:** `LinearPMap` has **no** `LinearPMap.range` declaration in `v4.35.0`; the range submodule in `F` is written `A.toFun.range : Submodule R F` (and global surjectivity works via `Function.Surjective A` using `CoeFun : A.domain → F`).
   - Partial map constructors and inverse: `LinearMap.toPMap`, `Submodule.toLinearPMap`, `LinearPMap.domRestrict`, `LinearPMap.inverse`, `LinearPMap.inverse_graph`, `LinearPMap.comp`.

2. **Topological & closed/closable `LinearPMap` API (`Mathlib/Topology/Algebra/Module/LinearPMap.lean`):**
   - `LinearPMap.IsClosed (f : E →ₛₗ.[σ] F) : Prop` — defined as `_root_.IsClosed (f.graph : Set (E × F))`.
   - `LinearPMap.IsClosable`, `LinearPMap.closure`, `LinearPMap.IsClosable.graph_closure_eq_closure_graph`, `LinearPMap.IsClosable.closure_isClosed`, `LinearPMap.isClosable_iff_exists_closed_extension`, `LinearPMap.le_closure`.
   - `LinearPMap.HasCore`, `LinearPMap.closureHasCore`, `LinearPMap.inverse_closed_iff`, `LinearPMap.closure_inverse_graph`, `LinearPMap.inverse_closure`.
   - Graph-to-bounded-map bridge (`Mathlib/Analysis/Normed/Operator/Banach.lean`): `LinearMap.exists_antilipschitzWith` and `ContinuousLinearMap.ofIsClosedGraph` (Closed Graph Theorem for globally defined linear maps between Banach spaces).

3. **Hilbert-space unbounded adjoint (`Mathlib/Analysis/InnerProductSpace/LinearPMap.lean` — inner product spaces ONLY!):**
   - Assumes `[RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]`; uses `InnerProductSpace.toDual` (`[CompleteSpace E]`) to return an operator on the **primal** spaces `F →ₗ.[𝕜] E` rather than `StrongDual`.
   - `LinearPMap.IsFormalAdjoint`, `LinearPMap.adjointDomain`, `LinearPMap.adjoint` (scoped notation `T†`), `LinearPMap.adjoint_apply_eq`, `LinearPMap.adjoint_isFormalAdjoint`, `LinearPMap.IsFormalAdjoint.le_adjoint`.
   - `ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense`, `Submodule.adjoint`, `LinearPMap.adjoint_graph_eq_graph_adjoint`, `LinearPMap.adjoint_isClosed` (Hilbert-only analogue of Prop. 2.17), `IsSelfAdjoint` (`LinearPMap`), `IsSelfAdjoint.dense_domain`, `IsSelfAdjoint.isClosed`.
   - **Design pattern to mirror:** When `¬ Dense (T.domain : Set E)`, Mathlib sets `(LinearPMap.adjoint T).toFun := 0` (`open Classical in if hT : Dense (T.domain : Set E) then ... else 0`) so that the adjoint needs no proof argument in its type, while every theorem about `T†` explicitly carries `(hT : Dense (T.domain : Set E))` (preventing vacuous statements).

4. **Normed duality, annihilators, extension, and biduality (`Mathlib/Analysis/Normed/Module/` & `LinearAlgebra/SesquilinearForm/`):**
   - `StrongDual ℝ E` (`E →L[ℝ] ℝ`), `ContinuousLinearMap.precomp` (`T.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E`), `ContinuousLinearMap.extend` (uniform-continuity extension from a dense subspace to a complete codomain — needs completeness only of `ℝ`!).
   - Dual annihilators and preannihilators via `Submodule.orthogonalBilin` and `topDualPairing ℝ E : StrongDual ℝ E →ₗ[ℝ] E →ₗ[ℝ] ℝ`:
     - For `M : Submodule ℝ E`, its annihilator $M^\perp \le E^*$ is `M.orthogonalBilin (topDualPairing ℝ E).flip : Submodule ℝ (StrongDual ℝ E)`.
     - For `N : Submodule ℝ (StrongDual ℝ E)`, its preannihilator ${}^\perp N \le E$ (which Brezis also writes $N^\perp \subset E$) is `N.orthogonalBilin (topDualPairing ℝ E) : Submodule ℝ E`.
   - Hahn–Banach separation & norm extension: `geometric_hahn_banach_closed_point`, `Submodule.exists_dual_map_eq_bot_of_notMem`, `exists_dual_vector`, `exists_extension_norm_eq`, `ContinuousLinearMap.norm_Inf_of_exists`.
   - Canonical bidual inclusion: `NormedSpace.inclusionInDoubleDual ℝ E : E →L[ℝ] StrongDual ℝ (StrongDual ℝ E)` and isometric `NormedSpace.inclusionInDoubleDualLi`.

5. **Confirmed absent from Mathlib `v4.35.0`:**
   - **No Banach-space adjoint** of a `LinearPMap` (`StrongDual 𝕜 F →ₗ.[𝕜] StrongDual 𝕜 E`).
   - **No Brezis Theorem 2.16** (closedness of $G + L$ vs $G^\perp + L^\perp$).
   - **No Banach-space Proposition 2.17, Corollary 2.18, or unbounded Theorems 2.19–2.21.**
   - **No Brezis Theorem 3.24** ($D(A^*)$ dense in $F^*$ and $A^{**} = A$ on reflexive Banach spaces — not even Hilbert double-adjoint $T^{\dagger\dagger} = \overline{T}$ is in Mathlib `v4.35.0`).
   - **No Brezis Proposition 7.6** (maximal monotone symmetric $\implies$ self-adjoint).

### 2.2 This project's `lean/` (and sibling task `FA-CLOSED-RANGE`)

1. **On `main` / `work/UNBOUNDED-OPERATORS-PLAN` (`lean/AnalysisBase/FunctionalAnalysis/`):**
   - `AnalysisBase.FunctionalAnalysis.Reflexive`: `reflexive_prod`, `reflexive_pi`, `reflexive_of_isClosed` (Brezis Prop. 3.20), `exists_subseq_weakly_tendsto`. Establishes the project's `Spec`-free convention for reflexivity: **`Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)`** (avoiding any custom `ReflexiveSpace` class).
   - `AnalysisBase.FunctionalAnalysis.ReflexiveGeneral`: `reflexive_of_uniformConvexSpace` (Milman–Pettis), `separableSpace_of_separableSpace_strongDual`, `exists_subseq_weakly_tendsto_of_reflexive`.
   - Zero occurrences of `LinearPMap` anywhere in `lean/` currently.

2. **In sibling delegated task `FA-CLOSED-RANGE` (`lean/AnalysisBase/FunctionalAnalysis/ClosedRange.lean`):**
   - Proves **Brezis Corollary 2.11** as `AnalysisBase.FunctionalAnalysis.closed_sum_distance_estimate`: for closed subspaces `G L : Submodule ℝ E` of a Banach space with `IsClosed ((G ⊔ L : Submodule ℝ E) : Set E)`, there exists `C > 0` such that every `z ∈ G ⊔ L` decomposes as `z = g + l` (`g ∈ G`, `l ∈ L`) with `‖g‖ ≤ C * ‖z‖` and `‖l‖ ≤ C * ‖z‖`. **This is the exact quantitative input needed to prove Brezis Theorem 2.16 (G2.2 below)!**
   - Also proves bounded `ker_precomp_eq_orthogonalBilin_range`, `orthogonalBilin_ker_precomp_eq_topologicalClosure_range`, `range_precomp_le_orthogonalBilin_ker`, `closed_range_theorem`, `surjective_iff_adjoint_bounded_below`, and `adjoint_surjective_iff_bounded_below` for `A : E →L[ℝ] F`, using `Submodule.orthogonalBilin` + `topDualPairing ℝ E` — the exact annihilator convention adopted in Section 3 below so bounded and unbounded statements compose seamlessly.

### 2.3 Read-only sibling repositories and `TauCeti`

1. **Read-only MFG siblings (`LpSpaces`, `StationaryMFG`, `WeakStrongMFG`, `LeanForMFG`, `DeGiorgi`, `priceMajidMelihKhaled`):**
   - Searched across all `.lean` files: **zero** occurrences of `LinearPMap`, unbounded adjoints, or closed-range theorems.

2. **`TauCeti` (`v4.35.0` pinned on `main`, plus `v4.36.0-rc2`):**
   - Contains unbounded resolvent/spectrum and Hille–Yosida semigroup generation for `LinearPMap` (`LinearPMap.IsResolventAt`, `LinearPMap.resolvent` in `TauCeti/Topology/Algebra/Module/LinearPMap/Resolvent/Basic.lean`; `TauCeti.Semigroups.hilleYosida_generation_iff` in `TauCeti/Analysis/Semigroups/Generation/HilleYosida/Generation.lean`), Hilbert self-adjointness / Kato–Rellich (`TauCeti/Analysis/InnerProductSpace/LinearPMap/{SelfAdjoint,KatoRellich}.lean`), and **bounded** closed-range a priori estimates (`ContinuousLinearMap.exists_norm_le_mul_norm_of_mem` in `TauCeti/Analysis/Normed/Operator/ClosedRange.lean`; plus bounded `ContinuousLinearMap.isClosed_range_precomp_iff` in `v4.36.0-rc2`'s `Dual/Adjoint.lean`).
   - **Confirmed absent from both `TauCeti v4.35.0` and `v4.36.0-rc2`:** Banach-space `banachAdjoint` for `LinearPMap`, Brezis Theorem 2.16, unbounded Banach Proposition 2.17, Corollary 2.18, Theorems 2.19–2.21, Theorem 3.24, and Proposition 7.6.

---

## 3. Proposed Exact Lean 4 Statements (Compiled Against Pinned Mathlib `v4.35.0`)

### 3.1 Choice of mathematical setting (`plan.md` §14) and `Spec` footprint

- **Setting (`plan.md` §14):** General real normed / Banach spaces `[NormedAddCommGroup E] [NormedSpace ℝ E]` and `[NormedAddCommGroup F] [NormedSpace ℝ F]`, adding `[CompleteSpace E] [CompleteSpace F]` **only** where completeness is mathematically used (Theorems 2.16, 2.19–2.21, and 3.24). No geometry enters, statements mirror Brezis verbatim, and downstream PDE consumers instantiate `E, F` to `Lp ℝ p μ` or `C(Q̄_T, ℝ)` without universe or `RCLike` friction.
- **Unavoidable `Spec` definition (1 total — requires owner approval):**
  - **`banachAdjoint`** (`(E →ₗ.[ℝ] F) → (StrongDual ℝ F →ₗ.[ℝ] StrongDual ℝ E)`), proposed for `lean/AnalysisBase/FunctionalAnalysis/Spec/UnboundedAdjoint.lean` (so `Challenges/AnalysisBase/FunctionalAnalysis/` can import `Spec/` directly under the layering rules).
  - **Why unavoidable:** Mathlib `v4.35.0` defines `LinearPMap.adjoint` **only** when `[InnerProductSpace 𝕜 E] [InnerProductSpace 𝕜 F]`. Every single target result in this plan (Proposition 2.17, Corollary 2.18, unbounded Theorems 2.19–2.21, and Theorem 3.24) states a property of the Banach-space adjoint $A^* : D(A^*) \subset F^* \to E^*$. Without naming `banachAdjoint`, none of these theorems can be stated on `LinearPMap`.
  - **Design & non-vacuity:** Mirrors Mathlib's `LinearPMap.adjoint` verbatim: `domain` is `{v : StrongDual ℝ F | Continuous ((v : F →L[ℝ] ℝ).toLinearMap.comp A.toFun)}` (which needs no density hypothesis!), and `toFun` extends `u ↦ v (A u)` uniquely from `A.domain` to `E` via `ContinuousLinearMap.extend` when `Dense (A.domain : Set E)` and returns `0` otherwise. Every theorem explicitly assumes `(hA : Dense (A.domain : Set E))` (except Remark 18, which doesn't mention `banachAdjoint`), eliminating vacuous junk-value conclusions. Note also that `banachAdjoint` requires **neither** `[CompleteSpace E]` nor `[CompleteSpace F]`, because `ContinuousLinearMap.extend` requires completeness only of the codomain `ℝ`!
- **Zero other new definitions:** Annihilators use Mathlib's `Submodule.orthogonalBilin` + `topDualPairing` (matching `FA-CLOSED-RANGE`), closures use `Submodule.topologicalClosure`, quotient distance uses `Metric.infDist`, and reflexivity uses `Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)` (matching `Reflexive.lean` and `ReflexiveGeneral.lean`).

### 3.2 Readable mathematical summary of the compiled statements (Groups 1–4)

- **Group 1 (Banach adjoint & Proposition 2.17):**
  - `mem_banachAdjoint_domain_iff`: $v \in D(A^*) \iff \exists c \ge 0,\; \forall u \in D(A),\; |\langle v, Au \rangle| \le c \|u\|_E$.
  - `banachAdjoint_apply_eq_and_unique`: If $\overline{D(A)} = E$ and $v \in D(A^*)$, then $\langle A^* v, u \rangle = \langle v, Au \rangle$ on $D(A)$, and $A^* v$ is the unique functional in $E^*$ with this property.
  - `toPMap_banachAdjoint_eq_precomp` (Brezis Remark 16): For $T \in \mathcal{L}(E, F)$ restricted to a dense subspace $p \le E$, $(T|_p)^* = T^*$ globally on $F^*$ and $\|T^*\| = \|T\|$.
  - `mem_banachAdjoint_graph_iff`: $(v, f) \in G(A^*) \iff \forall u \in D(A),\; -\langle f, u \rangle + \langle v, Au \rangle = 0$ (i.e., $\mathcal{I}(G(A^*)) = G(A)^\perp$).
  - `banachAdjoint_isClosed` (**Brezis Proposition 2.17**): If $\overline{D(A)} = E$, then $A^*$ is closed in $F^* \times E^*$.
- **Group 2 (Subspace sum orthogonality, Theorem 2.16, & Corollary 2.18):**
  - `closed_subspace_sup_inf_orthogonal` (**Brezis Proposition 2.14 & Corollary 2.15**): For closed $G, L \le E$, $G \cap L = (G^\perp + L^\perp)^\perp$, $G^\perp \cap L^\perp = (G + L)^\perp$, $G^\perp + L^\perp \le (G \cap L)^\perp$, and $(G^\perp \cap L^\perp)^\perp = \overline{G + L}$.
  - `isClosed_sup_iff_orthogonal` (**Brezis Theorem 2.16**): For closed $G, L \le E$ in a Banach space, $G + L$ closed $\iff G^\perp + L^\perp$ closed $\iff G + L = (G^\perp \cap L^\perp)^\perp \iff G^\perp + L^\perp = (G \cap L)^\perp$.
  - `banachAdjoint_ker_and_range_le_orthogonal`: For any densely defined $A$ (even unclosed), $N(A^*) = R(A)^\perp$, $R(A^*) \le N(A)^\perp$, and $N(A^*)^\perp = \overline{R(A)}$.
  - `closed_ker_and_range_orthogonal` (**Brezis Corollary 2.18**): If $A$ is densely defined and closed, then also $N(A) = R(A^*)^\perp$ alongside (ii)–(iv).
- **Group 3 (Unbounded Closed Range Theorems 2.19–2.21):**
  - `unbounded_closed_range_theorem` (**Brezis Theorem 2.19**): For densely defined closed $A$ between Banach spaces, $R(A)$ closed $\iff R(A^*)$ closed $\iff R(A) = N(A^*)^\perp \iff R(A^*) = N(A)^\perp$.
  - `unbounded_isClosed_range_iff_infDist_le` (**Brezis Remark 18**): For closed $A$ between Banach spaces, $R(A)$ is closed iff $\exists C > 0,\; \forall u \in D(A),\; \operatorname{dist}(u, N(A)) \le C \|Au\|$.
  - `unbounded_surjective_iff_banachAdjoint_bounded_below` (**Brezis Theorem 2.20**): $R(A) = F \iff (\exists C > 0,\; \forall v \in D(A^*),\; \|v\| \le C \|A^* v\|) \iff (N(A^*) = \{0\} \land R(A^*) \text{ closed})$.
  - `unbounded_banachAdjoint_surjective_iff_bounded_below` (**Brezis Theorem 2.21**): $R(A^*) = E^* \iff (\exists C > 0,\; \forall u \in D(A),\; \|u\| \le C \|Au\|) \iff (N(A) = \{0\} \land R(A) \text{ closed})$.
- **Group 4 (Reflexive biduality, Theorem 3.24):**
  - `banachAdjoint_domain_dense_of_reflexive` (**Brezis Remark 15 / Theorem 3.24(1)**): If $A$ is densely defined and closed and $F$ is reflexive, $D(A^*)$ is norm-dense in $F^*$.
  - `banachAdjoint_bidual_graph_eq`: Under reflexivity of $E$ and $F$, $G(A^{**}) = (J_E \times J_F)(G(A))$.
  - `banachAdjoint_bidual_eq` (**Brezis Theorem 3.24**): For densely defined closed $A$ between reflexive Banach spaces, $D(A^*)$ is dense in $F^*$, $u \in D(A) \iff J_E u \in D(A^{**})$, and $A^{**}(J_E u) = J_F(Au)$.

### 3.3 Exact Lean 4 code (compiled cleanly with `linter.mathlibStandardSet = true`)

All definitions (with **zero `sorry`s** in `banachAdjoint` and its helpers) and all 16 theorem statements across Groups 1–4 below were compiled in an out-of-repo scratch file against pinned Mathlib `v4.35.0` via `lake env lean`, exiting with code `0` and zero style/linter warnings:

```lean
import Mathlib

set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option maxSynthPendingDepth 3

open Set Filter Topology
open scoped NNReal

namespace AnalysisBase.FunctionalAnalysis

noncomputable section

/-! ## Proposed `Spec` definition: `banachAdjoint` (requires owner approval) -/

/-- Auxiliary domain submodule `D(A*) ⊆ F*` of the Banach adjoint of `A : E →ₗ.[ℝ] F`, consisting
of continuous linear functionals `v ∈ F*` for which `u ↦ v (A u)` is continuous on `D(A)`. -/
def banachAdjointDomain {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →ₗ.[ℝ] F) :
    Submodule ℝ (StrongDual ℝ F) where
  carrier := {v : StrongDual ℝ F | Continuous ((v : F →L[ℝ] ℝ).toLinearMap.comp A.toFun)}
  zero_mem' := by
    change Continuous ((0 : F →L[ℝ] ℝ).toLinearMap.comp A.toFun)
    rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.zero_comp]
    exact continuous_zero
  add_mem' {v₁ v₂} hv₁ hv₂ := by
    change Continuous (((v₁ + v₂ : StrongDual ℝ F) : F →L[ℝ] ℝ).toLinearMap.comp A.toFun)
    have hcomp :
        (((v₁ + v₂ : StrongDual ℝ F) : F →L[ℝ] ℝ).toLinearMap.comp A.toFun : A.domain → ℝ) =
          (fun u => v₁ (A u) + v₂ (A u)) := rfl
    rw [hcomp]
    exact hv₁.add hv₂
  smul_mem' c {v} hv := by
    change Continuous (((c • v : StrongDual ℝ F) : F →L[ℝ] ℝ).toLinearMap.comp A.toFun)
    have hcomp :
        (((c • v : StrongDual ℝ F) : F →L[ℝ] ℝ).toLinearMap.comp A.toFun : A.domain → ℝ) =
          (fun u => c * v (A u)) := rfl
    rw [hcomp]
    exact continuous_const.mul hv

/-- Auxiliary continuous linear functional `u ↦ v (A u)` on `A.domain` for `v ∈ D(A*)`. -/
def banachAdjointDomainMkCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →ₗ.[ℝ] F)
    (v : banachAdjointDomain A) : StrongDual ℝ A.domain :=
  ⟨(v.1 : F →L[ℝ] ℝ).toLinearMap.comp A.toFun, v.2⟩

/-- Unique continuous linear extension of `u ↦ v (A u)` from `A.domain` to `E`. -/
def banachAdjointExtend {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →ₗ.[ℝ] F)
    (v : banachAdjointDomain A) : StrongDual ℝ E :=
  (banachAdjointDomainMkCLM A v).extend (Submodule.subtypeL A.domain)

private theorem banachAdjointExtend_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E →ₗ.[ℝ] F}
    (hA : Dense (A.domain : Set E)) (v : banachAdjointDomain A) (u : A.domain) :
    banachAdjointExtend A v (u : E) = v.1 (A u) :=
  ContinuousLinearMap.extend_eq (banachAdjointDomainMkCLM A v) hA.denseRange_val
    isUniformEmbedding_subtype_val.isUniformInducing u

private theorem strongDual_eq_of_dense {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Submodule ℝ E} (hS : Dense (S : Set E)) {f g : StrongDual ℝ E}
    (hfg : ∀ u : S, f (u : E) = g (u : E)) : f = g := by
  ext x
  have hclosed : IsClosed {z : E | f z = g z} := isClosed_eq f.continuous g.continuous
  have hsub : (S : Set E) ⊆ {z : E | f z = g z} := fun z hz => hfg ⟨z, hz⟩
  have huniv : closure (S : Set E) ⊆ {z : E | f z = g z} := hclosed.closure_subset_iff.mpr hsub
  exact huniv (by simp [hS.closure_eq])

/-- Auxiliary linear map `D(A*) →ₗ[ℝ] E*` when `A` is densely defined. -/
def banachAdjointAux {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →ₗ.[ℝ] F)
    (hA : Dense (A.domain : Set E)) : banachAdjointDomain A →ₗ[ℝ] StrongDual ℝ E where
  toFun := banachAdjointExtend A
  map_add' v₁ v₂ :=
    strongDual_eq_of_dense hA fun u => by
      simp [banachAdjointExtend_apply hA]
  map_smul' c v :=
    strongDual_eq_of_dense hA fun u => by
      simp [banachAdjointExtend_apply hA, smul_eq_mul]

/-- **Proposed `Spec` definition (requires owner approval):** The Banach-space adjoint
`A* : D(A*) ⊆ F* → E*` of a partially defined linear operator `A : E →ₗ.[ℝ] F`, defined as a
`LinearPMap` `StrongDual ℝ F →ₗ.[ℝ] StrongDual ℝ E` (Brezis, §2.6, pp. 43–44). When `A.domain` is
not dense in `E`, `toFun` takes the junk value `0`, matching `LinearPMap.adjoint` in Mathlib; all
theorems explicitly assume `Dense (A.domain : Set E)`. -/
def banachAdjoint {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →ₗ.[ℝ] F) :
    StrongDual ℝ F →ₗ.[ℝ] StrongDual ℝ E where
  domain := banachAdjointDomain A
  toFun := open Classical in if hA : Dense (A.domain : Set E) then banachAdjointAux A hA else 0

/-! ## Group 1 (`AnalysisBase/FunctionalAnalysis`): Banach adjoint & Brezis Proposition 2.17 -/

/-- **G1.1 (Domain characterization, Brezis §2.6, p. 43).** A functional `v ∈ F*` belongs to
`D(A*)` if and only if there exists `c ≥ 0` such that `|v (A u)| ≤ c * ‖u‖` for all `u ∈ D(A)`. -/
theorem mem_banachAdjoint_domain_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →ₗ.[ℝ] F) (v : StrongDual ℝ F) :
    v ∈ (banachAdjoint A).domain ↔ ∃ c ≥ 0, ∀ u : A.domain, |v (A u)| ≤ c * ‖(u : E)‖ := by
  sorry

/-- **G1.2 (Fundamental duality relation & uniqueness, Brezis §2.6, p. 44).** If `D(A)` is dense in
`E`, then `(A* v) u = v (A u)` for all `u ∈ D(A)` and `v ∈ D(A*)`, and `A* v` is the unique element
of `E*` with this property. -/
theorem banachAdjoint_apply_eq_and_unique {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E →ₗ.[ℝ] F}
    (hA : Dense (A.domain : Set E)) (v : (banachAdjoint A).domain) :
    (∀ u : A.domain, banachAdjoint A v (u : E) = (v : StrongDual ℝ F) (A u)) ∧
      ∀ f : StrongDual ℝ E,
        (∀ u : A.domain, f (u : E) = (v : StrongDual ℝ F) (A u)) →
          f = banachAdjoint A v := by
  sorry

/-- **G1.3 (Compatibility with bounded operators, Brezis Remark 16, pp. 44–45).** Restricting a
bounded operator `T : E →L[ℝ] F` to a dense submodule `p ≤ E` (in particular `p = ⊤`) gives a
`LinearPMap` whose Banach adjoint coincides with `T.precomp ℝ` on all of `F*`, and has the same
operator norm `‖T.precomp ℝ‖ = ‖T‖`. -/
theorem toPMap_banachAdjoint_eq_precomp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) {p : Submodule ℝ E}
    (hp : Dense (p : Set E)) :
    banachAdjoint (T.toLinearMap.toPMap p) =
      (T.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).toLinearMap.toPMap ⊤ ∧
      ‖(T.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E)‖ = ‖T‖ := by
  sorry

/-- **G1.4 (Graph annihilator identity `I[G(A*)] = G(A)^⊥`, Brezis §2.6, p. 45).** For a densely
defined `A : E →ₗ.[ℝ] F`, `(v, f) ∈ G(A*)` iff `-f u + v (A u) = 0` for all `u ∈ D(A)`. -/
theorem mem_banachAdjoint_graph_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E →ₗ.[ℝ] F}
    (hA : Dense (A.domain : Set E)) (v : StrongDual ℝ F) (f : StrongDual ℝ E) :
    (v, f) ∈ (banachAdjoint A).graph ↔ ∀ u : A.domain, -f (u : E) + v (A u) = 0 := by
  sorry

/-- **G1.5 (Brezis Proposition 2.17, p. 45).** If `A : E →ₗ.[ℝ] F` is densely defined, then its
Banach adjoint `banachAdjoint A` is a closed operator (`G(A*)` is closed in `F* × E*`). -/
theorem banachAdjoint_isClosed {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E →ₗ.[ℝ] F}
    (hA : Dense (A.domain : Set E)) :
    (banachAdjoint A).IsClosed := by
  sorry

/-! ## Group 2 (`AnalysisBase/FunctionalAnalysis`): Subspace sum orthogonality & Corollary 2.18 -/

/-- **G2.1 (Brezis Proposition 2.14 & Corollary 2.15, pp. 40–41).** Orthogonality formulas for the
sum and intersection of two closed subspaces `G, L` of a real normed space `E`. -/
theorem closed_subspace_sup_inf_orthogonal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G L : Submodule ℝ E) (hG : IsClosed (G : Set E)) (hL : IsClosed (L : Set E)) :
    G ⊓ L =
      (G.orthogonalBilin (topDualPairing ℝ E).flip ⊔
        L.orthogonalBilin (topDualPairing ℝ E).flip).orthogonalBilin (topDualPairing ℝ E) ∧
    G.orthogonalBilin (topDualPairing ℝ E).flip ⊓
        L.orthogonalBilin (topDualPairing ℝ E).flip =
      (G ⊔ L).orthogonalBilin (topDualPairing ℝ E).flip ∧
    G.orthogonalBilin (topDualPairing ℝ E).flip ⊔
        L.orthogonalBilin (topDualPairing ℝ E).flip ≤
      (G ⊓ L).orthogonalBilin (topDualPairing ℝ E).flip ∧
    (G.orthogonalBilin (topDualPairing ℝ E).flip ⊓
        L.orthogonalBilin (topDualPairing ℝ E).flip).orthogonalBilin (topDualPairing ℝ E) =
      (G ⊔ L).topologicalClosure := by
  sorry

/-- **G2.2 (Brezis Theorem 2.16, p. 41).** For closed subspaces `G, L` of a real Banach space `E`,
closedness of `G + L` in `E`, closedness of `G^⊥ + L^⊥` in `E*`, `G + L = (G^⊥ ∩ L^⊥)^⊥`, and
`G^⊥ + L^⊥ = (G ∩ L)^⊥` are equivalent. -/
theorem isClosed_sup_iff_orthogonal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (G L : Submodule ℝ E)
    (hG : IsClosed (G : Set E)) (hL : IsClosed (L : Set E)) :
    (IsClosed ((G ⊔ L : Submodule ℝ E) : Set E) ↔
      IsClosed
        (((G.orthogonalBilin (topDualPairing ℝ E).flip ⊔
          L.orthogonalBilin (topDualPairing ℝ E).flip :
            Submodule ℝ (StrongDual ℝ E)) : Set (StrongDual ℝ E)))) ∧
    (IsClosed ((G ⊔ L : Submodule ℝ E) : Set E) ↔
      G ⊔ L =
        (G.orthogonalBilin (topDualPairing ℝ E).flip ⊓
          L.orthogonalBilin (topDualPairing ℝ E).flip).orthogonalBilin (topDualPairing ℝ E)) ∧
    (IsClosed ((G ⊔ L : Submodule ℝ E) : Set E) ↔
      G.orthogonalBilin (topDualPairing ℝ E).flip ⊔
          L.orthogonalBilin (topDualPairing ℝ E).flip =
        (G ⊓ L).orthogonalBilin (topDualPairing ℝ E).flip) := by
  sorry

/-- **G2.3 (Unconditional kernel/range orthogonality, Brezis Corollary 2.18(ii)–(iv), p. 45).**
For any densely defined `A : E →ₗ.[ℝ] F` (without assuming `A` is closed or `E, F` are complete),
`N(A*) = R(A)^⊥`, `R(A*) ≤ N(A)^⊥`, and `N(A*)^⊥ = closure R(A)`. -/
theorem banachAdjoint_ker_and_range_le_orthogonal {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E →ₗ.[ℝ] F} (hA : Dense (A.domain : Set E)) :
    (banachAdjoint A).ker =
      A.toFun.range.orthogonalBilin (topDualPairing ℝ F).flip ∧
    (banachAdjoint A).toFun.range ≤
      A.ker.orthogonalBilin (topDualPairing ℝ E).flip ∧
    ((banachAdjoint A).ker).orthogonalBilin (topDualPairing ℝ F) =
      A.toFun.range.topologicalClosure := by
  sorry

/-- **G2.4 (Brezis Corollary 2.18, p. 45).** For a densely defined closed operator `A : E →ₗ.[ℝ] F`
between real normed spaces, all four kernel-range orthogonality identities hold:
(i) `N(A) = R(A*)^⊥`, (ii) `N(A*) = R(A)^⊥`, (iii) `R(A*) ≤ N(A)^⊥`, and
(iv) `N(A*)^⊥ = closure R(A)`. -/
theorem closed_ker_and_range_orthogonal {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E →ₗ.[ℝ] F} (hA_dense : Dense (A.domain : Set E)) (hA_closed : A.IsClosed) :
    A.ker =
      (banachAdjoint A).toFun.range.orthogonalBilin (topDualPairing ℝ E) ∧
    (banachAdjoint A).ker =
      A.toFun.range.orthogonalBilin (topDualPairing ℝ F).flip ∧
    (banachAdjoint A).toFun.range ≤
      A.ker.orthogonalBilin (topDualPairing ℝ E).flip ∧
    ((banachAdjoint A).ker).orthogonalBilin (topDualPairing ℝ F) =
      A.toFun.range.topologicalClosure := by
  sorry

/-! ## Group 3 (`AnalysisBase/FunctionalAnalysis`): Unbounded Theorems 2.19–2.21 -/

/-- **G3.1 (Unbounded Closed Range Theorem, Brezis Theorem 2.19, p. 46).** Let `E` and `F` be real
Banach spaces and `A : E →ₗ.[ℝ] F` be densely defined and closed. Then closedness of `R(A)` in `F`,
closedness of `R(A*)` in `E*`, `R(A) = N(A*)^⊥`, and `R(A*) = N(A)^⊥` are equivalent. -/
theorem unbounded_closed_range_theorem {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : E →ₗ.[ℝ] F} (hA_dense : Dense (A.domain : Set E)) (hA_closed : A.IsClosed) :
    (IsClosed (A.toFun.range : Set F) ↔
      IsClosed ((banachAdjoint A).toFun.range : Set (StrongDual ℝ E))) ∧
    (IsClosed (A.toFun.range : Set F) ↔
      A.toFun.range = ((banachAdjoint A).ker).orthogonalBilin (topDualPairing ℝ F)) ∧
    (IsClosed (A.toFun.range : Set F) ↔
      (banachAdjoint A).toFun.range = A.ker.orthogonalBilin (topDualPairing ℝ E).flip) := by
  sorry

/-- **G3.2 (Closed range via quotient distance, Brezis Remark 18 / Exercise 2.14, p. 47).** For a
closed operator `A : E →ₗ.[ℝ] F` between real Banach spaces, `R(A)` is closed in `F` if and only if
there exists `C > 0` such that `dist(u, N(A)) ≤ C * ‖A u‖` for all `u ∈ D(A)`. -/
theorem unbounded_isClosed_range_iff_infDist_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : E →ₗ.[ℝ] F} (hA_closed : A.IsClosed) :
    IsClosed (A.toFun.range : Set F) ↔
      ∃ C > 0, ∀ u : A.domain, Metric.infDist (u : E) (A.ker : Set E) ≤ C * ‖A u‖ := by
  sorry

/-- **G3.3 (Unbounded surjectivity criterion, Brezis Theorem 2.20, p. 47).** For a densely defined
closed operator `A : E →ₗ.[ℝ] F` between real Banach spaces, `R(A) = F`, boundedness below of `A*`
on `D(A*)`, and `N(A*) = {0} ∧ R(A*)` closed are equivalent. -/
theorem unbounded_surjective_iff_banachAdjoint_bounded_below {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : E →ₗ.[ℝ] F} (hA_dense : Dense (A.domain : Set E)) (hA_closed : A.IsClosed) :
    (Function.Surjective A ↔
      ∃ C > 0, ∀ v : (banachAdjoint A).domain,
        ‖(v : StrongDual ℝ F)‖ ≤ C * ‖banachAdjoint A v‖) ∧
    (Function.Surjective A ↔
      (banachAdjoint A).ker = ⊥ ∧
        IsClosed ((banachAdjoint A).toFun.range : Set (StrongDual ℝ E))) := by
  sorry

/-- **G3.4 (Unbounded adjoint surjectivity criterion, Brezis Theorem 2.21, pp. 47–48).** For a
densely defined closed operator `A : E →ₗ.[ℝ] F` between real Banach spaces, `R(A*) = E*`,
boundedness below of `A` on `D(A)`, and `N(A) = {0} ∧ R(A)` closed are equivalent. -/
theorem unbounded_banachAdjoint_surjective_iff_bounded_below {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : E →ₗ.[ℝ] F} (hA_dense : Dense (A.domain : Set E)) (hA_closed : A.IsClosed) :
    (Function.Surjective (banachAdjoint A) ↔
      ∃ C > 0, ∀ u : A.domain, ‖(u : E)‖ ≤ C * ‖A u‖) ∧
    (Function.Surjective (banachAdjoint A) ↔
      A.ker = ⊥ ∧ IsClosed (A.toFun.range : Set F)) := by
  sorry

/-! ## Group 4 (`AnalysisBase/FunctionalAnalysis`): Reflexive bidual (Brezis Theorem 3.24) -/

/-- **G4.1 (Adjoint domain density for reflexive codomain, Brezis Remark 15 / Theorem 3.24(1),
pp. 44, 72).** If `A : E →ₗ.[ℝ] F` is densely defined and closed and `F` is reflexive, then
`D(A*)` is norm-dense in `F*`. -/
theorem banachAdjoint_domain_dense_of_reflexive {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E →ₗ.[ℝ] F} (hA_dense : Dense (A.domain : Set E)) (hA_closed : A.IsClosed)
    (hF : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ F)) :
    Dense ((banachAdjoint A).domain : Set (StrongDual ℝ F)) := by
  sorry

/-- **G4.2 (Double adjoint graph identity, Brezis Theorem 3.24 proof, p. 72).** If `E` and `F` are
reflexive real normed spaces and `A : E →ₗ.[ℝ] F` is densely defined and closed, then `G(A**)` is
the image of `G(A)` under `J_E × J_F`. -/
theorem banachAdjoint_bidual_graph_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E →ₗ.[ℝ] F} (hA_dense : Dense (A.domain : Set E)) (hA_closed : A.IsClosed)
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hF : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ F)) :
    (banachAdjoint (banachAdjoint A)).graph =
      A.graph.map
        (((NormedSpace.inclusionInDoubleDual ℝ E).prodMap
          (NormedSpace.inclusionInDoubleDual ℝ F)).toLinearMap) := by
  sorry

/-- **G4.3 (Brezis Theorem 3.24, p. 72).** Let `E` and `F` be reflexive real Banach spaces and let
`A : E →ₗ.[ℝ] F` be densely defined and closed. Then `D(A*)` is dense in `F*`, `u ∈ D(A)` iff
`J_E u ∈ D(A**)` for every `u : E`, and `A** (J_E u) = J_F (A u)` for every `u ∈ D(A)`. -/
theorem banachAdjoint_bidual_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : E →ₗ.[ℝ] F} (hA_dense : Dense (A.domain : Set E)) (hA_closed : A.IsClosed)
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hF : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ F)) :
    Dense ((banachAdjoint A).domain : Set (StrongDual ℝ F)) ∧
    (∀ u : E,
      u ∈ A.domain ↔
        NormedSpace.inclusionInDoubleDual ℝ E u ∈ (banachAdjoint (banachAdjoint A)).domain) ∧
    (∀ (u : A.domain) (u'' : (banachAdjoint (banachAdjoint A)).domain),
      (u'' : StrongDual ℝ (StrongDual ℝ E)) = NormedSpace.inclusionInDoubleDual ℝ E (u : E) →
        banachAdjoint (banachAdjoint A) u'' = NormedSpace.inclusionInDoubleDual ℝ F (A u)) := by
  sorry

end

end AnalysisBase.FunctionalAnalysis
```

---

## 4. Deliverable Groups (2–6 Results Each, Smallest Useful First)

Every group contains 3–5 results, respects the ~1,000-line module ceiling, and maps to a chapter in `book/structure.toml`:

| Group | Chapter (`book/structure.toml`) | Proposed Library Module(s) | Results (count) | Prerequisites & Proof Strategy |
|---|---|---|---|---|
| **Group 1** | `AnalysisBase/FunctionalAnalysis` (*"Functional analysis"*) | `Spec/UnboundedAdjoint.lean` + `UnboundedAdjoint.lean` | **5 results:** G1.1 (`mem_banachAdjoint_domain_iff`), G1.2 (`banachAdjoint_apply_eq_and_unique`), G1.3 (`toPMap_banachAdjoint_eq_precomp`, Remark 16), G1.4 (`mem_banachAdjoint_graph_iff`), G1.5 (`banachAdjoint_isClosed`, **Brezis Prop. 2.17**) | **Zero prerequisites beyond Mathlib `v4.35.0`!** Once the owner approves `banachAdjoint` in `Spec/UnboundedAdjoint.lean`, G1.5 follows immediately from G1.4 because $G(A^*) = \bigcap_{u \in D(A)} \ker((v, f) \mapsto -f(u) + v(Au))$ is an intersection of closed hyperplanes in $F^* \times E^*$. |
| **Group 2** | `AnalysisBase/FunctionalAnalysis` (*"Functional analysis"*) | `SubspaceOrthogonal.lean` + `UnboundedAdjoint.lean` | **4 results:** G2.1 (`closed_subspace_sup_inf_orthogonal`, **Brezis Prop. 2.14 & Cor. 2.15**), G2.2 (`isClosed_sup_iff_orthogonal`, **Brezis Thm. 2.16**), G2.3 (`banachAdjoint_ker_and_range_le_orthogonal`), G2.4 (`closed_ker_and_range_orthogonal`, **Brezis Cor. 2.18**) | **Depends on Group 1 + `FA-CLOSED-RANGE`'s `closed_sum_distance_estimate` (Cor. 2.11).** G2.1 uses Hahn–Banach (`geometric_hahn_banach_closed_point`). G2.2 uses `closed_sum_distance_estimate` + `exists_extension_norm_eq` for $(\implies)$ and dual-ball distance bounds for $(\Longleftarrow)$. G2.4(i) separates $(u_0, 0) \notin G(A)$ from the closed subspace $G(A) \le E \times F$. |
| **Group 3** | `AnalysisBase/FunctionalAnalysis` (*"Functional analysis"*) | `UnboundedClosedRange.lean` | **4 results:** G3.1 (`unbounded_closed_range_theorem`, **Brezis Thm. 2.19**), G3.2 (`unbounded_isClosed_range_iff_infDist_le`, **Remark 18**), G3.3 (`unbounded_surjective_iff_banachAdjoint_bounded_below`, **Brezis Thm. 2.20**), G3.4 (`unbounded_banachAdjoint_surjective_iff_bounded_below`, **Brezis Thm. 2.21**) | **Depends on Groups 1–2.** Applying G2.2 (Theorem 2.16) in the product Banach space $E \times F$ to the closed subspaces $G = G(A)$ and $L = E \times \{0\}$ (where $G + L = E \times R(A)$ and $G^\perp + L^\perp \simeq F^* \times R(A^*)$ via G1.4) yields Theorem 2.19 in ~40 lines! G3.2 uses the Open Mapping Theorem on the graph-norm quotient `(D(A), ‖·‖_G) ⧸ N(A) → R(A)`; G3.3–G3.4 combine G3.1, G3.2 (applied to $A$ and to the closed operator $A^*$), and G2.4. Note: `toPMap_banachAdjoint_eq_precomp` (G1.3) also recovers `FA-CLOSED-RANGE`'s bounded Theorems 2.19–2.21 as 3-line corollaries if desired. |
| **Group 4** | `AnalysisBase/FunctionalAnalysis` (*"Functional analysis"*) | `UnboundedReflexive.lean` | **3 results:** G4.1 (`banachAdjoint_domain_dense_of_reflexive`, **Remark 15 / Thm. 3.24(1)**), G4.2 (`banachAdjoint_bidual_graph_eq`), G4.3 (`banachAdjoint_bidual_eq`, **Brezis Thm. 3.24**) | **Depends on Group 1 + `Reflexive.lean`.** G4.1 separates $h \in F^{**}$ vanishing on $D(A^*)$ by pulling back $h = J_F y$, noticing $(0, y) \in G(A)$ because $G(A)$ is closed and orthogonal to $\mathcal{I}(G(A^*))$ (Hahn–Banach on $E \times F$), hence $y = A(0) = 0$. G4.2–G4.3 apply G1.4 twice on $(F^* \times E^*)$ using `reflexive_prod`. |
| **Group 5** *(optional downstream Hilbert/monotone bridge)* | `AnalysisBase/Monotone` (*"Monotone operators"*) | `HilbertSelfAdjoint.lean` | **3 results:** (1) Riesz–Fréchet bridge `(InnerProductSpace.toDual ℝ E).symm ∘ banachAdjoint A ∘ (InnerProductSpace.toDual ℝ F) = LinearPMap.adjoint A`; (2) Hilbert `LinearPMap.adjoint` specialization of Theorems 2.19–2.21; (3) **Brezis Proposition 7.6** (`isSelfAdjoint_of_maximalMonotone_of_isFormalAdjoint`, `Brezis2011-classified.csv` row 138) | **Depends on Groups 1 & 3 (or `TauCeti`'s `LinearPMap` resolvent API).** Connects `banachAdjoint` to Mathlib's `LinearPMap.adjoint` (`T†`) on real Hilbert spaces and proves Proposition 7.6 (by surjectivity of $I + A$ and symmetry: for $v \in D(A^*)$, solve $u + Au = v + A^* v$, deduce $\langle v - u, x + Ax \rangle = 0$ for all $x \in D(A)$, hence $v = u \in D(A)$), unblocking Brezis Theorem 7.7 and parabolic Theorems 10.1–10.2 (`GPS2015`, `GPS2016`). |

---

## 5. Imprecisions and Subtle Points in the Sources (For Owner Review)

1. **Typo in the statement of Brezis Theorem 2.21 (`brezisFunctionalAnalysisSobolev2010`, §2.7, printed p. 47):**
   - Brezis writes: *"Let $E$ and $F$ be two Banach spaces and let $A : D(A) \subset F$ be an unbounded linear operator that is densely defined and closed."* The domain/codomain arrow $E \to$ is omitted; the intended signature is $A : D(A) \subset E \to F$, as confirmed immediately by conclusion (a) $R(A^*) = E^*$ and (b) $\|u\| \le C \|Au\|\;\forall u \in D(A)$ on pp. 47–48. G3.4 above uses `(A : E →ₗ.[ℝ] F)`.

2. **Sign of the constant $C$ in Brezis Theorems 2.20(b), 2.21(b), and Remark 18 (pp. 47–48):**
   - Brezis writes *"there is a constant $C$ such that $\|v\| \le C \|A^* v\|\;\forall v \in D(A^*)$"* (and similarly $\|u\| \le C \|Au\|$, $\operatorname{dist}(u, N(A)) \le C \|Au\|$) without writing $C \ge 0$ or $C > 0$. Because norms are nonnegative, `∃ C : ℝ` and `∃ C > 0` are mathematically equivalent (replacing $C$ by $\max(C, 1)$). G3.2–G3.4 write `∃ C > 0` to match `FA-CLOSED-RANGE` (`surjective_iff_adjoint_bounded_below`, `adjoint_surjective_iff_bounded_below`).

3. **Completeness hypotheses in Brezis Section 2.6 vs Proposition 2.17 and Corollary 2.18 (pp. 43–45):**
   - Section 2.6 opens by assuming globally that $E$ and $F$ are Banach spaces, and on p. 43 justifies the extension of $u \mapsto \langle v, Au \rangle$ from $D(A)$ to $E$ *"by Hahn–Banach (Theorem 1.7)"* before Remark 14 notes that uniform continuity suffices because $\mathbb{R}$ is complete. In Lean, neither `banachAdjoint`, **Proposition 2.17** (G1.5), nor **Corollary 2.18** (G2.4) requires `[CompleteSpace E]` or `[CompleteSpace F]`! Completeness first enters in **Theorem 2.16** and **Theorems 2.19–2.21** (via Baire category / Open Mapping). Omitting `[CompleteSpace E] [CompleteSpace F]` in Groups 1–2 (except G2.2) strictly strengthens reuse at zero proof cost; if the owner prefers exact textbook parity with `[CompleteSpace E] [CompleteSpace F]` on all challenges, those two typeclass brackets can be added directly.

4. **Sharpness of `A.IsClosed` across the four parts of Brezis Corollary 2.18 (p. 45):**
   - Brezis states Corollary 2.18 under the blanket hypotheses that $A$ is densely defined **and closed**. In fact, parts (ii) $N(A^*) = R(A)^\perp$, (iii) $R(A^*) \subset N(A)^\perp$, and (iv) $N(A^*)^\perp = \overline{R(A)}$ hold for **any** densely defined operator without `A.IsClosed` (captured separately in helper G2.3), whereas **part (i) $N(A) = R(A^*)^\perp$ is false without `A.IsClosed`** (counterexample: on an infinite-dimensional Banach space $E$, pick a discontinuous linear functional $\varphi : E \to \mathbb{R}$ and $y_0 \ne 0 \in F$, and set $Au = \varphi(u) y_0$ with $D(A) = E$; then $D(A^*) = \ker(\cdot(y_0))$ gives $R(A^*) = \{0\}$, so $R(A^*)^\perp = E \ne \ker \varphi = N(A)$).

5. **Reflexivity of $E$ in Part 1 of Brezis Theorem 3.24 and implicit bidual identifications $J_E, J_F$ (p. 72):**
   - Theorem 3.24 assumes both $E$ and $F$ are reflexive Banach spaces and concludes: (1) $D(A^*)$ is dense in $F^*$ (so $A^{**}$ is well-defined), and (2) *"viewed as an unbounded operator from $E$ into $F$, we have $A^{**} = A$."*
   - First, conclusion (1) requires **only** reflexivity of the codomain $F$ (plus `Dense A.domain` and `A.IsClosed`), not reflexivity of $E$ — matching Brezis's own Remark 15 on p. 44; G4.1 records this sharper form, while G4.3 keeps both `hE` and `hF` to match Theorem 3.24.
   - Second, in type theory `StrongDual ℝ (StrongDual ℝ E)` is not definitionally equal to `E`, so *"viewed as an unbounded operator from $E$ into $F$"* must be expressed through `NormedSpace.inclusionInDoubleDual ℝ E` ($J_E$) and `NormedSpace.inclusionInDoubleDual ℝ F` ($J_F$), either via the product-map graph equality `G4.2` or the explicit domain-and-value conjunction `G4.3`.

6. **Overloaded $\perp$ notation in Brezis §§1.4 and 2.5–2.7 (pp. 8–9, 40–47):**
   - Brezis uses the same superscript $^\perp$ both for the dual annihilator $M^\perp \subset E^*$ of $M \subset E$ and for the **preannihilator in $E$** $N^\perp = \{x \in E : \langle f, x \rangle = 0\;\forall f \in N\} \subset E$ of $N \subset E^*$ (rather than the annihilator of $N$ in $E^{**}$, which differs when $E$ is not reflexive!). In Section 3 above, `M.orthogonalBilin (topDualPairing ℝ E).flip` ($M^\perp \le E^*$) and `N.orthogonalBilin (topDualPairing ℝ E)` (${}^\perp N \le E$) distinguish the two unambiguously and match `FA-CLOSED-RANGE`.
