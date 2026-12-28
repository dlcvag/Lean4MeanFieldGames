# Plan for the Hölder Spaces Chapter (`AnalysisBase/Holder`)

This document plans the Hölder spaces chapter (`AnalysisBase/Holder` in `book/structure.toml`, Part I: Analysis Base) for Lean4MFG. Following `plan.md` §14, we use Mathlib's `HolderWith`, `HolderOnWith`, `eHolderNorm`, `nnHolderNorm`, `MemHolder`, `ContDiffOn`, and `BoundedContinuousFunction` directly wherever possible, avoiding custom bundled Banach space types unless unavoidable, and choosing general pseudometric/normed settings for metric-only theorems and explicit Euclidean, periodic (`PeriodicOnUnitCube`), or cylinder (`TimeSpaceCylinder`) settings when derivatives or PDE scaling enter.

---

## 1. What the Papers and Foundational Sources Need

### 1.1 Foundational Textbook: Evans (`evansPartialDifferentialEquations2010`)
From L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010 (`literature/books/foundations/Evans2010.pdf`, citekey `evansPartialDifferentialEquations2010`):

1. **Section 5.1, Definitions (i)–(iv) and Theorem 1 (printed pp. 254–255, PDF pp. 269–270):**
   - Pointwise $\gamma$-Hölder continuity ($0 < \gamma \le 1$): $|u(x) - u(y)| \le C |x - y|^\gamma$.
   - Supremum norm $\|u\|_{C(\bar U)} := \sup_{x \in U} |u(x)|$, $\gamma$-Hölder seminorm $[u]_{C^{0,\gamma}(\bar U)} := \sup_{x \ne y \in U} \frac{|u(x) - u(y)|}{|x - y|^\gamma}$, and full norm $\|u\|_{C^{0,\gamma}(\bar U)} := \|u\|_{C(\bar U)} + [u]_{C^{0,\gamma}(\bar U)}$.
   - Higher-order Hölder spaces $C^{k,\gamma}(\bar U)$ with norm $\|u\|_{C^{k,\gamma}(\bar U)} := \sum_{|\alpha| \le k} \|D^\alpha u\|_{C(\bar U)} + \sum_{|\alpha| = k} [D^\alpha u]_{C^{0,\gamma}(\bar U)}$.
   - **Theorem 1 (Section 5.1, p. 255):** $C^{k,\gamma}(\bar U)$ is a Banach space (in particular, pointwise/uniform limits of sequences with uniformly bounded $C^{0,\gamma}$ seminorms preserve the Hölder constant $C$).
2. **Section 5.10, Problems 1–2 (printed pp. 305–306, PDF pp. 320–321):**
   - **Problem 1 (p. 305):** If $\alpha + \beta = 1$ ($\alpha, \beta > 0$), then $s^\alpha t^\beta \le \alpha s + \beta t$ for $s, t \ge 0$ (Young's inequality for exponents, used to interpolate Hölder norms).
   - **Problem 2 (p. 306):** For $0 < \beta < \gamma \le 1$, interpolation of Hölder seminorms and norms:
     $$[u]_{C^{0,\gamma}(U)} \le [u]_{C^{0,\beta}(U)}^{\frac{1-\gamma}{1-\beta}} [u]_{C^{0,1}(U)}^{\frac{\gamma-\beta}{1-\beta}}, \qquad \|u\|_{C^{0,\gamma}(U)} \le \|u\|_{C^{0,\beta}(U)}^{\frac{1-\gamma}{1-\beta}} \|u\|_{C^{0,1}(U)}^{\frac{\gamma-\beta}{1-\beta}},$$
     together with the interpolation between $C^0$ (`sup` norm) and $C^{0,\gamma}$ yielding compact embedding $C^{0,\gamma}(\bar U) \Subset C^{0,\beta}(\bar U)$ for $0 < \beta < \gamma \le 1$.
3. **Appendix C.8, Arzelà–Ascoli Compactness Criterion (printed p. 718, PDF p. 727):**
   - Let $\{f_k\}_{k=1}^\infty$ be a sequence of real-valued functions on $\mathbb{R}^n$ that is uniformly bounded ($|f_k(x)| \le M$) and uniformly equicontinuous on compact subsets. For any compact $K \subset \mathbb{R}^n$, there exists a subsequence $\{f_{k_j}\}$ converging uniformly on $K$ to a continuous function $f$.
   - Combined with Hölder seminorm bounds and interpolation: a sequence uniformly bounded in $C^{0,\gamma}(K)$ ($K$ compact, $0 < \gamma \le 1$) has a subsequence converging uniformly on $K$ (and in $C^{0,\beta}(K)$ for every $0 < \beta < \gamma$) to a limit in $C^{0,\gamma}(K)$ with the same bounds.
4. **Section 5.6.2 (Morrey's inequality, Theorems 4–5, printed pp. 280–284, PDF pp. 295–299) and Section 5.6.3 (General Sobolev inequalities, Theorem 6(ii), printed pp. 284–286, PDF pp. 299–301):**
   - **Theorem 4 (p. 280):** $\|u\|_{C^{0,\gamma}(\mathbb{R}^n)} \le C \|u\|_{W^{1,p}(\mathbb{R}^n)}$ for $n < p \le \infty$ with $\gamma = 1 - n/p$, proved via the mean oscillation / radial integral lemma on balls (`morrey_ball`, p. 281).
   - **Theorem 5 (p. 283):** Extension to bounded $C^1$ domains $U$ via $W^{1,p}(U) \to W^{1,p}(\mathbb{R}^n)$ extension, plus the almost-everywhere continuous representative $u^*$.
   - **Theorem 6(ii) (p. 284):** Iterated embedding $W^{k,p}(U) \hookrightarrow C^{k - \lfloor n/p \rfloor - 1, \gamma}(\bar U)$ when $k > n/p$.

---

### 1.2 Target MFG Papers (`paper_registry/` and `literature/papers/`)

1. **Gomes–Pimentel–Sánchez-Morgado 2015 (subquadratic time-dependent MFG)**
   - Analysis: `paper_registry/analysis/GomesPimentelSanchezMorgado2015-2016.md` (lines 38–42, 49, 64–72, 160–172); `paper_registry/ROADMAP.md` (lines 76–88).
   - Source: `literature/papers/GomesPimentelSanchezMorgado2015/cpde_final.tex`.
   - **Corollary `mholder` (`cpde_final.tex` lines 2239–2273; analysis lines 39, 65):** From $D_x m^\epsilon, D^2_{xx} m^\epsilon, m^\epsilon_t \in L^{\bar r}(\mathbb{T}^d \times [0,T])$ for some $\bar r > d$, claims $m^\epsilon \in C^{0, 1 - d/\bar r}(\mathbb{T}^d \times [0,T])$ uniformly in $\epsilon$ ("by Morrey's theorem"). Used in Corollary `m+regular` (`cpde_final.tex` lines 2275–2334, specifically lines 2297 and 2312) to upgrade $L^p$ bounds on $m^\epsilon$ to $L^\infty$.
   - **Lemma `lemma01sec17` (`cpde_final.tex` lines 2605–2617; analysis line 41):** From $D_x u^\epsilon \in L^\infty(\mathbb{T}^d \times [0,T])$ (`proplip`, line 1791) and $u^\epsilon_t \in L^p(\mathbb{T}^d \times [0,T])$ for every $p < \infty$ (`utlp`, line 2539), Morrey's inequality gives $\|u^\epsilon\|_{C^{0,\gamma}(\mathbb{T}^d \times [0,T])} \le C$ for some $\gamma \in (0,1)$, and Arzelà–Ascoli gives a subsequence converging to $u$ with $\|u\|_{C^{0,\gamma}(\mathbb{T}^d \times [0,T])} \le C$.
   - **Lemma `lemma1sec17` (`cpde_final.tex` lines 2619–2626; analysis line 41):** From Corollary `mholder`, $(m^\epsilon)_\epsilon$ is uniformly bounded in $C^{0,\gamma}(\mathbb{T}^d \times [0,T])$, hence equicontinuous and equibounded; Arzelà–Ascoli gives subsequence convergence $m^\epsilon \to m$ on $\mathbb{T}^d \times [0,T]$ with $\|m\|_{C^{0,\gamma}(\mathbb{T}^d \times [0,T])} \le C$.
   - **Corollary `cor1sec17` and Proof of Theorem `teo:intro1` (`cpde_final.tex` lines 2628–2665):** Uses the uniform/Hölder convergence of $(u^\epsilon, m^\epsilon)$ to pass to the limit in the regularized system as $\epsilon \to 0$ and obtain classical smooth solutions when $\epsilon = 1$.
   - **Regularized system existence (`eq:smfg`, `cpde_final.tex` lines 225–245; analysis lines 49, 142, 171–172):** Applies Schauder's fixed-point theorem on a closed, bounded, convex, equicontinuous (Hölder) subset of $C(\mathbb{T}^d \times [0,T])$.

2. **Gomes–Pimentel–Sánchez-Morgado 2016 (superquadratic time-dependent MFG)**
   - Analysis: `paper_registry/analysis/GomesPimentelSanchezMorgado2015-2016.md` (lines 79–99, 134–172).
   - Source: `literature/papers/GomesPimentelSanchezMorgado2016/super-April2015.tex`.
   - **Proof of Theorem `teo:intro2` (`super-April2015.tex` lines 505–525; analysis lines 98, 137–139):** After establishing the uniform spatial Lipschitz bound $\|Du^\epsilon\|_{L^\infty(\mathbb{T}^d \times [0,T])} \le K$ (Theorem `teo:sec12`, lines 497–501), the proof cites [GPM2] (`cpde_final.tex`) for uniform Hölder bounds on $u^\epsilon$ and $m^\epsilon$ and Arzelà–Ascoli subsequence convergence $u^\epsilon \to u, m^\epsilon \to m$ (lines 511–512).
   - **Alternative Duhamel / heat-kernel post-Lipschitz route (`GomesPimentelSanchezMorgado2015-2016.md` lines 160–170):**
     - Duhamel's formula on $\mathbb{T}^d \times [0,T]$ gives uniform $(x,t)$-Hölder continuity of $Du^\epsilon$ and $m^\epsilon$ from bounded drift/source.
     - Composition with the power nonlinearity $z \mapsto z^\alpha$ ($\alpha > 0$, $\alpha$-Hölder on $[0, \infty)$ for $\alpha \le 1$ and locally Lipschitz on $[0, M]$ for $\alpha \ge 1$) and periodic spatial mollification $\eta_\epsilon *$ preserve/contract the Hölder seminorm, making $g_\epsilon(m^\epsilon) = \eta_\epsilon * (\eta_\epsilon * m^\epsilon)^\alpha$ uniformly Hölder in $x$.
     - The spatial $\alpha$-Hölder continuity of $g_\epsilon(m^\epsilon)$ cancels the $O(|y|^{-d})$ heat-kernel second-derivative singularity via $\int_0^{T-t} \int_{\mathbb{T}^d} |D^2\theta(s,y)|\,|y|^\alpha\,dy\,ds < \infty$, giving $D^2 u^\epsilon \in L^\infty$ and full $C^k(\mathbb{T}^d \times [0,T])$ compactness via Arzelà–Ascoli.

3. **Ferreira–Gomes–Tada 2021 (time-dependent weak/regularized MFG via monotonicity)**
   - Analysis: `paper_registry/analysis/TimeDependent-GomesUcer2026-FerreiraGomesTada2021.md` (lines 95–150, 165–190); `paper_registry/ROADMAP.md` (lines 67–74).
   - Source: `literature/papers/FerreiraGomesTada2021/FGT_Jan2020.tex`.
   - **Morrey compact embedding on the space-time cylinder (`eq:MorreyET`, `FGT_Jan2020.tex` lines 1152–1170; analysis line 144):** States that for $2k > \frac{d+1}{2} + 3$, there exists $l \in (0,1)$ such that $H^{2k-3}(\Omega_T) \Subset C^{0,l}(\bar\Omega_T)$ with $\|\vartheta\|_{C^{0,l}(\bar\Omega_T)} \le C \|\vartheta\|_{H^{2k-3}(\Omega_T)}$, implying $m_1 \in C^{1,l}(\bar\Omega_T)$ and $u_1 \in C^{2,l}(\bar\Omega_T)$ (line 1169).
   - **Downstream uses in `FGT_Jan2020.tex`:**
     - Proposition `PMEL` (line 1307) and Proposition `ESBP1` (lines 1359–1360): classical regularity and pointwise evaluation of $m_1 \in C^{1,l}(\bar\Omega_T)$, $u_1 \in C^{2,l}(\bar\Omega_T)$.
     - Continuity and compactness of the Schaefer fixed-point map $A : H^{2k-3}(\Omega_T) \times H^{2k-3}(\Omega_T) \to H^{2k-3}(\Omega_T) \times H^{2k-3}(\Omega_T)$ (`eq:bounds`, lines 1523–1540, 1601) via $H^{2k-2}(\Omega_T) \Subset C^{1,l}(\bar\Omega_T)$.
     - Corollary `ECS1` (line 2362): classical solution $u \in C^{2,l}(\bar\Omega_T)$, $m \in C^{1,l}(\bar\Omega_T)$ of the regularized MFG system.
     - Congestion MFG Theorem `frtm1` (line 2873): quotient stability $|Dv|^\gamma / \eta^\tau \in C(\bar\Omega_T)$ (and Hölder) when $\eta \ge \delta_0 > 0$.
     - Density-constrained MFG Theorem `frtm2` (line 3326): subsequence convergence $w_n \to m$ in $C^{2,l}(\bar\Omega_T)$.

4. **Gomes–Ricciardi 2026 (first-order stationary/time-dependent boundary MFG duality)**
   - Analysis: `paper_registry/analysis/GomesRicciardi2026-graph.md` (lines 86, 152–153, 223, 272–273, 490–491).
   - Source: `literature/papers/GomesRicciardi2026/final_version.tex`.
   - **Assumption `hp2` Item 6.5 (`final_version.tex` lines 703–707; analysis line 86):** Spatial $\varsigma$-Hölder continuity of the Hamiltonian: $|H(x,\xi) - H(y,\xi)| \le C(1 + |\xi|)^\theta |x - y|^\varsigma$.
   - **Lemma `lem:holder` and Display `eq:holder` (`final_version.tex` lines 1676–1727; analysis lines 152–153, 223):** One-sided temporal $\kappa$-Hölder bound $v(s,x) \le v(t,x) + C(t-s)^\kappa (\|\alpha\|_{L^{q'}} + 1)$ for $s < t$ and $\kappa = \frac{\beta - (d+1)/q}{\beta}$, extended to boundary traces and used in Theorem `thm:duality` (lines 1765–1775) and Proposition `pos_est` (lines 1886–1890).

5. **Papers in `paper_registry/` that do NOT need Hölder spaces:**
   - Ferreira–Gomes–Üçer 2025 (`paper_registry/analysis/FerreiraGomesUcer2025.md`, line 54) and Gomes–Üçer 2026 (`paper_registry/analysis/TimeDependent-GomesUcer2026-FerreiraGomesTada2021.md`, line 88) work purely in monotone operator / Hilbert-Sobolev spaces without Hölder embeddings.

---

## 2. What Mathlib, `lean/`, and the Read-Only Siblings Already Have

### 2.1 Mathlib (`.lake/packages/mathlib`)

1. **`Mathlib/Topology/MetricSpace/Holder.lean`:**
   - `HolderWith (C r : ℝ≥0) (f : X → Y) : Prop` and `HolderOnWith (C r : ℝ≥0) (f : X → Y) (s : Set X) : Prop` (defined via `edist (f x) (f y) ≤ C * edist x y ^ (r : ℝ)`).
   - `HolderOnWith.univ : HolderOnWith C r f univ ↔ HolderWith C r f`.
   - `HolderWith.edist_le`, `HolderWith.dist_le`, `HolderWith.nndist_le`, and `HolderOnWith` counterparts (`edist_le`, `dist_le`, `nndist_le`, `edist_le_of_le`, `dist_le_of_le`).
   - `HolderWith.continuous` and `HolderOnWith.continuousOn` (when `0 < r`), `HolderWith.uniformContinuous` and `HolderOnWith.uniformContinuousOn` (when `0 < r`).
   - Composition and scaling: `HolderWith.comp`, `HolderOnWith.comp`, `HolderWith.comp_holderOnWith`, `HolderOnWith.mono`, `HolderWith.mono`, `LipschitzWith.holderWith` (`r = 1`), `LipschitzOnWith.holderOnWith`.
   - Exponent change on bounded-diameter sets: `HolderOnWith.of_le` (if `HolderOnWith C r f s`, `0 < r' ≤ r`, and `edist x y ≤ d` on `s`, then `HolderOnWith (C * d ^ (r - r' : ℝ)) r' f s`).
   - **Interpolation of two `HolderOnWith` hypotheses:** `HolderOnWith.interpolate` (lines 382–406): if `HolderOnWith C₁ r₁ f s`, `HolderOnWith C₂ r₂ f s`, and `a, b : ℝ≥0` with `a + b = 1`, then `HolderOnWith (C₁ ^ (a : ℝ) * C₂ ^ (b : ℝ)) (a * r₁ + b * r₂) f s`.
   - Algebraic operations in `NormedAddCommGroup`: `HolderWith.add`, `HolderWith.nsmul`, `HolderWith.smul`, `HolderOnWith.smul`. (Note: `HolderOnWith.add`, `HolderOnWith.sub`, `HolderOnWith.mul`, and `HolderOnWith.div` are **not** in Mathlib.)

2. **`Mathlib/Topology/MetricSpace/HolderNorm.lean`:**
   - `eHolderNorm (r : ℝ≥0) (f : X → Y) : ℝ≥0∞` (the infimum of `C` such that `HolderWith C r f`, equivalent to the supremum of `edist (f x) (f y) / edist x y ^ (r : ℝ)`).
   - `MemHolder (r : ℝ≥0) (f : X → Y) : Prop` (`eHolderNorm r f ≠ ⊤`, equivalent to `∃ C, HolderWith C r f` via `memHolder_iff`).
   - `nnHolderNorm (r : ℝ≥0) (f : X → Y) : ℝ≥0` (`(eHolderNorm r f).toNNReal`).
   - Key lemmas: `MemHolder.holderWith`, `HolderWith.eHolderNorm_le`, `HolderWith.nnHolderNorm_le`, `eHolderNorm_eq_zero`, `nnHolderNorm_eq_zero`, `MemHolder.add`, `MemHolder.smul`, `eHolderNorm_add_le`, `nnHolderNorm_add_le`, `MemHolder.of_le` (on `BoundedSpace X`).

3. **`Mathlib/Analysis/Calculus/ContDiffHolder/Pointwise.lean`:**
   - `ContDiffPointwiseHolderAt (𝕜 : Type*) (n : ℕ) (r : ℝ≥0) (f : E → F) (x₀ : E) : Prop`: `ContDiffAt 𝕜 n f x₀` and the $n$-th iterated Fréchet derivative satisfies the pointwise $r$-Hölder bound at `x₀`.
   - `ContDiffPointwiseHolderAt.add`, `sub`, `neg`, `const_smul`, `smul`, `mul`, `prodMk`, `clm_apply`.

4. **`Mathlib/Topology/ContinuousMap/Bounded/ArzelaAscoli.lean`:**
   - `BoundedContinuousFunction.arzela_ascoli₁` (`[CompactSpace X]`): if `A : Set (X →ᵇ α)` has compact closures of pointwise evaluations, then `IsCompact (closure A)` iff `A` is equicontinuous.
   - `BoundedContinuousFunction.arzela_ascoli₂`: version specifying `s : Set α` compact with `f x ∈ s`.
   - `BoundedContinuousFunction.arzela_ascoli`: equicontinuity equivalence with precompactness in `X →ᵇ α`.

### 2.2 Project `lean/` (`Lean4MFG`)
- `lean/AnalysisBase/` currently contains `Lp/`, `BanachSpaces/`, `Monotone/`, `Domains/`, and `Sobolev/`. There is no `lean/AnalysisBase/Holder/` directory yet.
- `lean/AnalysisBase/Domains/TorusModel.lean`: defines `UnitCube d`, `PeriodicOnUnitCube d f`, and proves basic periodicity lemmas.
- `lean/AnalysisBase/Sobolev/Cylinder.lean`: defines `TimeInterval T := Set.Icc (0 : ℝ) T` and `TimeSpaceCylinder d T := (Set.Icc (0 : ℝ) T) ×ˢ (UnitCube d)`.
- `lean/AnalysisBase/Sobolev/SobolevInequalitiesC1.lean`: $C^1$ Sobolev/Poincaré inequalities on `Metric.ball` and `[a,b]`.

### 2.3 Read-Only External Siblings (`~/WorkLocal/lean4mfg/external/`)
1. **`EllipticPDE-0ccb4cf` (`lean/EllipticPdes/Embedding/`):**
   - `lean/EllipticPdes/Embedding/Morrey.lean`:
     - `morrey_ball`: Evans §5.6.2 Lemma (`∫_{B(x,r)} ‖u y - u x‖ ≤ (r ^ n / (n * (1 - τ))) * ∫_{B(x,r)} ‖fderiv ℝ u y‖ * ‖y - x‖ ^ (1 - n)`).
     - `morrey_ball_contDiff`: Evans §5.6.2 Theorem 4 on balls (`u` in $C^1(\mathbb{R}^n) \cap W^{1,p}(\mathbb{R}^n)$ for $p > n$ is `HolderOnWith C γ u (ball 0 R)` with $\gamma = 1 - n/p$).
     - `exists_holderOnWith_of_extension`: Morrey's inequality on any domain $U$ admitting a bounded linear Sobolev extension to $\mathbb{R}^n$.
     - `exists_const_holderOnWith_of_gradClosed_domain`: Evans §5.6.2 Theorem 5 (`∃ C : ℝ≥0, ∀ u ∈ W^{1,p}(U), ∃ u* : E → F, (u* =ᵐ u on U) ∧ HolderOnWith (C * ‖u‖_{W^{1,p}}) γ u* U`).
   - `lean/EllipticPdes/Embedding/HigherOrder.lean`:
     - `contDiffOn_holder_of_gradClosed`: Evans §5.6.3 Theorem 6(ii) (`W^{k,p}(U) \hookrightarrow C^{m,\gamma}(U)` for $k - m - 1 = \lfloor n/p \rfloor$).
   - `lean/EllipticPdes/Campanato/Holder.lean`:
     - `holderSeminorm (α : ℝ) (u : E → ℝ) (Ω : Set E) : ℝ` (`sSup` of $|u x - u y| / \|x - y\|^\alpha$) and Campanato-to-Hölder isomorphism.
2. **`EllipticRegularityLean-1e29da0` (`PDEFoundation/Regularity/`):**
   - `SchauderEstimate Foundations.lean`: `SupHolderSeminormLE α M f`, `EuclideanHolderSeminormLE α M Ω f`, `euclideanFieldHolderSeminormOn α Ω B`, `euclideanHolderSeminormLE_div_of_one_le`, `abs_sub_le_of_localHolder_on_convex` (gluing local Hölder bounds on balls to global Hölder bounds on convex sets).
   - `SchauderGradientIteration.lean`: `schauderGradientIteration_explicit_bound` (absorbs interpolation terms in Schauder gradient bounds).
3. **`TauCeti-e8758b7` (`TauCeti/Analysis/Sobolev/`):**
   - `MorreyInequality.lean`: `enorm_sub_le_of_contDiff_of_finrank_lt` and `holderWith_of_contDiff_of_finrank_lt` (global Morrey inequality on finite-dimensional normed spaces via `Measure.IsAddHaarMeasure`).
4. **`DeGiorgi-4c1b307` (`DeGiorgi/Holder/`):**
   - `MoserHolder.lean` and `DeGiorgiHolder.lean`: `holder_Moser`, `holder_Moser_of_homogeneousWeakSolution` (interior De Giorgi–Nash–Moser Hölder continuity).

---

## 3. Proposed Exact Lean 4 Statements for Group 1 (`HOLDER-BASIC-INTERP` & `HOLDER-ARZELA-ASCOLI` Core)

### 3.1 Do We Need New `Spec/` Definitions for Group 1?
**No.** For Group 1 (and Groups 2–3), Mathlib's `HolderWith`, `HolderOnWith`, `LipschitzOnWith`, `BoundedContinuousFunction` (`X →ᵇ ℝ`), `TendstoUniformlyOn`, and `ContDiffOn` express every theorem directly and cleanly without introducing any new `Spec/` definitions.

> **Optional Definition Proposal for Group 4 (`HOLDER-PARABOLIC-CYLINDER`) Only:**
> When formalizing anisotropic parabolic Schauder or Duhamel estimates on `TimeSpaceCylinder d T` in Group 4, one can either:
> 1. *(Preferred, zero new definitions)* Express parabolic $(\alpha, \alpha/2)$-Hölder continuity on $Q_T = [0,T] \times [0,1]^d$ as the conjunction of uniform spatial Hölder continuity `∀ t ∈ TimeInterval T, HolderOnWith C_x α (fun x => u (t, x)) (UnitCube d)` and uniform temporal Hölder continuity `∀ x ∈ UnitCube d, HolderOnWith C_t (α / 2) (fun t => u (t, x)) (TimeInterval T)` (which is equivalent up to $C_x + C_t$ by the triangle inequality), or
> 2. *(If a single predicate is desired by the owner)* Introduce one thin predicate in `Spec/`:
>    ```lean
>    def ParabolicHolderOnWith {d : ℕ} (C α : ℝ≥0) (u : (ℝ × (Fin d → ℝ)) → ℝ)
>        (Q : Set (ℝ × (Fin d → ℝ))) : Prop :=
>      ∀ p ∈ Q, ∀ q ∈ Q,
>        |u p - u q| ≤ (C : ℝ) * (‖p.2 - q.2‖ + |p.1 - q.1| ^ (1 / 2 : ℝ)) ^ (α : ℝ)
>    ```
> Group 1 requires **zero** new definitions.

### 3.2 Group 1 Mathematical Statements and Settings (per `plan.md` §14)
Following `plan.md` §14, all five Group 1 statements are purely metric/normed-space results where no Euclidean or periodic geometry enters, and each has a direct identified use in Evans §5.1 / §5.10 / Appendix C.8, Gomes–Pimentel–Sánchez-Morgado (2015, 2016), and Ferreira–Gomes–Tada (2021). We therefore state them on general `PseudoMetricSpace X`:

1. **`holderOnWith_of_tendsto_pointwise` (`Holder-Pointwise-Limit`, Evans §5.1 Theorem 1, p. 255):**
   If $u_m : X \to Y$ is a sequence of functions between pseudometric spaces such that every $u_m$ is $(C, \gamma)$-Hölder on $s \subseteq X$ and $u_m(x) \to v(x)$ pointwise for all $x \in s$, then $v$ is $(C, \gamma)$-Hölder on $s$.
2. **`holderOnWith_interpolation_lipschitz` (`Holder-Interpolation-Inequality`, Evans §5.10 Problem 2, p. 306):**
   For $0 < \beta < \gamma \le 1$ and $\theta = \frac{1-\gamma}{1-\beta} \in [0,1)$, if $u : X \to Y$ ($Y$ a normed group) is $(C_1, \beta)$-Hölder and $C_2$-Lipschitz on $s \subseteq X$, then $u$ is $(C_1^\theta C_2^{1-\theta}, \gamma)$-Hölder on $s$; moreover, if $\|u(x)\| \le M$ on $s$, the full $C^{0,\gamma}$ norm bound satisfies $M + C_1^\theta C_2^{1-\theta} \le (M + C_1)^\theta (M + C_2)^{1-\theta}$.
3. **`holderOnWith_mul_and_div` (`Holder-Mul-And-Div`, Evans §5.1 & Ferreira–Gomes–Tada 2021 line 2873):**
   If $u, v : X \to \mathbb{R}$ are $(C_u, \gamma)$- and $(C_v, \gamma)$-Hölder on $s$ and bounded by $M_u, M_v$ on $s$, then $u v$ is $(M_u C_v + M_v C_u, \gamma)$-Hölder on $s$; if furthermore $|v(x)| \ge c > 0$ on $s$, then $u / v$ is $(C_u / c + M_u C_v / c^2, \gamma)$-Hölder on $s$.
4. **`exists_subseq_tendstoUniformlyOn_of_holderOnWith` (`Holder-Arzela-Ascoli`, Evans Appendix C.8 p. 718 & Problem 5.10.2 p. 306; GPS 2015 Lemmas `lemma01sec17` & `lemma1sec17`):**
   If $K \subseteq X$ is compact, $\gamma > 0$, and $u_m : X \to \mathbb{R}$ satisfies $|u_m(x)| \le M$ for all $x \in K$ and `HolderOnWith C γ (u m) K` for all $m$, then there exist a strictly increasing subsequence $\varphi : \mathbb{N} \to \mathbb{N}$ and a limit $v : X \to \mathbb{R}$ such that $|v(x)| \le M$ on $K$, `HolderOnWith C γ v K`, $u_{\varphi(k)} \to v$ uniformly on $K$, and for every $0 < \beta < \gamma$ and $\varepsilon > 0$, $u_{\varphi(k)} - v$ is eventually $(\varepsilon, \beta)$-Hölder on $K$ (i.e. $[u_{\varphi(k)} - v]_{C^{0,\beta}(K)} \to 0$).
5. **`isCompact_and_convex_holderWith_ball` (`Holder-Ball-Compact-Convex`, Schauder fixed-point domain in GPS 2015/2016 `eq:smfg`):**
   On a compact pseudometric space $X$, for any $M \in \mathbb{R}$ and $C, \gamma \in \mathbb{R}_{\ge 0}$ with $\gamma > 0$, the closed Hölder ball $\{f : X \to_b \mathbb{R} \mid \|f\| \le M \wedge \mathrm{HolderWith}\;C\;\gamma\;f\}$ is closed, convex, and compact in $X \to_b \mathbb{R}$.

### 3.3 Exact Compiled Lean 4 Code for Group 1
Compiled cleanly (exit code 0, with only the 5 expected `declaration uses sorry` warnings) against the pinned Mathlib using `lake env lean` in `~/.gemini/antigravity/brain/a8842fe3-8174-4592-a23c-b12e753b3e9d/scratch/HolderPlanCandidate.lean`:

```lean
import Mathlib

open Set Filter Topology Metric BoundedContinuousFunction
open scoped NNReal ENNReal

namespace AnalysisBase.Holder

/-- **Pointwise limit preserves Hölder continuity (`Holder-Pointwise-Limit`).**
If a sequence of functions `u m : X → Y` between pseudometric spaces is uniformly
`(C, γ)`-Hölder on a set `s` and converges pointwise on `s` to `u`, then `u` is also
`(C, γ)`-Hölder on `s`. (Core completeness step of Evans §5.1 Theorem 1, p. 255.) -/
theorem holderOnWith_of_tendsto_pointwise {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {s : Set X} {C γ : ℝ≥0} {u : ℕ → X → Y} {v : X → Y}
    (hu : ∀ m, HolderOnWith C γ (u m) s)
    (htend : ∀ x ∈ s, Tendsto (fun m => u m x) atTop (𝓝 (v x))) :
    HolderOnWith C γ v s := by
  sorry

/-- **Hölder interpolation inequality (`Holder-Interpolation-Inequality`).**
In the setting of Evans, *Partial Differential Equations*, 2nd ed., §5.10, Problem 2 (p. 306),
assume `0 < β < γ ≤ 1` and let `θ = (1 - γ) / (1 - β)`. If `u : X → Y` is `(C₁, β)`-Hölder and
`C₂`-Lipschitz (i.e. `(C₂, 1)`-Hölder) on `s`, then `u` is `(C₁ ^ θ * C₂ ^ (1 - θ), γ)`-Hölder
on `s`. Moreover, if `‖u x‖ ≤ M` on `s`, then the combined `C^{0,γ}` norm bound satisfies
`M + C₁ ^ θ * C₂ ^ (1 - θ) ≤ (M + C₁) ^ θ * (M + C₂) ^ (1 - θ)`. -/
theorem holderOnWith_interpolation_lipschitz {X Y : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup Y] {s : Set X} {C₁ C₂ : ℝ≥0} {β γ : ℝ≥0}
    (hβ0 : 0 < β) (hβγ : β < γ) (hγ1 : γ ≤ 1) {u : X → Y}
    (hβ : HolderOnWith C₁ β u s) (h1 : LipschitzOnWith C₂ u s) :
    let θ : ℝ := (1 - (γ : ℝ)) / (1 - (β : ℝ))
    HolderOnWith (C₁ ^ θ * C₂ ^ (1 - θ)) γ u s ∧
      ∀ {M : ℝ}, 0 ≤ M → (∀ x ∈ s, ‖u x‖ ≤ M) →
        M + ((C₁ ^ θ * C₂ ^ (1 - θ) : ℝ≥0) : ℝ) ≤
          (M + (C₁ : ℝ)) ^ θ * (M + (C₂ : ℝ)) ^ (1 - θ) := by
  sorry

/-- **Algebra and quotient stability of bounded Hölder functions (`Holder-Mul-And-Div`).**
On any set `s` in a pseudometric space `X`, the product of two bounded `γ`-Hölder real-valued
functions is `γ`-Hölder with constant `M_u * C_v + M_v * C_u`, and the quotient `u / v` when
`v x ≥ c > 0` on `s` is `γ`-Hölder with constant `C_u / c + M_u * C_v / c ^ 2`. -/
theorem holderOnWith_mul_and_div {X : Type*} [PseudoMetricSpace X] {s : Set X}
    {C_u C_v M_u M_v γ : ℝ≥0} {u v : X → ℝ}
    (hu : HolderOnWith C_u γ u s) (hv : HolderOnWith C_v γ v s)
    (hMu : ∀ x ∈ s, |u x| ≤ M_u) (hMv : ∀ x ∈ s, |v x| ≤ M_v) :
    HolderOnWith (M_u * C_v + M_v * C_u) γ (fun x => u x * v x) s ∧
      ∀ {c : ℝ≥0}, 0 < c → (∀ x ∈ s, (c : ℝ) ≤ |v x|) →
        HolderOnWith (C_u / c + M_u * C_v / (c ^ 2)) γ (fun x => u x / v x) s := by
  sorry

/-- **Arzelà–Ascoli compactness for Hölder sequences (`Holder-Arzela-Ascoli`).**
Let `K` be a compact subset of a pseudometric space `X`, and let `u : ℕ → X → ℝ` be a sequence of
functions uniformly bounded by `M` on `K` and uniformly `(C, γ)`-Hölder on `K` with `0 < γ`.
Then there exist a strictly increasing subsequence `φ : ℕ → ℕ` and a limit function `v : X → ℝ`
such that `v` is bounded by `M` and `(C, γ)`-Hölder on `K`, `u (φ k)` converges uniformly to `v`
on `K`, and for every `0 < β < γ` the subsequence converges to `v` in the `β`-Hölder seminorm on
`K` (Evans Appendix C.8, p. 718; Gomes–Pimentel–Sánchez-Morgado 2015, Lemmas 17.1–17.2). -/
theorem exists_subseq_tendstoUniformlyOn_of_holderOnWith {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K) {C γ : ℝ≥0} (hγ : 0 < γ) {M : ℝ}
    {u : ℕ → X → ℝ} (hbdd : ∀ m, ∀ x ∈ K, |u m x| ≤ M)
    (hhol : ∀ m, HolderOnWith C γ (u m) K) :
    ∃ (φ : ℕ → ℕ) (v : X → ℝ), StrictMono φ ∧
      (∀ x ∈ K, |v x| ≤ M) ∧
      HolderOnWith C γ v K ∧
      TendstoUniformlyOn (fun k x => u (φ k) x) v atTop K ∧
      ∀ {β : ℝ≥0}, 0 < β → β < γ → ∀ ε : ℝ≥0, 0 < ε →
        ∃ N : ℕ, ∀ k ≥ N, HolderOnWith ε β (fun x => u (φ k) x - v x) K := by
  sorry

/-- **Compactness and convexity of Hölder balls in `X →ᵇ ℝ` (`Holder-Ball-Compact-Convex`).**
On a compact pseudometric space `X`, for any `M : ℝ` and `C γ : ℝ≥0` with `0 < γ`, the set of
bounded continuous functions `f : X →ᵇ ℝ` satisfying `‖f‖ ≤ M` and `HolderWith C γ f` is closed,
convex, and compact in `X →ᵇ ℝ`. (Directly supplies the compact convex domain for Schauder's
fixed-point theorem without requiring a separate bundled Hölder space type.) -/
theorem isCompact_and_convex_holderWith_ball {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (M : ℝ) (C γ : ℝ≥0) (hγ : 0 < γ) :
    let S : Set (X →ᵇ ℝ) := {f : X →ᵇ ℝ | ‖f‖ ≤ M ∧ HolderWith C γ f}
    IsClosed S ∧ Convex ℝ S ∧ IsCompact S := by
  sorry

end AnalysisBase.Holder
```

---

## 4. Deliverable Groups of Results (Smallest Useful First)

Each group contains 3 to 5 results and maps to a chapter in `book/structure.toml`.

### Group 1: `HOLDER-BASIC-INTERP` & `HOLDER-ARZELA-ASCOLI` (5 results — compiled in Section 3.3)
- **Chapter:** `AnalysisBase/Holder` (`lean/AnalysisBase/Holder/Basic.lean` and `lean/AnalysisBase/Holder/ArzelaAscoli.lean`)
- **Dependencies:** Mathlib only (`HolderOnWith.interpolate`, `Real.geom_mean_le_arith_mean2_weighted`, `BoundedContinuousFunction.arzela_ascoli₁`).
- **Results:**
  1. `holderOnWith_of_tendsto_pointwise` (Evans §5.1 Theorem 1 core completeness step).
  2. `holderOnWith_interpolation_lipschitz` (Evans §5.10 Problem 2: seminorm and full norm interpolation between $C^{0,\beta}$ and $C^{0,1}$).
  3. `holderOnWith_mul_and_div` (bounded Hölder algebra and quotient stability away from zero, FGT 2021 line 2873).
  4. `exists_subseq_tendstoUniformlyOn_of_holderOnWith` (Arzelà–Ascoli subsequence extraction in $C^0(K)$ and $C^{0,\beta}(K)$ for $0 < \beta < \gamma$, Evans Appendix C.8 & Problem 5.10.2; GPS 2015 Lemmas `lemma01sec17` & `lemma1sec17`).
  5. `isCompact_and_convex_holderWith_ball` (closed, convex, compact Hölder ball in `X →ᵇ ℝ` for Schauder fixed-point applications in GPS 2015/2016 `eq:smfg`).

### Group 2: `HOLDER-TORUS-CONV-NONLIN` (4 results — Torus lifting, periodic convolution, and power nonlinearity)
- **Chapter:** `AnalysisBase/Holder` (`lean/AnalysisBase/Holder/Periodic.lean`)
- **Dependencies:** `lean/AnalysisBase/Domains/TorusModel.lean`, Group 1.
- **Results:**
  1. `PeriodicOnUnitCube.holderWith_of_holderOnWith_unitCube`: If $f : (\mathrm{Fin}\;d \to \mathbb{R}) \to \mathbb{R}$ is `PeriodicOnUnitCube d f` and `HolderOnWith C γ f (UnitCube d)`, then $f$ is globally $\gamma$-Hölder on $\mathbb{R}^d$ (`HolderWith (C * c_d) γ f`).
  2. `holderWith_periodic_convolution`: Periodic convolution $(\eta * f)(x) = \int_{\mathrm{UnitCube}\;d} \eta(y) f(x - y)\,dy$ with an integrable kernel $\eta$ preserves `HolderWith C γ f` with constant $\|\eta\|_{L^1(\mathrm{UnitCube}\;d)} C$.
  3. `holderOnWith_rpow_Ici`: The power nonlinearity $z \mapsto z^\alpha$ on $[0, \infty)$ is `(1, α)`-Hölder for $0 < \alpha \le 1$, and on $[0, M]$ is Lipschitz with constant $\alpha M^{\alpha - 1}$ for $\alpha \ge 1$ (used for $g_\epsilon(m^\epsilon) = \eta_\epsilon * (\eta_\epsilon * m^\epsilon)^\alpha$ in GPS 2016 `super-April2015.tex`).
  4. `exists_subseq_contDiffOn_tendsto_of_fderiv_holderOnWith`: Higher-order $C^{k,\gamma}$ Arzelà–Ascoli on compact convex sets (in particular `UnitCube d` and `TimeSpaceCylinder d T`): if $u_m \in C^1(K)$ has uniformly bounded $u_m$ and `fderiv ℝ (u m)` is uniformly $(C, \gamma)$-Hölder on $K$, then a subsequence converges in $C^1(K)$ (and in $C^{1,\beta}(K)$ for $\beta < \gamma$) to a $C^{1,\gamma}(K)$ limit (FGT 2021 lines 1169, 3326; GPS 2015/2016).

### Group 3: `HOLDER-PARABOLIC-CYLINDER` (3 results — Anisotropic Hölder on `TimeSpaceCylinder d T`)
- **Chapter:** `AnalysisBase/Holder` (`lean/AnalysisBase/Holder/Cylinder.lean`)
- **Dependencies:** `lean/AnalysisBase/Sobolev/Cylinder.lean`, Group 1.
- **Results:**
  1. `holderOnWith_timeSpaceCylinder_of_spatial_and_temporal`: Separate spatial `(C_x, α)`-Hölder continuity on `UnitCube d` (uniform in $t \in [0,T]$) and temporal `(C_t, β)`-Hölder continuity on `TimeInterval T` (uniform in $x \in \mathrm{UnitCube}\;d$) imply joint `HolderOnWith` on `TimeSpaceCylinder d T` with exponent $\min(\alpha, \beta)$ (and parabolic exponent $(\alpha, \alpha/2)$ when $\beta = \alpha/2$).
  2. `exists_subseq_timeSpaceCylinder_of_spatial_and_temporal_holder`: Parabolic Arzelà–Ascoli on `TimeSpaceCylinder d T` from uniform spatial $\alpha$-Hölder and temporal $\beta$-Hölder bounds, directly discharging GPS 2015 Lemmas `lemma01sec17` & `lemma1sec17` (`cpde_final.tex` lines 2605–2626) and GPS 2016 Theorem `teo:intro2` (`super-April2015.tex` lines 511–512).
  3. `spatial_holder_heat_kernel_second_deriv_integrable`: If $g : \mathbb{R} \times (\mathrm{Fin}\;d \to \mathbb{R}) \to \mathbb{R}$ is uniformly spatially $(C, \alpha)$-Hölder ($\alpha > 0$), the difference $|g(t-s, x-y) - g(t-s, x)| \le C \|y\|^\alpha$ cancels the $O(\|y\|^{-d} s^{-1})$ singularity of the second spatial derivative of the heat kernel over $(0, t) \times \mathrm{UnitCube}\;d$ (used in the Duhamel post-Lipschitz route for GPS 2016, `GomesPimentelSanchezMorgado2015-2016.md` lines 160–170).

### Group 4: `SOBOLEV-MORREY-EMBEDDING` (3 results — Porting Morrey's inequality from `EllipticPDE-0ccb4cf`)
- **Chapter:** `AnalysisBase/Sobolev` (`lean/AnalysisBase/Sobolev/Morrey.lean`, bridged with `AnalysisBase/Holder`)
- **Dependencies:** `lean/AnalysisBase/Sobolev/SobolevInequalitiesC1.lean`, Group 1; ports `morrey_ball` and `morrey_ball_contDiff` from `external/EllipticPDE-0ccb4cf/lean/EllipticPdes/Embedding/Morrey.lean` with full attribution in `NOTICE.md`.
- **Results:**
  1. `morrey_ball_rpow` (port of `EllipticPdes.Embedding.morrey_ball`, Evans §5.6.2 Lemma p. 281): Mean-oscillation / Riesz-potential estimate on balls for $C^1$ functions.
  2. `morrey_holderOnWith_ball` (port of `EllipticPdes.Embedding.morrey_ball_contDiff`, Evans §5.6.2 Theorem 4 p. 280): For $p > d$ and $\gamma = 1 - d/p$, a $C^1$ function on `Metric.ball 0 (2 * R)` is `HolderOnWith (C * ‖fderiv u‖_{L^p}) γ u (Metric.ball 0 R)`.
  3. `morrey_holderOnWith_periodic_and_cylinder`: Specialization of Morrey's inequality to periodic $C^1$ functions on `UnitCube d` ($p > d$, $\gamma = 1 - d/p$) and space-time $C^1$ functions on `TimeSpaceCylinder d T` ($p > d + 1$, $\gamma = 1 - (d+1)/p$), discharging FGT 2021 `eq:MorreyET` (`FGT_Jan2020.tex` line 1157) and GPS 2015 `lemma01sec17` (`cpde_final.tex` line 2605).

---

## 5. Imprecisions in the Sources (Stated Neutrally for the Owner)

1. **Evans §5.1 Definitions (i)–(ii) and Theorem 1 (printed pp. 254–255) vs. §5.10 Problem 2 (printed p. 306) — Open $U$ vs. Closure $\bar U$:**
   In §5.1 (pp. 254–255), Evans writes $\|u\|_{C(\bar U)} := \sup_{x \in U} |u(x)|$ and $[u]_{C^{0,\gamma}(\bar U)} := \sup_{x \ne y \in U} \frac{|u(x)-u(y)|}{|x-y|^\gamma}$ with a bar over $U$ in the norm symbol while taking the supremum over $x, y \in U$, and defines $C^{k,\gamma}(\bar U)$ as a subspace of $C^k(\bar U)$ (functions whose derivatives up to order $k$ are bounded and uniformly continuous on $U$, hence extend uniquely to $\bar U$). In §5.10 Problem 2 (p. 306), the same norms are written $\|u\|_{C^{0,\gamma}(U)}$ without the bar. In Lean 4, Mathlib's `HolderOnWith C γ u s` takes an arbitrary set `s : Set X` directly, avoiding any ambiguity between $U$ and $\bar U$: on compact domains such as `UnitCube d` and `TimeSpaceCylinder d T`, $s = \bar s$, and on open domains $U$, `HolderOnWith C γ u U` with $\gamma > 0$ implies `UniformContinuousOn u U` via `HolderOnWith.uniformContinuousOn`.

2. **Gomes–Pimentel–Sánchez-Morgado (2015) Lemmas `lemma01sec17` & `lemma1sec17` (`cpde_final.tex` lines 2605–2626) and (2016) Proof of Theorem `teo:intro2` (`super-April2015.tex` lines 511–512) — Convergence Exponent in Arzelà–Ascoli:**
   Both papers state that a sequence $(u^\epsilon)_\epsilon$ or $(m^\epsilon)_\epsilon$ uniformly bounded in $C^{0,\gamma}(\mathbb{T}^d \times [0,T])$ converges along a subsequence in $C^{0,\gamma}(\mathbb{T}^d \times [0,T])$ "by Ascoli–Arzelà". Strictly speaking, Arzelà–Ascoli gives uniform convergence in $C^0(\mathbb{T}^d \times [0,T])$ to a limit $u \in C^{0,\gamma}(\mathbb{T}^d \times [0,T])$ satisfying the same $(C, \gamma)$-Hölder bound (`holderOnWith_of_tendsto_pointwise`), and interpolation (`HolderOnWith.interpolate`) upgrades this to convergence in the $C^{0,\beta}$ norm for every strictly smaller exponent $0 < \beta < \gamma$, not in the critical $C^{0,\gamma}$ norm at exponent $\gamma$ itself. Our proposed `exists_subseq_tendstoUniformlyOn_of_holderOnWith` in Section 3.3 records all three conclusions (`HolderOnWith C γ v K` at the critical exponent $\gamma$, uniform convergence on $K$, and `HolderOnWith ε β (u (φ k) - v) K` convergence for every $0 < \beta < \gamma$), which suffices for all downstream limit passages in both papers.

3. **Gomes–Pimentel–Sánchez-Morgado (2015) Corollary `mholder` (`cpde_final.tex` lines 2239–2244; tracked as `SUB-MHOLDER-MORREY` in `paper_registry/ROADMAP.md` line 78) — Isotropic vs. Anisotropic Morrey Exponent on $\mathbb{T}^d \times [0,T]$:**
   Corollary `mholder` deduces $m^\epsilon \in C^{0, 1 - d/\bar r}(\mathbb{T}^d \times [0,T])$ from $D_x m^\epsilon, D^2_{xx} m^\epsilon, m^\epsilon_t \in L^{\bar r}(\mathbb{T}^d \times [0,T])$ for some $\bar r > d$ "by Morrey's theorem". Because the space-time cylinder $\mathbb{T}^d \times [0,T]$ has topological dimension $d + 1$ (and parabolic homogeneous dimension $d + 2$), isotropic first-order Morrey on $\mathbb{T}^d \times [0,T]$ requires $\nabla_{t,x} m^\epsilon \in L^p$ with $p > d + 1$ and gives exponent $1 - (d+1)/p$, whereas the anisotropic parabolic Sobolev embedding $W^{2,1}_{\bar r}(\mathbb{T}^d \times [0,T]) \hookrightarrow C^{\alpha, \alpha/2}(\mathbb{T}^d \times [0,T])$ requires $\bar r > (d+2)/2$ and gives spatial exponent $\alpha = 2 - (d+2)/\bar r$ (temporal $\alpha/2$). In `cpde_final.tex`, the bootstrap loop (Proposition `m+int` / Corollary `m+regular`) can either run one additional iteration to reach $\bar r > d + 1$ (where isotropic Morrey in Group 4 applies directly) or use the spatial/temporal decomposition in Group 3.
