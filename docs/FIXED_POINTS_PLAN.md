# Plan for Fixed-Point Theorems (`AnalysisBase.FixedPoints`)

This document plans the formalization of **Banach's**, **Brouwer's**, **Schauder's**, and **Schaefer's** fixed-point theorems in `AnalysisBase.FixedPoints` (Part IA of the book), which underpin the regularized existence proofs of the time-dependent Mean Field Games (MFG) papers in Part III (`FerreiraGomesTada2021`, `GomesPimentelSanchezMorgado2015`, `GomesPimentelSanchezMorgado2016`, and `GomesPimentelVoskanyan2016`).

Our primary textbook reference is Lawrence C. Evans, *Partial Differential Equations*, 2nd edition (`evansPartialDifferentialEquations2010`, Section 8.1.4 Theorem 3, Section 9.1 Lemma, and Section 9.2 Theorems 1, 3, and 4, pp. 463–464, 529, 534–541).

All proposed Lean 4 definitions and theorem signatures in Section 4 were typechecked against the pinned toolchain (`leanprover/lean4:v4.30.0-rc2` / Mathlib `v4.35.0`) via `lake env lean` with zero errors.

---

## 1. What the Papers Need (with Exact Citations)

### 1.1 Ferreira–Gomes–Tada 2021 (`FerreiraGomesTada2021`)

Source: `literature/papers/FerreiraGomesTada2021/FGT_Jan2020.tex` (*Existence of weak solutions for first-order stationary and time-dependent mean-field games with local coupling*, mapped in `paper_registry/analysis/TimeDependent-GomesUcer2026-FerreiraGomesTada2021.md`).

- **Theorem `thm:SFPT` (`FGT_Jan2020.tex`, lines 1607–1616, Section 5.2)**:
  States **Schaefer's fixed-point theorem on a closed convex subset containing $0$** (matching Evans `evansPartialDifferentialEquations2010`, §9.2.2, p. 540, *"A fixed point theorem for convex sets"*):
  > Let $X$ be a convex and closed subset of a Banach space such that $0 \in X$. Suppose that $A : X \to X$ is a continuous and compact mapping such that the set
  > $$\{w \in X \mid w = \lambda A[w] \text{ for some } \lambda \in [0, 1]\}$$
  > is bounded. Then $A$ has a fixed point.
- **How `FerreiraGomesTada2021` applies it**:
  1. **Setup (`FGT_Jan2020.tex`, lines 1396–1428)**: Fixes $k > \lfloor d/4 \rfloor + 2$ so that $H^{2k}(\Omega_T) \hookrightarrow C^4(\Omega_T)$ on the space-time cylinder $\Omega_T = [0, T] \times \mathbb{T}^d$. Defines the closed convex subsets $\widetilde{\mathcal{A}}_0, \widetilde{\mathcal{B}}_0 \subset H^{2k}(\Omega_T)$ with $(0, 0) \in \widetilde{\mathcal{A}}_0 \times \widetilde{\mathcal{B}}_0$ (`lem:L2`), and constructs the nonlinear elliptic-in-space-time regularized operator
     $$A : \widetilde{\mathcal{A}}_0 \times \widetilde{\mathcal{B}}_0 \to \widetilde{\mathcal{A}}_0 \times \widetilde{\mathcal{B}}_0$$
     via Lax–Milgram for the high-order regularized bilinear form $B[v, w] = \varepsilon (v, w)_{H^{2k}(\Omega_T)} + (\theta v, w)_{L^2(\Omega_T)}$.
  2. **Continuity and compactness (`Proposition ACC`, `FGT_Jan2020.tex`, lines 1429–1603)**: Uses the Rellich–Kondrachov compact embedding $H^{2k}(\Omega_T) \hookrightarrow H^{2k-2}(\Omega_T)$ and $H^{2k}(\Omega_T) \hookrightarrow H^{2k-1}(\Omega_T)$ to show that $A$ maps bounded sequences in $\widetilde{\mathcal{A}}_0 \times \widetilde{\mathcal{B}}_0 \subset H^{2k}(\Omega_T)^2$ to sequences with strongly convergent subsequences in $H^{2k}(\Omega_T)^2$.
  3. **Uniform $\lambda$-bound and existence (`Proposition ExiUniS1`, `FGT_Jan2020.tex`, lines 1620–1746)**: Proves a uniform bound $\|m_\varepsilon\|_{H^{2k}(\Omega_T)} + \|u_\varepsilon\|_{H^{2k}(\Omega_T)} \le C(\varepsilon)$ for all $(m_\varepsilon, u_\varepsilon) \in \widetilde{\mathcal{A}}_0 \times \widetilde{\mathcal{B}}_0$ satisfying $(m_\varepsilon, u_\varepsilon) = \lambda A[(m_\varepsilon, u_\varepsilon)]$ with $\lambda \in [0, 1]$, and invokes Theorem `thm:SFPT` (line 1744) to obtain a fixed point $(m_\varepsilon, u_\varepsilon) = A[(m_\varepsilon, u_\varepsilon)]$.
  4. **Main existence theorems (`Theorem MT`, line 1887, and `Theorem TOP`, line 245)**: Pass to the limit in the bilinear form (`Section 6`) and then send $\varepsilon \to 0$ via Minty's method (`Section 7`) to obtain weak solutions of the first-order time-dependent MFG system.

### 1.2 Gomes–Pimentel–Sánchez-Morgado 2015 & 2016 and Gomes–Pimentel–Voskanyan 2016

Sources:
- `literature/papers/GomesPimentelSanchezMorgado2015/super-April2015.tex` (*Time-dependent mean-field games in the superquadratic case*, Section 3, lines 431–432);
- `literature/papers/GomesPimentelSanchezMorgado2016/cpde_final.tex` (*Time-dependent mean-field games in the subquadratic case*, Section 2, line 298);
- `literature/books/mfg/GomesPimentelVoskanyan2016.pdf` (*Regularity Theory for Mean-Field Game Systems*, Chapter 10, §10.2, pp. 93–94, and Chapter 11, §11.2, p. 96), mapped in `paper_registry/analysis/GomesPimentelSanchezMorgado2015-2016.md` and `docs/TIME_DEPENDENT_EXISTENCE_PLAN.md`.

- **What they use**:
  1. **Banach's Contraction Mapping Theorem** (`evansPartialDifferentialEquations2010`, §9.2.1, Theorem 1, p. 534; used as in §9.2.1, Theorem 2, pp. 536–537): Applied on $X = C([0, T]; L^2(\mathbb{T}^d))$ (or short time intervals $[t_k, t_{k+1}]$) to solve the decoupled regularized Hamilton–Jacobi equation for a fixed density $m$.
  2. **Schauder's Fixed-Point Theorem** (`evansPartialDifferentialEquations2010`, §9.2.2, Theorem 3, p. 538; `GomesPimentelVoskanyan2016`, Theorem 10.2, Lemma 10.3, and Proposition 10.4, pp. 93–94):
     - Given $m \in C([0, T]; L^2(\mathbb{T}^d))$ (or in the closed convex subset $K$ of nonnegative mass-$1$ densities in $C([0, T]; L^2(\mathbb{T}^d))$), let $u$ solve the regularized HJB equation with coupling $g_\varepsilon(x, m)$ and let $\tilde m = \Phi(m)$ solve the linear Fokker–Planck equation with drift $-D_p H(x, Du)$.
     - Lemma 10.3 (p. 93) proves that $\Phi : C([0, T]; L^2(\mathbb{T}^d)) \to C([0, T]; L^2(\mathbb{T}^d))$ is continuous via $L^2$ energy estimates and Gronwall's inequality.
     - Proposition 10.4 (p. 94) proves that the image of $\Phi$ is precompact in $C([0, T]; L^2(\mathbb{T}^d))$ via uniform Sobolev/Hölder estimates and Arzelà–Ascoli.
     - Theorem 10.2 (p. 93) applies **Schauder's Fixed-Point Theorem** (in the closed convex set with precompact image form, or on the compact convex hull) to obtain a fixed point $m^\varepsilon = \Phi(m^\varepsilon)$, yielding a smooth solution $(u^\varepsilon, m^\varepsilon)$ of the mollified MFG system (`eq:smfg`).

### 1.3 Finite-Dimensional Variational Inequalities and Galerkin Approximations

- **Evans §9.1 (`evansPartialDifferentialEquations2010`, Lemma on p. 529 and Theorem 1 on p. 530)**:
  Uses **Brouwer's Fixed-Point Theorem** on $\overline{B}(0, r) \subset \mathbb{R}^m$ to prove the **Zeros of a Coercive Vector Field Lemma** ($v(x) \cdot x > 0$ on $\partial B(0, r) \implies \exists x \in B(0, r),\; v(x) = 0$), which constructs finite-dimensional Galerkin approximations for monotone PDEs.
- **Note on `FerreiraGomesUcer2025` and `GomesUcer2026`**:
  In this repository, the Minty–Browder / Hartman–Stampacchia theorem (`AnalysisBase.Monotone.exists_weak_vi` in `lean/AnalysisBase/Monotone/MintyBrowder.lean`) is already proved on `main` using **Sion's minimax theorem** (`Mathlib.Topology.Sion`, `Sion.exists_isSaddlePointOn`), so stationary and first-order VI existence do not wait on Brouwer. Nevertheless, Brouwer is required for **Schauder** and **Schaefer**, and providing Evans's §9.1 vector-field zero lemma as a 25-line corollary of Brouwer completes the textbook coverage of Evans §8.1.4, §9.1, and §9.2.

---

## 2. Inventory of Mathlib, Pinned `TauCeti`, Sibling Repos, and External Lean 4 Code

### 2.1 What Mathlib (`v4.35.0`) Already Has

We searched `.lake/packages/mathlib/Mathlib` for `brouwer`, `schauder`, `schaefer`, `kakutani`, `tychonoff`, `hairy`, `retract`, `fixedPoint`, `ContractingWith`, `IsCompactOperator`, `Sion`, `StdSimplex`, and `exists_norm_eq_iInf_of_complete_convex`:

| Topic | In Mathlib `v4.35.0`? | Exact Declarations & File | Notes |
|---|---|---|---|
| **Banach contraction** | **Yes** | `ContractingWith.exists_fixedPoint`, `ContractingWith.exists_fixedPoint'`, `ContractingWith.tendsto_iterate_fixedPoint` in `Mathlib/Topology/MetricSpace/Contracting.lean` | Proved both for `CompleteSpace α` and for complete invariant subsets `{s : Set α} (hs : IsComplete s) (hf : MapsTo f s s)`. |
| **Topological fixed-point basics** | **Yes** | `isFixedPt_of_tendsto_iterate`, `isClosed_fixedPoints` in `Mathlib/Dynamics/FixedPoints/Topology.lean` | Basic limit and closedness lemmas for `Function.IsFixedPt` and `Function.fixedPoints`. |
| **Order fixed points (Knaster–Tarski / Bourbaki–Witt)** | **Yes** | `OrderHom.lfp`, `fixedPoints.completeLattice` in `Mathlib/Order/FixedPoints.lean` | Lattice/cpo fixed points (not topological). |
| **Sion's minimax theorem** | **Yes** | `Sion.exists_isSaddlePointOn`, `Sion.iInf_iSup_eq_iSup_iInf` in `Mathlib/Topology/Sion.lean` | Proved via Helly's theorem on compact convex sets; already used in `lean/AnalysisBase/Monotone/MintyBrowder.lean`. |
| **Tychonoff product compactness** | **Yes** | `isCompact_pi_infinite`, `Pi.compactSpace` in `Mathlib/Topology/Compactness/Compact.lean` | Product compactness theorem (Tychonoff's *fixed-point* theorem on locally convex spaces is **not** in Mathlib). |
| **Hilbert projection onto closed convex sets** | **Yes** | `exists_norm_eq_iInf_of_complete_convex`, `norm_eq_iInf_iff_real_inner_le_zero` in `Mathlib/Analysis/InnerProductSpace/Projection/Minimal.lean` | Gives existence and the variational inequality characterization $\langle u - v, w - v \rangle \le 0$ for metric projection onto any nonempty complete convex subset $K$ of a real inner product space. |
| **Standard simplex & finite convex hulls** | **Yes** | `stdSimplex`, `isCompact_stdSimplex`, `convex_stdSimplex` in `Mathlib/Analysis/Convex/StdSimplex.lean`; ` Finset.convexHull_eq`, `Set.Finite.isCompact_convexHull` in `Mathlib/Analysis/Convex/Hull.lean` & `Mathlib/Analysis/Convex/Topology.lean` | `Set.Finite.isCompact_convexHull` already proves that the convex hull of a finite set in a real topological vector space is compact! |
| **Linear compact operators** | **Yes (linear only)** | `IsCompactOperator`, `isCompactOperator_iff_isCompact_closure_image_closedBall` in `Mathlib/Analysis/Normed/Operator/Compact/Basic.lean` | Defined via `∃ K, IsCompact K ∧ f ⁻¹' K ∈ 𝓝 0`; scaling to arbitrary bounded sets requires linearity (`f : M₁ →ₛₗ[σ₁₂] M₂`). Nonlinear compact maps need their own predicate `IsCompactMappingOn` / `IsCompactMapping`. |
| **Null-Lagrangian / zero-Jacobian measure zero** | **Yes** | `MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero` in `Mathlib/MeasureTheory/Function/Jacobian.lean` | Shows $\mu(f(s)) = 0$ if $\det Df = 0$ on $s$. |
| **Brouwer / No-Retraction / Hairy Ball / Degree ($n \ge 2$) / Kakutani / Schauder / Schaefer** | **No** | Absent from Mathlib `v4.35.0` | Confirmed by exhaustive search of `Mathlib/Topology`, `Mathlib/AlgebraicTopology`, `Mathlib/Analysis`, and `Mathlib/Dynamics`. |

### 2.2 What Pinned `TauCeti` (`v4.35.0`) Already Has

`TauCeti` is a pinned Lake dependency of `Lean4MFG` (`plan.md` §14, "Dependencies and vendoring", reachable from `Interface/` and `Spec/` modules). Inspection of `.lake/packages/TauCeti` reveals that **`TauCeti` already contains the complete singular homology machinery for spheres and disks, plus radial retractions on normed spaces**:

| Component | `TauCeti` File | Exact Declarations | Role in Fixed-Point Chain |
|---|---|---|---|
| **Reduced singular homology of $S^n$** | `TauCeti/AlgebraicTopology/Singular/Sphere.lean` | `TauCeti.reducedSingularHomologySphereIso`, `TauCeti.reducedSingularHomologyTopCatSphereIso`, `ModuleCat.finrank_reducedSingularHomology_sphere` | Proves $\tilde H_n(S^n; R) \cong R$ for the unit sphere $S^n \subset E$ of any $(n+1)$-dimensional real inner product space $E$ (including $n = 0$). |
| **Antipodal map degree on $S^n$** | `TauCeti/AlgebraicTopology/Singular/Sphere.lean` | `TauCeti.reducedSingularHomologyFunctor_map_sphere_neg`, `TauCeti.reducedSingularHomologyFunctor_map_diskBoundaryNeg` | Proves that $-1 : S^n \to S^n$ acts by $(-1)^{\operatorname{finrank} E}$ on $\tilde H_n(S^n; R)$ (which immediately gives the hairy ball theorem when $\operatorname{finrank} E$ is odd). |
| **Vanishing of reduced homology of contractible spaces (balls/disks)** | `TauCeti/AlgebraicTopology/Singular/Contractible.lean` & `TauCeti/AlgebraicTopology/Disk.lean` | `TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace`, `ModuleCat.subsingleton_reducedSingularHomology_of_contractibleSpace`, `TauCeti.TopCat.contractibleSpace_disk` | Proves $\tilde H_q(X; R) = 0$ for every contractible space $X$ (in particular `Metric.closedBall x₀ r` via `(convex_closedBall x₀ r).contractibleSpace`). |
| **Relative homology of $(D^n, S^{n-1})$ and Jordan–Brouwer** | `TauCeti/AlgebraicTopology/Singular/DiskSphere.lean` & `JordanBrouwer.lean` | `TauCeti.singularHomologyDiskBoundaryPairIso`, `TauCeti.natCard_zerothHomotopy_sphere_compl_range_eq_two` | Complete homology of disk-boundary pairs and Jordan–Brouwer separation. |
| **Radial retraction onto the closed ball** | `TauCeti/Analysis/Normed/Module/Ball/Retraction.lean` | `TauCeti.radialRetraction`, `TauCeti.radialRetraction_of_norm_le`, `TauCeti.radialRetraction_mem_closedBall`, `TauCeti.lipschitzWith_radialRetraction` | Defines $\rho_r(x) = \min(1, r/\|x\|) \cdot x$ on any normed space $E$, proves it maps $E \to \overline{B}(0, r)$, is the identity on $\overline{B}(0, r)$, and is $2$-Lipschitz (hence continuous). This is the exact cutoff operator $\tilde A = \rho_M \circ A$ in Evans's proof of **Schaefer's Fixed-Point Theorem** (§9.2.2, Theorem 4, eq. (18), p. 540)! |

### 2.3 Sibling Repositories and External Lean 4 Formalizations

- **Sibling repositories (`LpSpaces`, `WeakStrongMFG`, `StationaryMFG`, `EllipticPDE`)**:
  None of the sibling repositories contain a proof of Brouwer, Schauder, or Schaefer (an earlier note in `docs/TIME_DEPENDENT_EXISTENCE_PLAN.md` wondered whether `StationaryMFG` had a `FixPoint/Schauder.lean` module; inspection confirms `StationaryMFG` uses Minty–Browder via Sion's minimax theorem and has no `Schauder` or `Brouwer` file).
- **External Lean 4 repositories**:
  - `harfe/fixed-point-theorems-lean4` and `danlyng/Econlib` (`Econlib/FixedPoint/Schauder.lean`) formalize Brouwer's fixed-point theorem on the standard simplex via **Sperner's lemma** and barycentric/Freudenthal triangulation (~1,200–1,800 lines of custom combinatorial simplex infrastructure on older Lean 4 / Mathlib toolchains).
  - Neither is needed or competitive with `TauCeti`: because `TauCeti` is already a compiled Lake dependency of `Lean4MFG` and already proves $\tilde H_n(S^n; R) \cong R$ and $\tilde H_n(\overline{B}(0, 1); R) = 0$, the **no-retraction theorem** is a **~30-line functoriality corollary** of `TauCeti`!

---

## 3. Route Comparison and the Cheapest Honest Route

### 3.1 Comparing the Three Routes to Brouwer's Fixed-Point Theorem

| Route | Mechanism | Dependencies Used | Estimated New Lines in `Lean4MFG` | Pros & Cons |
|---|---|---|---:|---|
| **Route A (Recommended): Homological No-Retraction via `TauCeti`** | If $r : \overline{B}(0, 1) \to S(0, 1)$ is a continuous retraction ($r \circ \iota = \operatorname{id}_S$), then $\tilde H_{n-1}(\operatorname{id}_S) = \tilde H_{n-1}(r) \circ \tilde H_{n-1}(\iota)$ factors through $\tilde H_{n-1}(\overline{B}(0, 1); \mathbb{R}) = 0$, contradicting $\tilde H_{n-1}(S(0, 1); \mathbb{R}) \cong \mathbb{R} \ne 0$. Then ray projection gives Brouwer on $\overline{B}(x_0, R)$. | `TauCeti.reducedSingularHomologySphereIso`, `TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace` (in `Interface/NoRetraction.lean`) | **~60 lines** for `NoRetraction.lean` + **~130 lines** for `Brouwer.lean` | **Shortest by an order of magnitude.** Reuses `TauCeti`'s verified singular homology without duplicating a single line. `TauCeti` is confined to `Interface/NoRetraction.lean`, whose exported statement uses pure Mathlib types. |
| **Route B: Evans §8.1.4 Analytic Null-Lagrangian + Radial Mollification** | Prove $\int_B \det Dw\,dx = |B|$ for smooth $w$ with $w|_{\partial B} = \operatorname{id}$ via cofactor divergence identity $\sum_i (\operatorname{cof} Dw)_{ik, x_i} = 0$ and divergence theorem on balls; deduce $\det Dw = 0$ when $|w| = 1$; approximate continuous retractions by radial mollification. | Mathlib `ContDiffBump`, `Matrix.det`, multidimensional integration by parts on balls | **~550–700 lines** | Requires multidimensional divergence theorem on balls, mixed-partial symmetry for cofactor rows, and boundary correction after mollification. None of that is needed elsewhere in Part IA. |
| **Route C: Combinatorial Sperner's Lemma** | Define triangulations/subdivisions of $\Delta^n$, prove Sperner's lemma by induction on dimension via door-facet parity, pass to mesh $\to 0$. | Custom simplex triangulation types | **~1,200–1,800 lines** | Large combinatorial detour duplicating topological machinery already present in `TauCeti`. |

### 3.2 Two Key Simplifications in the Brouwer $\to$ Schauder $\to$ Schaefer Chain

Standard textbook proofs of Schauder and Schaefer (including Evans §9.2.2, pp. 538–540) invoke two auxiliary geometric facts that can look expensive to formalize naively, but admit elementary shortcuts using Mathlib's existing library:

1. **Passing from Brouwer on a closed ball $\overline{B}(0, R)$ to Brouwer on a nonempty compact convex set $K \subset E$ (avoiding the homeomorphism $K_\varepsilon \cong \overline{B}_{\mathbb{R}^{M_\varepsilon}}$)**:
   - In Step 2 of Theorem 3 (p. 539), Evans invokes the fact that the polytope $K_\varepsilon = \operatorname{conv}\{u_1, \dots, u_{N_\varepsilon}\}$ is homeomorphic to the closed unit ball in $\mathbb{R}^{M_\varepsilon}$ where $M_\varepsilon = \dim \operatorname{aff}(K_\varepsilon) \le N_\varepsilon$.
   - **Cheaper honest route (~45 lines)**:
     - Transfer $K \subset E$ along `ContinuousLinearEquiv.ofFinrankEq` to the finite-dimensional Hilbert space $F = \operatorname{EuclideanSpace} \mathbb{R} (\operatorname{Fin} (\operatorname{finrank} \mathbb{R} E))$.
     - Since $K \subset F$ is nonempty, compact (hence complete and bounded, $K \subset \overline{B}(0, R)$), and convex, Mathlib's **Hilbert projection theorem** (`exists_norm_eq_iInf_of_complete_convex` and `norm_eq_iInf_iff_real_inner_le_zero` in `Mathlib/Analysis/InnerProductSpace/Projection/Minimal.lean`) already gives for every $u \in F$ a point $\pi_K(u) \in K$ characterized by
       $$\forall w \in K,\quad \langle u - \pi_K(u),\, w - \pi_K(u) \rangle_{\mathbb{R}} \le 0.$$
     - Adding the inequalities for $u_1$ (with $w = \pi_K(u_2)$) and $u_2$ (with $w = \pi_K(u_1)$) gives $\|\pi_K(u_1) - \pi_K(u_2)\|^2 \le \langle u_1 - u_2, \pi_K(u_1) - \pi_K(u_2) \rangle \le \|u_1 - u_2\| \|\pi_K(u_1) - \pi_K(u_2)\|$, so $\pi_K : F \to F$ is **$1$-Lipschitz** (`LipschitzWith 1`), maps $F$ into $K$, and satisfies $\pi_K(x) = x$ on $K$.
     - Applying `brouwer_fixedPoint_closedBall` to $f \circ \pi_K : \overline{B}(0, R) \to \overline{B}(0, R)$ immediately yields a fixed point $x \in \overline{B}(0, R)$ with $x = f(\pi_K(x)) \in K$, hence $\pi_K(x) = x$ and $f(x) = x$!

2. **Proving Schauder in the precompact-image form directly, and deducing Schaefer without Mazur's compact-convex-hull theorem**:
   - In Evans §9.2.2, Theorem 3 is proved for a compact convex set $K$, and Theorem 4 (Schaefer, p. 540) forms $K = \overline{\operatorname{conv}}(\tilde A(B(0, M)))$ and invokes Mazur's theorem that the closed convex hull of a precompact set in a Banach space is compact.
   - **Cheaper honest route (~0 extra lines — prove `schauder_fixedPoint_of_isCompact_closure_image` directly via the Schauder projection)**:
     - Suppose $K \subset E$ is nonempty, closed, and convex, $A : K \to K$ is continuous, and $C := \overline{A(K)}$ is compact (note $C \subset K$ since $K$ is closed).
     - For each $\varepsilon = \frac{1}{n+1} > 0$, cover the compact set $C = \overline{A(K)}$ by finitely many open balls $B(u_i, \varepsilon)$ with centers $u_1, \dots, u_N \in C \subset K$.
     - Define the **Schauder projection** $P_\varepsilon : C \to \operatorname{conv}\{u_1, \dots, u_N\} =: K_\varepsilon \subset K$ using the tent weights
       $$\mu_i(u) := \max(0,\, \varepsilon - \|u - u_i\|), \qquad P_\varepsilon(u) := \frac{\sum_{i=1}^N \mu_i(u)\, u_i}{\sum_{i=1}^N \mu_i(u)}$$
       (using $\max(0, \varepsilon - \|u - u_i\|)$ rather than $\operatorname{dist}(u, K \setminus B(u_i, \varepsilon))$ avoids the edge case where $K \setminus B(u_i, \varepsilon) = \emptyset$!).
     - Since $K_\varepsilon = \operatorname{conv}\{u_1, \dots, u_N\}$ is a nonempty compact convex subset of the finite-dimensional subspace $\operatorname{span}_{\mathbb{R}}\{u_1, \dots, u_N\}$ (compactness of $K_\varepsilon$ is already in Mathlib as `Finset.isCompact_convexHull` / `Set.Finite.isCompact_convexHull`!) and $K_\varepsilon \subset K$, the composition $P_\varepsilon \circ A|_{K_\varepsilon} : K_\varepsilon \to K_\varepsilon$ has a fixed point $u_n \in K_\varepsilon \subset K$ by `brouwer_fixedPoint_compact_convex`.
     - Then $\|u_n - A(u_n)\| = \|P_\varepsilon(A(u_n)) - A(u_n)\| < \frac{1}{n+1}$. Since $A(u_n) \in A(K) \subset C$ and $C$ is compact, a subsequence $A(u_{n_k})$ converges to some $u \in C \subset K$; hence $u_{n_k} \to u$, and continuity of $A$ gives $A(u) = u$.
     - **Result**:
       1. `schauder_fixedPoint_compact_convex` (Evans §9.2.2, Theorem 3) is the immediate 5-line specialization where $K$ itself is compact ($C = \overline{A(K)} \subset K$ is a closed subset of the compact set $K$, hence compact by `IsCompact.of_isClosed_subset`).
       2. `schauder_fixedPoint_of_isCompact_closure_image` is simultaneously available for `GomesPimentelVoskanyan2016` Theorem 10.2!
       3. `schaefer_fixedPoint_on_convex` (`FerreiraGomesTada2021` Theorem `thm:SFPT` and Evans §9.2.2 p. 540) follows in **~45 lines** by applying `schauder_fixedPoint_of_isCompact_closure_image` to $K_R := K \cap \overline{B}(0, R)$ and $\tilde A(u) := \operatorname{radialRetraction} R (A u) = \min(1, R / \|A u\|) \cdot A u$, with **no need for Mazur's theorem**!

---

## 4. Proposed Module Layout and Verified Lean 4 Statements

### 4.1 Directory and Module Layout

In accordance with `plan.md` §2 and `book/structure.toml`, the chapter lives at `AnalysisBase/FixedPoints`:

| Path | Contents | Est. Lines |
|---|---|---:|
| `lean/AnalysisBase/FixedPoints/Banach.lean` | `existsUnique_fixedPoint_of_contractingWith` (Evans §9.2.1 Theorem 1 wrapper on complete/closed subsets with Picard iteration convergence) | ~60 |
| `lean/AnalysisBase/FixedPoints/Interface/NoRetraction.lean` | `no_retraction_closedBall_sphere` proved from `TauCeti.reducedSingularHomologySphereIso` and `TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace`; also re-exports radial retraction properties on closed balls | ~75 |
| `lean/AnalysisBase/FixedPoints/Brouwer.lean` | Ray retraction from a fixed-point-free self-map of $\overline{B}(x_0, R)$, `brouwer_fixedPoint_closedBall` (Evans §8.1.4 Theorem 3), `exists_lipschitz_retraction_of_complete_convex` (from Mathlib's Hilbert projection), `brouwer_fixedPoint_compact_convex`, and `exists_zero_of_inner_pos_on_sphere` (Evans §9.1 Lemma) | ~140 |
| `lean/AnalysisBase/FixedPoints/Schauder.lean` | Tent functions $\mu_i(u) = \max(0, \varepsilon - \|u - u_i\|)$, `exists_schauder_projection` (Evans §9.2.2 Step 1, eq. (16)), `schauder_fixedPoint_of_isCompact_closure_image`, and `schauder_fixedPoint_compact_convex` (Evans §9.2.2 Theorem 3) | ~120 |
| `lean/AnalysisBase/FixedPoints/Schaefer.lean` | `IsCompactMappingOn`, `IsCompactMapping` (Evans §9.2.2 Definition), `schaefer_fixedPoint_on_convex` (`FerreiraGomesTada2021` Theorem `thm:SFPT` & Evans §9.2.2 p. 540), and `schaefer_fixedPoint` (Evans §9.2.2 Theorem 4) | ~85 |
| **Total library code** | **5 files** | **~480 lines** |

Corresponding challenge, vault, and book folders:
- `Challenges/AnalysisBase/FixedPoints/{Banach,Brouwer,Schauder,Schaefer}.lean` (+ `.json` comparator descriptors)
- `vault/AnalysisBase/FixedPoints/` (one note per public definition and theorem)
- `book/AnalysisBase/FixedPoints/` (registered under Part IA in `book/structure.toml` when the first task lands)

### 4.2 Dependency Graph

```mermaid
flowchart TD
  TC["TauCeti.AlgebraicTopology.Singular.Sphere & Contractible"] --> NR["AnalysisBase.FixedPoints.Interface.NoRetraction\n(no_retraction_closedBall_sphere)"]
  MP["Mathlib.Analysis.InnerProductSpace.Projection.Minimal\n(exists_norm_eq_iInf_of_complete_convex)"] --> BR["AnalysisBase.FixedPoints.Brouwer\n(brouwer_fixedPoint_closedBall,\nbrouwer_fixedPoint_compact_convex,\nexists_zero_of_inner_pos_on_sphere)"]
  NR --> BR
  BR --> SC["AnalysisBase.FixedPoints.Schauder\n(exists_schauder_projection,\nschauder_fixedPoint_of_isCompact_closure_image,\nschauder_fixedPoint_compact_convex)"]
  SC --> SF["AnalysisBase.FixedPoints.Schaefer\n(IsCompactMappingOn, IsCompactMapping,\nschaefer_fixedPoint_on_convex,\nschaefer_fixedPoint)"]
  MC["Mathlib.Topology.MetricSpace.Contracting"] --> BA["AnalysisBase.FixedPoints.Banach\n(existsUnique_fixedPoint_of_contractingWith)"]
```

### 4.3 Verified Lean 4 Signatures (`AnalysisBase.FixedPoints`)

The following declarations were compiled together with `lake env lean` (exit code 0):

```lean
import Mathlib

open Set Filter Metric Bornology Function
open scoped Topology

namespace AnalysisBase.FixedPoints

/-!
### 1. Banach Contraction Fixed-Point Theorem on Closed Subsets (Evans §9.2.1 Theorem 1)
-/

/-- **Banach's Fixed-Point Theorem on a complete/closed subset** (Evans, §9.2.1, Theorem 1).
If `s` is a nonempty complete subset of a metric space `X` (for instance, a nonempty closed subset
of a Banach space) and `f : X → X` maps `s` into `s` and is a contraction on `s` with constant
`K < 1`, then `f` has a unique fixed point in `s`. -/
theorem existsUnique_fixedPoint_of_contractingWith
    {X : Type*} [MetricSpace X] {s : Set X} (hs_complete : IsComplete s) (hs_ne : s.Nonempty)
    {f : X → X} (hf_maps : MapsTo f s s) {K : NNReal} (hK : K < 1)
    (hf_lip : LipschitzOnWith K f s) :
    ∃! x, x ∈ s ∧ IsFixedPt f x := by
  sorry

/-!
### 2. No-Retraction and Brouwer's Fixed-Point Theorem (Evans §8.1.4 Theorem 3 & §9.1 Lemma)
-/

/-- **No-Retraction Theorem for the Closed Ball onto the Sphere**
(Evans, §8.1.4, Steps 1–3 of Theorem 3; deduced in `Interface/NoRetraction.lean` from
`TauCeti.reducedSingularHomologySphereIso` and
`TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace`).
In a finite-dimensional real normed space `E` of positive dimension, there is no continuous map
`r : E → E` that maps `closedBall x₀ R` (`R > 0`) into `sphere x₀ R` and fixes `sphere x₀ R`
pointwise. -/
theorem no_retraction_closedBall_sphere
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 0 < Module.finrank ℝ E) (x₀ : E) {R : ℝ} (hR : 0 < R)
    {r : E → E} (hr_cont : ContinuousOn r (closedBall x₀ R))
    (hr_maps : MapsTo r (closedBall x₀ R) (sphere x₀ R))
    (hr_id : ∀ x ∈ sphere x₀ R, r x = x) :
    False := by
  sorry

/-- **Brouwer's Fixed-Point Theorem on a Closed Ball**
(Evans, §8.1.4, Theorem 3).
Every continuous self-map of a closed ball `closedBall x₀ R` (`R ≥ 0`) in a finite-dimensional
real normed space `E` has a fixed point in `closedBall x₀ R`. -/
theorem brouwer_fixedPoint_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (x₀ : E) {R : ℝ} (hR : 0 ≤ R) {f : E → E}
    (hf_cont : ContinuousOn f (closedBall x₀ R))
    (hf_maps : MapsTo f (closedBall x₀ R) (closedBall x₀ R)) :
    ∃ x ∈ closedBall x₀ R, f x = x := by
  sorry

/-- **Hilbert-Space Metric Retraction onto a Nonempty Complete Convex Set**
(built from Mathlib's `exists_norm_eq_iInf_of_complete_convex` and
`norm_eq_iInf_iff_real_inner_le_zero`).
For any nonempty complete convex subset `K` of a real inner product space `F`, there exists a
`1`-Lipschitz retraction `π : F → F` mapping `F` into `K` and fixing `K` pointwise. -/
theorem exists_lipschitz_retraction_of_complete_convex
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {K : Set F} (hK_ne : K.Nonempty) (hK_complete : IsComplete K) (hK_conv : Convex ℝ K) :
    ∃ π : F → F, LipschitzWith 1 π ∧ range π ⊆ K ∧ ∀ x ∈ K, π x = x := by
  sorry

/-- **Brouwer's Fixed-Point Theorem on a Compact Convex Set**
(Evans, §8.1.4, Theorem 3 and §9.2.2, Step 2 of Theorem 3).
Every continuous self-map of a nonempty compact convex subset `K` of a finite-dimensional real
normed space `E` has a fixed point in `K`. -/
theorem brouwer_fixedPoint_compact_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK_ne : K.Nonempty) (hK_compact : IsCompact K) (hK_conv : Convex ℝ K)
    {f : E → E} (hf_cont : ContinuousOn f K) (hf_maps : MapsTo f K K) :
    ∃ x ∈ K, f x = x := by
  sorry

/-- **Zeros of a Coercive Continuous Vector Field on a Ball**
(Evans, §9.1, Lemma, p. 529).
If `v : E → E` is continuous on `closedBall 0 R` (`R > 0`) in a finite-dimensional real inner
product space `E` and satisfies `0 < inner ℝ (v x) x` for all `x ∈ sphere 0 R`, then there exists
`x ∈ ball 0 R` such that `v x = 0`. -/
theorem exists_zero_of_inner_pos_on_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : ℝ} (hR : 0 < R) {v : E → E} (hv_cont : ContinuousOn v (closedBall 0 R))
    (hv_sphere : ∀ x ∈ sphere (0 : E) R, 0 < @inner ℝ E _ (v x) x) :
    ∃ x ∈ ball (0 : E) R, v x = 0 := by
  sorry

/-!
### 3. Schauder Projection and Schauder's Fixed-Point Theorem (Evans §9.2.2 Theorem 3)
-/

/-- **Schauder Projection Lemma** (Evans, §9.2.2, Step 1 of Theorem 3, eq. (16)).
Given a nonempty compact subset `C` of a real normed space `E`, a convex subset `K ⊆ E` with
`C ⊆ K`, and `ε > 0`, there exist a nonempty finite set `F : Finset E` with `↑F ⊆ C` and a
continuous map `P : E → E` such that `P` maps `C` into `convexHull ℝ (↑F : Set E) ⊆ K` and
`‖P u - u‖ < ε` for all `u ∈ C`. -/
theorem exists_schauder_projection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C K : Set E} (hC_ne : C.Nonempty) (hC_compact : IsCompact C)
    (hK_conv : Convex ℝ K) (hCK : C ⊆ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset E) (P : E → E),
      (↑F : Set E) ⊆ C ∧ F.Nonempty ∧ ContinuousOn P C ∧
      MapsTo P C (convexHull ℝ (↑F : Set E)) ∧
      convexHull ℝ (↑F : Set E) ⊆ K ∧
      ∀ u ∈ C, ‖P u - u‖ < ε := by
  sorry

/-- **Schauder's Fixed-Point Theorem (Compact Convex Set Form)**
(Evans, §9.2.2, Theorem 3, p. 538).
If `K` is a nonempty compact convex subset of a real normed space `E` and `A : E → E` is
continuous on `K` with `MapsTo A K K`, then `A` has a fixed point in `K`. -/
theorem schauder_fixedPoint_compact_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK_ne : K.Nonempty) (hK_compact : IsCompact K) (hK_conv : Convex ℝ K)
    {A : E → E} (hA_cont : ContinuousOn A K) (hA_maps : MapsTo A K K) :
    ∃ u ∈ K, A u = u := by
  sorry

/-- **Schauder's Fixed-Point Theorem (Closed Convex Set with Precompact Image Form)**
(Evans, §9.2.2, Theorem 3 variant; used directly in `GomesPimentelVoskanyan2016` Theorem 10.2 and
in the proof of Schaefer's theorem).
If `K` is a nonempty closed convex subset of a real normed space `E`, `A : E → E` is continuous on
`K` with `MapsTo A K K`, and `closure (A '' K)` is compact, then `A` has a fixed point in `K`. -/
theorem schauder_fixedPoint_of_isCompact_closure_image
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {A : E → E} (hA_cont : ContinuousOn A K) (hA_maps : MapsTo A K K)
    (hA_compact : IsCompact (closure (A '' K))) :
    ∃ u ∈ K, A u = u := by
  sorry

/-!
### 4. Nonlinear Compact Mappings and Schaefer's Fixed-Point Theorem (Evans §9.2.2 Theorem 4)
-/

/-- **Compact Nonlinear Mapping on a Subset** (Evans, §9.2.2, Definition, p. 539).
A mapping `A : E → F` is *compact on `K`* if for every bounded subset `S ⊆ K`, the closure
`closure (A '' S)` is compact in `F`. -/
def IsCompactMappingOn
    {E F : Type*} [SeminormedAddCommGroup E] [TopologicalSpace F]
    (A : E → F) (K : Set E) : Prop :=
  ∀ S, S ⊆ K → Bornology.IsBounded S → IsCompact (closure (A '' S))

/-- **Compact Nonlinear Mapping on the Whole Space** (Evans, §9.2.2, Definition, p. 539). -/
def IsCompactMapping
    {E F : Type*} [SeminormedAddCommGroup E] [TopologicalSpace F]
    (A : E → F) : Prop :=
  ∀ S, Bornology.IsBounded S → IsCompact (closure (A '' S))

/-- **Schaefer's Fixed-Point Theorem on a Closed Convex Subset Containing `0`**
(Evans, §9.2.2, p. 540, "A fixed point theorem for convex sets";
`FerreiraGomesTada2021`, Theorem `thm:SFPT`).
Let `K` be a closed convex subset of a real normed space `E` with `0 ∈ K`. Suppose `A : E → E`
is continuous on `K`, maps `K` into `K`, is a compact mapping on `K`, and the a priori bound set
`{u ∈ K | ∃ λ ∈ Icc (0 : ℝ) 1, u = λ • A u}` is bounded. Then `A` has a fixed point in `K`. -/
theorem schaefer_fixedPoint_on_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_zero : (0 : E) ∈ K)
    {A : E → E} (hA_cont : ContinuousOn A K) (hA_maps : MapsTo A K K)
    (hA_compact : IsCompactMappingOn A K)
    (h_apriori : Bornology.IsBounded {u ∈ K | ∃ t ∈ Icc (0 : ℝ) 1, u = t • A u}) :
    ∃ u ∈ K, A u = u := by
  sorry

/-- **Schaefer's Fixed-Point Theorem on a Banach/Normed Space**
(Evans, §9.2.2, Theorem 4, p. 539).
Suppose `A : E → E` is continuous and compact on a real normed space `E`, and the set
`{u : E | ∃ λ ∈ Icc (0 : ℝ) 1, u = λ • A u}` is bounded. Then `A` has a fixed point. -/
theorem schaefer_fixedPoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → E} (hA_cont : Continuous A) (hA_compact : IsCompactMapping A)
    (h_apriori : Bornology.IsBounded {u : E | ∃ t ∈ Icc (0 : ℝ) 1, u = t • A u}) :
    ∃ u : E, A u = u := by
  sorry

end AnalysisBase.FixedPoints
```

> **Note on completeness vs. compactness hypotheses**: Notice that in `schauder_fixedPoint_compact_convex`, `schauder_fixedPoint_of_isCompact_closure_image`, `schaefer_fixedPoint_on_convex`, and `schaefer_fixedPoint`, `[CompleteSpace E]` does not even need to be assumed as a typeclass hypothesis once precompactness is stated as `IsCompact (closure (A '' S))`, because `IsCompact` is already absolute and `Finset.isCompact_convexHull` holds in any real topological vector space! This follows `plan.md` §14 ("Ask only for the structure the argument uses").

---

## 5. Atomic Task Packets, Order of Work, and Risks

Each packet below is self-contained, fits comfortably within a single worker session (<150 lines of Lean), and follows the dependency order in Section 4.2:

| Packet ID | Target Module | Target Declarations | Depends On | Est. Lines |
|---|---|---|---|---:|
| **`FP-BANACH`** | `lean/AnalysisBase/FixedPoints/Banach.lean` | `existsUnique_fixedPoint_of_contractingWith` | Mathlib `ContractingWith.exists_fixedPoint'` | ~60 |
| **`FP-NO-RETRACTION`** | `lean/AnalysisBase/FixedPoints/Interface/NoRetraction.lean` | `no_retraction_closedBall_sphere` | `TauCeti.reducedSingularHomologySphereIso`, `TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace` | ~75 |
| **`FP-BROUWER`** | `lean/AnalysisBase/FixedPoints/Brouwer.lean` | `brouwer_fixedPoint_closedBall`, `exists_lipschitz_retraction_of_complete_convex`, `brouwer_fixedPoint_compact_convex`, `exists_zero_of_inner_pos_on_sphere` | `FP-NO-RETRACTION`, Mathlib `exists_norm_eq_iInf_of_complete_convex` | ~140 |
| **`FP-SCHAUDER`** | `lean/AnalysisBase/FixedPoints/Schauder.lean` | `exists_schauder_projection`, `schauder_fixedPoint_of_isCompact_closure_image`, `schauder_fixedPoint_compact_convex` | `FP-BROUWER` | ~120 |
| **`FP-SCHAEFER`** | `lean/AnalysisBase/FixedPoints/Schaefer.lean` | `IsCompactMappingOn`, `IsCompactMapping`, `schaefer_fixedPoint_on_convex`, `schaefer_fixedPoint` | `FP-SCHAUDER` | ~85 |

### Risks and Mitigations

1. **Ray-retraction algebra on arbitrary norms vs. Euclidean norm in `FP-BROUWER`**:
   - *Risk*: Given $f : \overline{B}(0, 1) \to \overline{B}(0, 1)$ with $f(x) \ne x$, the explicit quadratic formula for the ray intersection $t(x) > 0$ such that $\|x + t(x)(x - f(x))\| = 1$ requires an inner product norm so that $t(x)$ is a closed-form continuous function of $x$.
   - *Mitigation*: Prove `no_retraction_closedBall_sphere` and `brouwer_fixedPoint_closedBall` first on `EuclideanSpace ℝ (Fin n)` using the explicit inner-product quadratic root
     $$t(x) = \frac{-\langle x, x - f(x) \rangle + \sqrt{\langle x, x - f(x) \rangle^2 + \|x - f(x)\|^2 (1 - \|x\|^2)}}{\|x - f(x)\|^2} \ge 0,$$
     then deduce `brouwer_fixedPoint_compact_convex` for any finite-dimensional real normed space $E$ by transferring $K$ to `EuclideanSpace ℝ (Fin (Module.finrank ℝ E))` via `(FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq ...).some`, and finally deduce `brouwer_fixedPoint_closedBall` on $E$ as a 1-line specialization of `brouwer_fixedPoint_compact_convex` (since `closedBall x₀ R` in $E$ is compact and convex by `ProperSpace.isCompact_closedBall` and `convex_closedBall`)! That completely avoids solving ray intersection in a non-inner-product norm!
2. **Restricting `brouwer_fixedPoint_compact_convex` to the finite-dimensional span in `FP-SCHAUDER`**:
   - *Risk*: In `schauder_fixedPoint_of_isCompact_closure_image`, the ambient space $E$ is infinite-dimensional, while `brouwer_fixedPoint_compact_convex` requires `[FiniteDimensional ℝ F]`.
   - *Mitigation*: Given the finite set $F : \operatorname{Finset} E$ from `exists_schauder_projection`, let $V := \operatorname{Submodule.span} \mathbb{R} (F : \operatorname{Set} E) \le E$. Mathlib's `Submodule.finiteDimensional_span_finset` automatically provides `FiniteDimensional ℝ V`, and the preimage of `convexHull ℝ (F : Set E)` under `V.subtype` is convex and compact in $V$ (since `V.subtype` is an isometric embedding). Applying `brouwer_fixedPoint_compact_convex` in $V$ and pushing forward by `V.subtype` takes ~20 lines.
