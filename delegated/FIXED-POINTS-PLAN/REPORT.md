# Report for `FIXED-POINTS-PLAN`

## Summary of Work

1. **Mapped What the Time-Dependent MFG Papers Need (with Exact Citations)**:
   - **`FerreiraGomesTada2021` (`literature/papers/FerreiraGomesTada2021/FGT_Jan2020.tex`)**:
     - States **Schaefer's fixed-point theorem on a closed convex subset $X$ containing $0$** in Theorem `thm:SFPT` (lines 1607–1616, matching Evans `evansPartialDifferentialEquations2010`, §9.2.2, p. 540, *"A fixed point theorem for convex sets"*).
     - Applies Theorem `thm:SFPT` in Proposition `ExiUniS1` (lines 1620–1746) to the nonlinear elliptic-in-space-time regularized operator $A : \widetilde{\mathcal{A}}_0 \times \widetilde{\mathcal{B}}_0 \to \widetilde{\mathcal{A}}_0 \times \widetilde{\mathcal{B}}_0$ in $H^{2k}(\Omega_T)^2$, using continuity and compactness from Proposition `ACC` (lines 1429–1603) and the uniform $\lambda$-a priori bound on $w = \lambda A[w]$, to prove Theorems `MT` (line 1887) and `TOP` (line 245).
   - **`GomesPimentelSanchezMorgado2015` (`super-April2015.tex`, lines 431–432), `GomesPimentelSanchezMorgado2016` (`cpde_final.tex`, line 298), and `GomesPimentelVoskanyan2016` (§10.2 Theorem 10.2, Lemma 10.3, Proposition 10.4, pp. 93–94, and §11.2 p. 96)**:
     - Use **Banach's contraction mapping theorem** (Evans §9.2.1, Theorem 1) for short-time decoupled Picard steps and **Schauder's fixed-point theorem** (Evans §9.2.2, Theorem 3, in the precompact-image form) on $C([0, T]; L^2(\mathbb{T}^d))$ to obtain smooth solutions $(u^\varepsilon, m^\varepsilon)$ of the mollified second-order MFG system (`eq:smfg`).
   - **Evans (`evansPartialDifferentialEquations2010`)**:
     - Mapped exact theorem numbering and proofs in §8.1.4 Theorem 3 (Brouwer's Fixed Point Theorem, pp. 463–464), §9.1 Lemma (Zeros of a coercive vector field, p. 529), §9.2.1 Theorem 1 (Banach's Fixed Point Theorem, p. 534) & Theorem 2 (p. 536), and §9.2.2 Theorem 3 (Schauder's Fixed Point Theorem, pp. 538–539), Definition of compact nonlinear mapping (p. 539), Theorem 4 (Schaefer's Fixed Point Theorem, pp. 539–540), and the convex-set variant of Schaefer (p. 540).

2. **Inventoried Mathlib (`v4.35.0`), Pinned `TauCeti` (`v4.35.0`), Sibling Repos, and External Lean 4 Code**:
   - **Mathlib (`v4.35.0`)**: Has `ContractingWith.exists_fixedPoint'` (`Mathlib/Topology/MetricSpace/Contracting.lean`), `isFixedPt_of_tendsto_iterate` & `isClosed_fixedPoints` (`Mathlib/Dynamics/FixedPoints/Topology.lean`), `Sion.exists_isSaddlePointOn` (`Mathlib/Topology/Sion.lean`), Tychonoff product compactness `isCompact_pi_infinite`, Hilbert convex metric projection `exists_norm_eq_iInf_of_complete_convex` & `norm_eq_iInf_iff_real_inner_le_zero` (`Mathlib/Analysis/InnerProductSpace/Projection/Minimal.lean`), `Set.Finite.isCompact_convexHull` (`Mathlib/Analysis/Convex/Topology.lean`), and linear `IsCompactOperator` (`Mathlib/Analysis/Normed/Operator/Compact/Basic.lean`). It has **no** Brouwer, no-retraction, hairy ball, degree theory ($n \ge 2$), Kakutani, Schauder, or Schaefer.
   - **Pinned `TauCeti` (`v4.35.0`)**: Already contains:
     - `TauCeti.reducedSingularHomologySphereIso` ($\tilde H_n(S^n; R) \cong R$) and `TauCeti.reducedSingularHomologyFunctor_map_sphere_neg` in `TauCeti/AlgebraicTopology/Singular/Sphere.lean`,
     - `TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace` ($\tilde H_q(X; R) = 0$ for contractible $X$) in `TauCeti/AlgebraicTopology/Singular/Contractible.lean`,
     - `TauCeti.radialRetraction` ($\min(1, r/\|x\|) \cdot x$) and `TauCeti.lipschitzWith_radialRetraction` in `TauCeti/Analysis/Normed/Module/Ball/Retraction.lean`.
   - **Cheapest Honest Route (~480 lines total across 5 files)**:
     1. Deduce `no_retraction_closedBall_sphere` in `lean/AnalysisBase/FixedPoints/Interface/NoRetraction.lean` (~75 lines) by functoriality of `TauCeti.reducedSingularHomologyFunctor` applied to $S(0, 1) \hookrightarrow \overline{B}(0, 1) \xrightarrow{r} S(0, 1)$.
     2. Deduce `brouwer_fixedPoint_closedBall` on `EuclideanSpace ℝ (Fin n)` via the explicit inner-product quadratic ray retraction, extend to `brouwer_fixedPoint_compact_convex` on any finite-dimensional real normed space $E$ using the $1$-Lipschitz Hilbert metric retraction onto complete convex sets (`exists_lipschitz_retraction_of_complete_convex`, built from Mathlib's `exists_norm_eq_iInf_of_complete_convex` + `norm_eq_iInf_iff_real_inner_le_zero`, completely avoiding the polytope-to-ball homeomorphism!), and deduce `brouwer_fixedPoint_closedBall` on $E$ and Evans's §9.1 vector-field zero lemma (`~140 lines`).
     3. Prove `exists_schauder_projection` using tent functions $\mu_i(u) = \max(0, \varepsilon - \|u - u_i\|)$ and prove `schauder_fixedPoint_of_isCompact_closure_image` directly, yielding both `schauder_fixedPoint_compact_convex` (Evans §9.2.2 Theorem 3) and the precompact-image form without needing Mazur's compact-convex-hull theorem (`~120 lines`).
     4. Prove `schaefer_fixedPoint_on_convex` (`FerreiraGomesTada2021` Theorem `thm:SFPT` & Evans §9.2.2 p. 540) and `schaefer_fixedPoint` (Evans §9.2.2 Theorem 4) via radial cutoff onto $K \cap \overline{B}(0, R)$ (`~85 lines`).

3. **Verification**:
   - Typechecked all 11 proposed theorem signatures and 2 definitions (`IsCompactMappingOn`, `IsCompactMapping`) with `lake env lean` (exit code 0) and removed the temporary scratch file.
   - Wrote the complete plan in `docs/FIXED_POINTS_PLAN.md`.
