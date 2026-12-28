# PDEBase audit and refactoring proposal · v2

Source baseline `3bbec98e`, 1 December 2026. Paths below are relative to `lean/` unless specified otherwise. This is a static source audit. Import directions and the module inventory were examined across the base. The proposed theorem changes come from reading selected signatures, proofs, and callers. The Lean snippets are implementation sketches in the original modules’ local notation. They have not been elaborated.

## Assessment

The division by equation family is working. The 149 modules under `PDEBase/` contain 81,974 lines. Their direct imports are rooted in Mathlib, AnalysisBase, PDEBase, and TauCeti. Direct TauCeti imports occur only in the four Interface modules. There is evidence of good internal factoring. Both elliptic and parabolic maximum principles already use `PDEBase.SecondOrderTest`; Kirchhoff uses SphericalMeans; and the terminal-value viscosity comparison uses time reversal to reuse the initial-value theory. Retain these dependency directions.

The weakness is the ownership of elementary analytic lemmas. Independent developments reconstruct the same periodic integration formula, interval Hilbert space, or touching argument inside private sections. A private name search was used to locate candidates. The cases below also have matching mathematical statements, an existing stronger result, or a specific specialization argument.

The ledger at the audit snapshot records 112 PDEBase theorem notes, 81 challenge passes and 31 with no formal statement. Across all 138 PDEBase notes, 82 are approved and 56 are pending. These counts describe the ledger; many internal Lean declarations have no separate note.

## 1. Periodic cell calculus for Fokker–Planck and its adjoint

**First patch.** The existing public `AnalysisBase.Sobolev.CylinderGreen.integral_partialDeriv_eq_zero_c1` (CylinderGreen.lean, line 353) takes exactly the function, periodicity, and coordinate hypotheses of `PDEBase/FokkerPlanck/ClassicalBasics.lean:109`. Equivalent private proofs occur in AdjointEstimates and EntropyDissipation, and a primed version in RelativeEntropyIntegral. Replace each compatible proof with this call, then remove the wrapper when its callers can use the public name directly.

```lean
exact AnalysisBase.Sobolev.CylinderGreen.integral_partialDeriv_eq_zero_c1 hf hfp i
```

If importing CylinderGreen introduces an unnecessarily broad dependency, move the implementation and its elementary box lemma to a low-level periodic integration module in AnalysisBase.Domains. Keep the original public CylinderGreen declaration as a forwarding theorem. The existing smooth version in TorusModel and the private C¹ proof in TorusChainRule are additional reuse sites. Compare dependencies before placing the new module.

**Second patch.** Share closed-cell compactness (seven unprimed copies across FP and HJ, plus a primed version) and the spatial and temporal slice calculus. Start with ClassicalBasics, AdjointEstimates and EntropyDissipation. Preserve the generic codomain of the spatial slice lemma and the one-sided time derivative on the closed time interval. The compact closed cell bounds the half-open integration cell; they serve different purposes.

**Useful generalization.** Both public mass-conservation theorems already call `mass_conservation_of_zero_slice_integral`. The remaining duplication is in proving that the time-derivative slice integrates to zero. Introduce a periodic flux lemma for a coordinate family of C¹ fluxes. Use the sum of the componentwise identities and verify integrability before commuting the finite sum with the integral. Apply it with fluxes `bᵢ m` for transport and `bᵢ m − ∂ᵢm` for diffusion. Require spatial C¹ regularity and periodicity of each flux at the time in question. Time regularity belongs to the density in the mass-balance argument. The existing regularity assumptions on each public corollary suffice.

**Acceptance.** Rebuild ClassicalBasics, AdjointEstimates, EntropyDissipation, RelativeEntropyIntegral, and the MFG consumers TimeDependentExistence.LogarithmicIdentity and TimeDependentExistence.CongestionBounds. A single proof should handle periodic differentiation under spatial integration across those four PDE modules.

## 2. Interval Dirichlet existence as a Sturm–Liouville specialization

At `PDEBase/Elliptic/IntervalDirichlet.lean:445` the bilinear form is the case $p=q=1$ of `IntervalSturmLiouville.lean:651`. The conclusions match beyond existence. Both include energy minimization, equality of continuous representatives on the closed interval, and a.e. uniqueness of the weak derivative. The general module has no import of IntervalDirichlet.

**First patch.** Make the constant-coefficient theorem delegate to the variable-coefficient theorem. A candidate replacement for its proof body is

```lean
simpa only [one_mul] using
  (interval_sturm_liouville_dirichlet_weak_solution
    (p := fun _ => 1) (q := fun _ => 1) (α := 1)
    zero_lt_one contDiff_const (fun _ _ => le_rfl)
    continuousOn_const (fun _ _ => zero_le_one) hf)
```

Use the existing name and signature for the public constant-coefficient result. Check which private helpers still serve the classical regularity and comparison theorems before removing them. Prefer an import of a focused weak-existence module if importing all of SturmLiouville also pulls in the unrelated Neumann proofs.

**Second patch.** The proof of weak existence uses `hp : ContDiff ℝ 1 p` just once, at line 684, to obtain `ContinuousOn p (Icc 0 1)`. Introduce a weak theorem with that latter hypothesis, retain coercivity, continuity and nonnegativity of $q$, and keep the same conclusion. The existing challenge theorem then delegates with `hp.continuous.continuousOn`. Leave stronger coefficient hypotheses on the regularity theorems where differentiation of the coefficient enters. Essentially bounded measurable coefficients would require a separate multiplication-operator argument.

**Shared space.** Both interval files define the same ambient product, test vectors, intersection of kernels, closedness and reconstruction (Dirichlet lines 327–389; SturmLiouville lines 349–421). First measure what disappears after specialization. For surviving users, reuse `AnalysisBase.Sobolev.Interval.H1Ambient` and compare its `H1.value` and `H1.weakDeriv` projections with the local ones. The PDE kernel uses unrestricted C¹ tests to impose the **two zero traces**. An ordinary H¹ graph alone loses them. Preserve the trace characterization in both directions. Coordinate any interval-representative extraction with v1.

**Acceptance.** Build both public equation modules, IntervalMaximumPrinciple, and IntervalGreenKernel, which imports SturmLiouville. Check the specialization retains minimization and both modes of uniqueness. Verify the new weak theorem can be invoked with just continuity on the interval.

## 3. Local touching calculus for static HJ comparison

`HamiltonJacobi/StaticComparison.lean:42`, StaticComparisonLipschitz:56 and StaticLipschitz:80 prove the same global-maximum implication for Fréchet superdifferentials, with matching minimum versions. A stronger private theorem already exists in `AnalysisBase/Convex/FrechetDifferentialsDensity.lean:45`. Its only extremum hypothesis is local.

```lean
lemma mem_frechetSuperdiff_of_hasFDerivAt_isLocalMax {n : ℕ}
    {f φ : EuclideanSpace ℝ (Fin n) → ℝ} {y p : EuclideanSpace ℝ (Fin n)}
    (hfd : HasFDerivAt φ (innerSL ℝ p) y)
    (hmax : IsLocalMax (fun z => f z - φ z) y) :
    p ∈ frechetSuperdiff f y := by
  -- Move the existing proof from FrechetDifferentialsDensity.
  sorry
```

Expose it in the underlying Fréchet calculus, so the comparison modules need no density-theorem dependency. Provide the local-minimum counterpart via negation. Global extrema give the local hypotheses immediately. Then share `hasFDerivAt_doubling_x` and `hasFDerivAt_doubling_y` between the two StaticComparison modules. Keep the two comparison theorems distinct. Their Hamiltonian control and solution regularity enter at different points when bounding the penalized gradients. Build both comparison modules, StaticLipschitz, and FrechetDifferentialsDensity.

## 4. Canonical coordinate formula for the Euclidean Laplacian

The same coordinate Hessian trace appears in HopfCole:44, BochnerIdentity:48, Barenblatt:275, PoissonBall:73 and PoissonGradientEstimates:36. There are dimension-three versions in Kirchhoff and SphericalMeans. Use the short proof via Mathlib’s orthonormal-basis theorem from PoissonGradientEstimates as the common implementation.

```lean
theorem laplacian_eq_sum_fderiv_euclidean {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Δ u x = ∑ i : Fin n,
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
```

Use the source file’s Laplacian namespace and notation. The coordinate identity expands Lean’s operator. The PDEs using it retain their independent smoothness hypotheses. Start with the five identical scalar formulas. For the 3D wave modules check the basis and Hessian convention before specializing. This small patch exercises four chapters without changing a PDE statement.

## 5. Player exchange in differential games

`Control/DifferentialGameDPP.lean:491` and `HamiltonJacobi/IsaacsEquation.lean:578` both develop `neg_minimax`, `isGameData_swap`, `gameTrajectory_swap`, and `gamePayoff_swap`. IsaacsEquation already imports DifferentialGameDPP. Put this algebra in Control, in a sibling module over DifferentialGame or in the existing foundational module. Export the payoff and value identities used by both clients. Keep the order-theoretic helper private if the clients no longer need it.

The drift swaps control arguments, the running and terminal costs change sign, and the trajectory is the same. DifferentialGameDPP proves that the lower value of the swapped game is minus the original upper value. IsaacsEquation needs the opposite orientation. Derive it by swapping twice and simplifying double negation. Keep the Hamiltonian identity and viscosity negation argument in HJ. This symmetry exchanges strategy roles; equality of the two values in the original game still uses its minimax hypothesis. Rebuild both DPPs and the upper and lower Isaacs viscosity results.

## 6. Whole-space comparison across elliptic and parabolic problems

The two WholeSpaceComparison modules already import PDEBase.SecondOrderTest. Both nonetheless reprove the gradient and Hessian of the spatial quadratic barrier and the bounded drift representation (elliptic lines 53 and 318; parabolic lines 78 and 462). Extract the spatial calculations into one module. The drift proof uses only the real inner product and norm, so a candidate common statement is

```lean
theorem exists_drift_vector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P Q : E) (d L : ℝ) (hd : |d| ≤ L * ‖P - Q‖) :
    ∃ c : E, ‖c‖ ≤ max L 0 ∧ inner ℝ (P - Q) c = d := by
  -- Split on P = Q. Otherwise take (d / ‖P - Q‖ ^ 2) • (P - Q).
  sorry
```

The two comparison proofs themselves should stay separate. The elliptic estimate uses a positive zeroth-order term. The evolution estimate has an initial boundary and time derivative. Check both viscous HJ comparison consumers, including the case of coincident gradients.

## Organization and verification

- The largest file, PoissonGradientEstimates (2,827 lines), has a natural split. Keep the cube and interior gradient estimates together; move the auxiliary material for the log-Lipschitz estimate (beginning at line 953) and the final estimate (line 2510) into a dependent module. An umbrella at the old import path preserves clients. Separate any helpers used by both first; this split follows the mathematics and can wait until shared calculus is extracted.
- In HJ, `ViscosityTerminal` proves inequalities at terminal-time extrema, while `TerminalViscosity` defines terminal-data problems and transfers comparison by time reversal. Add reciprocal module-doc references for discoverability. Their names are close but their mathematical roles differ.
- Implement each item as an independent patch. Keep challenge declarations and existing public signatures intact when replacing proof bodies. For a newly registered generalized theorem, add its own note and independent target following the project workflow. Keep proof and review statuses separate.
- Example targeted build from the root:

```bash
python3 tools/mfg.py with-slot --purpose "interval elliptic consumers" -- lake build PDEBase.Elliptic.IntervalDirichlet PDEBase.Elliptic.IntervalSturmLiouville PDEBase.Elliptic.IntervalGreenKernel
```

Run the corresponding targeted builds per item, then `python3 tools/mfg.py preflight --base main` and `python3 tools/mfg.py check`. Report the old proofs eliminated, surviving public wrappers, actual builds, and challenge outcomes. The stubs above are confined to this proposal.
