# Fidelity comparison: Lipschitz-Graph-Theorem

Source-first reconstruction (written before opening the target Lean or challenges). Source: `literature/books/Tran2021/chapter-weakkam.tex`, 577–651, Theorem 7.16.

Standing assumptions, source lines 17–28: finite spatial dimension n, unit-periodic position, H and its Legendre dual L of class C², and a positive θ with θI ≤ D²_ppH ≤ θ⁻¹I (equivalently two-sided uniform velocity Hessian bounds for L, after reducing θ). Cohomology is P=0; H̄(0) is the cell critical value. No flow invariance, minimizer regularity, or graph theorem is part of these standing premises. Statements concerning just the carrier or closedness do not need all of this analytic structure.

There is C>0 depending only on H, uniformly for all periodic Lipschitz cell solutions u, such that for every x in projected Mather set and y arbitrary, |u(y)−u(x)−Du(x)·(y−x)|≤C|y−x|²; for every x,y in the projected set, |Du(x)−Du(y)|≤C|x−y|. Differentiability there is part of the interpretation, not an assumed extra regularity. Differences use real lifts.

Verdict: PASS

The audited mathematical statement matches the source, with the disclosed and justified encodings described below.

Citation checked against `bibliography/mfgv10_nn.bib`, key `tranHamiltonJacobiEquationsTheory2021`, and the local author's LaTeX. This is a comparison to that source version, not a claim to have checked the publisher's typesetting. The bibliography key is correct. No other model's comparison of these notes was consulted.

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ, finite Euclidean dimension; unit lattice | standing |
| L : ℝⁿ → ℝⁿ → ℝ, position then velocity | standing |
| θ : ℝ, quantitative convexity parameter | standing |
| hL : IsPeriodicTonelli L θ | standing |
| hL.theta_pos : 0 < θ | standing |
| hL.periodic : ∀ v, IsPeriodic (L · v) | standing |
| hL.contDiff : joint C² regularity | standing |
| hL.hess_lower : θ‖w‖² ≤ D²ᵥᵥL(y,v)[w,w] | standing |
| hL.hess_upper : D²ᵥᵥL(y,v)[w,w] ≤ θ⁻¹‖w‖² | standing |
| y in both Hessian fields, arbitrary position | standing |
| v in periodicity and both Hessian fields, arbitrary velocity | standing |
| w in both Hessian fields, arbitrary test vector | standing |
| C : ℝ, existential before c and u | source |
| c : ℝ, universal after C | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decisions of 13 December 2026; docs/SPEC_CHANGES.md, Chapter 7 batch C) |
| u : ℝⁿ → ℝ, universal after C | source |
| Continuous u | source |
| IsPeriodic u | standing |
| IsCellSolution H 0 c u | source |
| x : ℝⁿ, arbitrary base point | source |
| x ∈ projectedMatherSet L | source |
| DifferentiableAt ℝ u x, concluded not assumed | source |
| y : ℝⁿ, arbitrary point in the Taylor bound | source |
| x in gradient estimate, arbitrary projected Mather point | source |
| y in gradient estimate, arbitrary projected Mather point | source |
| y ∈ projectedMatherSet L in the gradient estimate | source |

Source → note: Theorem 7.16 requires a constant depending only on H. Note → Lean: `Challenges/PDEBase/Control/MatherMeasures.lean:147` has ∃C BEFORE ∀c,u and their solution hypotheses. Thus C cannot depend on a chosen solution or its additive normalization. n and a convexity certificate θ are fixed with L; L determines H and supplies all required quantitative bounds. The source's C>0 can be recovered from this C by replacing it with max(C,0)+1; no estimate is weakened by dropping positivity from the witness.

Both parts are present: a quadratic Taylor bound against every y∈ℝⁿ and a Lipschitz gradient bound for all pairs of projected Mather points. Differentiability is CONCLUDED, so gradient cannot silently be zero at a singular point.

Proof check: calibration on [-1,0] and [0,1], followed by the competitor shifts (1+s)h and (1−s)h, bounds the relevant differences by second-order Taylor remainders of L on a bounded velocity set. Mather energy and the cell critical level bound that set solely from L. Local estimates extend to large displacements using the uniform Lipschitz bound of cell solutions. For the gradient estimate combine Taylor bounds at x,y and z=y+‖x−y‖(Du(x)−Du(y))/‖Du(x)−Du(y)‖. Treat Du(x)=Du(y) separately before dividing. Integer-translated lifts give the intrinsic torus estimate as well.

Nonvacuity: kinetic L has all positions in the projection and constant solutions; the mechanical example with V≥0 vanishing only at lattice points has a proper projected set. The targets are the full estimates, not just differentiability. Misprint row 77 correctly reads the displacement h in ℝⁿ rather than as a residue class.

The five fields of `IsPeriodicTonelli` were opened in `lean/PDEBase/Spec/Control/PeriodicTonelli.lean:46`; none asserts a desired flow or measure theorem. Joint C² makes both gradients and the velocity Hessian genuine derivatives. Strong convexity makes v↦DᵥL(x,v) bijective: strict monotonicity gives injectivity and coercivity of L(x,v)−p·v gives a minimizer for every p. Hence the `velOfMom` choice is unique and its zero fallback is unreachable. `hamOfTonelli` is exactly the Legendre dual, C² with two-sided momentum Hessian bounds. Taking L rather than H as datum is equivalent to the chapter's standing class, after adjusting θ.

`IsCellSolution` is not an equation involving a junk gradient of u: it unfolds to the subsolution test H(x,p)≤c for every p in D⁺u(x), and the supersolution test H(x,p)≥c for every p in D⁻u(x), at every x∈ℝⁿ. The Fréchet differentials use the ε-neighbourhood inequalities, with every ε>0, on Set.univ. Thus there is no boundary weakening. Under coercivity, continuous periodic solutions are Lipschitz by comparison with cones; the uniform coercivity bound bounds their slopes. They exist at the unique critical level. Replacing the source's Lipschitz solution by a continuous periodic viscosity solution therefore neither removes a source case nor allows an irrelevant level.

The flow is a chosen global C¹ position curve with differentiable momentum, with an identity fallback outside the existence domain (`lean/PDEBase/Spec/Control/LagrangianFlow.lean:61`). Under hL this fallback is unreachable: set p=DᵥL(x,x′), solve the C¹ Hamiltonian vector field, and use conservation of energy. Uniform convexity and periodicity imply A‖v‖²−B ≤ DᵥL·v−L ≤ A′‖v‖²+B′, so ‖v(t)‖≤K(1+‖v(0)‖). Position cannot escape in finite time either. Uniqueness in Hamiltonian coordinates makes the chosen curve independent of choice, gives the group law and integer equivariance, and gives joint continuity. This is a mathematical justification, not a claim that the open Lean targets have proofs. Periodicity makes the projected flow independent of the (0,1]ⁿ section even at its seams.

`IsMatherMeasure` expands to invariance, integrability of L, and comparison with every invariant probability of integrable action; it does not assume calibration, a graph, or a chosen critical value. `matherSetTorus` is the closure of the union of all such supports; `matherSet` is its full preimage and `projectedMatherSet` its position image. Probability is genuinely mass one on the Borel phase space, not a finitely additive object. Finite Borel measures here are Radon. Quadratic coercivity bounds L below, so a non-integrable action has extended value +∞; deleting it from real-valued comparisons does not delete a minimizer. Finite action also gives a finite second, hence first, velocity moment. Thus these predicates cannot succeed through a junk Bochner integral.

Mechanical check: the existing production/challenge export has an input fingerprint equal to the current tree. I decoded its declaration closures and ran `coherence.disguised_theorems`, the exact nullary-Prop warning routine used by `mfg.py coherence`, on all 27 requested notes: no warnings. The only project structure in these closures is `IsPeriodicTonelli`; its five fields are expanded where used. I did not run a rebuilding coherence command or write records. The theorem signatures are open challenge targets, not production proofs; this verdict concerns fidelity, not proof completion.

Known traps: no compact-support/restricted-domain density claim, L∞ dual identification, abstract vector-target omission, or inference of weak compactness from L¹ boundedness occurs. Where occupational measures are used, compactness is narrow compactness of probabilities on a compact phase-space subset with bounded velocity. All derivatives concern finite-dimensional Euclidean spaces. The n=0 analytic case reduces to a singleton, zero velocities and constant functions; there is no lost positive-dimensional endpoint. The language and quantifiers are standard for periodic weak KAM theory.

Validation: `mfg.py audit-form` passed for this comparison and all 27 files in this batch.
