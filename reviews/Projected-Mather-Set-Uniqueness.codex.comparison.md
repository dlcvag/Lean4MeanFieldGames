# Fidelity comparison: Projected-Mather-Set-Uniqueness

Source-first reconstruction (written before opening the target Lean or challenges). Source: `literature/books/Tran2021/chapter-weakkam.tex`, 475–509, Theorem 7.14.

Standing assumptions, source lines 17–28: finite spatial dimension n, unit-periodic position, H and its Legendre dual L of class C², and a positive θ with θI ≤ D²_ppH ≤ θ⁻¹I (equivalently two-sided uniform velocity Hessian bounds for L, after reducing θ). Cohomology is P=0; H̄(0) is the cell critical value. No flow invariance, minimizer regularity, or graph theorem is part of these standing premises. Statements concerning just the carrier or closedness do not need all of this analytic structure.

For every two periodic Lipschitz viscosity solutions u₁,u₂ at cohomology zero, equality on projected Mather set implies equality everywhere. No normalization, differentiability, or pointwise order elsewhere is assumed.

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
| c : ℝ, common cell level | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decisions of 13 December 2026; docs/SPEC_CHANGES.md, Chapter 7 batch C) |
| u₁ : ℝⁿ → ℝ | source |
| u₂ : ℝⁿ → ℝ | source |
| hu₁_cont : Continuous u₁ | source |
| hu₁_per : IsPeriodic u₁ | standing |
| hu₁ : IsCellSolution H 0 c u₁ | source |
| hu₂_cont : Continuous u₂ | source |
| hu₂_per : IsPeriodic u₂ | standing |
| hu₂ : IsCellSolution H 0 c u₂ | source |
| heq : EqOn u₁ u₂ (projectedMatherSet L) | source |
| x in EqOn, every point of the projected set | source |

Source → note: Theorem 7.14 is equality everywhere from equality on the projected Mather set, with two arbitrary cell solutions. Note → Lean: `Challenges/PDEBase/Control/MatherMeasures.lean:119` concludes function equality u₁=u₂, not almost-everywhere equality or equality up to a constant. No normalization is added.

Proof check: along a backward calibrated trajectory of u₁ from x, domination for u₂ gives (u₂−u₁)(x)≤(u₂−u₁)(ξ(t)). Average on longer intervals; a bounded-speed occupational limit is a Mather probability supported over the equality set, so the limit bound is zero. Reverse the roles. All averaging witnesses may depend on x and the chosen solution, and disappear from the conclusion. Periodicity makes the tests bounded, so their averages and limits are genuine. Kinetic L has constant solutions and full projected set; L=v²/2+V(x) with smooth periodic V≥0 vanishing just at lattice points gives projected set ℤⁿ, a nontrivial uniqueness set.

The five fields of `IsPeriodicTonelli` were opened in `lean/PDEBase/Spec/Control/PeriodicTonelli.lean:46`; none asserts a desired flow or measure theorem. Joint C² makes both gradients and the velocity Hessian genuine derivatives. Strong convexity makes v↦DᵥL(x,v) bijective: strict monotonicity gives injectivity and coercivity of L(x,v)−p·v gives a minimizer for every p. Hence the `velOfMom` choice is unique and its zero fallback is unreachable. `hamOfTonelli` is exactly the Legendre dual, C² with two-sided momentum Hessian bounds. Taking L rather than H as datum is equivalent to the chapter's standing class, after adjusting θ.

`IsCellSolution` is not an equation involving a junk gradient of u: it unfolds to the subsolution test H(x,p)≤c for every p in D⁺u(x), and the supersolution test H(x,p)≥c for every p in D⁻u(x), at every x∈ℝⁿ. The Fréchet differentials use the ε-neighbourhood inequalities, with every ε>0, on Set.univ. Thus there is no boundary weakening. Under coercivity, continuous periodic solutions are Lipschitz by comparison with cones; the uniform coercivity bound bounds their slopes. They exist at the unique critical level. Replacing the source's Lipschitz solution by a continuous periodic viscosity solution therefore neither removes a source case nor allows an irrelevant level.

The flow is a chosen global C¹ position curve with differentiable momentum, with an identity fallback outside the existence domain (`lean/PDEBase/Spec/Control/LagrangianFlow.lean:61`). Under hL this fallback is unreachable: set p=DᵥL(x,x′), solve the C¹ Hamiltonian vector field, and use conservation of energy. Uniform convexity and periodicity imply A‖v‖²−B ≤ DᵥL·v−L ≤ A′‖v‖²+B′, so ‖v(t)‖≤K(1+‖v(0)‖). Position cannot escape in finite time either. Uniqueness in Hamiltonian coordinates makes the chosen curve independent of choice, gives the group law and integer equivariance, and gives joint continuity. This is a mathematical justification, not a claim that the open Lean targets have proofs. Periodicity makes the projected flow independent of the (0,1]ⁿ section even at its seams.

`IsMatherMeasure` expands to invariance, integrability of L, and comparison with every invariant probability of integrable action; it does not assume calibration, a graph, or a chosen critical value. `matherSetTorus` is the closure of the union of all such supports; `matherSet` is its full preimage and `projectedMatherSet` its position image. Probability is genuinely mass one on the Borel phase space, not a finitely additive object. Finite Borel measures here are Radon. Quadratic coercivity bounds L below, so a non-integrable action has extended value +∞; deleting it from real-valued comparisons does not delete a minimizer. Finite action also gives a finite second, hence first, velocity moment. Thus these predicates cannot succeed through a junk Bochner integral.

Mechanical check: the existing production/challenge export has an input fingerprint equal to the current tree. I decoded its declaration closures and ran `coherence.disguised_theorems`, the exact nullary-Prop warning routine used by `mfg.py coherence`, on all 27 requested notes: no warnings. The only project structure in these closures is `IsPeriodicTonelli`; its five fields are expanded where used. I did not run a rebuilding coherence command or write records. The theorem signatures are open challenge targets, not production proofs; this verdict concerns fidelity, not proof completion.

Known traps: no compact-support/restricted-domain density claim, L∞ dual identification, abstract vector-target omission, or inference of weak compactness from L¹ boundedness occurs. Where occupational measures are used, compactness is narrow compactness of probabilities on a compact phase-space subset with bounded velocity. All derivatives concern finite-dimensional Euclidean spaces. The n=0 analytic case reduces to a singleton, zero velocities and constant functions; there is no lost positive-dimensional endpoint. The language and quantifiers are standard for periodic weak KAM theory.

Validation: `mfg.py audit-form` passed for this comparison and all 27 files in this batch.
