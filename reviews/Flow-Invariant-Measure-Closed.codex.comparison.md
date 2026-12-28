# Fidelity comparison: Flow-Invariant-Measure-Closed

Source-first reconstruction (written before opening the target Lean or challenges). Source: `literature/books/Tran2021/chapter-weakkam.tex`, 665–688, Lemma 7.17.

Standing assumptions, source lines 17–28: finite spatial dimension n, unit-periodic position, H and its Legendre dual L of class C², and a positive θ with θI ≤ D²_ppH ≤ θ⁻¹I (equivalently two-sided uniform velocity Hessian bounds for L, after reducing θ). Cohomology is P=0; H̄(0) is the cell critical value. No flow invariance, minimizer regularity, or graph theorem is part of these standing premises. Statements concerning just the carrier or closedness do not need all of this analytic structure.

Every flow-invariant probability μ belongs to F. The proof differentiates ∫φ(πΦ_t)dμ at zero and obtains ∫v·Dφdμ=0. Moment/dominated convergence requirements are not printed and must be checked; invariance alone need not give a finite first moment.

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
| μ : ProbabilityMeasure (TorusPhase n) | source |
| hμ : IsFlowInvariant L μ | source |
| hv : Integrable (q ↦ ‖q.2‖) μ | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decisions of 13 December 2026; docs/SPEC_CHANGES.md, Chapter 7 batch C) |
| IsFlowInvariant: every time τ : ℝ | source |
| IsFlowInvariant: measurability of Φτ | typing |
| IsFlowInvariant: (Φτ)₊μ = μ | source |
| IsClosedMeasure: Integrable (q ↦ ‖q.2‖) μ | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decisions of 13 December 2026; docs/SPEC_CHANGES.md, Chapter 7 batch C) |
| IsClosedMeasure: φ : ℝⁿ → ℝ, every test function | source |
| IsClosedMeasure: ContDiff ℝ 1 φ | source |
| IsClosedMeasure: IsPeriodic φ | standing |
| IsClosedMeasure: ∫ v·Dφ(x) dμ = 0 for every such φ | source |

Source → note: the printed Lemma 7.17 omits a first moment. The note's title, Statement and Fidelity all state the restriction, explicitly authorized by owner decision 3. Note → Lean: `Challenges/PDEBase/Control/MatherMeasures.lean:64` includes exactly hμ and hv, and concludes full closedness for every C¹ periodic test.

Independent justification: for periodic φ, ‖Dφ‖∞ is finite. Energy controls |v(s)|≤K(1+|v|); thus time-zero difference quotients of φ(x(t)) are bounded by an integrable multiple of 1+|v|. Dominated convergence identifies the derivative with ∫Dφ·v. Invariance makes the function constant, so that derivative vanishes. No compact support of μ is assumed. The constants used in domination depend on L and φ, not on a hidden bound on the support; none is in the conclusion.

Necessity check: kinetic L with Haar position times a Cauchy velocity law is invariant and has infinite first moment. Thus hv is not falsely classified as a consequence of invariance. For a finite-moment witness use Haar×δ_V, including V≠0: the constraint is V·∫Dφ=0. The note correctly records finding TRAN-LEM-7-17-INTEGRABILITY.

The five fields of `IsPeriodicTonelli` were opened in `lean/PDEBase/Spec/Control/PeriodicTonelli.lean:46`; none asserts a desired flow or measure theorem. Joint C² makes both gradients and the velocity Hessian genuine derivatives. Strong convexity makes v↦DᵥL(x,v) bijective: strict monotonicity gives injectivity and coercivity of L(x,v)−p·v gives a minimizer for every p. Hence the `velOfMom` choice is unique and its zero fallback is unreachable. `hamOfTonelli` is exactly the Legendre dual, C² with two-sided momentum Hessian bounds. Taking L rather than H as datum is equivalent to the chapter's standing class, after adjusting θ.

The flow is a chosen global C¹ position curve with differentiable momentum, with an identity fallback outside the existence domain (`lean/PDEBase/Spec/Control/LagrangianFlow.lean:61`). Under hL this fallback is unreachable: set p=DᵥL(x,x′), solve the C¹ Hamiltonian vector field, and use conservation of energy. Uniform convexity and periodicity imply A‖v‖²−B ≤ DᵥL·v−L ≤ A′‖v‖²+B′, so ‖v(t)‖≤K(1+‖v(0)‖). Position cannot escape in finite time either. Uniqueness in Hamiltonian coordinates makes the chosen curve independent of choice, gives the group law and integer equivariance, and gives joint continuity. This is a mathematical justification, not a claim that the open Lean targets have proofs. Periodicity makes the projected flow independent of the (0,1]ⁿ section even at its seams.

Mechanical check: the existing production/challenge export has an input fingerprint equal to the current tree. I decoded its declaration closures and ran `coherence.disguised_theorems`, the exact nullary-Prop warning routine used by `mfg.py coherence`, on all 27 requested notes: no warnings. The only project structure in these closures is `IsPeriodicTonelli`; its five fields are expanded where used. I did not run a rebuilding coherence command or write records. The theorem signatures are open challenge targets, not production proofs; this verdict concerns fidelity, not proof completion.

Known traps: no compact-support/restricted-domain density claim, L∞ dual identification, abstract vector-target omission, or inference of weak compactness from L¹ boundedness occurs. Where occupational measures are used, compactness is narrow compactness of probabilities on a compact phase-space subset with bounded velocity. All derivatives concern finite-dimensional Euclidean spaces. The n=0 analytic case reduces to a singleton, zero velocities and constant functions; there is no lost positive-dimensional endpoint. The language and quantifiers are standard for periodic weak KAM theory.

Validation: `mfg.py audit-form` passed for this comparison and all 27 files in this batch.
