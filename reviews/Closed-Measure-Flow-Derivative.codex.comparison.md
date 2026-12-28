# Fidelity comparison: Closed-Measure-Flow-Derivative

Source-first reconstruction (written before opening the target Lean or challenges). Source: `literature/books/Tran2021/chapter-weakkam.tex`, 774–790, Lemma 7.20.

Standing assumptions, source lines 17–28: finite spatial dimension n, unit-periodic position, H and its Legendre dual L of class C², and a positive θ with θI ≤ D²_ppH ≤ θ⁻¹I (equivalently two-sided uniform velocity Hessian bounds for L, after reducing θ). Cohomology is P=0; H̄(0) is the cell critical value. No flow invariance, minimizer regularity, or graph theorem is part of these standing premises. Statements concerning just the carrier or closedness do not need all of this analytic structure.

For every holonomic probability ν and every periodic C¹ f, the printed lemma claims constancy for all real t of ∫ f(πΦ_t) dν. Its proof computes only the derivative at t=0. That implication is false: for L(x,v)=v²/2+sin(2πx), ν=δ_(0,0) is closed, but acceleration at zero is 2π; with f(x)=sin(2πx), f(x(t)) is not constant. A derivative-at-zero claim must be explicitly identified as a correction, not the printed full conclusion.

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
| ν : ProbabilityMeasure (TorusPhase n) | source |
| ν has total mass 1; Borel probability on the phase space | source |
| hν : IsClosedMeasure ν | source |
| IsClosedMeasure: Integrable (q ↦ ‖q.2‖) ν | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decisions of 13 December 2026; docs/SPEC_CHANGES.md, Chapter 7 batch C) |
| IsClosedMeasure: φ : ℝⁿ → ℝ, every test function | source |
| IsClosedMeasure: ContDiff ℝ 1 φ | source |
| IsClosedMeasure: IsPeriodic φ | standing |
| IsClosedMeasure: ∫ v·Dφ(x) dν = 0 for every such φ | source |
| f : ℝⁿ → ℝ, arbitrary test | source |
| hf : ContDiff ℝ 1 f | source |
| hf_per : IsPeriodic f | standing |
| t : ℝ in the function differentiated; evaluation point is 0 | source |
| derivative value 0, rather than a constancy conclusion | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decisions of 13 December 2026; docs/SPEC_CHANGES.md, Chapter 7 batch C) |

Source → note: the printed constancy lemma is false; the note identifies the correction in its title and Fidelity and cites owner decision 5 and finding TRAN-LEM-7-20-CONSTANT. Note → Lean: `Challenges/PDEBase/Control/MatherMeasures.lean:179` is HasDerivAt F 0 0. It asserts an actual derivative at zero, not `deriv F 0 = 0`, which could hold at a nondifferentiable point.

Proof sketch: let x_q(t) be the trajectory with initial position the section of q and velocity v. Its velocity is bounded by K(1+‖v‖), uniformly in time by energy. The quotient [f(x_q(t))−f(x_q(0))]/t is bounded by ‖Df‖∞K(1+‖v‖), integrable for the closed probability. Measurability follows from the flow and section, and dominated convergence gives F′(0)=∫Df(x)·v dν=0. The integrals F(t) exist because periodic f is bounded. All lifts give the same value by periodicity. No hidden bounded-support assumption is needed.

Countercheck of the correction: with n=1, L=v²/2+cos(2πx), ν=δ_([1/4],0), and f=cos(2πx), x″(0)=−2π and F″(0)=4π². ν is closed, F′(0)=0, and F is not constant. This verifies the note's counterexample and prevents interpreting the corrected target as full invariance. There are no concluding constants or witnesses. Typographical row 78 was checked in the source.

The five fields of `IsPeriodicTonelli` were opened in `lean/PDEBase/Spec/Control/PeriodicTonelli.lean:46`; none asserts a desired flow or measure theorem. Joint C² makes both gradients and the velocity Hessian genuine derivatives. Strong convexity makes v↦DᵥL(x,v) bijective: strict monotonicity gives injectivity and coercivity of L(x,v)−p·v gives a minimizer for every p. Hence the `velOfMom` choice is unique and its zero fallback is unreachable. `hamOfTonelli` is exactly the Legendre dual, C² with two-sided momentum Hessian bounds. Taking L rather than H as datum is equivalent to the chapter's standing class, after adjusting θ.

The flow is a chosen global C¹ position curve with differentiable momentum, with an identity fallback outside the existence domain (`lean/PDEBase/Spec/Control/LagrangianFlow.lean:61`). Under hL this fallback is unreachable: set p=DᵥL(x,x′), solve the C¹ Hamiltonian vector field, and use conservation of energy. Uniform convexity and periodicity imply A‖v‖²−B ≤ DᵥL·v−L ≤ A′‖v‖²+B′, so ‖v(t)‖≤K(1+‖v(0)‖). Position cannot escape in finite time either. Uniqueness in Hamiltonian coordinates makes the chosen curve independent of choice, gives the group law and integer equivariance, and gives joint continuity. This is a mathematical justification, not a claim that the open Lean targets have proofs. Periodicity makes the projected flow independent of the (0,1]ⁿ section even at its seams.

Mechanical check: the existing production/challenge export has an input fingerprint equal to the current tree. I decoded its declaration closures and ran `coherence.disguised_theorems`, the exact nullary-Prop warning routine used by `mfg.py coherence`, on all 27 requested notes: no warnings. The only project structure in these closures is `IsPeriodicTonelli`; its five fields are expanded where used. I did not run a rebuilding coherence command or write records. The theorem signatures are open challenge targets, not production proofs; this verdict concerns fidelity, not proof completion.

Known traps: no compact-support/restricted-domain density claim, L∞ dual identification, abstract vector-target omission, or inference of weak compactness from L¹ boundedness occurs. Where occupational measures are used, compactness is narrow compactness of probabilities on a compact phase-space subset with bounded velocity. All derivatives concern finite-dimensional Euclidean spaces. The n=0 analytic case reduces to a singleton, zero velocities and constant functions; there is no lost positive-dimensional endpoint. The language and quantifiers are standard for periodic weak KAM theory.

Validation: `mfg.py audit-form` passed for this comparison and all 27 files in this batch.
