# Fidelity comparison: Euler-Lagrange-Curve-Existence-Uniqueness

Source-first reconstruction (written before opening the target Lean or challenges). Source: `literature/books/Tran2021/chapter-weakkam.tex`, 315–330, Euler–Lagrange initial value problem.

Standing assumptions, source lines 17–28: finite spatial dimension n, unit-periodic position, H and its Legendre dual L of class C², and a positive θ with θI ≤ D²_ppH ≤ θ⁻¹I (equivalently two-sided uniform velocity Hessian bounds for L, after reducing θ). Cohomology is P=0; H̄(0) is the cell critical value. No flow invariance, minimizer regularity, or graph theorem is part of these standing premises. Statements concerning just the carrier or closedness do not need all of this analytic structure.

For every initial (x,v), the autonomous Euler–Lagrange system d/dt D_vL(x,x′)=D_xL(x,x′), x(0)=x, x′(0)=v defines a unique global trajectory for every real t. Existence/uniqueness is implicit in defining Φ, not a separately numbered theorem. Momentum coordinates yield a C¹ Hamiltonian vector field; conserved coercive energy prevents finite-time escape.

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
| z : ℝⁿ × ℝⁿ, arbitrary initial data | source |
| ∃! γ : ℝ → ℝⁿ, global trajectory witness | source |
| IsEulerLagrangeCurve: ContDiff ℝ 1 γ | source |
| IsEulerLagrangeCurve: ∀ t, HasDerivAt momentum (DₓL) t | source |
| γ 0 = z.1 | source |
| deriv γ 0 = z.2 | source |
| uniqueness: every other γ satisfying these same conditions equals γ | source |

Source → note: the IVP of source lines 314–324 is stated explicitly as an implicit project lemma, not attributed a nonexistent theorem number. Note → Lean: `Challenges/PDEBase/Control/EulerLagrangeFlow.lean:38` has the full global ∃! claim, including both initial conditions. Uniqueness is of position curves on all real times, not just of an arbitrary chosen curve. The momentum derivative condition plus inverse Legendre regularity upgrades C¹ position to C² under hL. The witness depends only on L and z; θ is only a certificate of the standing assumptions.

Nonvacuity: L=‖v‖²/2, θ=1 gives exactly γ(t)=x+tv for every z=(x,v), including nonzero velocities. Direct differentiation proves the equation; γ(t)=t²e₁ fails it. The target does not assert only conditional uniqueness or only local existence.

The five fields of `IsPeriodicTonelli` were opened in `lean/PDEBase/Spec/Control/PeriodicTonelli.lean:46`; none asserts a desired flow or measure theorem. Joint C² makes both gradients and the velocity Hessian genuine derivatives. Strong convexity makes v↦DᵥL(x,v) bijective: strict monotonicity gives injectivity and coercivity of L(x,v)−p·v gives a minimizer for every p. Hence the `velOfMom` choice is unique and its zero fallback is unreachable. `hamOfTonelli` is exactly the Legendre dual, C² with two-sided momentum Hessian bounds. Taking L rather than H as datum is equivalent to the chapter's standing class, after adjusting θ.

The flow is a chosen global C¹ position curve with differentiable momentum, with an identity fallback outside the existence domain (`lean/PDEBase/Spec/Control/LagrangianFlow.lean:61`). Under hL this fallback is unreachable: set p=DᵥL(x,x′), solve the C¹ Hamiltonian vector field, and use conservation of energy. Uniform convexity and periodicity imply A‖v‖²−B ≤ DᵥL·v−L ≤ A′‖v‖²+B′, so ‖v(t)‖≤K(1+‖v(0)‖). Position cannot escape in finite time either. Uniqueness in Hamiltonian coordinates makes the chosen curve independent of choice, gives the group law and integer equivariance, and gives joint continuity. This is a mathematical justification, not a claim that the open Lean targets have proofs. Periodicity makes the projected flow independent of the (0,1]ⁿ section even at its seams.

Record hygiene: the Fidelity paragraph identifies this as a project lemma with no numbered printed theorem, and the proof sketch above supplies the justification required by plan.md section 7. Its front matter lacks the requested `project-lemma` tag; that metadata should be corrected. The mathematical fidelity verdict is independent of that missing tag.

Mechanical check: the existing production/challenge export has an input fingerprint equal to the current tree. I decoded its declaration closures and ran `coherence.disguised_theorems`, the exact nullary-Prop warning routine used by `mfg.py coherence`, on all 27 requested notes: no warnings. The only project structure in these closures is `IsPeriodicTonelli`; its five fields are expanded where used. I did not run a rebuilding coherence command or write records. The theorem signatures are open challenge targets, not production proofs; this verdict concerns fidelity, not proof completion.

Known traps: no compact-support/restricted-domain density claim, L∞ dual identification, abstract vector-target omission, or inference of weak compactness from L¹ boundedness occurs. Where occupational measures are used, compactness is narrow compactness of probabilities on a compact phase-space subset with bounded velocity. All derivatives concern finite-dimensional Euclidean spaces. The n=0 analytic case reduces to a singleton, zero velocities and constant functions; there is no lost positive-dimensional endpoint. The language and quantifiers are standard for periodic weak KAM theory.

Validation: `mfg.py audit-form` passed for this comparison and all 27 files in this batch.
