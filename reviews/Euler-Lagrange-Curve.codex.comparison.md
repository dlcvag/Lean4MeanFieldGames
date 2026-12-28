# Fidelity comparison: Euler-Lagrange-Curve

Source-first reconstruction (written before opening the target Lean or challenges). Source: `literature/books/Tran2021/chapter-weakkam.tex`, 315–330.

Standing assumptions, source lines 17–28: finite spatial dimension n, unit-periodic position, H and its Legendre dual L of class C², and a positive θ with θI ≤ D²_ppH ≤ θ⁻¹I (equivalently two-sided uniform velocity Hessian bounds for L, after reducing θ). Cohomology is P=0; H̄(0) is the cell critical value. No flow invariance, minimizer regularity, or graph theorem is part of these standing premises. Statements concerning just the carrier or closedness do not need all of this analytic structure.

An Euler–Lagrange curve is a global trajectory solving d/dt D_vL(x(t),x′(t))=D_xL(x(t),x′(t)). Position is C², velocity is its derivative; the initial position and velocity are specified when solving the initial value problem. Real lifts are natural for differentiating torus curves.

Verdict: PASS

The audited mathematical statement matches the source, with the disclosed and justified encodings described below.

Citation checked against `bibliography/mfgv10_nn.bib`, key `tranHamiltonJacobiEquationsTheory2021`, and the local author's LaTeX. This is a comparison to that source version, not a claim to have checked the publisher's typesetting. The bibliography key is correct. No other model's comparison of these notes was consulted.

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ, finite Euclidean dimension; unit lattice | standing |
| L : ℝⁿ → ℝⁿ → ℝ, position then velocity | standing |
| γ : ℝ → ℝⁿ | source |
| ContDiff ℝ 1 γ | source |
| t : ℝ, every time | source |
| HasDerivAt (DᵥL(γ,γ′)) (DₓL(γ,γ′)) t | source |

Source → note → Lean: the momentum equation in source lines 314–319 is exactly `lean/PDEBase/Spec/Control/LagrangianFlow.lean:49`. Initial conditions are rightly kept outside the curve predicate. C¹ plus differentiable momentum is sufficient, since under the source's Tonelli conditions inverse Legendre regularity upgrades the curve to C².

Definition body — PASS: C¹ curve and genuine momentum HasDerivAt equation; not an equality of totalized derivatives alone.

Carrier/type — PASS: global real-time Euclidean lifts with tangent velocities.

Representative independence — PASS on the source domain: adding an integer to the position preserves the equation by periodicity.

Characterization — PASS on the source domain: equivalent to the classical Euler–Lagrange system, via momentum coordinates.

Choice/default values — PASS as disclosed totalization: no chosen curve here, but DxL and DvL are totalized gradients. For arbitrary nonsmooth L the predicate is not an assertion of classical gradients; the note explicitly warns of this. Under standing C² L neither gradient is junk.

Nonvacuity: kinetic L gives precisely affine curves; γ(t)=t²e₁ is excluded. No regularity of L has been illicitly inferred from this standalone predicate; all analytic targets supply hL. An off-domain diagnostic is L(v)=|v| and γ≡0: the totalized velocity gradient at the cusp is zero, so the predicate can hold even though classical DᵥL there does not exist. The Fidelity paragraph discloses this limit; the definition's source characterization is asserted only on the chapter's C² domain.

The flow is a chosen global C¹ position curve with differentiable momentum, with an identity fallback outside the existence domain (`lean/PDEBase/Spec/Control/LagrangianFlow.lean:61`). Under hL this fallback is unreachable: set p=DᵥL(x,x′), solve the C¹ Hamiltonian vector field, and use conservation of energy. Uniform convexity and periodicity imply A‖v‖²−B ≤ DᵥL·v−L ≤ A′‖v‖²+B′, so ‖v(t)‖≤K(1+‖v(0)‖). Position cannot escape in finite time either. Uniqueness in Hamiltonian coordinates makes the chosen curve independent of choice, gives the group law and integer equivariance, and gives joint continuity. This is a mathematical justification, not a claim that the open Lean targets have proofs. Periodicity makes the projected flow independent of the (0,1]ⁿ section even at its seams.

Mechanical check: the existing production/challenge export has an input fingerprint equal to the current tree. I decoded its declaration closures and ran `coherence.disguised_theorems`, the exact nullary-Prop warning routine used by `mfg.py coherence`, on all 27 requested notes: no warnings. The only project structure in these closures is `IsPeriodicTonelli`; its five fields are expanded where used. I did not run a rebuilding coherence command or write records. Related theorem signatures in this batch are open challenge targets, not production proofs; this verdict concerns fidelity, not proof completion.

Known traps: no compact-support/restricted-domain density claim, L∞ dual identification, abstract vector-target omission, or inference of weak compactness from L¹ boundedness occurs. Where occupational measures are used, compactness is narrow compactness of probabilities on a compact phase-space subset with bounded velocity. All derivatives concern finite-dimensional Euclidean spaces. The n=0 analytic case reduces to a singleton, zero velocities and constant functions; there is no lost positive-dimensional endpoint. The language and quantifiers are standard for periodic weak KAM theory.

Validation: `mfg.py audit-form` passed for this comparison and all 27 files in this batch.
