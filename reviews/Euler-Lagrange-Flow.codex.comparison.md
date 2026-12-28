# Fidelity comparison: Euler-Lagrange-Flow

Source-first reconstruction (written before opening the target Lean or challenges). Source: `literature/books/Tran2021/chapter-weakkam.tex`, 315–330.

Standing assumptions, source lines 17–28: finite spatial dimension n, unit-periodic position, H and its Legendre dual L of class C², and a positive θ with θI ≤ D²_ppH ≤ θ⁻¹I (equivalently two-sided uniform velocity Hessian bounds for L, after reducing θ). Cohomology is P=0; H̄(0) is the cell critical value. No flow invariance, minimizer regularity, or graph theorem is part of these standing premises. Statements concerning just the carrier or closedness do not need all of this analytic structure.

For every initial (x,v) and t∈R, Φ_t(x,v)=(x(t),x′(t)), where x solves the specified initial value problem. There is no arbitrary default evolution in the mathematical source.

Verdict: PASS

The audited mathematical statement matches the source, with the disclosed and justified encodings described below.

Citation checked against `bibliography/mfgv10_nn.bib`, key `tranHamiltonJacobiEquationsTheory2021`, and the local author's LaTeX. This is a comparison to that source version, not a claim to have checked the publisher's typesetting. The bibliography key is correct. No other model's comparison of these notes was consulted.

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ, finite Euclidean dimension; unit lattice | standing |
| L : ℝⁿ → ℝⁿ → ℝ, position then velocity | standing |
| t : ℝ, arbitrary time | source |
| z : ℝⁿ × ℝⁿ, arbitrary initial phase | source |
| γ : ℝ → ℝⁿ in the existence test | source |
| IsEulerLagrangeCurve L γ: C¹ and momentum derivative at every time | source |
| γ 0 = z.1 in the existence test | source |
| deriv γ 0 = z.2 in the existence test | source |
| chosen γ if one exists; otherwise return z | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decisions of 13 December 2026; docs/SPEC_CHANGES.md, Chapter 7 batch C) |

Source → note → Lean: `lean/PDEBase/Spec/Control/LagrangianFlow.lean:61` chooses the curve with both initial conditions and returns its position AND derivative at t. The existence condition does not depend on t, so it chooses a trajectory, not independent points at different times.

Definition body — PASS: it evaluates the selected solution; the else branch is explicitly stated in both note and code.

Carrier/type — PASS: lifted phase ℝⁿ×ℝⁿ, time ℝ; the torus version is separate.

Representative independence — PASS on the Tonelli domain: translating initial position translates the unique curve.

Characterization — PASS on the source domain: global existence and uniqueness identify it with the source IVP flow.

Choice/default values — PASS on that domain: Classical.choose is immaterial by uniqueness and the identity fallback is impossible. Outside it, choice/fallback can change the value and no flow law is claimed by this standalone definition.

The definition is not a bundled Flow carrying the desired theorems as assumptions. The existence, group, continuity and equivariance statements are separate open challenges. Kinetic L gives Φ_t(x,v)=(x+tv,v), so for nonzero velocity this is demonstrably not the identity. Source fidelity is not being inferred from a proof-free assertion that the default branch is impossible: the Hamiltonian proof sketch below establishes why it is impossible mathematically.

The flow is a chosen global C¹ position curve with differentiable momentum, with an identity fallback outside the existence domain (`lean/PDEBase/Spec/Control/LagrangianFlow.lean:61`). Under hL this fallback is unreachable: set p=DᵥL(x,x′), solve the C¹ Hamiltonian vector field, and use conservation of energy. Uniform convexity and periodicity imply A‖v‖²−B ≤ DᵥL·v−L ≤ A′‖v‖²+B′, so ‖v(t)‖≤K(1+‖v(0)‖). Position cannot escape in finite time either. Uniqueness in Hamiltonian coordinates makes the chosen curve independent of choice, gives the group law and integer equivariance, and gives joint continuity. This is a mathematical justification, not a claim that the open Lean targets have proofs. Periodicity makes the projected flow independent of the (0,1]ⁿ section even at its seams.

Mechanical check: the existing production/challenge export has an input fingerprint equal to the current tree. I decoded its declaration closures and ran `coherence.disguised_theorems`, the exact nullary-Prop warning routine used by `mfg.py coherence`, on all 27 requested notes: no warnings. The only project structure in these closures is `IsPeriodicTonelli`; its five fields are expanded where used. I did not run a rebuilding coherence command or write records. Related theorem signatures in this batch are open challenge targets, not production proofs; this verdict concerns fidelity, not proof completion.

Known traps: no compact-support/restricted-domain density claim, L∞ dual identification, abstract vector-target omission, or inference of weak compactness from L¹ boundedness occurs. Where occupational measures are used, compactness is narrow compactness of probabilities on a compact phase-space subset with bounded velocity. All derivatives concern finite-dimensional Euclidean spaces. The n=0 analytic case reduces to a singleton, zero velocities and constant functions; there is no lost positive-dimensional endpoint. The language and quantifiers are standard for periodic weak KAM theory.

Validation: `mfg.py audit-form` passed for this comparison and all 27 files in this batch.
