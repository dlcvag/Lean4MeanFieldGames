# Fidelity comparison: Torus-Euler-Lagrange-Flow

Source-first reconstruction (written before opening the target Lean or challenges). Source: `literature/books/Tran2021/chapter-weakkam.tex`, 315–342.

Standing assumptions, source lines 17–28: finite spatial dimension n, unit-periodic position, H and its Legendre dual L of class C², and a positive θ with θI ≤ D²_ppH ≤ θ⁻¹I (equivalently two-sided uniform velocity Hessian bounds for L, after reducing θ). Cohomology is P=0; H̄(0) is the cell critical value. No flow invariance, minimizer regularity, or graph theorem is part of these standing premises. Statements concerning just the carrier or closedness do not need all of this analytic structure.

Φ_t acts on Tⁿ×Rⁿ by solving the Euler–Lagrange initial value problem in any real position lift and projecting the evolved position. Its result is independent of the lift; the velocity remains an actual vector, not a residue class.

Verdict: PASS

The audited mathematical statement matches the source, with the disclosed and justified encodings described below.

Citation checked against `bibliography/mfgv10_nn.bib`, key `tranHamiltonJacobiEquationsTheory2021`, and the local author's LaTeX. This is a comparison to that source version, not a claim to have checked the publisher's typesetting. The bibliography key is correct. No other model's comparison of these notes was consulted.

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ, finite Euclidean dimension; unit lattice | standing |
| L : ℝⁿ → ℝⁿ → ℝ, position then velocity | standing |
| t : ℝ, arbitrary time | source |
| q : TorusPhase n, arbitrary phase point | source |

Source → note → Lean: `lean/PDEBase/Spec/Control/LagrangianFlow.lean:99` is projection ∘ lifted-flow ∘ section, exactly as stated. It gives a map for arbitrary L, and the note limits the classical continuous group-action claims to periodic Tonelli L.

Definition body — PASS: lift position, evolve position and velocity together, then project only position.

Carrier/type — PASS: time-parameterized self-map of torus phase space, not a map into a chosen cell.

Representative independence — PASS on the source domain by integer equivariance of the unique flow. Periodicity ALONE without uniqueness is not a sufficient justification; the Lean docstring should say periodic Tonelli, as the note does.

Characterization — PASS on source domain: any lifted IVP projects to the book trajectory, and uniqueness identifies every lift.

Choice/default values — PASS on source domain: all inherited choices/fallbacks are removed by the global uniqueness argument. The fixed section is measurable, not generally continuous; quotient descent, rather than composition with a continuous section, proves continuity.

Kinetic L gives ([x+tv],v) for arbitrary initial v. At the half-open-cell seam, alternative representatives evolve by an integer translation, so their projected output agrees. No assumption of a measurable or continuous arbitrary chosen off-domain flow is used in the measure theorems.

The flow is a chosen global C¹ position curve with differentiable momentum, with an identity fallback outside the existence domain (`lean/PDEBase/Spec/Control/LagrangianFlow.lean:61`). Under hL this fallback is unreachable: set p=DᵥL(x,x′), solve the C¹ Hamiltonian vector field, and use conservation of energy. Uniform convexity and periodicity imply A‖v‖²−B ≤ DᵥL·v−L ≤ A′‖v‖²+B′, so ‖v(t)‖≤K(1+‖v(0)‖). Position cannot escape in finite time either. Uniqueness in Hamiltonian coordinates makes the chosen curve independent of choice, gives the group law and integer equivariance, and gives joint continuity. This is a mathematical justification, not a claim that the open Lean targets have proofs. Periodicity makes the projected flow independent of the (0,1]ⁿ section even at its seams.

Mechanical check: the existing production/challenge export has an input fingerprint equal to the current tree. I decoded its declaration closures and ran `coherence.disguised_theorems`, the exact nullary-Prop warning routine used by `mfg.py coherence`, on all 27 requested notes: no warnings. The only project structure in these closures is `IsPeriodicTonelli`; its five fields are expanded where used. I did not run a rebuilding coherence command or write records. Related theorem signatures in this batch are open challenge targets, not production proofs; this verdict concerns fidelity, not proof completion.

Known traps: no compact-support/restricted-domain density claim, L∞ dual identification, abstract vector-target omission, or inference of weak compactness from L¹ boundedness occurs. Where occupational measures are used, compactness is narrow compactness of probabilities on a compact phase-space subset with bounded velocity. All derivatives concern finite-dimensional Euclidean spaces. The n=0 analytic case reduces to a singleton, zero velocities and constant functions; there is no lost positive-dimensional endpoint. The language and quantifiers are standard for periodic weak KAM theory.

Validation: `mfg.py audit-form` passed for this comparison and all 27 files in this batch.
