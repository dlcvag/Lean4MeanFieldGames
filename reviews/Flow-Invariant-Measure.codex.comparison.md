# Fidelity comparison: Flow-Invariant-Measure

Source-first reconstruction (written before opening the target Lean or challenges). Source: `literature/books/Tran2021/chapter-weakkam.tex`, 327–333, Definition 7.8.

Standing assumptions, source lines 17–28: finite spatial dimension n, unit-periodic position, H and its Legendre dual L of class C², and a positive θ with θI ≤ D²_ppH ≤ θ⁻¹I (equivalently two-sided uniform velocity Hessian bounds for L, after reducing θ). Cohomology is P=0; H̄(0) is the cell critical value. No flow invariance, minimizer regularity, or graph theorem is part of these standing premises. Statements concerning just the carrier or closedness do not need all of this analytic structure.

A Radon probability μ on Tⁿ×Rⁿ is invariant when ∫ψ∘Φ_t dμ=∫ψdμ for every bounded continuous real ψ and every real t. Any general-measure predicate must disclose the separation of probability and justify push-forward equivalence on the source domain.

Verdict: PASS

The audited mathematical statement matches the source, with the disclosed and justified encodings described below.

Citation checked against `bibliography/mfgv10_nn.bib`, key `tranHamiltonJacobiEquationsTheory2021`, and the local author's LaTeX. This is a comparison to that source version, not a claim to have checked the publisher's typesetting. The bibliography key is correct. No other model's comparison of these notes was consulted.

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ, finite Euclidean dimension; unit lattice | standing |
| L : ℝⁿ → ℝⁿ → ℝ, position then velocity | standing |
| μ : Measure (TorusPhase n), Borel measure | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decisions of 13 December 2026; docs/SPEC_CHANGES.md, Chapter 7 batch C) |
| IsFlowInvariant: every time τ : ℝ | source |
| IsFlowInvariant: measurability of Φτ | typing |
| IsFlowInvariant: (Φτ)₊μ = μ | source |
| A : Borel subset in the equivalent measure-equality description | source |

Source → note → Lean: `lean/PDEBase/Spec/Control/MatherMeasures.lean:46` is universal time-wise MeasurePreserving. The note correctly states both measurability and preimage measure equality. The source's Radon probability restriction is separated and used where needed, with equivalence to its bounded-continuous tests on finite measures.

Definition body — PASS: preserves the measure at every real time, not merely a single time or infinitesimal derivative.

Carrier/type — PASS: actual torus Borel measure; no extra dynamical theorem is packed into μ.

Representative independence — PASS under source assumptions: the underlying flow descends independently of position representative.

Characterization — PASS on the source domain: for a measurable flow, push-forward equality implies equality of bounded continuous integrals; conversely those tests determine finite Borel measures. Finite Borel measures here are Radon.

Choice/default values — PASS on source domain: the only inherited choice is the unique global trajectory; no integral junk occurs in the body. Outside the disclosed Tonelli regime the map remains a specified total function, not guaranteed to be classical dynamics.

The measure-predicate factoring also works for infinite measures: preimage equality is a meaningful definition and does not assert bounded tests are integrable there. Haar×δ_V for kinetic L is invariant; a moving point mass with nonzero velocity is not. For L=|v−V|²/2 the flow still transports each initial velocity v, so Haar×δ_V is indeed an example; no claim that all trajectories have velocity V is needed here.

The flow is a chosen global C¹ position curve with differentiable momentum, with an identity fallback outside the existence domain (`lean/PDEBase/Spec/Control/LagrangianFlow.lean:61`). Under hL this fallback is unreachable: set p=DᵥL(x,x′), solve the C¹ Hamiltonian vector field, and use conservation of energy. Uniform convexity and periodicity imply A‖v‖²−B ≤ DᵥL·v−L ≤ A′‖v‖²+B′, so ‖v(t)‖≤K(1+‖v(0)‖). Position cannot escape in finite time either. Uniqueness in Hamiltonian coordinates makes the chosen curve independent of choice, gives the group law and integer equivariance, and gives joint continuity. This is a mathematical justification, not a claim that the open Lean targets have proofs. Periodicity makes the projected flow independent of the (0,1]ⁿ section even at its seams.

Mechanical check: the existing production/challenge export has an input fingerprint equal to the current tree. I decoded its declaration closures and ran `coherence.disguised_theorems`, the exact nullary-Prop warning routine used by `mfg.py coherence`, on all 27 requested notes: no warnings. The only project structure in these closures is `IsPeriodicTonelli`; its five fields are expanded where used. I did not run a rebuilding coherence command or write records. Related theorem signatures in this batch are open challenge targets, not production proofs; this verdict concerns fidelity, not proof completion.

Known traps: no compact-support/restricted-domain density claim, L∞ dual identification, abstract vector-target omission, or inference of weak compactness from L¹ boundedness occurs. Where occupational measures are used, compactness is narrow compactness of probabilities on a compact phase-space subset with bounded velocity. All derivatives concern finite-dimensional Euclidean spaces. The n=0 analytic case reduces to a singleton, zero velocities and constant functions; there is no lost positive-dimensional endpoint. The language and quantifiers are standard for periodic weak KAM theory.

Validation: `mfg.py audit-form` passed for this comparison and all 27 files in this batch.
