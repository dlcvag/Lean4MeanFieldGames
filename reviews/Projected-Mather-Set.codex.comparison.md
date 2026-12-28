# Fidelity comparison: Projected-Mather-Set

Source-first reconstruction (written before opening the target Lean or challenges). Source: `literature/books/Tran2021/chapter-weakkam.tex`, 411–423, Definition 7.11.

Standing assumptions, source lines 17–28: finite spatial dimension n, unit-periodic position, H and its Legendre dual L of class C², and a positive θ with θI ≤ D²_ppH ≤ θ⁻¹I (equivalently two-sided uniform velocity Hessian bounds for L, after reducing θ). Cohomology is P=0; H̄(0) is the cell critical value. No flow invariance, minimizer regularity, or graph theorem is part of these standing premises. Statements concerning just the carrier or closedness do not need all of this analytic structure.

Projected Mather set is π of the closed union of minimizing supports, with π(x,v)=x. On Rⁿ it is the full periodic lift, equivalently the set of positions admitting a velocity in the lifted Mather set. It is not the support of one chosen projected measure.

Verdict: PASS

The audited mathematical statement matches the source, with the disclosed and justified encodings described below.

Citation checked against `bibliography/mfgv10_nn.bib`, key `tranHamiltonJacobiEquationsTheory2021`, and the local author's LaTeX. This is a comparison to that source version, not a claim to have checked the publisher's typesetting. The bibliography key is correct. No other model's comparison of these notes was consulted.

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ, finite Euclidean dimension; unit lattice | standing |
| L : ℝⁿ → ℝⁿ → ℝ, position then velocity | standing |
| μ : ProbabilityMeasure (TorusPhase n), union index | source |
| IsMatherMeasure L μ, qualifying union index | source |
| IsMatherMeasure: invariance of μ | source |
| IsMatherMeasure: integrability of L under μ | source |
| ν : ProbabilityMeasure (TorusPhase n), every competing measure | source |
| IsMatherMeasure: invariance of ν | source |
| IsMatherMeasure: integrability of L under ν | source |
| IsMatherMeasure: ∫L dμ ≤ ∫L dν | source |
| IsFlowInvariant: every time τ : ℝ | source |
| IsFlowInvariant: measurability of Φτ | typing |
| IsFlowInvariant: (Φτ)₊μ = μ | source |
| x : ℝⁿ, arbitrary projected position | source |
| v : ℝⁿ, existential velocity above x | source |

Source → note → Lean: `lean/PDEBase/Spec/Control/MatherMeasures.lean:99` is the position image of the lifted closed Mather set, precisely the existential-velocity Statement. The source is Definition 7.11; the lifted version is owner decision 1.

Definition body — PASS: image of the full lifted set; no extra closure or chosen velocity is substituted.

Carrier/type — PASS: a periodic subset of ℝⁿ representing the torus position set.

Representative independence — PASS: projection and full preimage commute with integer position translations; velocity is unchanged.

Characterization — PASS: membership is exactly existence of a velocity over a source Mather point; image of the lift equals the lift of the source image.

Choice/default values — PASS: no selected minimizing measure or support; the family is universally indexed. Inherited flow choices are irrelevant on the Tonelli domain.

Kinetic L gives torus Mather set Tⁿ×{0} and projected lift ℝⁿ. A smooth periodic potential V≥0 vanishing only at lattice points in L=|v|²/2+V gives the singleton torus support ([0],0) and projected lift ℤⁿ. Nonemptiness on the source domain follows from the attained invariant minimum and nonempty support of a probability on a second-countable space. No assertion of nonemptiness for every arbitrary off-domain L is built into these definitions.

The flow is a chosen global C¹ position curve with differentiable momentum, with an identity fallback outside the existence domain (`lean/PDEBase/Spec/Control/LagrangianFlow.lean:61`). Under hL this fallback is unreachable: set p=DᵥL(x,x′), solve the C¹ Hamiltonian vector field, and use conservation of energy. Uniform convexity and periodicity imply A‖v‖²−B ≤ DᵥL·v−L ≤ A′‖v‖²+B′, so ‖v(t)‖≤K(1+‖v(0)‖). Position cannot escape in finite time either. Uniqueness in Hamiltonian coordinates makes the chosen curve independent of choice, gives the group law and integer equivariance, and gives joint continuity. This is a mathematical justification, not a claim that the open Lean targets have proofs. Periodicity makes the projected flow independent of the (0,1]ⁿ section even at its seams.

`IsMatherMeasure` expands to invariance, integrability of L, and comparison with every invariant probability of integrable action; it does not assume calibration, a graph, or a chosen critical value. `matherSetTorus` is the closure of the union of all such supports; `matherSet` is its full preimage and `projectedMatherSet` its position image. Probability is genuinely mass one on the Borel phase space, not a finitely additive object. Finite Borel measures here are Radon. Quadratic coercivity bounds L below, so a non-integrable action has extended value +∞; deleting it from real-valued comparisons does not delete a minimizer. Finite action also gives a finite second, hence first, velocity moment. Thus these predicates cannot succeed through a junk Bochner integral.

Mechanical check: the existing production/challenge export has an input fingerprint equal to the current tree. I decoded its declaration closures and ran `coherence.disguised_theorems`, the exact nullary-Prop warning routine used by `mfg.py coherence`, on all 27 requested notes: no warnings. The only project structure in these closures is `IsPeriodicTonelli`; its five fields are expanded where used. I did not run a rebuilding coherence command or write records. Related theorem signatures in this batch are open challenge targets, not production proofs; this verdict concerns fidelity, not proof completion.

Known traps: no compact-support/restricted-domain density claim, L∞ dual identification, abstract vector-target omission, or inference of weak compactness from L¹ boundedness occurs. Where occupational measures are used, compactness is narrow compactness of probabilities on a compact phase-space subset with bounded velocity. All derivatives concern finite-dimensional Euclidean spaces. The n=0 analytic case reduces to a singleton, zero velocities and constant functions; there is no lost positive-dimensional endpoint. The language and quantifiers are standard for periodic weak KAM theory.

Validation: `mfg.py audit-form` passed for this comparison and all 27 files in this batch.
