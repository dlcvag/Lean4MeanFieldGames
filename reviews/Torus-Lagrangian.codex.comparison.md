# Fidelity comparison: Torus-Lagrangian

Source-first reconstruction (written before opening the target Lean or challenges). Source: `literature/books/Tran2021/chapter-weakkam.tex`, 17–28 and 345–356.

Standing assumptions, source lines 17–28: finite spatial dimension n, unit-periodic position, H and its Legendre dual L of class C², and a positive θ with θI ≤ D²_ppH ≤ θ⁻¹I (equivalently two-sided uniform velocity Hessian bounds for L, after reducing θ). Cohomology is P=0; H̄(0) is the cell critical value. No flow invariance, minimizer regularity, or graph theorem is part of these standing premises. Statements concerning just the carrier or closedness do not need all of this analytic structure.

L is C² and periodic in position, an actual function on Tⁿ×Rⁿ. Its value in integrals is L(x,v) for any representative x of the torus point. Choice of fundamental cell must not affect it on this domain.

Verdict: PASS

The audited mathematical statement matches the source, with the disclosed and justified encodings described below.

Citation checked against `bibliography/mfgv10_nn.bib`, key `tranHamiltonJacobiEquationsTheory2021`, and the local author's LaTeX. This is a comparison to that source version, not a claim to have checked the publisher's typesetting. The bibliography key is correct. No other model's comparison of these notes was consulted.

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ, finite Euclidean dimension; unit lattice | standing |
| L : ℝⁿ → ℝⁿ → ℝ, position then velocity | standing |
| q : TorusPhase n, arbitrary phase point | source |

Source → note → Lean: `lean/PDEBase/Spec/Control/LagrangianFlow.lean:91` is L(torusSection(q.1),q.2), exactly the specified half-open-cell value. The source regards periodic L as a function on the quotient.

Definition body — PASS: position is lifted and velocity preserved, with no altered sign or argument order.

Carrier/type — PASS: real-valued function on UnitAddTorus(Fin n)×EuclideanSpace ℝ(Fin n).

Representative independence — PASS for periodic L; FAIL as an unconditional representative-independent interpretation for arbitrary L, which the note explicitly disclaims. For L(x,v)=x in dimension one, representatives 0 and 1 give different values. The fixed-section definition is nevertheless unambiguous.

Characterization — PASS on the source domain: it is exactly the unique descended L; continuity follows by quotient descent, not continuity of the section.

Choice/default values — PASS as stated: the section uses the specified (0,1]ⁿ convention, not Classical.choose. Periodicity removes dependence on that convention in all source applications.

For kinetic L its value is |v|²/2. The body has no derivative or integral and cannot itself use a junk integral. Analytic measure statements separately assume the needed integrability. The statement does not claim continuity for arbitrary L, so the off-domain counterexample is a scope check, not an objection to this definition.



Mechanical check: the existing production/challenge export has an input fingerprint equal to the current tree. I decoded its declaration closures and ran `coherence.disguised_theorems`, the exact nullary-Prop warning routine used by `mfg.py coherence`, on all 27 requested notes: no warnings. The only project structure in these closures is `IsPeriodicTonelli`; its five fields are expanded where used. I did not run a rebuilding coherence command or write records. Related theorem signatures in this batch are open challenge targets, not production proofs; this verdict concerns fidelity, not proof completion.

Known traps: no compact-support/restricted-domain density claim, L∞ dual identification, abstract vector-target omission, or inference of weak compactness from L¹ boundedness occurs. Where occupational measures are used, compactness is narrow compactness of probabilities on a compact phase-space subset with bounded velocity. All derivatives concern finite-dimensional Euclidean spaces. The n=0 analytic case reduces to a singleton, zero velocities and constant functions; there is no lost positive-dimensional endpoint. The language and quantifiers are standard for periodic weak KAM theory.

Validation: `mfg.py audit-form` passed for this comparison and all 27 files in this batch.
