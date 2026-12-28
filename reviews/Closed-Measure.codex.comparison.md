# Fidelity comparison: Closed-Measure

Source-first reconstruction (written before opening the target Lean or challenges). Source: `literature/books/Tran2021/chapter-weakkam.tex`, 650–660.

Standing assumptions, source lines 17–28: finite spatial dimension n, unit-periodic position, H and its Legendre dual L of class C², and a positive θ with θI ≤ D²_ppH ≤ θ⁻¹I (equivalently two-sided uniform velocity Hessian bounds for L, after reducing θ). Cohomology is P=0; H̄(0) is the cell critical value. No flow invariance, minimizer regularity, or graph theorem is part of these standing premises. Statements concerning just the carrier or closedness do not need all of this analytic structure.

The source class F consists of probability measures ν on Tⁿ×Rⁿ satisfying ∫v·Dφ(x)dν=0 for every φ∈C¹(Tⁿ). The source does not print a finite first moment. The usual real integral requires its integrands to exist. Closedness is independent of H and L.

Verdict: PASS

The audited mathematical statement matches the source, with the disclosed and justified encodings described below.

Citation checked against `bibliography/mfgv10_nn.bib`, key `tranHamiltonJacobiEquationsTheory2021`, and the local author's LaTeX. This is a comparison to that source version, not a claim to have checked the publisher's typesetting. The bibliography key is correct. No other model's comparison of these notes was consulted.

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ, finite Euclidean dimension | standing |
| ν : Measure (TorusPhase n), arbitrary Borel measure | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decisions of 13 December 2026; docs/SPEC_CHANGES.md, Chapter 7 batch C) |
| IsClosedMeasure: Integrable (q ↦ ‖q.2‖) ν | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decisions of 13 December 2026; docs/SPEC_CHANGES.md, Chapter 7 batch C) |
| IsClosedMeasure: φ : ℝⁿ → ℝ, every test function | source |
| IsClosedMeasure: ContDiff ℝ 1 φ | source |
| IsClosedMeasure: IsPeriodic φ | standing |
| IsClosedMeasure: ∫ v·Dφ(x) dν = 0 for every such φ | source |

Audit-order disclosure: this note was initially opened to locate its source citation, before the source-first reconstruction was written. The source was then read and its premises written before opening any target Lean or challenge. Thus the stronger source-before-note ordering requested for this one note was not fully met.

Source → note: the finite first moment and separating probability are explicit, authorized by decision 3 and the accepted definitions in docs/SPEC_CHANGES.md. The printed class is at `chapter-weakkam.tex:658`, not lines 610–619 as the note claims; those lines are graph-proof calculations. The subsection and mathematical citation are identifiable, but the locator should be corrected. Note → Lean: `lean/PDEBase/Spec/Control/MatherMeasures.lean:58` is exactly the two clauses of the Statement.

Definition body — PASS: finite speed moment and the integral constraint for every C¹ periodic test.

Carrier/type — PASS: a Borel measure predicate; probability is required separately in every minimization theorem. This disclosed factoring does not lose the source class.

Representative independence — PASS: C¹ periodic φ has periodic gradient; replacing the section by any lattice translate changes no integrand.

Characterization — PASS with the recorded first-moment convention: conjunction with mass one is exactly the adopted holonomic class, not merely a necessary condition.

Choice/default values — PASS: no choice of measure/test; gradient is genuine because φ is C¹, and the integrand is measurable and bounded by ‖Dφ‖∞‖v‖, hence integrable.

For any measure, even infinite mass, the bound proves integrability of the constraint when the speed is integrable; no constant test integral is needed. δ_([0],0) is closed, and for n≥1 δ_([0],e₁) fails the sine test. The n=0 case has only zero velocity and all constraints vanish legitimately.

Prose correction: the Fidelity paragraph overstates that EVERY measure of infinite first moment would automatically satisfy all unguarded integral tests. For n=2 take mass 1/2 at ((0,0),(1,0)) and mass 1/2 with position (0,0), velocity (0,W), W a Cauchy law. Total speed has infinite integral, but φ(x)=sin(2πx₁) gives an integrable pairing with integral π, not zero. The actual conjunction avoids the problem and its definition remains faithful; the correct warning is that junk integrals CAN admit spurious measures, not that they always do.



Mechanical check: the existing production/challenge export has an input fingerprint equal to the current tree. I decoded its declaration closures and ran `coherence.disguised_theorems`, the exact nullary-Prop warning routine used by `mfg.py coherence`, on all 27 requested notes: no warnings. The only project structure in these closures is `IsPeriodicTonelli`; its five fields are expanded where used. I did not run a rebuilding coherence command or write records. Related theorem signatures in this batch are open challenge targets, not production proofs; this verdict concerns fidelity, not proof completion.

Known traps: no compact-support/restricted-domain density claim, L∞ dual identification, abstract vector-target omission, or inference of weak compactness from L¹ boundedness occurs. Where occupational measures are used, compactness is narrow compactness of probabilities on a compact phase-space subset with bounded velocity. All derivatives concern finite-dimensional Euclidean spaces. The n=0 analytic case reduces to a singleton, zero velocities and constant functions; there is no lost positive-dimensional endpoint. The language and quantifiers are standard for periodic weak KAM theory.

Validation: `mfg.py audit-form` passed for this comparison and all 27 files in this batch.
