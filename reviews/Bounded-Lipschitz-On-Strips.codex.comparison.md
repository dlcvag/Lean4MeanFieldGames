# Fidelity comparison: Bounded-Lipschitz-On-Strips

## Source premises reconstructed before opening the note or Lean

Source: `literature/books/Tran2021/chapter1-HJ.tex:307–318; chapter-periodic.tex:2385–2416`.

The Cauchy solution class is bounded uniformly continuous on each finite time strip, and the homogenization setting with bounded Lipschitz initial datum has space and time Lipschitz estimates. Bounded on strips means for every T>0 there exists a finite bound valid for all x and 0≤t≤T; it does not require one bound for all t≥0. A project predicate combining boundedness and Lipschitz regularity should quantify a bound and Lipschitz constant after T and restrict both function arguments to that strip. Negative times are outside this domain.

This source reconstruction was written before reading the audited notes, declarations or challenges.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| n : finite spatial dimension | source |
| w : real-valued function of (t,x) | source |
| T : arbitrary real strip endpoint | source |
| M : real bound chosen after T | source |
| L : real Lipschitz constant chosen after T | source |
| z : point in Icc 0 T × univ | source |
| Membership of z in the strip | source |
| abs(w z) ≤ M | source |
| z′ : second point in Icc 0 T × univ | source |
| Membership of z′ in the strip | source |
| abs(w z − w z′) ≤ L dist(z,z′) | source |

## Comparison and checks

Current definition: `lean/PDEBase/Spec/HamiltonJacobi/HomogenizationRate.lean:33`. Body: PASS. ∀T∃M,L precedes both spatial-time arguments, so neither bound can vary with the points. Carrier/type: PASS. The product uses maximum distance; equivalence with the Euclidean product distance changes the Lipschitz constant by at most sqrt(2). This explicitly named class combines the finite-strip uniqueness class with the source's a priori Lipschitz regularity; it does not pretend BUC alone implies Lipschitz continuity.

Representative independence: PASS. Only values for t≥0 matter; there is no a.e. quotient. Characterization: PASS. The two clauses are exactly boundedness and Lipschitz continuity on each strip, and impose no global bound in t. Allowing T≤0 causes no restriction: negative strips are empty, and T=0 is covered by restriction from any positive strip. Conversely all positive T are tested. M and L are real, but may be enlarged to nonnegative bounds, so omitting their signs does not enlarge the function class. Arbitrary-choice verdict: PASS. Existential constants are not chosen into a definition whose value matters.

Witness w=0 uses M=L=0; w=t² uses M=T²,L=2T for T≥0, yet is not bounded uniformly over all time. w=sqrt(abs(t)) fails the Lipschitz clause near zero, and norm(x) fails boundedness in positive dimension. There is no derivative, division, or integration fallback. The claim of relevance to the rate equations is verified against the estimates preceding the source's proof, not taken as a separate theorem for every arbitrary coercive Hamiltonian. The new predicate is logged in `docs/SPEC_CHANGES.md`, 13 December 2026.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. It printed no statement-specific warning for this note, including no nullary `Prop` warning; it exited 1 because `docs/ledger.csv` is out of date and also reported the project-wide upstream-note backlog. This is not a fresh-export or kernel-build certification. I inspected the relevant definition bodies as text; their predicates have explicit mathematical arguments, not a fixed unproved claim hidden as a premise. No other auditor's comparison was read. The bibliography key `tranHamiltonJacobiEquationsTheory2021` identifies Tran's book; the author's source edition is identified in `paper_registry/Tran2021.toml`. Citations here refer to its local LaTeX files, not an assumed pagination of the AMS printing.

The compact-support, L∞ duality, vector-target completeness and L¹ weak-compactness traps do not occur in this statement. Finite-dimensional Euclidean norms and the indicated real-valued functions are explicit. This is a fidelity audit of the current statement, not a claim that the target has been proved. Only the requested comparison file is changed.

Verdict: PASS

The current mathematical definition or target agrees with the source reading explained above and the handwritten Statement, with no excess hypothesis.

Validation: `mfg.py audit-form` accepted this comparison with its PASS verdict and binder table.
