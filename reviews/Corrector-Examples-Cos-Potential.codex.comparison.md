# Fidelity comparison: Corrector-Examples-Cos-Potential

## Source premises (recorded before reading the note or Lean)

In dimension one, V(y)=1-cos(4 pi y), periodically extended. Its primitive is A(y)=y-sin(4 pi y)/(4 pi). Example 2 defines v1=A on [0,1/2] and -A on [-1/2,0], extended with period one, and v2(y)=v1(y+1/2). Example 3 fixes p in (0,1) and b in (1/2,1) with p=integral(0,b)V-integral(b,1)V=2A(b)-1, defines v1=A(y)-py on [0,b] and -A(y)-py on [b-1,0], then extends periodically and shifts by 1/2 for v2. The parameter b depends on p; arbitrary independent p,b do not guarantee seam continuity or the cell equation. Source: literature/books/Tran2021/chapter-periodic.tex:2773–2863.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| y in correctorPotentialCos : ℝ | source |
| y in cosPrim : ℝ | source |
| y in correctorEx2V1 : ℝ | source |
| y in correctorEx2V2 : ℝ | source |
| p in correctorEx3V1 : ℝ | source |
| ybar in correctorEx3V1 : ℝ | source |
| y in correctorEx3V1 : ℝ | source |
| p in correctorEx3V2 : ℝ | source |
| ybar in correctorEx3V2 : ℝ | source |
| y in correctorEx3V2 : ℝ | source |
| r, locally defined representative in Example 3 | typing |
| 0 ≤ r, branch condition (not an assumed hypothesis) | source |


Verdict: PASS

Source against note and note against Lean: the six definitions in `lean/PDEBase/Spec/HamiltonJacobi/CorrectorExamples.lean:32`–56 give exactly the note's formulas. The note explicitly distinguishes the total parameterized formulas from the solution assertions that require 0<p<1 and a balancing ybar in (1/2,1). Those are not hidden assumptions of the definitions. The solution wording in the Example 3 Lean docstring must be read in that referenced example's setting, as the note explains; it does not establish a solution theorem for arbitrary parameters.

Separate definition verdicts, for all six: **bodies PASS** (potential, primitive, both periodic extensions and both half-shifts); **carriers PASS** (real functions, with p,ybar parameters only for Example 3); **representative independence PASS** (fract(t+k)=fract(t) for integer k); **characterization PASS** on the source's parameter domain by the endpoint computations below; **choice PASS** (floor/fract is deterministic and no witness is chosen).

Write A=cosPrim. Then A is odd, A(y+1)=A(y)+1, A(0)=0, A(1/2)=1/2, and A'=V. On [-1/2,1/2], the folded representative in Example 2 has absolute value |y|, including both endpoints. Thus A(|y|) equals A(y) for y≥0 and -A(y) for y≤0. The values at ±1/2 agree and V vanishes at 0 and ±1/2, so the extension is C¹ even at its joins. The half-period shift agrees exactly with the source, since V also has period 1/2.

For Example 3, r lies in [b-1,b) and shifts of y by integers leave it unchanged. At zero both branches vanish. At the seam the left formula has value A(b)-pb and the right representative has value -A(b-1)-p(b-1)=1-A(b)-pb+p. Their difference is 2A(b)-1-p, precisely zero under the source's balance. The derivative jumps from V(b)-p to -V(b)-p, a downward corner, as stated by the source. This confirms the endpoint rather than assuming periodicity by itself guarantees continuity.

Outside that domain the total formula can be discontinuous: p=0,b=3/4 gives seam values 3/4 and 1/4. This is a boundary-of-scope check, not a counterexample to the note, which explicitly withholds solution properties without the balance. A valid nonzero-momentum witness is p=1/2,b=3/4. The formulas have no junk integral or derivative: the primitive is explicit, and 4π≠0. The dependence on p,b is visible; the definition neither promises nor chooses b. These definitions supply the examples, and do not replace the separate nonuniqueness theorem.


## Mechanical checks and scope

The read-only `coherence.disguised_theorems` routine used by `mfg.py coherence` was run on these notes and their existing production-export closures: all requested declarations were present and no warning was returned. This avoids the full command's automatic export rebuild and file writes. The relevant source definitions were also inspected directly; no argument-free project proposition is assumed. No fresh compilation or kernel replay is claimed. No other auditor's comparison was read.

These are definitions, not substitutes for the chapter's existence, homogenization or nonuniqueness theorems; there is no challenge. The compact-support, L-infinity duality, vector-valued duality and L1 weak-compactness traps do not arise. The carriers are explicit finite-dimensional real Euclidean spaces (or the real line). The misprint list in `paper_registry/misprints/Tran2021.md` was checked; none changes these definitions. Form validation: `mfg.py audit-form`.
