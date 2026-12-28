# Fidelity comparison: ProbSimplex-Compact-And-Convex

Auditor: codex. Date: 2026-11-28.

## Premises reconstructed before reading the note statement or Lean

Source verification blocked before Lean inspection: neither cited Gomes–Mohr–Souza paper (2010 or 2013) is present among files under literature/. Bibliography entries alone do not establish the premises on the claimed pages. Independent mathematical baseline (not a purported transcription): for a finite state set I, Δ(I)={m:I→ℝ : every m_i≥0 and sum m_i=1}; it is compact and convex in finite-dimensional coordinate space. For I empty it is empty, still compact and convex. No existence of a probability vector follows without I nonempty.

This premises section was written before opening the target Lean or challenge. Only citation metadata and Fidelity text were consulted to locate sources. No other comparison was read.

Verdict: FAIL — The note and Lean agree mathematically, but neither cited paper is locally available for the required source verification.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / provenance |
|---|---|---|
| ι : Type* | typing | Finite-state labels, no specific enumeration required. |
| [Fintype ι] | standing | Finite-state mathematical setting; source-page confirmation unavailable. |
| ProbSimplex: m : ι→ℝ | typing | Carrier of probability vectors. |
| ProbSimplex: ∀ i, 0≤m i | standing | Definition of nonnegative probability weights; exact source wording unverified. |
| ProbSimplex: sum i, m i = 1 | standing | Mass one; exact source wording unverified. |
| m,n∈ProbSimplex; a,b≥0 and a+b=1 in convexity | typing | Unfolding of the usual convexity conclusion. |

## Source against note: verification failure

The canonical bibliography identifies the two articles and their DOI/page ranges, but their PDFs/TeX are absent from the actual literature tree. The note is not declared source-free and specifically asserts agreement with §2, p. 310 and §2, p. 102. That assertion cannot be certified from a bibliography entry or a remembered theorem. The table describes the independent mathematical setting; `standing` rows are not a claim that the inaccessible pages have been inspected. No pass can be recorded until the sources are supplied or the note adopts the source-free project-lemma route of §7.

Counterexample status: no mathematical counterexample is asserted or available; the elementary proof below establishes the result. The failure is missing required evidence, not falsity. An empty state set is a useful boundary test: there is no probability vector (empty sum 0≠1), but the empty simplex remains compact and convex. Thus an added claim of nonemptiness would be false, while the actual statement avoids it.

## Note against Lean and independent proof

The target in `MFG/FiniteState/Kolmogorov.lean` returns exactly IsCompact K ∧ Convex ℝ K, with no hidden Nonempty assumption. For any m∈K each m_i lies in [0,1], so K is bounded. It is closed as the intersection of coordinate nonnegative half-spaces and the inverse image of {1} under the continuous finite sum. Finite-dimensional compactness follows. Convex combinations preserve nonnegativity and sum one. There are no existential constants or chosen witnesses.

## Definitions, witnesses, and traps

Inspected `lean/MFG/Spec/FiniteState/Basic.lean`. ProbSimplex is exactly {m : ι→ℝ : (∀ i, 0≤m_i) ∧ sum m_i=1}. IsLasryLionsMonotoneOn expands to the nonnegative dot product of the difference of values with the difference of points, for all pairs IN the set. Its strict version requires strict positivity only for distinct pairs. These are predicates, not structures hiding extra fields. Their complete logical components are listed in the table.

Definition body PASS: the sums and inequalities have the intended signs. Carrier PASS: all real coordinate functions, with finite-dimensional topology; no positivity required outside the simplex. Representatives PASS: no quotient, all equalities are ordinary pointwise equalities. Characterization PASS: precisely the simplex and the stated monotonicity properties. Arbitrary-choice PASS: no selected distribution, extension or default changes any definition. The note's location claim is stale: the definitions are now in Spec, re-exported from Basic. No challenge is supplied.

The vector type uses the sup norm, which defines the usual finite-dimensional topology; the displayed dot product is a dual pairing and does not pretend to be that norm's inner product. No integral, derivative, division, support assumption, L∞ duality claim or weak-L¹ compactness argument occurs. These targets concern finite-state variational inequalities, not existence of an entire forward-backward MFG ODE system.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` (without `--write`) printed no warning specific to this statement and no nullary-Prop warning for these targets. It failed on an out-of-date built book, with unrelated task-status warnings for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; it also reported 388 upstream declarations without notes globally. No files were regenerated. No build or fresh kernel replay, audit registration, approve/review command, or git write was performed.
