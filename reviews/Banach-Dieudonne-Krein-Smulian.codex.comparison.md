# Fidelity comparison: Banach-Dieudonne-Krein-Smulian

Auditor: codex. Date: 2026-11-23.

Source reconstruction (recorded before opening the Lean or challenge): Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations (2011), Theorem 3.33, printed p.79 (PDF p.94), checked against bibliography key brezisFunctionalAnalysisSobolev2010 (the key ends in 2010 but the bibliography correctly gives 2011). Universally fix a real Banach space E and a convex subset C of the continuous dual E′. Assume for every positive integer n that C∩nB_E′ is closed in σ(E′,E), where B_E′ is the closed unit ball. Then C is weak-* closed. No boundedness of C, separability, reflexivity or sequential compactness is assumed. The converse follows because every norm closed dual ball is weak-* closed: it is the intersection over x∈E of the closed evaluation inequalities |f(x)|≤r‖x‖. Thus all positive real radii is an equivalent test. No conclusion witness or quantitative constant occurs; the statement is a topological closure criterion, not a sequential one.

Verdict: PASS

The note and Lean give the source's weak-* closure criterion and its elementary equivalent formulations. No boundedness, separability or reflexivity assumption is hidden. Real radii, including zero and negative radii, do not strengthen the criterion: the zero ball is a singleton and negative-radius balls are empty.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| universe `u_1` | typing | Universe level only. |
| `E : Type u_1` | source | Arbitrary Banach space E. |
| `[NormedAddCommGroup E]` | source | Normed additive structure of the Banach space. |
| `[NormedSpace ℝ E]` | standing | Real scalar convention. |
| `[CompleteSpace E]` | source | E is Banach. |
| `C : Set (StrongDual ℝ E)` | source | Arbitrary subset of the continuous dual. |
| `hC : Convex ℝ C` | source | Explicit convexity premise. |
| `r : ℝ` in the first equivalence | source | Arbitrary closed-ball radius; integer criterion is equivalent by intersecting with a larger integer ball. |
| `n : ℕ` in the second equivalence | source | The source's integer balls; adding n=0 is automatic. |

Source against note: Brezis prints the implication from integer sections to closure. The reverse implication follows from weak-* closedness of norm balls. If integer sections are closed and r≥0, take an integer n≥r; the r-section equals the n-section intersected with the weak-* closed r-ball. This proves equivalence with all real radii without imposing a new assumption. The name, citation, Banach setting and topological (not sequential) conclusion match.

Note against Lean: `IsClosed (WeakDual.toStrongDual ⁻¹' C)` evaluates closedness in `WeakDual ℝ E`, whose topology is σ(E′,E). The map `WeakDual.toStrongDual` is the canonical linear equivalence on the same continuous functionals, not an arbitrary choice or an assertion of norm/weak-* topological equivalence. Thus the preimage transports only the set, and does not incorrectly test norm closedness. The conjunction of the two iff statements is exactly the three-way equivalence. `Metric.closedBall` is taken in `StrongDual` with its operator norm before this transport. The theorem and challenge signatures agree.

Dependencies and nonvacuity: there is no existential conclusion, no numerical constant, and no hidden dependence on C or a radius. Examples C=∅, C=E′, and the closed dual unit ball satisfy convexity, with genuine closedness assertions. The conclusion is the full closure criterion rather than a bounded-case or sequential surrogate. The only bundles used are upstream standard normed spaces and continuous duals, with no project-defined structure fields in the statement. The transport definition's body, carrier, representation independence, characterization of weak-* sets, and freedom from arbitrary choices all pass. No integral, derivative, real-valued supremum fallback, or division is present. All hypotheses have their ordinary functional-analytic meanings. The L∞ dual, L¹ weak-compactness and compact-support traps do not occur.

Mechanical warnings and verification: `python3 tools/mfg.py coherence` was run read-only by the coordinating auditor and exited 0 (686 notes, 0 problems). It printed no warning for this statement, and no zero-argument `Prop` warning. Its three unrelated open-task warnings concern GPSM notes; the global missing-upstream-note count is not a statement-specific warning. I inspected the named declaration, its independent challenge, relevant definitions, and the local source; I did not compile, record an audit, or inspect another comparison. No new axiom or formal proof certification is claimed by this review.
