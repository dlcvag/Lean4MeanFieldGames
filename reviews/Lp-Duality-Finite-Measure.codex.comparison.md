# Fidelity comparison: Lp-Duality-Finite-Measure

Auditor: codex. Date: 2026-11-24.

## Source premises recorded before opening Lean or challenge

Checked the local `literature/books/foundations/Brezis2011.pdf`, printed p. 97, Theorem 4.11 (PDF p. 112), and the chapter's standing conventions on printed pp. 89–90. The bibliography key `brezisFunctionalAnalysisSobolev2010` actually records the 2011 Springer book, consistently with the local title/copyright. The source begins with a measurable space (Omega, M), a nonnegative measure mu, and a standing sigma-finiteness convention (explicitly called inessential for some results). Functions are real-valued and Lp identifies equality almost everywhere. For every real exponent 1 < p < infinity, put q=p/(p-1). For every continuous linear functional phi on Lp(mu), there is a UNIQUE u in Lq(mu) such that phi(f)=integral u*f dmu for EVERY f in Lp(mu), and norm(u)=norm(phi). The representing class can depend on mu,p,phi; no choice may depend on the test f. The theorem does not assume finite total measure. The p=1 endpoint is a separate theorem (4.14); p=infinity is not asserted.

## Verdict

Verdict: PASS

The statement is a correct, explicitly disclosed finite-measure, existence-and-norm restriction of Brezis Theorem 4.11. It does not claim the omitted uniqueness or the full sigma-finite theorem. Its statement and challenge agree exactly. The endpoint explanation is mathematically correct, although its secondary Brezis locator needs correction (below).

## Binder and hypothesis inventory

The classification of a restriction uses the owner's recorded decision of 22 November 2026 in plan.md section 7, “Restricted statements and project lemmas.” There is no project-defined structure or predicate in this statement; the continuous linear map, Lp, conjugate-exponent class and measure are upstream Mathlib objects.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level of `α` | typing | Universe polymorphism carries no mathematical condition. |
| `α : Type*` | source | Arbitrary carrier Omega. |
| `MeasurableSpace α` | source | The sigma-algebra M in Chapter 4. |
| `μ : Measure α` | source | Nonnegative measure on that measurable space. |
| `[IsFiniteMeasure μ]` | ruled | Owner's decision in plan.md section 7, 22 November 2026: explicitly named and disclosed finite-measure restriction of the sigma-finite theorem. |
| `p : ENNReal` | source | Exponent p, restricted to the source range by hp and hp_top. |
| `q : ENNReal` | source | Conjugate exponent p-prime in the source. |
| `[Fact (1 ≤ p)]` | typing | Redundant consequence of hp, supplies the normed Lp instance. |
| `[Fact (1 ≤ q)]` | typing | Consequence of conjugacy and hp, supplies the normed Lq instance. |
| `[ENNReal.HolderConjugate p q]` | source | Precisely reciprocal-sum conjugacy; hp and hp_top imply 1<q<infinity. |
| `hp : 1 < p` | source | Theorem 4.11's strict lower bound. |
| `hp_top : p ≠ ∞` | source | Theorem 4.11's finite upper endpoint. |
| `φ : Lp ℝ p μ →L[ℝ] ℝ` | source | Arbitrary continuous real linear functional. Its linearity and continuity are the source hypothesis, not hidden extras. |
| Existential `g : Lp ℝ q μ` | source | Representing real Lq class. |
| Conclusion `‖g‖ = ‖φ‖` | source | Exact norm equality, with no extra constant. |
| Universal `f : Lp ℝ p μ` | source | All tests in Lp, after the existential choice of g. |
| Integration variable `x : α` | typing | Bound dummy variable of the source integral. |

## Source against note; note against Lean

The title and Statement name finite measure; Fidelity explicitly says Brezis assumes sigma-finiteness and adds uniqueness, and says that this note gives existence and norm without an isometric-equivalence package. This meets the section 7 restricted-result decision; it must not count as complete coverage of Theorem 4.11. Abstract measures are already the book's setting, and have the identified uses of restricted Lebesgue measure, periodic cells and cylinders (plan.md section 14). No unrecorded generalization is being used.

Compared `lean/AnalysisBase/Lp/Duality.lean:100` against `Challenges/AnalysisBase/Lp/Duality.lean:19`: all parameters, typeclasses, hypotheses, existential type, norm equality and universal testing identity coincide. The note's real finite p notation is equivalent to the ENNReal range in Lean. q is not an unconstrained exponent, infinity is excluded for p, and conjugacy forces q finite and greater than one. The theorem asserts no vector-valued duality and no `(L∞)* = L1`.

The endpoint p=1 is expressly separated in Fidelity. Its different L-infinity representer is also implemented as `exists_representer_of_finiteMeasure_one_le` in `DualityL1.lean`; this note is not falsely calling that endpoint impossible. The p=infinity exclusion has a valid counterexample: extend evaluation at zero from C([-1,1]) isometrically embedded in L-infinity([-1,1]) by Hahn–Banach. If an L1 density represented the extension, continuous triangular bumps with value one at zero and shrinking support would have integrals tending to zero, yet the functional always gives one. Thus no such density exists.

Citation correction, not a mathematical mismatch: Fidelity points to Brezis section 4.3, Remark 5, pp. 99–100 for this L-infinity obstruction. The local book's Remark 5 on p. 99 concerns `(L1)* = L∞`; the nonrepresentation discussion and evaluation-functional example are on printed p. 102, subsection C “Study of L∞,” immediately before Remark 7. The principal Theorem 4.11/p. 97 citation is correct. No source text has been silently changed.

## Independent proof sketch and dependence

On finite measure, define the signed measure E ↦ φ(1_E). Continuity and p<infinity supply countable additivity and absolute continuity. Radon–Nikodym yields a measurable density. Testing with bounded truncations of sign(g)|g|^(q-1) establishes its Lq membership and norm at most ‖φ‖; density of simple functions extends the identity to every Lp test. Hölder gives the reverse norm bound. This proves the stated restricted result without assuming it in a bundle. If desired, uniqueness follows by testing the difference of two representatives with its dual power, but is not claimed here.

The single representing class g may depend on α, its measurable structure, μ, p (and determined q), and φ. It is chosen before every f. The norm identity has constant one, independent of all these data, matching the source. Proof witnesses do not add any mathematical dependence.

## Definitions, vacuity and known traps

Carrier: Lp is the real almost-everywhere quotient with finite p-norm, not all arbitrary functions. Body/characterization: the pairing is the ordinary product integral. Representative independence: changing either representative on a μ-null set leaves the product unchanged almost everywhere and preserves its integral. Although coercion chooses a representative, the conclusion does not depend on that choice. Upstream Hölder guarantees integrability of `g*f` from the two Lp memberships and conjugacy; the Bochner integral cannot succeed by its nonintegrable zero fallback. Both norms are genuine finite norms. No derivative, singular division or compact-support test space occurs.

The assumptions have nontrivial examples: a probability space with p=q=2 and φ(f)=integral f has representative g=1; φ=0 has g=0 on every allowed measure space. The zero measure case is also correct: Lp is the zero space and every functional is zero. There is no appeal to L1 weak subsequences or missing Banach/Radon–Nikodym property for vector targets because the target is scalar real. The theorem is a disclosed useful stepping stone, not a replacement falsely advertised as full duality.

## Mechanical checks and limits

`python3 -B tools/mfg.py coherence` completed with 986 notes and two global problems: the built book and status editions are out of date. Its only task warnings concern GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters. It also reports an aggregate of 388 upstream declarations without notes. It prints no warning for this note, no nullary Prop in this statement's closure, and no hidden premise requiring justification. Existing compiled exports were used; no build, audit-recording command, or git mutation was run. This is a fidelity comparison, not a fresh kernel-check certificate.
