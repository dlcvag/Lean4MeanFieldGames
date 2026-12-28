# Fidelity comparison: Measure-Theoretic-Interior

Auditor: codex. Sources and premises recorded before opening the Lean declaration or challenge; no other comparison consulted.

## Source reconstruction (premises first)

Evans–Gariepy (2015), literature/books/foundations/EvansGariepy2015.pdf, Definition 5.13(i), printed p.250. For every Lebesgue-measurable E⊆Rⁿ, its measure-theoretic interior consists of all x for which |B(x,r)\E|/rⁿ→0 as r↓0 through positive radii. No finite-perimeter or finite-volume hypothesis is imposed. Equivalently E has density one at x, for measurable E. The complement-zero formulation must remain the actual definition if arbitrary nonmeasurable sets are later admitted.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n : ℕ | ruled | plan.md section 14: finite Euclidean setting, including the checked n=0 case. |
| s : Set Rⁿ | ruled | plan.md section 14: arbitrary-subset outer-measure extension, proved below. |
| x : Rⁿ in the set comprehension | source | Every candidate interior point. |
| r : ℝ in the ratio | source | Radius tending to zero through positive values. |

No structures are bundled in the statement. The interior/exterior dependencies are direct predicates on s and contain no additional hypotheses or argument-free propositions.

## Source conventions and justified extension

The local PDF was checked, including a rendered image of printed p.250. Definition 5.13 is in §5.11, not §5.8 as these notes say. Definition 5.7 is in §5.8, printed p.235, not §5.7. Definition 5.13 assumes Lebesgue-measurable E; Definition 5.7 is introduced under a standing locally-finite-perimeter assumption. These source assumptions must not be forgotten merely because the expressions also make sense more generally.

The notes explicitly state an arbitrary-subset outer-measure extension. This is justified under plan.md section 14's measure-theory setting: for every set E and r>0 the outer measures of its intersection with a closed ball and of its complement within that ball lie between zero and the finite ball volume. No measurable-set subtraction identity is used. The closed-ball volume is ω_n rⁿ with 0<ω_n<∞. Hence division by ball volume versus rⁿ differs by a positive fixed factor, so the zero-limit predicates are equivalent for all E, not only measurable E. Open and closed balls give the same numerators at positive radii because their difference is a Lebesgue-null sphere (in n=0 both balls are the singleton). This supplies an independent proof of the harmless normalization change and arbitrary-set extension; it does not extend finite-perimeter theorems to arbitrary sets.

Along `𝓝[>] 0`, the denominator is always positive and finite. ENNReal division is therefore ordinary finite division, and neither infinity/infinity nor 0/0 is used. At r=0 or negative r the totalized expression is irrelevant to this filter. In n=0 the positive-radius ball is the singleton of volume 1, so the interior is E, the exterior is its complement and the boundary is empty. This is a non-vacuous degenerate extension.

All three definitions are invariant under modification of E by a Lebesgue-null symmetric difference: both ball-intersection outer measures and complementary ball-intersection outer measures are unchanged, by monotonicity and subadditivity with a null error. Thus their sets of points do not depend on an a.e. representative. No quotient, selected representative or `Classical.choose` is involved. Beware that for arbitrary nonmeasurable sets, complement density zero cannot be replaced without proof by outer density one; the definitions correctly retain the complement-zero formulation.

## Source → note → Lean and separate definition verdicts

Inspected `lean/AnalysisBase/Spec/BoundedVariation/MeasureTheoreticBoundary.lean:34` (`measureTheoreticInterior`). No challenge is attached.

The note's Statement and the Lean body both use `volume (closedBall x r \ s) / volume (closedBall x r)` tending to zero. The numerator is the complement within the ball, not E itself, and the limit is a right-hand limit. This is precisely Definition 5.13(i) on the source's measurable sets. For measurable E, local additivity gives the equivalent density-one condition. That additivity is not being asserted for arbitrary E.

- **Body: PASS.** The actual complement-density ratio and filter match the printed formula in the note.
- **Carrier/type: PASS.** A set of Euclidean points, with outer measure making it defined for every subset; the justified source extension is explicit.
- **Independence of representatives: PASS.** Null modifications leave every relevant outer measure unchanged, as shown above.
- **Characterization: PASS.** On source sets it is exactly the source interior, and it records complement density zero on all sets. It is not the topological interior: E=Rⁿ minus a point in positive dimension still has every point in this measure-theoretic interior.
- **Arbitrary choice/defaults: PASS.** Neither choice nor a degenerate limit denominator determines membership.

Non-vacuity checks: I(∅)=∅ and I(Rⁿ)=Rⁿ. For a half-space in positive dimension, points strictly inside belong to I, while boundary points have complementary density 1/2 and do not. These distinguish the definition from both the exterior and an always-true predicate. The descriptive claim of a canonical representative is restricted in the note to measurable E; no erroneous density-one statement for nonmeasurable sets is made.

Verdict: PASS — the body exactly defines complement density zero, with an independently justified outer-measure extension and safe positive-radius normalization.

There are no theorem constants or witnesses to track. The statement is readable as a density definition. It makes no test-support, vector-target, L∞-duality or L¹-weak-compactness claim.

## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this target or an argument-free project `Prop` in its statement closure. Its two failures were the pre-existing generated book and ledger being out of date; five open-task warnings concerned other notes. No audit/approval command or writing Git command was run. This is a fidelity review of the source, current Lean text and challenge where present, not a new kernel replay. No other system's comparison was read.
