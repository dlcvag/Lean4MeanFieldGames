# Fidelity comparison: Measure-Theoretic-Exterior

Auditor: codex. Sources and premises recorded before opening the Lean declaration or challenge; no other comparison consulted.

## Source reconstruction (premises first)

Evans–Gariepy (2015), literature/books/foundations/EvansGariepy2015.pdf, Definition 5.13(ii), printed p.250. For every Lebesgue-measurable E⊆Rⁿ, its measure-theoretic exterior consists of all x for which |B(x,r)∩E|/rⁿ tends to zero as r decreases to zero through strictly positive values. The numerator is Lebesgue measure, not a signed integral; total measure of E need not be finite. Multiplying the denominator by the positive volume of the unit ball gives the same zero-limit condition.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n : ℕ | ruled | plan.md section 14: finite Euclidean setting, including the checked n=0 case. |
| s : Set Rⁿ | ruled | plan.md section 14: arbitrary-subset outer-measure extension, proved below. |
| x : Rⁿ in the set comprehension | source | Every candidate exterior point. |
| r : ℝ in the ratio | source | Radius tending to zero through positive values. |

No structures are bundled in the statement. The interior/exterior dependencies are direct predicates on s and contain no additional hypotheses or argument-free propositions.

## Source conventions and justified extension

The local PDF was checked, including a rendered image of printed p.250. Definition 5.13 is in §5.11, not §5.8 as these notes say. Definition 5.7 is in §5.8, printed p.235, not §5.7. Definition 5.13 assumes Lebesgue-measurable E; Definition 5.7 is introduced under a standing locally-finite-perimeter assumption. These source assumptions must not be forgotten merely because the expressions also make sense more generally.

The notes explicitly state an arbitrary-subset outer-measure extension. This is justified under plan.md section 14's measure-theory setting: for every set E and r>0 the outer measures of its intersection with a closed ball and of its complement within that ball lie between zero and the finite ball volume. No measurable-set subtraction identity is used. The closed-ball volume is ω_n rⁿ with 0<ω_n<∞. Hence division by ball volume versus rⁿ differs by a positive fixed factor, so the zero-limit predicates are equivalent for all E, not only measurable E. Open and closed balls give the same numerators at positive radii because their difference is a Lebesgue-null sphere (in n=0 both balls are the singleton). This supplies an independent proof of the harmless normalization change and arbitrary-set extension; it does not extend finite-perimeter theorems to arbitrary sets.

Along `𝓝[>] 0`, the denominator is always positive and finite. ENNReal division is therefore ordinary finite division, and neither infinity/infinity nor 0/0 is used. At r=0 or negative r the totalized expression is irrelevant to this filter. In n=0 the positive-radius ball is the singleton of volume 1, so the interior is E, the exterior is its complement and the boundary is empty. This is a non-vacuous degenerate extension.

All three definitions are invariant under modification of E by a Lebesgue-null symmetric difference: both ball-intersection outer measures and complementary ball-intersection outer measures are unchanged, by monotonicity and subadditivity with a null error. Thus their sets of points do not depend on an a.e. representative. No quotient, selected representative or `Classical.choose` is involved. Beware that for arbitrary nonmeasurable sets, complement density zero cannot be replaced without proof by outer density one; the definitions correctly retain the complement-zero formulation.

## Source → note → Lean and separate definition verdicts

Inspected `lean/AnalysisBase/Spec/BoundedVariation/MeasureTheoreticBoundary.lean:41` (`measureTheoreticExterior`). No challenge is attached.

The note's Statement and Lean body both test `volume (closedBall x r ∩ s) / volume (closedBall x r)` for convergence to zero. This is Definition 5.13(ii) after the explicitly justified normalization; it does not swap the set and its complement.

- **Body: PASS.** Intersection with E, right-hand radius filter and zero limit all agree.
- **Carrier/type: PASS.** A subset of Euclidean space, with finite nonnegative ratios at positive radii even when E has infinite total outer measure.
- **Independence of representatives: PASS.** Null changes to E preserve all ratios, as proved above.
- **Characterization: PASS.** Exactly density zero on source measurable sets; the same formula is meaningful for arbitrary sets, with no false assertion of density existence everywhere.
- **Arbitrary choice/defaults: PASS.** No choice or fallback value enters the limit along positive radii.

Non-vacuity: O(∅)=Rⁿ and O(Rⁿ)=∅. A null singleton in positive dimension has O(E)=Rⁿ, which is correct even at the point of E itself. For a half-space the boundary points have density 1/2 and are not exterior. The operation therefore differs from the topological exterior and is not made trivial by a zero measure or wrong quotient.

Verdict: PASS — the exterior is precisely the zero-density set and remains well defined under the stated arbitrary-subset extension.

There are no theorem constants or witnesses to track. The statement is readable as a density definition. It makes no test-support, vector-target, L∞-duality or L¹-weak-compactness claim.

## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this target or an argument-free project `Prop` in its statement closure. Its two failures were the pre-existing generated book and ledger being out of date; five open-task warnings concerned other notes. No audit/approval command or writing Git command was run. This is a fidelity review of the source, current Lean text and challenge where present, not a new kernel replay. No other system's comparison was read.
