# Fidelity comparison: Measure-Theoretic-Boundary

Auditor: codex. Sources and premises recorded before opening the Lean declaration or challenge; no other comparison consulted.

## Source reconstruction (premises first)

Evans–Gariepy (2015), literature/books/foundations/EvansGariepy2015.pdf, Definition 5.13 and following remark, printed p.250 (and §5.8). For a Lebesgue-measurable E⊆Rⁿ, let I be the points where |B(x,r)\E|/rⁿ→0 as r↓0 and O those where |B(x,r)∩E|/rⁿ→0. The measure-theoretic boundary is Rⁿ\(I∪O). This includes points without a density limit; it is not just density strictly between zero and one. Neither finite perimeter nor finite total volume is required.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n : ℕ | ruled | plan.md section 14: finite Euclidean setting, including the checked n=0 case. |
| s : Set Rⁿ | ruled | plan.md section 14: arbitrary-subset outer-measure extension, proved below. |
| x : Rⁿ in the interior dependency | source | All points whose complementary density vanishes. |
| r : ℝ in the interior dependency | source | Positive radii tending to zero. |
| x : Rⁿ in the exterior dependency | source | All points whose set density vanishes. |
| r : ℝ in the exterior dependency | source | Positive radii tending to zero. |

No structures are bundled in the statement. The interior/exterior dependencies are direct predicates on s and contain no additional hypotheses or argument-free propositions.

## Source conventions and justified extension

The local PDF was checked, including a rendered image of printed p.250. Definition 5.13 is in §5.11, not §5.8 as these notes say. Definition 5.7 is in §5.8, printed p.235, not §5.7. Definition 5.13 assumes Lebesgue-measurable E; Definition 5.7 is introduced under a standing locally-finite-perimeter assumption. These source assumptions must not be forgotten merely because the expressions also make sense more generally.

The notes explicitly state an arbitrary-subset outer-measure extension. This is justified under plan.md section 14's measure-theory setting: for every set E and r>0 the outer measures of its intersection with a closed ball and of its complement within that ball lie between zero and the finite ball volume. No measurable-set subtraction identity is used. The closed-ball volume is ω_n rⁿ with 0<ω_n<∞. Hence division by ball volume versus rⁿ differs by a positive fixed factor, so the zero-limit predicates are equivalent for all E, not only measurable E. Open and closed balls give the same numerators at positive radii because their difference is a Lebesgue-null sphere (in n=0 both balls are the singleton). This supplies an independent proof of the harmless normalization change and arbitrary-set extension; it does not extend finite-perimeter theorems to arbitrary sets.

Along `𝓝[>] 0`, the denominator is always positive and finite. ENNReal division is therefore ordinary finite division, and neither infinity/infinity nor 0/0 is used. At r=0 or negative r the totalized expression is irrelevant to this filter. In n=0 the positive-radius ball is the singleton of volume 1, so the interior is E, the exterior is its complement and the boundary is empty. This is a non-vacuous degenerate extension.

All three definitions are invariant under modification of E by a Lebesgue-null symmetric difference: both ball-intersection outer measures and complementary ball-intersection outer measures are unchanged, by monotonicity and subadditivity with a null error. Thus their sets of points do not depend on an a.e. representative. No quotient, selected representative or `Classical.choose` is involved. Beware that for arbitrary nonmeasurable sets, complement density zero cannot be replaced without proof by outer density one; the definitions correctly retain the complement-zero formulation.

## Source → note → Lean and separate definition verdicts

Inspected `lean/AnalysisBase/Spec/BoundedVariation/MeasureTheoreticBoundary.lean:49` (`measureTheoreticBoundary`). No challenge is attached.

Read the interior and exterior dependency bodies as well as the boundary. The actual boundary body is `univ \ (measureTheoreticInterior s ∪ measureTheoreticExterior s)`, exactly the note's Statement and the remark after Definition 5.13. Both dependency ratios were checked rather than trusting their names.

The source's other characterization uses two strictly positive limsups. Each normalized ratio is bounded in [0,1]; for a nonnegative bounded function along the nontrivial positive-radius filter, failure to tend to zero is equivalent to positive limsup. Consequently complement of the union means both limsups are positive, matching Definition 5.7 wherever that source definition applies and extending the same formula. This includes oscillatory-density points. It does not demand that a density limit exist and lie strictly between zero and one.

- **Body: PASS.** Complement of the union, not intersection or topological frontier.
- **Carrier/type: PASS.** A subset of the same Rⁿ; arbitrary E is an explicit outer-measure extension.
- **Independence of representatives: PASS.** Both dependencies are invariant under null modification, so their complement-union is too.
- **Characterization: PASS.** Equivalent to the source's two-limsup criterion, not just compatible with examples.
- **Arbitrary choice/defaults: PASS.** No choice is made; the dependency denominator check rules out fallback-driven membership.

Examples: ∂*(∅)=∂*(Rⁿ)=∅; for a half-space in positive dimension it is the bounding hyperplane. A dense null set such as Q in R has empty measure-theoretic boundary, whereas its topological frontier is all R. This verifies the intended distinction. The interior and exterior cannot both contain a point, since ball volume is at most the sum of the two outer measures, so two zero limits are impossible. The partition into interior, exterior and boundary is meaningful also for arbitrary sets.

Verdict: PASS — the complement-union body and its dependencies capture the measure-theoretic boundary, including nonconvergent density points.

There are no theorem constants or witnesses to track. The statement is readable as a density definition. It makes no test-support, vector-target, L∞-duality or L¹-weak-compactness claim.

## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this target or an argument-free project `Prop` in its statement closure. Its two failures were the pre-existing generated book and ledger being out of date; five open-task warnings concerned other notes. No audit/approval command or writing Git command was run. This is a fidelity review of the source, current Lean text and challenge where present, not a new kernel replay. No other system's comparison was read.
