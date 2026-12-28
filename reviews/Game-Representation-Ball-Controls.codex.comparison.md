# Fidelity comparison: Game-Representation-Ball-Controls

## Source premises reconstructed before opening the note or Lean

Source: `literature/books/Tran2021/chapter3-HJ.tex`, Chapter 3, with bibliography key `tranHamiltonJacobiEquationsTheory2021` (Tran, AMS GSM 213, 2021). The source was read from the main checkout's literature directory because this worktree has no literature directory. All statements use finite-dimensional Euclidean space R^n, the Euclidean norm and inner product.

Section 3.2 assumes a common C>0: |H(x,0)|≤C and |H(x,p)-H(y,q)|≤C(|x-y|+|p-q|) for every x,y,p,q; H is uniformly coercive in p. Terminal g (or initial u0) is bounded Lipschitz with sup norm plus gradient bound ≤C. The unique solution u is Lipschitz on the closed time strip. Choose any R>0 bounding its spatial gradient throughout that strip, and let A be the closed radius-R ball and B the closed unit ball. The game has f=Cb. Terminal running payoff is H(x,a)-C a·b; initial running payoff is -H(x,a)-C a·b, evaluated at starting time T-t. The source states the formulas for all x and 0<t<T. No optimal strategy is asserted to exist.

The remark following the terminal representation theorem identifies measurable A-valued controls modulo a.e. equality with L∞([t,T],R^n) of norm at most R. This is a representative/existence assertion: measurable a with the a.e. radius bound has a measurable closed-ball-valued representative, and conversely. The interval and R are fixed before choosing a representative.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | standing |
| `R : ℝ` | source |
| `a : ℝ → ℝⁿ` as a globally defined pointwise control | ruled (plan.md section 7, Restricted statements and project lemmas; restriction disclosed in Statement and Fidelity) |
| Existential `α : ℝ → closedBall 0 R` | source |
| `Measurable α` | source |
| Equality binder `s : ℝ` | ruled (plan.md section 7; the explicit pointwise restriction) |
| `↑(α s) = a s` for every s | ruled (plan.md section 7; pointwise rather than a.e. equality) |
| `Measurable a` | source |
| Bound binder `s : ℝ` | ruled (plan.md section 7; explicit whole-line restriction) |
| `‖a s‖ ≤ R` for every s | ruled (plan.md section 7; pointwise rather than essential bound) |
| Ball subtype value and membership proof | typing |

Verdict: PASS — a correctly disclosed pointwise restricted version of Remark 3.12, not a proof of the full L∞ representative assertion.

## Source against note; note against Lean

Remark 3.12 (`chapter3-HJ.tex:601`) identifies controls modulo a.e. equality with an L∞ ball on [t,T]. The note’s Statement instead explicitly requires pointwise equality at every real s and bounds everywhere; its Fidelity says the null-set modification step is not proved. This satisfies the restricted-statement ruling in `plan.md` section 7: the Statement identifies the restriction and the Fidelity says it proves less. It must not be counted as full coverage of the source’s L∞ assertion.

`lean/PDEBase/HamiltonJacobi/GameRepresentation.lean:328` and the same target in `Challenges/PDEBase/HamiltonJacobi/GameRepresentation.lean` agree, including the existential closed-ball-valued map, Borel measurability, every s, and both directions. The norm is Euclidean; subtype measurability is the induced Borel structure. There is no hidden game-data bundle in this statement.

Proof sketch: project a measurable α into Euclidean space for the forward direction; conversely define α(s)=⟨a(s), bound(s)⟩. Its measurability is precisely measurability into the induced sigma algebra. The witness α may depend on n,R and all of a, but its vector values are forced pointwise; no measurable-selection theorem or arbitrary optimizer is being assumed. The proof does not manufacture an L∞ class or recover a ball-valued representative from an a.e. bound.

For example, a=0 and R≥0 satisfies both sides, including n=0 and R=0. If R<0 the ball is empty and the right-hand norm bound is impossible at s=0, so both sides are false rather than the equivalence being wrong. A spike a(0)=2R with R>0 and a(s)=0 elsewhere illustrates what is omitted: its L∞ class is admissible, but the pointwise property is false. This is the disclosed restriction, not a counterexample to the audited equivalence. No derivative, integral, quotient representative, division or conditional supremum is used. It is readable and useful for the game’s subtype controls; no known support, L∞-duality, vector-space or weak-L1 compactness trap applies.

## Mechanical check and limits

`mfg.py coherence` completed with 1173 notes, 0 problems, and no mechanical warnings (including no nullary Prop warning for these declarations). It reported 448 upstream declarations lacking notes project-wide, without a statement-specific warning. This is a source/statement audit, not a fresh kernel replay. No other system’s comparison was read. The final comparison is checked with `mfg.py audit-form`.
