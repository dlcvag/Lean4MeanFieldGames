# Fidelity comparison: Isaacs-Minimax-Condition

## Source premises reconstructed before opening the note or Lean

Source: `literature/books/Tran2021/chapter3-HJ.tex`, Chapter 3, with bibliography key `tranHamiltonJacobiEquationsTheory2021` (Tran, AMS GSM 213, 2021). The source was read from the main checkout's literature directory because this worktree has no literature directory. All statements use finite-dimensional Euclidean space R^n, the Euclidean norm and inner product.

Section 3.1 Settings fixes T>0, nonempty compact metric control spaces A,B, continuous f:R^n×A×B→R^n and h:R^n×A×B→R, uniformly bounded and uniformly Lipschitz in x, and bounded Lipschitz g:R^n→R. Bounds are uniform over every x,a,b and every pair x,y, with some positive constant depending on the data. Controls on [t,T] are measurable and identified a.e.; strategies are nonanticipating for a.e. agreement on each prefix [t,s). The unique absolutely continuous trajectory solves y'=f(y,a,b), y(t)=x. Payoff is the genuine integral of h plus g(y(T)). V=inf_beta sup_a payoff; U=sup_alpha inf_b payoff. All x and relevant t are quantified, with terminal values supplied by continuity.

The minimax condition is equality H^-=H^+ for every x,p. It is an additional property of game data, not automatically a theorem about all games, and not merely equality of values at one state.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` (including dimension zero) | standing |
| Universe levels of control types | typing |
| `A : Type*` | typing |
| `B : Type*` | typing |
| `f : ℝⁿ → A → B → ℝⁿ` | source |
| `h : ℝⁿ → A → B → ℝ` | source |
| `x : ℝⁿ` | source |
| `p : ℝⁿ` | source |
| Inner extremum variable `b : B` | source |
| Outer extremum variable `a : A` | source |

Verdict: PASS — equality is quantified over every state and momentum, and the note correctly identifies when the real suprema and infima recover the source’s extrema.

## Source against note; note against Lean

Definition 3.5, `chapter3-HJ.tex:207`, is exactly universal equality of the two Hamiltonians. `lean/PDEBase/Spec/HamiltonJacobi/IsaacsHamiltonians.lean:57` unfolds to `∀ x p, lowerIsaacsHamiltonian f h x p = upperIsaacsHamiltonian f h x p`. There is no challenge. It is a predicate on f,h, not a hypothesis that every game satisfies minimax. The global quantifier, inner product, order of players, and absence of terminal payoff agree with the source. The source’s term “has a value” is not confused with existence of a saddle strategy or attainment over strategies.

The extension to bare control types uses the explicitly totalized Hamiltonians described by the linked note; Fidelity says the correspondence with Tran is in the nonempty compact continuous setting. The source does not assert this analytic correspondence for unbounded or empty controls. No bundle of further hypotheses is hidden in this predicate. The independent compactness argument is: the continuous affine payoff on A×B has bounded range, inner extrema are attained and continuous in the remaining control, and hence outer extrema are attained. This validates the use of sup/inf in place of max/min; no control metric is needed for that step.

## Separate definition verdicts

Body: PASS, precisely universal equality. Carrier/type: PASS, a Prop depending on the game data rather than a fixed theorem. Representative independence: PASS, point controls and actual functions are used; bijective reindexing changes neither range. Characterization: PASS in the explicitly identified game setting; equality of fallback zeros outside that setting is not asserted to characterize a genuine game value. Arbitrary choice: PASS in that setting; no selected optimizer or witness enters, and bounded nonempty extrema have unique real values. The raw extension inherits the documented zero fallbacks.

For a positive instance take f=h=0 on singleton A,B. For a negative instance take A=B={-1,1}, f=0, h=ab: each row has minimum -1 and each column maximum 1, so H^-=-1≠1=H^+. This rules out a tautological predicate. The quantified x,p are not empty even at n=0. The unrelated convexity error in the Hamiltonians note does not affect either defining formula or this characterization. No test derivatives, integrals, divisions, support, L∞ duality or weak-L1 compactness enter. All vector spaces are explicit finite-dimensional Euclidean ones.

## Mechanical check and limits

`mfg.py coherence` completed with 1173 notes, 0 problems, and no mechanical warnings (including no nullary Prop warning for these declarations). It reported 448 upstream declarations lacking notes project-wide, without a statement-specific warning. This is a source/statement audit, not a fresh kernel replay. No other system’s comparison was read. The final comparison is checked with `mfg.py audit-form`.
