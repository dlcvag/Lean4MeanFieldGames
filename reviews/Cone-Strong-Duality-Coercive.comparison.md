# Fidelity comparison: Cone-Strong-Duality-Coercive

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises recorded before reading the note statement or Lean

Source read: Ekeland and Témam, *Convex Analysis and Variational Problems* (SIAM 1999), Chapter III, Section 5: hypotheses (5.10)-(5.14), the dual problem (5.23), Proposition 5.1, Proposition 5.2 with its proof and footnotes, printed pp. 63-66, and the Lagrangian computation on p. 67 and Theorem 5.1 on p. 68 with its footnote (sign convention p* <-> -p*) (PDF pp. 78-83; PDF = printed + 15, confirmed by the header "62" on PDF 77). Also Chapter III Section 2 (Proposition 2.2, Lemma 2.4, Proposition 2.4: stability and extremality), printed pp. 51-53.

Premises:

- Setting (p. 63): V, V* and Y, Y* pairs of locally convex spaces in duality. Hypotheses (5.10)-(5.13) as in the sibling notes: A non-empty closed convex in V; J : A -> R convex lsc; C a closed convex cone of Y; B C-convex (5.11); u -> <p*, B u> lsc on A for every p* in C* (5.12); the feasible set {u in A : B u <= 0} non-empty (5.13). (5.24) Slater: exists u_0 in A with -B u_0 in interior of C.
- Primal problem P: inf J(u) over {u in A : B u <= 0} (5.14). Dual P*: sup over p* <= 0 of inf_{u in A} { -<p*, B u> + J(u) } (5.23); the footnote on p. 68 explains that one may replace p* by -p* to work with elements of C* (multipliers q = -p* >= 0).
- Proposition 5.2 (printed p. 66): V reflexive Banach; the conditions (5.10), (5.11), (5.13), (5.24) hold and (5.25) lim J(u) = +infinity if u in A and |u|_V -> infinity. Then P and P* each possess at least one solution, inf P = sup P* (5.26), and <p-bar*, B u-bar> = 0 (5.27). Proof: Lemma 5.2 and the proof of Proposition 5.1 give the hypotheses of Proposition 2.5 (existence and extremality).
- The printed header of Proposition 5.2 lists (5.10), (5.11), (5.13), (5.24) and (5.25), and omits (5.12). Its proof invokes Lemma 5.2, which uses (5.12).

## Verification of the note's claimed correction (the missing (5.12))

The note claims that without (5.12) the printed statement is false, with this example: V = Y = R, C = K = [0, infinity), A = [1, infinity), J(u) = u^2, B(1) = 1 and B(u) = -1 for u > 1. I checked: B is K-convex on A (for u = 1 and v > 1: B(lambda + (1 - lambda) v) = -1 <= 2 lambda - 1 = lambda B(1) + (1 - lambda) B(v); for u, v > 1: -1 <= -1); A is closed convex; J is convex, lsc, coercive; Slater at u_0 = 2 (-B(2) = 1 is interior to K); (5.13) holds. The feasible set is {u > 1}, J has infimum 1 there and it is not attained, so "P has a solution" fails. And (5.12) fails for q = 1 at u = 1 (B(1) = 1 > liminf = -1). So the printed proposition is false without (5.12), and including hB_lsc is a correction of the printing, in the book's own hypotheses ((5.12) of its section standing assumptions) and in the proof it quotes.

## Note Statement and Lean compared with this

Note Statement: V, Y real normed spaces, V reflexive; A closed convex; K closed pointed convex cone; J convex, lsc, coercive on A; B K-convex, scalarwise lsc; Slater; then there exist u-bar in A and q-bar in K* such that (1) u-bar feasible and optimal, (2) q-bar maximizes the dual function over K* (in EReal), (3) strong duality in EReal, (4) complementary slackness. Lean (`Challenges/AnalysisBase/Convex/ConeConstraints.lean`, `cone_strong_duality_of_reflexive_coercive`; solution in `lean/AnalysisBase/Convex/ConeConstraints.lean`):

`∃ u_bar q_bar, u_bar ∈ A ∧ -B u_bar ∈ K ∧ (∀ u ∈ A, -B u ∈ K → J u_bar ≤ J u) ∧ q_bar ∈ K* ∧ (∀ q ∈ K*, ⨅ u ∈ A, ↑(J u + q (B u)) ≤ ⨅ u ∈ A, ↑(J u + q_bar (B u))) ∧ ⨅ u ∈ {u ∈ A | -B u ∈ K}, ↑(J u) = ⨆ q ∈ K*, ⨅ u ∈ A, ↑(J u + q (B u)) ∧ q_bar (B u_bar) = 0`.

Matching with the book: u-bar solution of P; q-bar = -p-bar* a solution of P* (P* in the q-variable: sup over q in K* of inf over A of J + q B, as in the footnote of p. 68 and (5.28)); extremality <p-bar*, B u-bar> = 0 becomes q-bar(B u-bar) = 0; (5.26) inf P = sup P*. In EReal the infima over A of ↑(J u + q (B u)) are in [-infinity, +infinity), and the sup is of a family; strong duality is stated in EReal, so no real junk: for q with unbounded-below dual value the value is ⊥ rather than 0. `PointedCone.dual (topDualPairing ℝ Y).flip ↑K` is the polar cone K* = {q in Y* : q >= 0 on K} (Mathlib Dual.lean, mem_dual).

Differences: (a) normed spaces; (b) V reflexive via surjectivity of the canonical embedding (so V is complete automatically: the canonical embedding is isometric and a normed dual is complete; the book says "reflexive Banach"); (c) A nonempty and the feasibility (5.13) not assumed: both follow from Slater (-B u_0 in interior K, so in K); (d) Y not assumed reflexive or complete (the book does not assume it either); (e) (5.12) included, correcting the header; (f) multipliers q = -p* in K*, per the book's footnote (p. 68).

My sketch that nothing is lost in the generalisations: Lemma 5.1/5.2 do not use completeness; for the existence of a primal minimiser: the feasible set {u in A : -B u in K} is closed convex (Lemma 5.1) and non-empty (u_0), J is convex lsc hence weakly lsc, and coercive, so a minimising sequence is bounded, has a weakly convergent subsequence (V reflexive), and the weak limit is a minimiser; the infimum is finite and <= J(u_0). Then Slater (Proposition 5.1 / Cone-Slater-Stability) gives stability, hence a subgradient p* in the subdifferential of h at 0; q-bar = -p* lies in K* (h is non-increasing in p along K) and gives dual attainment, no gap, and (5.27) (Lemma 2.4, Proposition 2.4). This matches the book's own proof.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| V, Y (Type) | typing | Carriers. |
| [NormedAddCommGroup V] [NormedSpace ℝ V] | ruled | plan.md section 14: normed spaces; specialisation of the locally convex setting. |
| [NormedAddCommGroup Y] [NormedSpace ℝ Y] | ruled | plan.md section 14 (The setting): same as the row above, for Y; Y not assumed complete, as in the book. |
| hV : Surjective (inclusionInDoubleDual ℝ V) | source | Proposition 5.2: V reflexive Banach; completeness is automatic (see above). |
| A : Set V | source | (5.10). |
| hA_closed : IsClosed A | source | (5.10). |
| hA_conv : Convex ℝ A | source | (5.10). Non-emptiness dropped (follows from Slater). |
| K : PointedCone ℝ Y | source | The cone C. |
| hK_closed : IsClosed ↑K | source | C closed (5.10 context). |
| J : V → ℝ | source | (5.10), total on V (typing), only A matters. |
| hJ_conv : ConvexOn ℝ A J | source | (5.10). |
| hJ_lsc : LowerSemicontinuousOn J A | source | (5.10). |
| B : V → Y | source | (5.11)-(5.12). |
| hB_conv | source | (5.11). |
| hB_lsc | standing | (5.12) is among the Section 5 hypotheses (5.10)-(5.13) and is used by the proof (via Lemma 5.2); omitted from the printed header; necessary for truth (counterexample above). |
| hslater : ∃ u₀ ∈ A, -B u₀ ∈ interior ↑K | source | (5.24). |
| hcoer : ∀ M, ∃ R, ∀ u ∈ A, R < ‖u‖ → M < J u | source | (5.25): J(u) -> +infinity as |u| -> infinity in A (vacuous when A is bounded, as in the book). |

Conclusion components (all source): u-bar in A, -B u-bar in K and J u-bar <= J u for feasible u: P has a solution (5.26); q-bar in K* and q-bar maximising over K*: P* has a solution; the displayed equality: inf P = sup P* (5.26); q-bar(B u-bar) = 0: (5.27).

## Constants and witnesses

The witnesses u-bar and q-bar are existentially quantified and may depend on all the data, as in the book ("at least one solution"); the equation of values is stated for the problem data without them. The sign convention (q = -p*) is the book's footnote on p. 68.

## Traps

- Junk values: the dual function inf_{u in A} ↑(J u + q (B u)) is taken in EReal; it may be ⊥, no real-valued `sInf` junk. The primal infimum is over the feasible set in EReal. The real inequality `J u_bar ≤ J u` is between real numbers. No fderiv, integral, division.
- Vacuity: satisfiable (V = R, Y = R, K = [0, infinity), A = V, J(u) = u^2, B(u) = -1: inf = 0 attained, q-bar = 0). The conclusion is non-trivial: false without (5.12), as shown above.
- Whether the Statement stands alone: the dual cone K* is not defined in this Statement (it is in the sibling note), "pointed" is in the book's sense; coercive is defined; only LaTeX. Minor readability finding (add one line defining K* and drop "pointed" in favour of "convex cone containing 0").
- Note's Fidelity section: correct on all points I checked (header omission of (5.12), counterexample, dropping of (5.13), reflexivity only on V, the footnote on p. 68).
- Mathlib restatement: no.

Verdict: PASS

Reasons: the Lean is Proposition III.5.2 with the hypothesis the printed header forgot (I verified the counterexample), generalisations that I checked follow from Slater or from the book's own proof route, and the extended-real encoding of the dual problem is the book's.
