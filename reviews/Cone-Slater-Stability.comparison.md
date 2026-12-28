# Fidelity comparison: Cone-Slater-Stability

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises recorded before reading the note statement or Lean

Source read: Ekeland and Témam, *Convex Analysis and Variational Problems* (SIAM 1999), Chapter III: Section 2 (perturbation function h(p) = inf_u Phi(u,p), Lemma 2.1, Definition 2.2 of stability, Proposition 2.3 with proof), printed pp. 50-53; Section 5, hypotheses (5.10)-(5.17) and Proposition 5.1 with proof, printed pp. 63-66 (PDF pp. 65-68 and 78-81; PDF = printed + 15, confirmed by the header "62" on PDF 77).

Premises:

- Setting: pairs of locally convex spaces in duality V,V* and Y,Y*.
- Definition 2.2: problem P (inf over V of Phi(u,0)) is stable if h(0) is finite and h is subdifferentiable at 0 (the subdifferential taken in the duality of Y with Y*: Y* elements p* with h(0) + <p - 0, p*> <= h(p) for all p).
- Proposition 2.3 (stability criterion): Phi convex, inf P finite, and some u_0 in V with p -> Phi(u_0,p) finite and continuous at 0; then P is stable. Its proof: h is convex (Lemma 2.1), h(0) finite, Phi(u_0,.) bounded above on a neighbourhood so h is bounded above there, hence h is continuous at 0 and subdifferentiable at 0.
- Proposition 5.1: in addition to (5.10)-(5.13) ((5.10) A non-empty closed convex, J convex lsc on A; closed convex cone C; (5.11) B C-convex; (5.12) scalarwise lsc; (5.13) feasible set non-empty), assume the infimum in (5.14) is finite and (5.24): exists u_0 in A with -B u_0 in the interior of C (Slater). Then problem (5.14) is stable. Proof: for p in a neighbourhood of 0, -B u_0 + p in C, so Phi(u_0, p) = J(u_0) is finite and continuous at 0 (it is constant near 0), so (2.7) holds.
- Here Phi(u,p) = J(u) if u in A and Bu <= p (5.17), so h(p) = inf{J(u) : u in A, p - B u in C}.

## Note Statement and Lean compared with this

Note Statement: V,Y normed; A convex; K pointed convex cone; J convex on A; B K-convex on A; Slater; -infinity < primal infimum; then h is proper, its real part is convex on {h < +infinity}, and the subdifferential of h at 0 is non-empty. Lean (`Challenges/AnalysisBase/Convex/ConeConstraints.lean`, `coneValueFunction_proper_convex_supported_of_slater`; solution in `lean/AnalysisBase/Convex/ConeConstraints.lean`):

`IsProper h ∧ ConvexOn ℝ {p | h p < ⊤} (fun p => (h p).toReal) ∧ (subdifferential h 0).Nonempty` with `h p = ⨅ u ∈ {u | u ∈ A ∧ p - B u ∈ K}, ↑(J u)` in EReal.

Definitions opened: `subdifferential f x = {p | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ y, f x + ↑(p (y - x)) ≤ f y}` with p in the strong dual; for x = 0 this is exactly "h(0) finite and p* in the subdifferential" of Definition 2.2 and (I.5.x). So `(subdifferential h 0).Nonempty` is "problem stable" of Definition 2.2, as the note says. The iInf over the empty set is ⊤ in EReal, which is the right convention for an infeasible perturbation (+infinity); unbounded-below problems give ⊥ rather than 0.

Differences from the source: A, K not assumed closed; J, B not assumed lsc; (5.13) not assumed; V, Y normed; the finiteness of the primal infimum is replaced by `⊥ < inf`, and the conclusion adds `IsProper h` and convexity of h. My sketch that the Lean statement is true and that the differences are harmless: Lemma 2.1 (convexity of h) uses only convexity of Phi, i.e. convexity of A, J, and the C-convexity of B, no closedness or lsc. Slater gives u_0 in A with -B u_0 in int K, hence B u_0 <= 0 so u_0 is feasible and the primal infimum is at most J(u_0) < top; with `⊥ < inf` it is finite, so (5.13) is automatic. For small p, p - B u_0 = p + (-B u_0) is in K, so h(p) <= J(u_0) on a ball around 0. A convex function that is finite at 0 and bounded above on a neighbourhood of 0 never takes -infinity (if h(p_0) = -infinity, choose eps > 0 so small that q = -eps p_0 lies in the neighbourhood; since 0 = (eps p_0 + q)/(1 + eps) is a convex combination, h(0) <= (eps h(p_0) + h(q))/(1 + eps) = -infinity, contradicting h(0) finite; this is the book's Proposition I.2.4 route), is continuous at 0 (Proposition I.2.5) and subdifferentiable there (Proposition I.5.2). None of these steps uses closedness or lsc. So the statement holds as given, and is a stronger result than the printed Proposition 5.1 (a lemma-level generalisation allowed by plan.md section 14, weakest hypotheses).

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| V, Y (Type) | typing | Carriers. |
| [NormedAddCommGroup V] [NormedSpace ℝ V] | ruled | plan.md section 14: normed spaces; specialisation of the locally convex duality setting. |
| [NormedAddCommGroup Y] [NormedSpace ℝ Y] | ruled | plan.md section 14 (The setting): same as the row above, for Y; the interior in (5.24) and the dual Y* are those of the norm. |
| A : Set V | source | (5.10). |
| hA_conv : Convex ℝ A | source | (5.10) convex. Closedness and non-emptiness of (5.10) are dropped; sketch above (non-emptiness follows from Slater). |
| K : PointedCone ℝ Y | source | The cone C (5.1). Closedness of C dropped; the sketch above uses only that K is a convex cone and has interior points. |
| J : V → ℝ | source | (5.10); total on V (typing), only A matters. |
| hJ_conv : ConvexOn ℝ A J | source | (5.10) convex. Lower semicontinuity of (5.10) is dropped; not used (sketch). |
| B : V → Y | source | (5.11). |
| hB_conv | source | (5.11). |
| hslater : ∃ u₀ ∈ A, -B u₀ ∈ interior ↑K | source | (5.24), exactly; interior in the norm topology of Y. |
| hfin : ⊥ < ⨅ u ∈ {u ∣ u ∈ A ∧ -B u ∈ K}, ↑(J u) | source | "the infimum in (5.14) is finite", (5.14) being inf over {u in A, B u <= 0} = {u in A : -B u in C}; the upper bound J(u_0) < top is implied by Slater, so `⊥ <` is the whole content. |

## Constants and witnesses

No constants. The subdifferential element is a witness (an existence statement), with no further quantifier or dependence, as in the book (stability = existence of a subgradient of h at 0).

## Traps

- Junk values: none that matter. EReal infima are used for h; `toReal` is applied only on {h < top}, where h p is a real number because h is proper (never ⊥); no division, integral or fderiv. The infimum over u of ↑(J u) with J real-valued never yields junk 0.
- Vacuity: hypotheses satisfiable (A = V = Y = R, K = [0, infinity), B(u) = -1, J(u) = u^2; Slater at any u_0; the infimum 0 finite). The conclusion is not trivial: with Slater dropped the subdifferential can be empty: A = V = Y = R, K = [0, infinity), J(u) = u, B(u) = u^2 (K-convex, no Slater point) gives h(p) = -sqrt(p) for p >= 0 and +infinity for p < 0, which has no subgradient at 0.
- Note's Fidelity section: says p. 66, (5.24), plus Definition III.2.2 and Proposition III.2.3. All correct; the citation of "(5.24)" and the printed pp. 51-52 and 66 are right.
- Whether the Statement stands alone: yes; "pointed convex cone" is in the book's sense (vertex 0), as in the sibling notes; the subdifferential is a wikilink to Subdifferential (the Statement does not recall its definition; acceptable since it is a project note, but a reader of the book of results sees only the link). Only LaTeX.
- Mathlib restatement: no.

Verdict: PASS

Reasons: the Lean states Proposition III.5.1 (stability under Slater) in a strengthened form with fewer hypotheses, which I proved true by hand along the book's own route (Lemma 2.1, Proposition 2.3); every binder is classified source or ruled; `subdifferential` is the book's with its finiteness guard.
