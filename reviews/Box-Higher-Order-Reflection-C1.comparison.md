# Fidelity comparison: Box-Higher-Order-Reflection-C1

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Lean

Source read: Evans, *Partial Differential Equations*, 2nd ed., §5.4 (Extensions), Theorem 1 and the proof, printed pp. 268-271 (`Evans2010.pdf`, PDF pp. 283-286, page images; the text layer is garbled OCR). Printed = PDF - 15, confirmed at pp. 267-274, 280-282, 286-291.

What the source says. Standing: 1 <= p <= infinity (p. 268). Theorem 1: for U bounded with C^1 boundary and U compactly inside V, there is a bounded linear extension operator E from W^{1,p}(U) to W^{1,p}(R^n) with Eu = u a.e. in U, support in V, and norm bound with a constant depending on p, U, V. Proof, Step 1 (p. 268): fix a boundary point, assume the boundary is flat near it, in {x_n = 0}, with B^+ in the closure of U and B^- outside. Step 2 (p. 269, formula (3)), temporarily assuming u in C^1 of the closure: define u-bar(x) = u(x) on B^+ and -3u(x_1,...,x_(n-1),-x_n) + 4u(x_1,...,x_(n-1),-x_n/2) on B^-, "a higher-order reflection". Step 3 (p. 269): u-bar is C^1 in B, because the normal derivatives agree on {x_n = 0} (the coefficients satisfy 3 - 2 = 1) and the tangential derivatives agree since the values agree (-3 + 4 = 1). Step 4 (p. 270, eq. (7)): the W^{1,p}(B) norm of u-bar is at most C times the W^{1,p}(B^+) norm of u, for a constant independent of u. Steps 5-7 (pp. 270-271) straighten the boundary, patch with a partition of unity, and pass to W^{1,p} by density. Evans's W^{1,p} norm for finite p is the l^p combination of the L^p norms of u and of its first derivatives (printed p. 259, stated in the note; I did not open p. 259).

## Status of the statement

The note formalizes the flat-face reflection of Steps 2-4 only, for a box and a lower face, and says that it does not carry out the straightening, the partition of unity, the density passage or the support conclusion. That is the right description. The Statement is a project lemma adapting the printed construction to a coordinate box; the printed formula (3) and the estimate (7) are what it corresponds to, with an explicit constant in place of Evans's unspecified one.

## Mathematics (my own sketch, independent of the Lean proof)

Reflections: R_1 sends x_i to 2a_i - x_i and R_2 sends x_i to (3a_i - x_i)/2; these are Evans's -x_n and -x_n/2 after translating the face to x_i = a_i. For x in Q' with x_i < a_i (so x_i is in [2a_i - b_i, a_i)), R_1 x has i-th coordinate in (a_i, b_i] and R_2 x has i-th coordinate in (a_i, (a_i + b_i)/2]; other coordinates are unchanged, so R_1 x and R_2 x lie in Q, and u is C^1 near them. Hence both branches of w are C^1 near every point of Q' (including the new lower face x_i = 2a_i - b_i, where the lower branch is defined by u near a point of Q, and the face x_i = a_i, where both branches are defined near the point). At x_i = a_i the values agree (-3 + 4 = 1), the tangential derivatives agree, and the normal derivatives agree: the branch has d_i of (-3 u(R_1 x) + 4 u(R_2 x)) = 3 d_i u(R_1 x) - 2 d_i u(R_2 x), which is d_i u at the face. Two C^1 functions defined on a neighbourhood and agreeing to first order on the hyperplane glue to a C^1 function, so w is C^1 near every point of Q'. Norm bounds: for p finite, R_1 preserves measure and R_2 scales the i-th variable by 1/2 (so the pushforward density is 2), giving the L^p(Q' with x_i < a_i) norm of u o R_1 at most the L^p(Q) norm of u and that of u o R_2 at most 2^(1/p) <= 2 times it. Thus the L^p(Q') norm of w is at most (1 + 3 + 8) = 12 times the L^p(Q) norm of u, and likewise for each tangential partial derivative (coefficients -3 and 4, so at most 12), while the normal derivative has coefficients 3 and -2 and gives at most 1 + 3 + 4 = 8. Since 12 <= 18, the bound with 18 holds, at p = infinity as well (essential suprema; the R_j are bi-Lipschitz so null sets correspond). Summing gives the final inequality. If the box is empty (some a_k > b_k, including k = i, where a'_i = 2a_i - b_i > b_i) both boxes are empty and everything is 0; if a_i = b_i then Q' = Q and w = u on Q'. The Statement is true as mathematics and readable alone.

## Lean (Challenges.AnalysisBase.Sobolev.BoxReflection, `box_higher_order_reflection_c1`)

`{n} {a b : Fin n → ℝ} (i : Fin n) {u} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) {p : ENNReal} (hp : 1 ≤ p)`, then with `a' := Function.update a i (2 * a i - b i)` and `w x := if x i < a i then -3 * u (update x i (2 * a i - x i)) + 4 * u (update x i ((3 * a i - x i) / 2)) else u x`, the conclusion is a conjunction of four parts: C^1 of w at every point of Icc a' b; the L^p bound of w with 18; the L^p bound of each coordinate derivative with 18; and the summed bound. There is no `p ≠ ⊤` assumption, so p = infinity is included. There is no `a ≤ b` hypothesis. The note's Lean block matches the challenge (I read the challenge file).

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n : ℕ, a b : Fin n → ℝ | typing | The box Q; no ordering assumed, empty boxes allowed (a more general reading, still true as shown). |
| i : Fin n | source | The reflecting coordinate (Evans's x_n). |
| u : (Fin n → ℝ) → ℝ with hu : ContDiffAt ℝ 1 u x for every x in Icc a b | source | Evans Step 2, "temporarily suppose u in C^1 of the closure". The ambient neighbourhood version is the classical C^1-to-the-boundary class on a box. |
| p : ENNReal, hp : 1 ≤ p | source | Evans's standing 1 <= p <= infinity (p. 268); p = infinity is covered. |
| the reflection formulas with coefficients -3 and 4 and factor 1/2 | source | Evans formula (3), p. 269, translated to the face x_i = a_i. |
| the lower-face doubled box Icc a' b, a' = update a i (2a_i - b_i) | typing | The box on which Evans's B (B^+ together with B^-) is replaced by the doubled box. |
| the constant 18 | typing | Explicit constant in place of Evans's unspecified C in (7); a stronger conclusion, true by the sketch above. |

## Constants and witnesses

No existential constants. The constant 18 is explicit and independent of p, u, n and the box. Evans's C is unspecified and may depend on p, U, V; an explicit universal constant is a stronger conclusion, proved above.

## Traps of step 4

- Junk values: `fderiv` is genuine at every point of Q' because the first conjunct gives ContDiffAt there, and the derivative of u at points of Q is genuine by hu. Both sides use `eLpNorm`, which is finite or 0 as shown; there is no Bochner integral, no `sSup`, no division by zero ((3a_i - x_i)/2 is division by the literal 2), and no truncated subtraction (the exponent arithmetic is in ℝ and the `ℝ≥0∞` expressions only add and multiply).
- Vacuity: no; the hypotheses are satisfiable and the conclusion is not trivially true for non-empty boxes.
- Restriction of class: the source's theorem is for W^{1,p}(U), U a C^1 domain, and its extension E is a bounded linear operator on W^{1,p}(U). The note does not claim that theorem. It claims only the printed flat-boundary construction of Steps 2-4, which Evans itself first treats for C^1 functions. That is the printed content of those steps, so no printed class is restricted; the note's Fidelity section says exactly what is and is not asserted (no extension theorem, no support conclusion, no partition of unity).
- Statement stands alone: yes. All of w, R_1, R_2, Q' and the seminorms are defined in the Statement.
- Mathlib restatement: no.
- Fidelity section: accurate. I confirm formula (3) and Step 3 on printed p. 269 and (7) on p. 270; the note says Step 3 runs "pp. 269-270" which is fine. The note's remark about the W^{1,p} norm on p. 259 I did not open.

Verdict: PASS

The Lean statement is the printed flat-boundary higher-order reflection (Evans §5.4, formula (3) and the estimates of Steps 3-4), transcribed to a box face with an explicit constant, and my own sketch confirms both the C^1 gluing and the constant 18 for every 1 <= p <= infinity, with no hypothesis beyond the source's own.
