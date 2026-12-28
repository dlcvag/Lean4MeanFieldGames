# Fidelity comparison: Arrow-Hurwicz-Algorithm-Convergence

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises recorded before reading the note statement or Lean

Source read: Ekeland and Témam, *Convex Analysis and Variational Problems* (SIAM 1999), Chapter VII, Section 1.2 ("Arrow-Hurwicz's algorithm"), Proposition 1.2 with its proof, printed pp. 191-193 (PDF pp. 206-208; I confirmed PDF = printed + 15 on the page headed "191"). I also read the Section 1.1 background it refers to (printed pp. 186-191, PDF 201-206): Lemma 1.2 (existence of a saddle point) and Proposition 1.1 with its Remark 1.2.

Premises as I reconstructed them:

- V and Z are Hilbert spaces; B is a non-empty closed convex subset of Z (1.33). Phi is a bounded linear map V to Z. A is a bounded linear operator V to V' with A = A* (1.34) and <Av,v> >= alpha |v|^2 with alpha > 0 (1.35). l is in V'. The Lagrangian is L(u,p) = J(u) + (p, Phi u), with J' (u) = Au - l (this is what (1.38)-(1.39) say; the printed (1.36) reads J(v) = <Av,v> - 2<l,v>, whose derivative would be 2(Au - l); the two are inconsistent, and the factor 1/2 is missing in (1.36)).
- (u_bar, p_bar) is the saddle point of L on V x B, and u_bar is the solution of (1.37). Its existence is asserted on p. 191 via Lemma 1.2; the proof of Lemma 1.2 (p. 188) needs B bounded (1.5), or A bounded (1.5'). The very top of p. 191 (end of Remark 1.2) says that for the variant 1.5' "we must also assume the existence of a saddle point", which then does not follow from the other hypotheses.
- The algorithm: p^0 in B arbitrary, u^0 arbitrary (implicit), u^{n+1} = u^n - rho_1 S^{-1}(A u^n - l + Phi* p^n) (1.41), p^{n+1} = Pi_B(p^n + rho_2 Phi u^{n+1}) (1.43), with rho_1, rho_2 > 0 to be "stated precisely later".
- Conclusion (1.44): u^n -> u_bar strongly in V, for suitable rho_1, rho_2.
- The proof fixes the step sizes: rho_1 small enough that |I - rho_1 S^{-1}A| <= beta < 1, and lambda = rho_2/rho_1 small enough that lambda^2 rho_1^2 |Phi|^2 + 2 lambda (beta - 1) <= -gamma < 0. Dividing by lambda this reads rho_1 rho_2 |Phi|^2 < 2 (1 - beta); the best beta is the operator norm itself. The quantifier is therefore "for step sizes in an explicit admissible range", and the book only says that such a range exists.

## Note Statement and Lean compared with this

The note's Statement reproduces exactly this setting in canonical Riesz-identified form (A in L(V), l in V, Phi* the Hilbert adjoint). Lean (`Challenges/AnalysisBase/Convex/Uzawa.lean`, `arrow_hurwicz_tendsto`; solution `lean/AnalysisBase/Convex/Uzawa.lean`) matches it. Definitions opened: `IsSaddlePointOn X Y f a b` is Mathlib's `forall x in X, forall y in Y, f a y <= f x b` (Mathlib/Order/SaddlePoint.lean) and does not itself require `a in X`, `b in Y`; here X = univ, and `hp_bar : p_bar in B` supplies the second membership, so it is equivalent to L(u_bar,p) <= L(u_bar,p_bar) <= L(u,p_bar), the book's saddle point on V x B. `ContinuousLinearMap.adjoint` needs both spaces complete (typing).

Equivalence of `hp_proj` with the projection (1.43): `p (n+1)` is in B (`hp_mem`) and no point of B is nearer to p n + rho_2 Phi(u(n+1)); that is the nearest-point projection onto B (unique for convex B when it exists). The book's B is closed, so the projection always exists; Lean does not assume closedness and instead assumes the projection exists, which is more general and still covers the book.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| V, Z (Type) | typing | Carriers of the two Hilbert spaces. |
| [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] | standing | V is a (real) Hilbert space (1.33 and p. 191 "two Hilbert spaces"). |
| [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] | standing | Z is a Hilbert space; completeness is also what `ContinuousLinearMap.adjoint` needs. |
| B : Set Z | source | The dual constraint set (1.33). |
| hB_conv : Convex ℝ B | source | (1.33) B convex. Non-emptiness and closedness are not assumed: non-emptiness follows from `hp_bar`; closedness is replaced by the assumed existence of the projections (more general, see above). |
| A : V →L[ℝ] V | source | Operator of (1.34)-(1.35), Riesz-identified (S^{-1}A). |
| ℓ : V | source | The element l of V' (Riesz-identified). |
| Φ : V →L[ℝ] Z | source | Phi in L(V,Z). |
| hA_symm | source | A = A* (1.34). |
| u_bar : V | source | First component of the saddle point. |
| p_bar : Z | source | Second component. |
| hp_bar : p_bar ∈ B | source | The saddle point is on V x B; needed for the Mathlib saddle notion to mean the book's. |
| hsaddle : IsSaddlePointOn univ B (1/2 <Au,u> - <l,u> + <p,Phi u>) u_bar p_bar | source | The book asserts a saddle point of L on V x B (p. 191, via Lemma 1.2) and itself says (top of p. 191) that it must be assumed when it does not follow from the other hypotheses. The Lagrangian is the book's J + (p,Phi u) with J(v) = (1/2)<Av,v> - <l,v>, the reading forced by (1.38)-(1.39) and by the algorithm (1.41). Lean replaces B bounded (1.5) by this assumption; the bounded case satisfies it (Lemma 1.2), so the Lean statement covers the book's. |
| u : ℕ → V | source | The primal iterates u^n. |
| p : ℕ → Z | source | The dual iterates p^n. |
| ρ₁ ρ₂ : ℝ | source | Step sizes rho_1, rho_2. |
| hρ₁ : 0 < ρ₁ | source | rho_1 > 0 (1.41). |
| hρ₂ : 0 < ρ₂ | source | rho_2 > 0 (1.43). |
| hstep : ρ₁ρ₂‖Φ‖² < 2(1 − ‖I − ρ₁A‖) | source | The explicit admissible range extracted from the proof (beta = |I - rho_1 A|, lambda = rho_2/rho_1; see premises). It implies |I - rho_1 A| < 1, hence (using hρ₁) the coercivity (1.35): <Av,v> >= ((1 - beta)/rho_1)|v|^2, so the book's coercivity hypothesis is not lost. |
| hu_step : u (n+1) = u n − ρ₁ (A (u n) − ℓ + Φ* (p n)) for all n | source | (1.41). |
| hp_mem : p n ∈ B for all n | source | (1.40) and (1.43). |
| hp_proj : p (n+1) is a nearest point of B to p n + ρ₂ Φ(u (n+1)) | source | (1.43), the projection Pi_B (see above). |

## Constants and witnesses

The conclusion `Tendsto u atTop (nhds u_bar)` has no constant. The step sizes are universally quantified in an explicit region (hstep), where the book says only that suitable ones exist; the region is the one its proof produces, so this is the book's theorem made precise, not a different statement. u_bar is the u-component of the given saddle point, which is unique (strict convexity of J), so it is "the solution of (1.37)".

## Traps

- Junk values: none. No fderiv, integral, division, sSup or EReal. The operator norms are of bounded operators (norm 0 on trivial spaces is harmless).
- Vacuity: hypotheses are satisfiable, e.g. V = Z = R, A = Phi = 1, l = 0, B = {1}: then ‖I - rho_1 A‖ = |1 - rho_1| and hstep holds for small rho_1, rho_2; the saddle point exists. Not trivially true either: with B = {1} the iterates are u_{n+1} = (1 - rho_1) u_n - rho_1 and the claim u_n -> -1 (the minimiser of the 1/2-normalised u^2/2 + u) is real content.
- The note's two stated corrections of the printed text are right. (1) The missing 1/2 in (1.36): with the printed J(u) = u^2 and B = {1}, A = Phi = 1, l = 0 the algorithm (1.41) converges to -1, not to the minimiser -1/2 of u^2 + u; I checked this by hand. (2) Saddle existence on unbounded B: with B = Z the supremum over p of <p,Phi u> is +infinity unless Phi u = 0, so a saddle point needs l - A u_bar in the range of Phi*, not just in its closure; this fails when Phi does not have closed range (e.g. a compact injective Phi on l^2). Lemma 1.2 needs (1.5) or (1.5') as I read on p. 188-190.
- Whether the statement stands alone: yes; all notions (symmetric, adjoint, saddle point on V x B, metric projection by an inequality) are defined in the Statement; only LaTeX is used.
- Not a Mathlib restatement.

Verdict: PASS

Reasons: every Lean hypothesis is the book's, a precise form of the book's "sufficiently small" step sizes, or the saddle-point assumption that the book itself says must be assumed; the printed 1/2 omission and the unbounded-B gap are real and correctly handled. A weakness to record: the Lean theorem is not literally the printed proposition (it assumes a saddle point instead of bounded B, and fixes the Riesz-normalised J); the Fidelity section of the note says so, which is adequate.
