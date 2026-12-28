# Fidelity comparison: Parabolic-Weak-Maximum-Principle-Nonnegative-Zeroth-Order

Auditor: codex (OpenAI). Date: 2026-11-29. Independent source-first review; no other comparison consulted.

## Source reconstruction (recorded first)

Source premises reconstructed before opening the Lean or challenge: `literature/books/foundations/Evans2010.pdf`, section 7.1.1 printed p.372 and section 7.1.4 pp.389–391, Theorems 8 and 9. U is an open bounded subset of R^n, T > 0, U_T=U x (0,T]. Its parabolic boundary is closure(U_T) minus U_T: the initial face and lateral boundary, not the final face over U. L=-sum a_ij partial_ij + sum b_i partial_i + c, with continuous coefficients, symmetric a and a uniform positive ellipticity bound for every point and every vector. u is C^{2,1} on U_T and continuous on its closure. If c=0 and u_t+Lu<=0, the maximum is on the parabolic boundary; apply this to -u for the minimum. If c>=0, the upper bound is the boundary maximum of u^+, and the lower bound is minus the boundary maximum of u^-. Comparison is the consequence for u-v, provided both functions have this regularity, the same operator, interior residual ordering and boundary ordering. There is no extra derivative identity or interior bound to assume.

## Comparison and verdict

Verdict: PASS

The note, the production statement in `lean/PDEBase/Parabolic/WeakMaximumPrinciple.lean`, and `Challenges/PDEBase/Parabolic/WeakMaximumPrinciple.lean` agree. A direct source-text comparison found the production and challenge signatures identical modulo whitespace. This is evidence about transcription, not a new Comparator or compilation receipt. The source hypotheses from pp.372 and 389–391 are all present. In particular, unused continuity assumptions in the proof are source assumptions rather than excess hypotheses.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n : ℕ | standing | Finite Euclidean spatial dimension. |
| hn : 0<n | standing | Source dimension n is positive. |
| U : Set (EuclideanSpace ℝ (Fin n)) | source | Spatial domain. |
| hU : IsOpen U | source | Chapter 7 standing domain assumption, printed p.372. |
| hUb : IsBounded U | source | Same standing domain assumption. |
| hUne : U.Nonempty | standing | A nonempty PDE domain; required for literal maxima rather than empty-set sSup defaults. |
| T : ℝ | source | Finite time horizon. |
| hT : 0<T | source | Positive time horizon, p.372. |
| a | source | Matrix of second-order coefficients. |
| b | source | Vector of first-order coefficients. |
| θ : ℝ | source | One ellipticity constant for this operator and cylinder. |
| hθ : 0<θ | source | Strictly positive ellipticity constant. |
| ha_cont | source | Every a_ij continuous on U×(0,T], p.389. |
| hb_cont | source | Every b_i continuous on U×(0,T]. |
| hsymm | source | a_ij=a_ji for every point and both indices. |
| hpar | source | Uniform positive quadratic-form bound for every point and every real coordinate vector ξ. |
| c | source | Zeroth-order coefficient. |
| hc_cont | source | Continuity on U×(0,T]. |
| hc_nonneg | source | Pointwise c≥0 in Theorem 9; zero is allowed. |
| u | source | Arbitrary real classical function on the cylinder, encoded by an ambient function. |
| hux | source | Each spatial slice is C2 on open U. |
| hut | source | Each time slice is C1 on (0,T], with a left derivative at T. |
| hux_cont | source | Joint continuity of every spatial first derivative, part of C^{2,1}. |
| huxx_cont | source | Joint continuity of every spatial second derivative, part of C^{2,1}. |
| hut_cont | source | Joint continuity of the within time derivative, part of C^{2,1}. |
| huc | source | Continuity on the closed cylinder. |
| subsolution premise (first implication) | source | For all p in U×(0,T], residual≤0. |
| supersolution premise (second implication) | source | For all p in U×(0,T], residual≥0. |
| q (existential conclusion, each branch) | source | Boundary point witnessing the corresponding extremum/bound; may depend on the function and the branch. |
| q ∈ Γ_T (witness condition) | source | The extremizer lies on the parabolic boundary. |
| p (universal conclusion, each branch) | source | Every point of the closed cylinder, after the boundary witness is chosen. |
| p ∈ closure (U×(0,T]) (conclusion hypothesis) | source | The complete closed-cylinder bound. |

The parabolic boundary is exactly Γ_T=(closure U×{0}) union (frontier U×[0,T]). Because U is open and T>0, this equals closure(U×(0,T]) minus U×(0,T]. It includes the lateral rim at T but not the top face over the interior U. The operator has the source signs: time derivative minus the a-weighted Hessian plus the b-weighted gradient plus c times the function. All i,j entries and test vectors are quantified, not only diagonal terms.

Regularity and junk-value checks: on open U, slicewise C2 gives actual first and second Fréchet derivatives in a neighborhood of each x. Thus `fderiv (fderiv ...)` is not being evaluated at nondifferentiable points. On (0,T], slicewise C1 gives differentiability within that interval. Since T>0 and t>0, this interval has unique derivatives at each of its points, including the left derivative at T. Outside-time values of the ambient function cannot produce a spurious total `deriv` value, because the statement uses `derivWithin`. The joint derivative-continuity assumptions unpack Evans's C^{2,1}; they do not demand second derivatives in time. The closure is compact, and Γ_T is compact and nonempty. Therefore continuity gives genuine attained extrema and bounded nonempty image sets; the real sSup/sInf operations are not empty-set or unbounded defaults. There are no integrals or divisions, and no project-defined bundles in the signature.

The upper conclusion bounds u by the boundary positive part max(u(q),0); it does not incorrectly assert equality of signed maxima when c>0. The lower conclusion is -max(-u(q),0)≤u(p), with the minus sign outside the supremum in the sInf form, exactly the source negative-part convention. Boundary extrema exist by compactness, so adding an explicit q is equivalent to the printed maximum formulation. The witness in the upper branch may differ from that in the lower branch and depends on u and the cylinder; it is not uniform over all subsolutions. The only fixed coefficient constant θ is a hypothesis, not a claimed estimate constant.

An independent proof check uses u-epsilon*t. Its residual is at most -epsilon-c*epsilon*t<0. At a positive interior-or-top maximum, the spatial gradient is zero, the Hessian negative semidefinite, the time derivative nonnegative, and c times the positive value nonnegative, giving a contradiction. Passing epsilon down to zero and applying the same argument to -u proves the two bounds. The strict perturbation is compatible with c=0 and arbitrary bounded open U.

Vacuity witness: n=1, U=(0,1), T=1, a=1, b=0, θ=1, and u=0, c=1 satisfy all hypotheses, and both signs of the residual hold. Nonzero smooth heat solutions give the familiar nontrivial setting. There is no support/density theorem, scalar-duality claim, vector-valued integration, or L1 weak compactness inference. The long signature is readable as standard classical PDE regularity and uniform parabolicity, with no unnamed fixed proposition in its closure.

Mechanical check: `mfg.py coherence` printed no warning for this note and no nullary-Prop warning. It exited 1 for the stale generated ledger; five task warnings were about other notes, and the missing-upstream count was global. No ledger, code, challenge or review record was modified, and no Lean build was run.
