# Audit of Cylinder-Smooth-Chain-Rule (claude)

## Premises from the source (Evans-Gariepy 2015, Thm 4.4(ii) and the remark, printed p. 153)
U ⊂ R^n open, f in W^{1,p}(U), 1 <= p < infty, G in C^1(R) with G' bounded (G(0) = 0 needed when |U| = infty; finite-measure remark removes it). Then G(f) in W^{1,p}(U) and D(G(f)) = G'(f) Df.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| d, T (any real) | ruled | plan.md sec. 7, ruling of 22 Nov 2026 (stepping stone): periodic cylinder (0,T) x T^d with its project measure replaces the source's Euclidean open set U, with the weak derivative notions of the approved definition Cylinder-Weak-Derivatives; title says "Cylinder"; the Fidelity says what the source states and that this is an analogue for one integrable derivative pair, with p = 1 (decided by the owner, plan.md section 7 / section 14) |
| G : R -> R, hG : ContDiff R 1 G | source | C^1 |
| C, hC : forall s, norm(deriv G s) <= C | source | G' bounded (deriv is classical because G is C^1 everywhere, so no fderiv junk); G(0) = 0 not needed since the cylinder measure is finite (zero for T <= 0) |
| f, g and HasWeakTimeDeriv f g (resp. HasWeakSpaceDeriv i f g) | source | f has weak derivative g in L^1 along one direction; the definition includes f, g integrable |

## Note against source
Conclusion: HasWeakTimeDeriv (G ∘ f) (G'(f) g) and the same for each spatial direction i, including integrability of G∘f and G'(f)g. This is the chain rule in the p = 1 setting, one direction at a time (it does not require the existence of the other derivatives), which is more general than the full-W^{1,p} statement in that respect and restricts the exponent to p = 1 (L^1 weak derivatives; for p > 1 the cylinder is finite so L^p subset L^1, and the one-direction statement lands in L^1; the note says no exponent parameter). Proof check: G is Lipschitz, so G∘f in L^1 on a finite measure; approximation f_k -> f in L^1 by smooth functions, classical chain rule + integration by parts for the approximants, and dominated convergence with bounded continuous G' give the weak relation. True.

## Vacuity / junk values
Hypotheses satisfiable (G = id, f, g = 0). Weak relations include integrability, so no integral junk; deriv G is genuine. For T <= 0 the measure is zero and the claim is trivially true (disclosed).

## Mechanical warnings
None.

Verdict: PASS
