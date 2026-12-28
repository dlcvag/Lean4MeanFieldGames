# Audit of Cylinder-Test-Multiplier (claude)

## Premises from the source (Evans, PDE, 2nd ed., Sec. 5.2.3, Thm 1(iv), printed p. 261)
Leibniz rule: for u in W^{k,p}(U) and zeta in C_c^infty(U), zeta u in W^{k,p}(U) with D^alpha(zeta u) = sum_{beta <= alpha} C(alpha,beta) D^beta zeta D^{alpha-beta} u.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| d, T (any real) | ruled | plan.md sec. 7, ruling of 22 Nov 2026 (stepping stone): periodic cylinder (0,T) x T^d with the project's weak derivative notions (approved definition Cylinder-Weak-Derivatives) instead of a Euclidean open set; title says "Cylinder"; Fidelity says what the source states (multiindex Leibniz rule, W^{k,p}, compactly supported smooth multiplier) and that this proves only first derivatives, one direction at a time, with L^1 (decided by the owner, plan.md section 7 / section 14) |
| phi : C1PeriodicTest d | ruled | same ruling: globally C^1, spatially periodic multiplier, replaces C_c^infty(U) (no cutoff, no time-face condition) (decided by the owner, plan.md section 7 / section 14) |
| f, g with HasWeakTimeDeriv f g (resp. HasWeakSpaceDeriv i f g) | source | weak derivative pair, with f, g integrable (part of the definition) |

## Note against source
Conclusion: product phi f has weak derivative phi_t f + phi g in time, resp. phi_i f + phi g in space direction i, including integrability. This is the first-order Leibniz rule. Proof check: time case: the test psi vanishes at both faces and so does phi psi; testing the weak identity of (f,g) against phi psi and expanding d_t(phi psi) = phi_t psi + phi psi_t gives the claim; spatial case similarly with all periodic C^1 tests (phi psi is again periodic C^1). Integrability: phi and its first derivatives are continuous and periodic in space, but time is on the interval (0,T) (the measure is finite and supported there), so they are bounded on the support; products with integrable f, g are integrable. True.

## Vacuity / junk values
Satisfiable (phi = 1, f = g = 0). Weak relations include integrability, so no integral junk; derivatives of phi are classical since phi is C^1 globally. T <= 0 gives the zero measure, where the statement is trivially true (disclosed).

## Mechanical warnings
None.

Verdict: PASS
