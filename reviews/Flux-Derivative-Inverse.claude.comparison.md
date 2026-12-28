# Audit of Flux-Derivative-Inverse (claude)

## Premises from the source (Evans, PDE, 2nd ed., Sec. 3.4.2, eq. (28), printed p. 144; Sec. 3.4.4, p. 153)
For a uniformly convex, smooth flux F (F'' >= theta > 0), F' is strictly increasing and onto R, and G := (F')^{-1} is its inverse, used for the rarefaction profile u = G(x/t). The source defines G only in this regime.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| F : R -> R | source | the flux; the definition itself takes no convexity hypothesis (the uniform convexity and C^2 appear in the theorems that use it, see Flux-Derivative-Inverse-Spec) |

## Definition verdicts
Body: fluxDerivInv F := Function.invFun (deriv F), i.e. for each y a preimage z with deriv F z = y if one exists, otherwise an arbitrary default value. Carrier/type: R -> R, matching G.
Well defined independently of representatives: there are no representatives (F is a function). Where F' is bijective (the source's regime: F in C^2 with F'' >= theta > 0, so deriv F is the classical derivative, strictly increasing and surjective by uniform convexity) the preimage is unique, so invFun is exactly the two-sided inverse (F')^{-1} regardless of the choice: no dependence on Classical.choice in the regime where the source defines G.
Characterizes the source's notion: yes in the source's regime (it is (F')^{-1}). Outside it the value is arbitrary (junk), but the source has no notion there, and the note says so plainly; every use of the definition carries the hypotheses that make deriv classical and bijective (Flux-Derivative-Inverse-Spec, Riemann-Problem-Rarefaction-Solution).
Arbitrary choice: Classical.choice through invFun, harmless exactly on the source's domain, as shown.

## Vacuity / junk values
The definition has junk values for non-bijective deriv F (deriv F at non-differentiable points is 0): both are neutralized by the hypotheses in uses. Not a fixed claim; no argumentless Prop.

## Mechanical warnings
None (a function of F).

Verdict: PASS
