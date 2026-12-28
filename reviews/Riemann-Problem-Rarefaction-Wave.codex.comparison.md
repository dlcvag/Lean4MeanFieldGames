# Riemann-Problem-Rarefaction-Wave

## Source premises and quantifiers

Evans, literature/books/foundations/Evans2010.pdf, §3.4.4 pp. 153–155, Theorem 4(ii), (53), (56). For every uniformly convex C² real flux F on the line (one positive lower bound for F″ everywhere), put G = (F′)⁻¹. For every pair of constant real states l < r, all real x and all t > 0, use l below speed F′(l), G(x/t) between speeds and r above F′(r). The inverse fixes the matching values on both rays. This is the profile only. The entropy and uniqueness assertions are separate.

| Binder or hypothesis | Classification |
|---|---|
| F, real scalar flux | source |
| u_l, left state | source |
| u_r, right state | source |
| x, spatial coordinate | source |
| t, time | source |

Verdict: PASS

**Body — pass.** I checked the printed strict inequalities in (56) on p. 154 and the continuity argument on p. 155. The note supplies the continuous extension on the two omitted rays. The nested strict tests in `lean/PDEBase/Spec/Hyperbolic/ConservationLaw.lean` select the inverse at the lower ray and the right state at the upper ray. They reproduce the note's priority even for reversed speeds. There is no challenge.

**Carrier — pass.** The five inputs give a real value, curried in x then t. The note clearly separates the total formula from its physical domain. Smoothness, uniform convexity, state ordering and positive time are conditions on the interpretation, absent as proof arguments. The integral solution predicate in the same file integrates the profile on positive times and uses the initial datum separately.

**Representatives — pass.** All inputs are pointwise functions or numbers. No almost-everywhere representative enters.

**Characterization — pass.** For b > a, F′(b) − F′(a) ≥ θ(b − a). Hence F′ is strictly increasing and tends to opposite infinities at the two ends. Continuity gives surjectivity. The unique inverse therefore sends both edge speeds to their states. With F(s)=s²/2 and states 0,1 one obtains the clipped ratio, including value 1/2 at (1,2). This checks a nonconstant fan. The readable definition captures the full profile without claiming to prove entropy or uniqueness.

**Choice and defaults — pass within the specified scope.** `fluxDerivInv` uses `Function.invFun` (Mathlib/Logic/Function/Basic.lean), choosing a preimage if possible and an arbitrary real otherwise. Uniqueness removes the choice in Evans's regime. Outside it, F(s)=s³/3, states 0,2 and ratio 1 actually reach the ambiguous ±1 branch. The note also records zero derivative on failure and zero quotient at time zero. Neither occurs in the source regime. No support, duality, vector-target or weak compactness inference enters.

## Mechanical checks

`mfg.py coherence` gave no warning for this statement or its closure, including no fixed proposition hidden as a hypothesis. The two failures concern stale book and status editions. The upstream coverage count is repository-wide.
