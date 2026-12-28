# Fidelity comparison: inverse flux derivative

Auditor: codex. Date: 2026-11-24.

## Source premises recorded before reading the note body or Lean

Evans, *Partial Differential Equations*, second edition, §3.4.1–3.4.2,
pp.142–145 (`literature/books/foundations/Evans2010.pdf`), assumes a smooth real
flux F on R, uniformly convex in the sense F″≥θ>0 for a constant θ. At p.144,
the notation G=(F′)⁻¹ is introduced because F′ is strictly increasing and onto.
Thus for each such F there is one inverse on all R, with both inverse identities.
The smooth inverse has derivative 1/F″(G(y)), hence is C¹ and increasing, with
0<G′≤1/θ. In particular G(y₂)−G(y₁)≤(y₂−y₁)/θ whenever y₁≤y₂. The derivative
and Lipschitz assertions here are elementary consequences reconstructed from the
source assumptions, not separately numbered statements on p.144. The source
normalizes F(0)=0 for the Lax–Oleinik formula, which does not affect F′ or G;
initial data g and time t do not enter this inverse assertion. θ is given first,
and the bound must use that same θ, uniformly in both y variables.

## Source against note; note against Lean

The source citation key resolves to the supplied second edition. Further inspection
of the cited §3.4.4, p.153, confirms that Evans explicitly assumes **C²** there;
the note's Fidelity sentence claiming C∞ throughout §3.4.2–3.4.4 is inaccurate.
The theorem's C² hypothesis nevertheless matches this later source setting.
Page155 uses the inverse's Lipschitz bound in the rarefaction calculation. The
Statement is a precise collected assertion of these inverse properties, with a
sharper explicit bound 1/θ, justified by the proof below.

`lean/PDEBase/Hyperbolic/RiemannProblem.lean:119` asserts exactly the four items of
the Statement. There is no independent challenge for this note, as the request
specifies; its formal status is not inferred from this fidelity pass.
The Statement's “there exists θ” is naturally read by fixing any witness θ>0
with F″≥θ, then asserting the bound with that same θ. Lean makes this dependence
explicit rather than choosing a different convexity constant afterward.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `F : ℝ → ℝ` | source | Real scalar flux. |
| `hF : ContDiff ℝ 2 F` | source | Evans explicitly assumes C² in §3.4.4 p.153. |
| `θ : ℝ` | source | Uniform convexity constant. |
| `hθ : 0 < θ` | source | Strictly positive constant in F″≥θ>0. |
| `hF'' : ∀ z, θ ≤ deriv (deriv F) z` | source | Global lower bound on the second derivative. |
| `z : ℝ` in `hF''` | source | Every real input to the flux. |
| `z : ℝ` in expanded `LeftInverse` | source | G(F′(z))=z everywhere. |
| `y : ℝ` in expanded `RightInverse` | source | F′(G(y))=y everywhere. |
| First input `a : ℝ` in expanded `StrictMono` | source | First point in the strict-increase assertion. |
| Second input `b : ℝ` in expanded `StrictMono` | source | Second point in the strict-increase assertion. |
| Strict-order premise in `StrictMono` | typing | Defines the meaning of strict monotonicity. |
| `y₁ : ℝ` in the bound | source | Arbitrary first inverse argument. |
| `y₂ : ℝ` in the bound | source | Arbitrary second inverse argument. |
| `y₁ ≤ y₂` in the bound | source | Ordered formulation of the inverse slope estimate. |
| `F` in `fluxDerivInv` | source | Same flux; the definition adds no condition. |

There are no project-defined structures or bundled hypotheses. The only project
definition in the statement is `fluxDerivInv`, inspected at
`lean/PDEBase/Spec/Hyperbolic/ConservationLaw.lean:98`.

## Definition checks and independent proof

Definition body: PASS in this theorem's stated domain. It is exactly
`Function.invFun (deriv F)`. Carrier/type: PASS, R→R, matching the source's global
inverse. Representative independence: PASS, these are actual real functions,
not equivalence classes. Characterization: PASS, both inverse equations are
conclusions, so this is not a merely compatible right inverse. Arbitrary choice:
PASS under the hypotheses; although `invFun` uses classical choice and has a
fallback for an input outside the range, here every fiber has exactly one point.
Without these hypotheses it would not deserve an unconditional inverse claim;
for example F=0 has no bijective derivative. This theorem does not make that claim.

For a<b, integrate F″≥θ to obtain F′(b)−F′(a)≥θ(b−a)>0. The same estimate
forces F′ to tend to +∞ and −∞ at the two ends of R. Continuity and the intermediate
value theorem therefore give a global bijection. Its unique inverse satisfies
θ(G(y₂)−G(y₁))≤y₂−y₁ for y₁≤y₂. The inverse function theorem applies because
F″ never vanishes, giving G′=1/(F″∘G); continuity of F″ and G gives C¹ regularity.
Thus the numerical bound depends only on the supplied θ, uniformly in both
arguments, and G depends only on F, not on θ or on a chosen preimage.

Vacuity: F(z)=z²/2, θ=1 gives G(y)=y and equality in the bound. All derivatives
are genuine by C² regularity. The denominator θ is positive; no integral or
zero denominator can create a default-value proof. This is the complete inverse
specification advertised, without assuming surjectivity, monotonicity, or the
inverse identities in a hidden bundle. The hypotheses are readable scalar
calculus. None of the four known measure/duality/weak-subsequence traps applies.

## Mechanical warnings and verdict

`mfg.py coherence` without `--write` printed no statement-specific or zero-argument
Prop warning. Its failures were only stale generated book editions, alongside
unrelated GPSM15/16 task warnings and the global upstream-note count. No build
or audit-recording command was run.

Verdict: PASS
The conditional inverse specification has the intended mathematical content,
with no choice-dependent junk value under its hypotheses. The Fidelity prose's
claim about C∞ throughout the source should read C² in §3.4.4, as verified above.
