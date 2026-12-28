# Fidelity audit: Interval-Sobolev-Reflexivity (claude)

Fingerprint: 3d8d2efa95ae2ef1dbbcf0ae20eb604e56fe92e36d28d8594f85ecd64b2d89ad

Verdict: PASS

## Premises from the source (written before reading the note or the Lean)

Brezis (2011), Proposition 8.1(b), pp. 203–204: for $I=(a,b)$ an open interval, possibly unbounded, $W^{1,p}(I)$ is reflexive **for $1<p<\infty$**. Proof: $T u = [u,u']$ is an isometry onto a closed subspace of the reflexive $L^p\times L^p$. Real functions, Lebesgue measure. Reflexive means the canonical map into the bidual is onto.

## Table of binders

| Binder or hypothesis | Classification |
|---|---|
| `I : Opens ℝ`; pending_decisions.md R4 and SPEC_CHANGES.md | ruled |
| `p : ℝ≥0∞`, `[Fact (1 ≤ p)]` | source |
| `hp : 1 < p` | source |
| `hp_top : p ≠ ⊤` | source |

## Source against note, note against Lean

The conclusion `Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (W1p I p))` is reflexivity in the standard sense, for the space with Brezis's sum norm; reflexivity doesn't depend on the choice among equivalent norms anyway. The exponent range is exactly Brezis's. The endpoints are rightly excluded, since the result fails there: $W^{1,1}(0,1)$ is isomorphic to $\mathbb R\times L^1(0,1)$ and $W^{1,\infty}(0,1)$ to $\mathbb R\times L^\infty(0,1)$ (by $u\mapsto(u(0),u')$), and neither is reflexive. The open carrier covers every bounded or unbounded open interval.

## Constants and witnesses

None.

## Vacuity and junk values

Satisfiable with $I=(0,1)$, $p=2$. No integrals, derivatives or divisions in the statement; `inclusionInDoubleDual` is Mathlib's canonical map, not a junk construction.

## Mechanical warnings

`mfg.py coherence` printed no warning for this statement.

## Conclusion

PASS: Proposition 8.1(b) in full.
