# Fidelity audit: Interval-Sobolev-Separability (claude)

Fingerprint: a93f558602f435d593a3d122857d3064b46bb893b147adb3a2128fecc55394e3

Verdict: PASS

## Premises from the source (written before reading the note or the Lean)

Brezis (2011), Proposition 8.1(c), pp. 203–204: for $I=(a,b)$ an open interval, possibly unbounded, $W^{1,p}(I)$ is separable **for $1\le p<\infty$**. Proof: $Tu=[u,u']$ embeds it isometrically in the separable $L^p\times L^p$, and subspaces of separable metric spaces are separable. Real functions, Lebesgue measure.

## Table of binders

| Binder or hypothesis | Classification |
|---|---|
| `I : Opens ℝ`; pending_decisions.md R4 and SPEC_CHANGES.md | ruled |
| `p : ℝ≥0∞`, `[Fact (1 ≤ p)]` | source |
| `hp_top : p ≠ ⊤` | source |

## Source against note, note against Lean

`separableSpace (hp_top : p ≠ ⊤) : TopologicalSpace.SeparableSpace (W1p I p)` is Brezis's claim for exactly his range $1\le p<\infty$, on every open carrier (so every bounded or unbounded open interval). The endpoint $p=\infty$ is rightly excluded: $W^{1,\infty}(0,1)$ contains the uncountable 1-separated family $u_s(x)=(x-s)^+$, $s\in(0,1)$, whose derivatives $\mathbf 1_{(s,1)}$ are pairwise at $L^\infty$ distance 1, so it isn't separable. Separability is topological and the same for any equivalent norm.

## Constants and witnesses

None.

## Vacuity and junk values

Satisfiable ($I=(0,1)$, $p=1$). No integrals, derivatives or divisions in the statement.

## Mechanical warnings

`mfg.py coherence` printed no warning for this statement.

## Conclusion

PASS: Proposition 8.1(c) in full.
