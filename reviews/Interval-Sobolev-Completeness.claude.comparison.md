# Fidelity audit: Interval-Sobolev-Completeness (claude)

Fingerprint: ffb3ea5557fc5d11f2eb9d48b0b06bea7345948931bc66bd018bc436aa83efd2

Verdict: PASS

## Premises from the source (written before reading the note or the Lean)

Brezis (2011), Proposition 8.1, p. 203, part (a): for $I=(a,b)$ an open interval, possibly unbounded, and $1\le p\le\infty$, the space $W^{1,p}(I)$ with norm $\|u\|_p+\|u'\|_p$ is a Banach space. The proof: a Cauchy sequence gives $u_n\to u$, $u_n'\to g$ in $L^p$, and the weak identity passes to the limit, i.e. the graph is closed in $L^p\times L^p$. No other hypotheses; real functions, Lebesgue measure.

## Table of binders

| Binder or hypothesis | Classification |
|---|---|
| `I : Opens ℝ`; pending_decisions.md R4 and SPEC_CHANGES.md | ruled |
| `p : ℝ≥0∞` | source |
| `[Fact (1 ≤ p)]` | source |

## Source against note, note against Lean

`weakDerivGraph_isClosed I p` states that the graph is closed in $L^p(I)\times_1 L^p(I)$, which is the core of Brezis's proof of (a), and `w1p_complete` is the instance `CompleteSpace (W1p I p)`, so `W1p I p` with its sum norm (`norm_eq`, audited in Interval-Sobolev-Space) is a Banach space. Both cover every $1\le p\le\infty$, including both endpoints, and every open carrier, so every bounded or unbounded open interval: nothing restricted. The proof uses continuity of the pairing with $\varphi,\varphi'\in C_c\subset L^{p'}$, which is valid on unbounded $I$ as well.

## Constants and witnesses

None.

## Vacuity and junk values

No hypotheses beyond the exponent range and the carrier, all satisfiable ($I=(0,1)$, $p=2$). No integrals, derivatives or divisions in the statements. The definition the statements rest on has genuine integrals (checked in Interval-Sobolev-Space).

## Mechanical warnings

`mfg.py coherence` printed no warning for this statement.

## Conclusion

PASS: Proposition 8.1(a) in full.
