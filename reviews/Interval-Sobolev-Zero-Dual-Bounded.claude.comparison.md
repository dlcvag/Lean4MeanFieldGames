# Fidelity audit: Interval-Sobolev-Zero-Dual-Bounded (claude)

Verdict: PASS

Audited on branch `spec/m1-m2-batches`, from scratch against the current note, the challenge target `intervalSobolevZero_strongDual_representation_bounded` in `Challenges/AnalysisBase/Sobolev/IntervalDual.lean`, and `lean/AnalysisBase/Spec/Sobolev/Interval.lean`. The recorder attaches the `mfg.py coherence` output; I did not run it. Sources were read from the main checkout (`literature/books/foundations/Brezis2011.pdf`, printed pp. 217-220, PDF pages 232-235).

## Premises from the source (written before reading the note or the Lean)

- Proposition 8.13 (p. 218): on a bounded interval, `||u||_{W^{1,p}} <= C ||u'||_p` on `W_0^{1,p}(I)`, so `||u'||_p` is an equivalent norm.
- Proposition 8.14 (pp. 219-220), `1 <= p < infinity`: "When `I` is bounded we can take `f0 = 0`." Proof (p. 220): "When `I` is bounded the space `W_0^{1,p}(I)` may be equipped with the norm `||u'||_p`. We repeat the same argument with `E = L^p(I)` and `T : u -> u'`." So the representation is `<F,u> = int f1 u'` with `f1 in L^{p'}(I)`, and, by the repeated argument (Hahn-Banach preserves the norm, Riesz is isometric), `||f1||_{p'}` is the dual norm of `F` with respect to `||u'||_p`. Brezis prints the clause "we can take `f0 = 0`" and the repeated argument, not the dual-norm identity as a displayed formula.
- `W_0^{1,p}` is defined only for `p < infinity` (p. 217, footnote 10).

## Source against note

The note states: for `a < b`, `1 <= p < infinity`, every `F` in `W_0^{1,p}(a,b)*` equals `v -> int_{(a,b)} f1 v'` for some `f1 in L^{p'}`, with integrability asserted, and `||f1||_{p'}` is the least `M >= 0` with `|F v| <= M ||v'||_p` for all `v`. The representation is the printed clause. The least-`M` identity is the printed proof's byproduct, and it is true; I check it: `T : v -> v'` is injective on `W_0^{1,p}(a,b)` (Poincare, Proposition 8.13, valid for `p = 1` too, from `|u(x)| <= ||u'||_1`), so `G(v') := F(v)` is a well defined linear functional on `V = {v'} subset L^p`, bounded by the dual norm `||G||` (the least `M`); Hahn-Banach extends it to `L^p` with the same norm, and `(L^p)* = L^{p'}` (sigma-finite, `p < infinity`, including `p = 1` with `p' = infinity`) gives `f1` with `||f1|| = ||G||`; conversely Holder gives `|int f1 v'| <= ||f1|| ||v'||`, so `||f1||` lies in the set and every element `M` of the set satisfies `M >= ||G|| = ||f1||`. So `IsLeast` is exact. Endpoints: `p = infinity` is excluded and the note gives the reason (Brezis defines `W_0^{1,p}` and Proposition 8.14 for `p < infinity`; `(L^infinity)* != L^1`); `p = 1` is included. The note's use of the set `{M | 0 <= M and ...}` avoids an `sSup`.

## Changed or only moved?

The statement did not change. `intervalSobolevZero` (the only definition this target uses beyond `IntervalJet`) moved verbatim into `Spec/Sobolev/Interval.lean` (`docs/SPEC_CHANGES.md`, 4 December 2026 entry; `git diff main...HEAD`). The challenge imports only Mathlib and the Spec file, and the target signature equals the production one in `IntervalDual.lean` (whitespace-normalized comparison). The challenge file is shared with the two other `IntervalDual` notes.

## Table of binders

| Binder or hypothesis | Classification |
|---|---|
| `a b : R`, `hab : a < b` (the interval is `(a,b)` as `Opens` with `isOpen_Ioo`) | source |
| `p : ENNReal`, `[Fact (1 <= p)]` | source |
| `hp_top : p != top` | source |
| `F : StrongDual R (intervalSobolevZero (Ioo a b) p)` | source |
| `f1 : Lp R (conjExponent p) (volume.restrict (Ioo a b))` (existential) | source |
| `intervalSobolevZero` hidden structure: closure of the span of jets of `C^1`, compactly supported test functions with `tsupport subset (a,b)` | source |
| `Integrable (f1 * v.snd)` conjunct | source |
| The `IsLeast` clause: `norm f1` is the least `M >= 0` with `abs (F v) <= M * norm v.snd` for all `v` (dual norm with respect to the gradient norm, not the sum norm) | source (the by-product of Brezis's repeated argument with `E = L^p(I)`, `T u = u'`, p. 220; verified above) |

The carrier `Opens R` is not a generalization here: the statement is on the bounded interval `(a,b)` itself, so no open-set generalization is used.

## Definitions

`intervalSobolevZero (Ioo a b) p`: body, carrier, class-independence and absence of arbitrary choices as in the other Zero-Dual audits (closure of the test-jet span in the jet space; equals Brezis's closure of `C^1_c(a,b)` in `W^{1,p}(a,b)` since `W^{1,p}` is closed and the jet map isometric).

## Theorem constants and witnesses

`f1` depends on `F`, `a`, `b`, `p` only. The identity of `||f1||` with the least admissible `M` is exact; no constant depending on `b - a` appears (the Poincare constant is hidden in the fact that `||v'||` is a norm, and is not part of the conclusion), as in the source.

## Vacuity and junk values

`(a,b) = (0,1)`, `p = 2`, `F = 0`, `f1 = 0` satisfies the hypotheses (the set contains `0` and `IsLeast` holds with `norm f1 = 0`); non-zero examples exist, such as `F(v) = int v.fst` on `W_0^{1,2}(0,1)`, whose representing `f1` is non-zero by Poincare. Integrability of `f1 v'` is asserted before the integral formula. The set in `IsLeast` is nonempty (it contains `||f1||`) and bounded below by `0`, so there is no junk `sSup`. `v.snd` is an `Lp` class, so `norm v.snd` is the honest `L^p(a,b)` norm. No division, no non-`C^1` `deriv`.

## Mechanical warnings

The recorder attaches the `mfg.py coherence` output; I did not run it. By reading the closure (`intervalSobolevZero`, `IntervalJet`, `StrongDual`) every definition takes arguments; no argument-free `Prop`.

## Conclusion

PASS. The representation is Brezis's `f0 = 0` clause; the stronger `IsLeast` identity is true and follows from the printed proof (repeat the argument with `E = L^p(I)`, `T u = u'`). Not blocking: the note says "as noted in the proposal", a reference a reader cannot follow; it would be better to say that the identity is the byproduct of Brezis's repeated argument. The generated block says "Review: stale", expected until recorded.

## Output of `mfg.py coherence` (attached by the recorder)

Run in this checkout at commit a69c9d9f on 2026-12-07T10:35Z.

No warning or problem names this note.

Last line: coherence: 1069 notes, 0 problems
