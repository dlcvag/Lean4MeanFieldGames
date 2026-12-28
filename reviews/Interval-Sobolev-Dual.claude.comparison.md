# Fidelity audit: Interval-Sobolev-Dual (claude)

Verdict: PASS

Audited on branch `spec/m1-m2-batches`, from scratch against the current note, `Challenges/AnalysisBase/Sobolev/IntervalDual.lean` (targets `intervalSobolevGraph_strongDual_representation` and `existsUnique_intervalSobolevGraph_functional`) and the definitions in `lean/AnalysisBase/Spec/Sobolev/Interval.lean`. The recorder attaches the `mfg.py coherence` output; I did not run it. Sources were read from the main checkout (`literature/books/foundations/Brezis2011.pdf`, printed pp. 202-204 and 219-220, PDF pages 217-219 and 234-235).

## Premises from the source (written before reading the note or the Lean)

- Brezis Section 8.2 (p. 202): `I` an open interval, possibly unbounded, `1 <= p <= infinity`; `W^{1,p}(I)` as the set of `u in L^p` with a weak derivative `g in L^p` tested against `C^1_c(I)`; norm `||u||_p + ||u'||_p` (p. 203).
- Proposition 8.14 (pp. 219-220), for `W_0^{1,p}`, `1 <= p < infinity`: every `F` is `int f0 u + int f1 u'` with `f0, f1 in L^{p'}`, and `||F|| = max(||f0||_{p'}, ||f1||_{p'})`. Proof: `T u = [u, u']` is an isometry into `E = L^p x L^p` with norm `||h0||_p + ||h1||_p`; Hahn-Banach extends `F` with the same norm; Riesz gives `f0, f1`; the dual norm of `E` is the max.
- Remark 21 (p. 220): "The first assertion of Proposition 8.14 also holds for continuous linear functionals on `W^{1,p}` (`1 <= p < infinity`)", with `f0, f1 in L^{p'}`. The printed Remark states only the representation; the norm identity is the proof's by-product (the same Hahn-Banach argument), and I verify it below.
- Quantifiers: `forall F exists f0 f1 forall u`; the pair depends on `F`, `I`, `p`, not on `u`.

## Source against note

Part 1 of the note is Remark 21 together with the norm identity of Proposition 8.14, on an open set, with integrability of both products asserted. Part 2 (the converse for all `1 <= p <= infinity`, uniqueness, and `||F|| <= max`) is not printed in Brezis; it is Holder's inequality and is presented as an addition. Nothing is restricted relative to the printed Remark 21. Endpoints: `p = infinity` is excluded from part 1 and the note says why (`(L^infinity)* != L^1`, the proof reads off two coordinate functionals in `(L^infinity)*`) and cites the printed range `1 <= p < infinity` of Remark 21 and Proposition 8.14; `p = 1` is included (`p' = infinity`, `(L^1)* = L^infinity` for sigma-finite measures). The failure at `p = infinity` is real: for `I = (0,1)`, `F(v) = Lambda(v')` with `Lambda` a singular functional on `L^infinity` supported at `0` has `F(min(x, delta)) = 1` for every `delta`, while any `f0, f1 in L^1` representation would give a value tending to 0. The note gives the citation and the reason rather than this counterexample; the citation meets the plan.md section 14 requirement ("counterexample or citation"). Part 2 holds at every `p` by Holder, so keeping it at `p = infinity` is right. The note's Statement lists `(v, v')` for elements of `W^{1,p}`, matching the jet encoding.

## Changed or only moved?

The statements did not change. `intervalSobolevGraph` (with its `Submodule` proof and the private lemmas `memLp_restrict_of_continuous_hasCompactSupport` and `integrable_mul_of_continuous_hasCompactSupport`) and `IntervalJet` moved verbatim from `IntervalDual.lean` into `Spec/Sobolev/Interval.lean` (`git diff main...HEAD`; `docs/SPEC_CHANGES.md`, 4 December 2026 entry). `IntervalDual.lean` keeps its own private copy of the first lemma. The challenge imports only Mathlib and the Spec file, and its five signatures are identical to those in `IntervalDual.lean` (compared mechanically after whitespace normalization). The note's `lean:` list names only the two graph theorems, and the challenge file is shared with Interval-Sobolev-Zero-Dual and Interval-Sobolev-Zero-Dual-Bounded, which is consistent with a challenge covering several notes.

## Table of binders

| Binder or hypothesis | Classification |
|---|---|
| `I : TopologicalSpace.Opens R` (open set, not only open interval) | ruled (docs/SPEC_CHANGES.md, 2 December 2026 entry; pending_decisions.md R4 decided by the owner; plan.md section 14). Proof sketch below |
| `p : ENNReal`, `[Fact (1 <= p)]` | source |
| `hp_top : p != top` (part 1 only) | source |
| `F : StrongDual R (intervalSobolevGraph I p)` (part 1) | source |
| `f0 f1 : Lp R (conjExponent p) (volume.restrict I)` (part 2) | source |
| `p = top` allowed in part 2 (no `hp_top`) | ruled (plan.md section 14, Endpoints: the result holds at the endpoint, so it is kept; proof sketch below) |
| `intervalSobolevGraph I p` hidden structure: `phi` with `ContDiff R 1`, `HasCompactSupport`, `tsupport phi subset I`, and `int x.fst phi' = - int x.snd phi` | source |
| `Integrable` conjuncts for `f0 v.fst` and `f1 v.snd` in part 1 | source |

Proof sketches. (i) Part 1 on an open set. `v -> (v.fst, v.snd)` is the inclusion of the subspace into `E = WithLp 1 (L^p x L^p)`, isometric by definition of the sum norm. Hahn-Banach extends `F` to `Phi` on `E` with `||Phi|| = ||F||`. For `p < infinity` and the sigma-finite measure `volume.restrict I`, `(L^p)* = L^{p'}` isometrically, so `Phi(h) = int f0 h0 + int f1 h1`, and the dual norm of an `l^1` sum is the max, so `||Phi|| = max(||f0||, ||f1||)`. Integrability of the products is Holder. Connectedness of `I` is not used. (ii) Part 2 at every `p`: Holder gives `|int f0 v.fst + int f1 v.snd| <= max(||f0||,||f1||)(||v.fst|| + ||v.snd||)`, including `p = infinity` (`f` in `L^1` against `L^infinity`) and `p = 1` (`L^infinity` against `L^1`), so the functional is bounded with the stated norm bound; uniqueness is extensionality, since the formula determines `F` on every `v`. The integrals in part 2 are of integrable products by the same Holder estimate, so the formula is not a junk-zero identity even though part 2 does not assert integrability.

## Definitions

`intervalSobolevGraph I p`: body is the set of jets satisfying the Brezis integration-by-parts identity against `C^1_c(I)`; carrier `Submodule R (IntervalJet I p)`, with `IntervalJet I p = WithLp 1 (L^p x L^p)` (the sum norm of p. 203); independent of representatives (the integrands are `Lp` class times continuous compactly supported function on `volume.restrict I`, integrable, so each integral is defined on classes); it is exactly the image of `W^{1,p}(I)` under `u -> (u,u')`, so it characterizes the source space; no arbitrary choice (`deriv phi` is a genuine derivative since `phi` is `C^1`; no `Classical.choose`).

## Theorem constants and witnesses

`f0, f1` depend on `F`, `I`, `p` only (existential after `F`), as in the source. The norm identity `||F|| = max(||f0||, ||f1||)` is exact; there is no constant.

## Vacuity and junk values

`I = (0,1)`, `p = 2`, `F = 0` (then `f0 = f1 = 0`) satisfies the hypotheses; for `p = 2` there are non-zero examples (`F(v) = int v`). Part 1 asserts `Integrable` for both products, so the Bochner integrals cannot default to 0. No division and no `deriv` of a non-`C^1` function.

## Mechanical warnings

The recorder attaches the `mfg.py coherence` output; I did not run it. By reading the closure (`intervalSobolevGraph`, `IntervalJet`, `StrongDual`) every definition takes arguments, so there is no argument-free `Prop` in it.

## Readability and weak targets

Standard statement; the jet encoding is explained in the note. The challenge states the Remark 21 representation with the norm identity and the Holder converse; it is the theorem, not a stand-in.

## Conclusion

PASS. Minor, not blocking: the printed Remark 21 gives only the representation, and the note's attribution of the norm identity to Remark 21 is by way of Proposition 8.14's proof; a clause saying so would be more exact. The generated block says "Review: stale", which is expected until this audit is recorded.

## Output of `mfg.py coherence` (attached by the recorder)

Run in this checkout at commit 7c0e427d on 2026-12-07T10:34Z.

No warning or problem names this note.

Last line: coherence: 1069 notes, 0 problems
