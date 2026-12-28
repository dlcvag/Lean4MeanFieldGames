# Fidelity audit: Interval-Sobolev-Zero-Dual (claude)

Verdict: PASS

Audited on branch `spec/m1-m2-batches`, from scratch against the current note, `Challenges/AnalysisBase/Sobolev/IntervalDual.lean` (targets `intervalSobolevZero_strongDual_representation` and `existsUnique_intervalSobolevZero_functional`) and `lean/AnalysisBase/Spec/Sobolev/Interval.lean`. The recorder attaches the `mfg.py coherence` output; I did not run it. Sources were read from the main checkout (`literature/books/foundations/Brezis2011.pdf`, printed pp. 202-203, 217-220, PDF pages 217-218, 232-235).

## Premises from the source (written before reading the note or the Lean)

- Section 8.3, Definition (p. 217): for `1 <= p < infinity`, `W_0^{1,p}(I)` is the closure of `C^1_c(I)` in `W^{1,p}(I)`, with the `W^{1,p}` norm `||u||_p + ||u'||_p`. Footnote 10: "We do not define `W_0^{1,p}` for `p = infinity`."
- Proposition 8.14 (pp. 219-220): for `1 <= p < infinity`, every `F in W^{-1,p'}(I) = (W_0^{1,p}(I))*` is `<F,u> = int f0 u + int f1 u'` for some `f0, f1 in L^{p'}(I)`, and `||F|| = max(||f0||_{p'}, ||f1||_{p'}). When `I` is bounded we can take `f0 = 0`. The proof is Hahn-Banach on `T : u -> [u,u'] in E = L^p x L^p` (an isometry for the `l^1` sum norm), then `(L^p)* = L^{p'}`, the dual norm being the max.
- `I` an open interval, possibly unbounded. Quantifiers: `forall F exists f0 f1 forall u`.

## Source against note

Part 1 matches Proposition 8.14's first two assertions (representation, norm identity) on an open set; the `f0 = 0` clause is split into Interval-Sobolev-Zero-Dual-Bounded as the note says. Part 2 (the converse for `1 <= p <= infinity`, uniqueness, and `||F|| <= max`) is an unprinted Holder addition, presented as such. Endpoints: part 1 excludes `p = infinity` with a reason (`(L^infinity)* != L^1`, the Hahn-Banach proof produces coordinate functionals in `(L^infinity)*`) and the citation that Brezis defines `W_0^{1,p}` and states Proposition 8.14 only for `p < infinity` (verified on pp. 217 and 219). `p = 1` is included (`p' = infinity`). The note also says Brezis does not define `W_0^{1,infinity}`. Part 2 at `p = infinity` therefore concerns the Lean space `intervalSobolevZero I top`, the closure of test jets in the `L^infinity` sum norm, which is the project's extension and not a source object; the converse (Holder) is true for it, and the note discloses that Brezis does not define it, though it does not say outright that part 2 at `p = infinity` is about the closure space. That is a wording nit, not an error, since the Statement says "the zero-boundary interval Sobolev space" and links Interval-Sobolev-Spaces, whose Fidelity states the `p = infinity` extension.

## Changed or only moved?

The statements did not change. `intervalSobolevZero` moved verbatim from `IntervalDual.lean` into `Spec/Sobolev/Interval.lean` (`git diff main...HEAD`; `docs/SPEC_CHANGES.md`, 4 December 2026 entry). Its body, the topological closure in `IntervalJet I p` of the span of jets `(phi, deriv phi)` with `phi` `C^1`, compactly supported, `tsupport phi subset I`, is the same as Brezis's closure of `C^1_c(I)` in `W^{1,p}(I)`, because `W^{1,p}` is closed in the jet space (so closures agree) and the jet map is an isometry. The challenge imports only Mathlib and the Spec file, and its five signatures equal those in `IntervalDual.lean` (whitespace-normalized comparison). The challenge file is shared with the other two Zero-Dual and Dual notes.

## Table of binders

| Binder or hypothesis | Classification |
|---|---|
| `I : TopologicalSpace.Opens R` | ruled (docs/SPEC_CHANGES.md, 2 December 2026 entry; pending_decisions.md R4 decided by the owner; plan.md section 14). Proof sketch below |
| `p : ENNReal`, `[Fact (1 <= p)]` | source |
| `hp_top : p != top` (part 1) | source |
| `F : StrongDual R (intervalSobolevZero I p)` (part 1) | source |
| `f0 f1 : Lp R (conjExponent p) (volume.restrict I)` (part 2) | source |
| `p = top` allowed in part 2, for the closure space `intervalSobolevZero I top` | ruled (plan.md section 14, Endpoints; proof sketch below; the space at `top` is the project's extension, disclosed in Interval-Sobolev-Spaces) |
| `intervalSobolevZero I p` hidden structure: closure of the span of jets of `C^1`, compactly supported `phi` with `tsupport phi subset I` | source |
| `Integrable` conjuncts for `f0 v.fst` and `f1 v.snd` | source |

Proof sketches. (i) Part 1 on an open set: as in Brezis, the inclusion of the subspace into `E = WithLp 1 (L^p x L^p)` is isometric; Hahn-Banach extends `F` with the same norm; for `p < infinity` and sigma-finite `volume.restrict I`, `(L^p)* = L^{p'}`; the dual of the `l^1` sum has the max norm; Holder gives integrability. Connectedness is not used. (ii) Part 2 at any `p` including `top`: Holder bounds the functional by `max(||f0||,||f1||)(||v.fst|| + ||v.snd||)`; uniqueness is extensionality; the bound holds on any subspace, including the `L^infinity` closure. The integrals are of integrable products, so there is no junk zero in the formula.

## Definitions

`intervalSobolevZero I p`: body as above; carrier `Submodule R (IntervalJet I p)` (a closed subspace; `topologicalClosure` of a submodule is a submodule); independent of representatives (the span set is defined by a.e. equality to `phi` and `deriv phi`); characterizes Brezis's `W_0^{1,p}` for `p < infinity`; no arbitrary choice; `deriv phi` is classical because `phi` is `C^1`. At `p = infinity` it is the extension noted above.

## Theorem constants and witnesses

`f0, f1` depend on `F`, `I`, `p`; the norm identity is exact; no constant. Matches the source.

## Vacuity and junk values

`I = (0,1)`, `p = 2`, `F = 0` satisfies part 1; `F(v) = int v.fst` is non-zero. Integrability is asserted in part 1. No division, no `deriv` of non-`C^1` functions.

## Mechanical warnings

The recorder attaches the `mfg.py coherence` output; I did not run it. By reading the closure (`intervalSobolevZero`, `IntervalJet`, `StrongDual`) every definition takes arguments; no argument-free `Prop`.

## Conclusion

PASS. Nits, not blocking: the Fidelity sentence "`IsOpen I` covers all bounded and unbounded open intervals" is stale, since the carrier is now `I : Opens R` (the next sentence added in this branch is correct); and part 2 at `p = infinity` could say it is about the closure space. The generated block says "Review: stale", expected until recorded.

## Output of `mfg.py coherence` (attached by the recorder)

Run in this checkout at commit 20d8b3fb on 2026-12-07T10:36Z.

No warning or problem names this note.

Last line: coherence: 1069 notes, 0 problems
