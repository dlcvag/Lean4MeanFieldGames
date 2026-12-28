# Fidelity audit: Interval-Sobolev-Space (claude)

Verdict: PASS

Audited on branch `spec/m1-m2-batches`, from scratch against the current note (a definition note with no challenge), `lean/AnalysisBase/Spec/Sobolev/Interval.lean` and the production module `lean/AnalysisBase/Sobolev/IntervalBanach.lean`. The recorder attaches the `mfg.py coherence` output; I did not run it. Sources were read from the main checkout (`literature/books/foundations/Brezis2011.pdf`, printed pp. 202-204, PDF pages 217-219).

## Premises from the source (written before reading the note or the Lean)

Brezis (2011), Section 8.2:

- `I = (a,b)` an open interval, possibly unbounded; `1 <= p <= infinity`; real functions, Lebesgue measure.
- `W^{1,p}(I) = {u in L^p(I) : exists g in L^p(I), int_I u phi' = - int_I g phi for all phi in C^1_c(I)}`; `u' := g`, well defined a.e. (footnote 2, Corollary 4.24). Remark 1: `C^infty_c` test functions give the same space. Norm `||u||_p + ||u'||_p`; `H^1 = W^{1,2}` with the Hilbert scalar product `int (uv + u'v')` and norm `(||u||_2^2 + ||u'||_2^2)^{1/2}` (p. 203).
- Proposition 8.1 (pp. 203-204): the map `T u = [u, u']` is an isometry of `W^{1,p}` onto a closed subspace of `L^p x L^p` (the graph).
- Remark 5 (p. 204): membership depends only on the a.e. class of `u`.

## Source against note

The Statement defines test functions as `C^1(R)` with compact topological support in `I`, the weak-derivative relation with local integrability, uniqueness a.e., and `W^{1,p}(I)` as the subspace of pairs in `L^p x_1 L^p` with the sum norm and the two projections; the value projection is injective. That is Brezis's definition, presented through the graph that Proposition 8.1 uses. Nothing is restricted. `p` ranges over `[1, infinity]` as in the source. The note discloses two differences: the graph presentation (exact sum norm), and the open-set carrier `I : Opens R` (R4). Neither loses anything.

## Changed or only moved?

The statement did not change. `value` and `weakDeriv` (the `W1p` projections) and the `H1` family (`H1Ambient`, `h1Graph`, `H1`, `H1.value`, `H1.weakDeriv`, `H1.equivW1p`, with private `h1AmbientEquiv`) moved verbatim from `IntervalBanach.lean` into `Spec/Sobolev/Interval.lean` (`git diff main...HEAD`; `docs/SPEC_CHANGES.md`, 4 December 2026 entry). Only the proof term of the `invFun` membership obligation in `H1.equivW1p` differs. The note's `lean:` list now also names these six `H1` definitions. They are in `Spec/` as the generated status block says. `HasWeakDeriv`, `ofWeakDeriv` and the lemmas in the list stay in `IntervalBanach.lean`; they are not Spec definitions, but the Spec `weakDerivGraph` does not depend on them, and `mem_weakDerivGraph_iff` shows `weakDerivGraph I p` is `{u | HasWeakDeriv I u.fst u.snd}`.

## Table of binders

| Binder or hypothesis | Classification |
|---|---|
| `I : TopologicalSpace.Opens R` (open set, not only interval) | ruled (docs/SPEC_CHANGES.md, 2 December 2026 entry; pending_decisions.md R4 decided by the owner; plan.md section 14, Sobolev spaces on open sets). A definition, so it needs no proof sketch: the object is the same space for every open `I`, and an interval is a special case |
| `p : ENNReal`, `[Fact (1 <= p)]` (`1 <= p <= infinity`) | source |
| `C1Test I` field `toFun : R -> R` | source |
| `C1Test I` field `contDiff : ContDiff R 1 toFun` | source |
| `C1Test I` field `hasCompactSupport` | source |
| `C1Test I` field `tsupport_subset : tsupport toFun subset I` (so `C^1_c(I)`, not `HasCompactSupport` on a restricted measure) | source |
| `testPairing`: `hpsi_cont`, `hpsi_supp` and the instance `Fact (1 <= conjExponent p)` | typing |
| `Ambient I p = WithLp 1 (L^p(I) x L^p(I))` | source |
| `H1Ambient I = WithLp 2 (L^2(I) x L^2(I))` | source |
| `HasWeakDeriv`: `LocallyIntegrableOn u I` and `LocallyIntegrableOn g I` | source |
| `HasWeakDeriv`: the identity `int_I u phi' = - int_I g phi` for all `C^1_c(I)` tests | source |
| `ofWeakDeriv`: `hu`, `hg : MemLp _ p (volume.restrict I)` and `h : HasWeakDeriv I u g` | source |
| `hasWeakDeriv_congr`: `hu`, `hg` a.e. equalities on `I` | source |
| `hasWeakDeriv_Ioo_iff`: `a b`, `hab : a <= b` | typing |
| `hasWeakDeriv_Ioo_iff`: `hp : 1 <= p`, `hu`, `hg` membership in `L^p(a,b)` | source |
| `HasWeakDeriv.unique`: `h1`, `h2` | source |
| `HasWeakDeriv.integrableOn_mul`: `h`, `hphi`, `hphi_supp`, `hphi_sub` | source |
| `H1.equivW1p`: `I` only | source |

## Definitions

- `C1Test I`: body is the bundled `C^1`, compactly supported function with `tsupport subset I`, which is Brezis's `C^1_c(I)` (Remark 1 notes `C^infty_c` is equivalent). `deriv phi` is a genuine derivative because of `ContDiff R 1`.
- `testPairing`: continuous linear functional `f -> int f psi` on `L^p(volume.restrict I)` for continuous compactly supported `psi`, via the `L^p`-`L^q` Holder pairing with `q = conjExponent p` (valid for every `1 <= p <= infinity`); `psi` in `L^q` because continuous with compact support. The value of the pairing does not depend on `q`.
- `weakDerivGraph I p`, `W1p I p`: the intersection over `phi : C1Test I` of the kernels of `(u,g) -> int u phi' + int g phi`. Body: exactly Brezis's relation. Carrier: `Submodule R (WithLp 1 (L^p x L^p))`, so the norm is exactly `||u||_p + ||g||_p`. Representatives: defined on `Lp` classes; `hasWeakDeriv_congr` shows the function-level relation depends only on a.e. classes on `I` (Remark 5). Characterization: `value_injective` (from `HasWeakDeriv.unique`, which uses that `I` is open) identifies the graph with Brezis's subset of `L^p(I)`, and `ofWeakDeriv` realizes each Brezis pair. Arbitrary choices: none.
- `value`, `weakDeriv`: first and second coordinate projections composed with the subtype inclusion; continuous linear maps into `L^p(I)`.
- `H1Ambient`, `h1Graph`, `H1`: `H1Ambient I = WithLp 2 (L^2 x L^2)`; `h1Graph I` is `weakDerivGraph I 2` pulled back along the continuous linear equivalence between the `l^2` and `l^1` products (identity on pairs), so the same pairs with the Hilbert norm and inner product of p. 203. `H1 I := h1Graph I`. `H1.value`, `H1.weakDeriv`: projections into `L^2(I)`. `H1.equivW1p`: the identity on pairs through `h1AmbientEquiv`; linear, continuous both ways, mutually inverse; the membership obligations are the defining condition. No arbitrary choices.

## Theorem constants and witnesses

The listed theorems (`norm_eq`, `mem_weakDerivGraph_iff`, `value_injective`, and so on) have no constants. `hasWeakDeriv_Ioo_iff` rewrites `int` over `Ioo a b` as an interval integral for `a <= b` and is exact.

## Vacuity and junk values

`I = (0,1)`, `p = 2`, `u = g = 0`; and `u(x) = x`, `g = 1`. The integrals in `HasWeakDeriv` cannot default to 0: local integrability on the open `I` and compact support of `phi` in `I` make both products Bochner integrable (`HasWeakDeriv.integrableOn_mul`). The graph definition integrates `L^p` classes against continuous compactly supported functions on `volume.restrict I`, also integrable. No division; `deriv` only of `C^1` functions. `p = 1` and `p = infinity` are included and the pairing is defined at both (`q = infinity` and `q = 1`).

## Mechanical warnings

The recorder attaches the `mfg.py coherence` output; I did not run it. By reading the closure (`W1p`, `weakDerivGraph`, `C1Test`, `testPairing`, `Ambient`, `H1Ambient`, `h1Graph`, `H1`) every definition takes arguments, and `HasWeakDeriv` takes `I u g`; there is no argument-free `Prop` in the closure.

## Conclusion

PASS. Nits, not blocking: the note's Statement and Fidelity never describe the six `H1` definitions that its `lean:` list now carries (they are described in Interval-H1-Hilbert-Space, whose Fidelity points here); one sentence in Statement or Fidelity saying that `H1 I` is the `p = 2` graph with the Hilbert norm and `H1.equivW1p` the identity-on-pairs equivalence would close that. I audited those definitions directly above, and they are correct. The generated block still reads "Review: approved", which the move makes stale.

## Output of `mfg.py coherence` (attached by the recorder)

Run in this checkout at commit 21e4264a on 2026-12-07T10:35Z.

No warning or problem names this note.

Last line: coherence: 1069 notes, 0 problems
