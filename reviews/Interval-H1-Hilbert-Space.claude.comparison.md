# Fidelity audit: Interval-H1-Hilbert-Space (claude)

Verdict: PASS

Audited on branch `spec/m1-m2-batches` (worktree `spec-m1-m2-batches`), from scratch against the current note, `Challenges/AnalysisBase/Sobolev/IntervalH1.lean` and `lean/AnalysisBase/Spec/Sobolev/Interval.lean`. The recorder attaches the `mfg.py coherence` output; I did not run it. Sources were read from the main checkout (`literature/books/foundations/Brezis2011.pdf`, printed pp. 202-204, PDF pages 217-219).

## Premises from the source (written before reading the note or the Lean)

Brezis (2011), Section 8.2, printed pp. 202-203:

- `I = (a,b)` an open interval, possibly unbounded; real-valued functions; Lebesgue measure.
- `W^{1,p}(I) = {u in L^p(I) : exists g in L^p(I), int_I u phi' = - int_I g phi for all phi in C^1_c(I)}`, `H^1(I) = W^{1,2}(I)`.
- `H^1` carries the scalar product `(u,v)_{H^1} = (u,v)_{L^2} + (u',v')_{L^2} = int_a^b (uv + u'v')` and the norm `(||u||_2^2 + ||u'||_2^2)^{1/2}` (p. 203).
- Proposition 8.1 (p. 203): `W^{1,p}` is Banach for `1 <= p <= infinity`; `H^1` is a separable Hilbert space. Proof: `T u = [u,u']` embeds `W^{1,p}` isometrically as a closed subspace of `L^p x L^p`; completeness from the closed graph; separability from `L^p x L^p`.
- Quantifiers: `I` fixed first, then `u, v` in `H^1(I)`. Nothing depends on a constant.

## Source against note

The note states: closedness of the graph in `L^2 x_2 L^2`, hence a complete separable Hilbert space; for all `u, v`, the integrand `uv + u'v'` is integrable and the inner product is its integral; the norm is `sqrt(||u||^2 + ||u'||^2)`; and `H^1(I)` is canonically topologically isomorphic to `W^{1,2}(I)` preserving the value and weak-derivative classes. That is Brezis's Section 8.2 definition of `H^1` plus the `H^1` part of Proposition 8.1, with the integrability of the integrand made explicit. Nothing is restricted. Two disclosed generalizations: the carrier is an open set `I : Opens R` (R4, see the table), and the equivalence with `W^{1,2}` is an explicit map because `W^{1,2}` has the sum norm, which is not a Hilbert norm. The exponent is fixed at `p = 2` by the source, so there is no endpoint issue; the `p = 1` and `p = infinity` cases of Proposition 8.1 belong to other notes.

## Changed or only moved?

`git diff main...HEAD` shows the statements did not change. The definitions `value`, `weakDeriv`, `H1Ambient`, `h1Graph`, `H1`, `H1.value`, `H1.weakDeriv`, `H1.equivW1p` moved verbatim from `IntervalBanach.lean` into `Spec/Sobolev/Interval.lean`; the only difference is the proof term of `invFun`'s membership obligation in `H1.equivW1p` (`simp [v.property]` became `rw [apply_symm_apply]; exact v.property`), which does not change the map. `IntervalBanach.lean` keeps a private copy of `h1AmbientEquiv` for the proofs, with the same body as the Spec one. `docs/SPEC_CHANGES.md` (4 December 2026 entry) records the move. The challenge `IntervalH1.lean` imports only Mathlib and `AnalysisBase.Spec.Sobolev.Interval`, and its seven target signatures are character-for-character those of `IntervalBanach.lean` (checked mechanically with a whitespace-normalized comparison for `H1.norm_eq`, `H1.inner_eq`, `h1Graph_isClosed`, `h1_complete`, `h1_separableSpace`, and by eye for `H1.value_equivW1p`, `H1.weakDeriv_equivW1p`, whose production forms are `@[simp] ... := rfl`). `h1_complete` is an `instance` in production and a `theorem` in the challenge; both have the same `Prop` type, and the challenge docstring says so.

## Table of binders

| Binder or hypothesis | Classification |
|---|---|
| `I : TopologicalSpace.Opens R` in all seven targets (open set, not only open interval) | ruled (docs/SPEC_CHANGES.md, 2 December 2026 entry; pending_decisions.md R4 decided by the owner; plan.md section 14, Sobolev spaces live on open sets). Proof sketch below |
| `u : H1 I` (`H1.value_equivW1p`, `H1.weakDeriv_equivW1p`, `H1.norm_eq`) and `u v : H1 I` (`H1.inner_eq`) | source |
| `h1_separableSpace`, `h1_complete`, `h1Graph_isClosed`: only `I`, no further hypothesis | source |
| `H1 I = h1Graph I` hidden structure: pairs `(u,g)` in `WithLp 2 (L^2(I) x L^2(I))` with `(u,g)` in `weakDerivGraph I 2`, i.e. `int u phi' + int g phi = 0` for every `C1Test I` | source |
| `C1Test I` fields `toFun`, `contDiff : ContDiff R 1`, `hasCompactSupport`, `tsupport_subset : tsupport toFun subset I` (this is `C^1_c(I)`, not `HasCompactSupport` on a restricted measure) | source |
| `testPairing` arguments `hpsi_cont : Continuous psi`, `hpsi_supp : HasCompactSupport psi` and the instance `Fact (1 <= q)` for `q = conjExponent p` | typing |
| `[Fact (1 <= p)]` inside `weakDerivGraph I 2` at `p = 2` | typing |
| `Integrable (...)` conjunct of `H1.inner_eq` | source |

Proof sketch for the open-set generalization (plan.md section 14 allows Sobolev spaces on open sets; R4 as recorded says "open interval" and the owner's SPEC_CHANGES entry adopts `Opens R`). Closedness: if `(u_n, g_n) -> (u, g)` in `L^2 x L^2` and each satisfies `int u_n phi' = - int g_n phi`, pass to the limit using Holder against `phi', phi` in `L^2(I)` (continuous with compact support, so in `L^2` of the restricted measure). Completeness follows. Separability: `volume.restrict I` on the Borel sigma-algebra of `R` has a countably generated sigma-algebra, so `L^2` is separable, and a subspace of a separable metric space is separable. Connectedness of `I` is never used, so the statement is true, and implies the interval case.

## Definitions (the Spec definitions this note's challenge relies on)

- `weakDerivGraph I p`: body is the intersection over `phi : C1Test I` of the kernel of `u,g -> int u phi' + int g phi` (via `testPairing` composed with the coordinate projections). Characterizes Brezis's relation exactly (`mem_weakDerivGraph_iff` shows equivalence with `HasWeakDeriv`, whose local integrability clauses are automatic for `L^p` classes). Carrier `Submodule R (WithLp 1 (L^p x L^p))`. Well defined on classes (it is a subset of `Lp`). No arbitrary choice: `testPairing` uses `conjExponent` only to place `psi` in `L^q`.
- `h1Graph I`: `weakDerivGraph I 2` pulled back along the continuous linear equivalence between the `l^2` and `l^1` products, which is the identity on pairs. So it is the same set of pairs with the Hilbert norm. Carrier `Submodule R (WithLp 2 (L^2 x L^2))`. Characterizes `H^1 = W^{1,2}` with the p. 203 scalar product and norm. No arbitrary choice.
- `H1.value`, `H1.weakDeriv`: first and second coordinate projections composed with the subtype inclusion; continuous linear maps into `L^2(I)`. `H1.equivW1p`: identity on pairs through `h1AmbientEquiv`; the membership obligations are exactly the defining condition. Both are linear, continuous, mutually inverse.

## Theorem constants and witnesses

No constants and no existential witnesses. `H1.norm_eq` and `H1.inner_eq` are exact identities (the `WithLp 2` product norm and inner product), matching the p. 203 formulas.

## Vacuity and junk values

Hypotheses are only `I`, satisfiable for `I = (0,1)`, and `H1 I` is nonempty (the zero pair, and for `I = (0,1)` the pair `(x, 1)`). `H1.inner_eq` asserts `Integrable` of `uv + u'v'` on `volume.restrict I` before equating the inner product with the integral, so the integral cannot default to 0. The statement contains no `deriv` and no division; `deriv phi` occurs only inside `weakDerivGraph`, applied to `C^1` functions, so it is a genuine derivative. `value u x`, `weakDeriv u x` are representatives of `Lp` classes, which is harmless inside integrals.

## Mechanical warnings

The recorder attaches the `mfg.py coherence` output; I did not run it. By reading the closure (`H1`, `h1Graph`, `weakDerivGraph`, `testPairing`, `C1Test`, `H1Ambient`, `Ambient`) every definition takes arguments, so there is no `Prop`-valued constant in the closure.

## Readability and weak targets

Each hypothesis reads in standard mathematical language. The seven targets cover every assertion of the note and the `H^1` assertion of Proposition 8.1; none is a lemma standing in for a harder theorem (completeness and separability are stated for the Hilbert-norm space, not only for the equivalent `W^{1,2}`).

## Conclusion

PASS. The note, the challenge and the Lean agree with Brezis's `H^1(I)` and Proposition 8.1 for `p = 2`, on an open-set carrier that is a correct generalization. Minor: the generated block still prints "Review: approved", which will be stale after the move.

## Output of `mfg.py coherence` (attached by the recorder)

Run in this checkout at commit ce5eb35a on 2026-12-07T10:34Z.

No warning or problem names this note.

Last line: coherence: 1069 notes, 28 problems
