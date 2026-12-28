# Fidelity comparison: Interval-Neumann-Homogeneous-Solution

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is Brezis's Proposition 8.17 apart from its final `C^2` clause, which the note says is in `Interval-Neumann-Classical-Regularity`. For every `f ∈ L^2(0,1)` there is `u ∈ H^2(0,1)` with `u'(0) = u'(1) = 0` on the continuous representative of `u'`, `−u'' + u = f` a.e., the weak equation (22) for all `v ∈ H^1`, and the energy minimization over `H^1`. Uniqueness holds in that `H^2` class. No `excess` hypothesis.

## Source premises (read before the Lean)

Brezis 2011, `literature/books/foundations/Brezis2011.pdf`, §8.4, Example 3, printed p. 225.

- Problem (21): `−u'' + u = f` on `I = (0,1)`, `u'(0) = u'(1) = 0`.
- Proposition 8.17: given `f ∈ L^2(I)`, there is a unique `u ∈ H^2(I)` satisfying (21), and `u` is obtained by `min_{v ∈ H^1} ½∫(v'^2 + v^2) − ∫fv`. If in addition `f ∈ C(Ī)`, then `u ∈ C^2(Ī)`.
- Footnote 13: `u ∈ H^2 ⇒ u ∈ C^1(Ī)`, so `u'(0)`, `u'(1)` make sense.
- (22): `∫ u'v' + ∫ uv = ∫ fv` for all `v ∈ H^1(I)`.
- `H^1`, `H^2` are defined with weak derivatives tested against `C^1_c(I)`.

## Note against source

States existence with `u, u', u''` (`H^2` inline), Neumann conditions on the continuous representative of `u'`, the a.e. equation, (22) and the minimization over `H^1`, and uniqueness. The `C^2` clause is delegated to the classical-regularity note, which states it. Nothing lost.

## Lean against note

Challenge `Challenges.PDEBase.Elliptic.IntervalSturmLiouville` and `lean/PDEBase/Elliptic/IntervalSturmLiouville.lean` line 1237 have identical signatures.

- `u, u', u'' ∈ L^2`, with `u'` the weak derivative of `u` and `u''` that of `u'` (tests in `C^1_c((0,1))`, `tsupport ⊆ Ioo 0 1`), is `u ∈ H^2`. Requiring `u, u'` continuous on `[0,1]` picks the representatives, which always exist, so nothing is restricted. `u' 0 = 0`, `u' 1 = 0` on the continuous representative are footnote 13's reading.
- Test pairs in (22) and the energy clause: `v, v' ∈ L^2` with the weak-derivative identity is exactly `H^1`, with no boundary constraint, as Neumann requires. No point values of `v` are used, so no continuity is needed.
- Uniqueness: any `H^2` triple with the Neumann conditions and the a.e. equation agrees with `u` and `u'` on `[0,1]` and with `u''` a.e. That is uniqueness in `H^2`, and the continuous representatives make pointwise equality meaningful.
- All integrands are products or squares of `L^2(0,1)` functions: no junk integrals.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `f`, `hf : MemLp f 2 (volume.restrict (Ioo 0 1))` | source | `f ∈ L^2(I)` |
| `u, u', u''` (existential) with continuity of `u, u'`, `L^2` memberships and the two weak-derivative identities | source | `u ∈ H^2(I)` |
| `u' 0 = 0`, `u' 1 = 0` | source | (21), footnote 13 |
| `−u'' + u = f` a.e. on `(0,1)` | source | (21) |
| test pairs `v, v'` (`L^2`, weak derivative) | source | `v ∈ H^1(I)` |
| weak equation, energy inequality | source | (22) and the minimization |
| uniqueness triples `v, v', v''` with the same conditions | source | uniqueness in `H^2` |
| `φ` (`ContDiff ℝ 1`, `HasCompactSupport`, `tsupport ⊆ Ioo 0 1`) | source | `C^1_c(I)` |

## Constants and witnesses

Witnesses `u, u', u''` depend only on `f`. No constants.

## Vacuity

Satisfiable (`f ≡ 0`, all zero). The only division is `1/2`. No `Classical.choose`, no project definitions.
