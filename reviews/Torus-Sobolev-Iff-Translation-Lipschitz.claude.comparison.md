# Fidelity audit: Torus-Sobolev-Iff-Translation-Lipschitz

Auditor: claude (the note is by codex). Fresh audit of the statement widened to `1 < p ≤ ∞` on
branch `work/P-INFTY-TORUS-DIFFERENCE-QUOTIENTS`. Nothing was compiled, and no fingerprint was
taken: the recorder takes it.

Source files. The clone has no `literature/` folder. I read the registered copies in the main
checkout, `literature/books/foundations/Brezis2011.pdf` (printed pp. 267–268, 206 and 101–102)
and `literature/books/foundations/Evans2010.pdf` (printed pp. 292–293).

## Premises, from the sources, written before reading the note or the Lean

Brezis, Proposition 9.3, printed p. 267. Standing: `Ω ⊂ ℝ^N` open, Lebesgue measure, real
functions, `τ_h u(x) = u(x + h)`, `|h|` the Euclidean norm. Let `u ∈ L^p(Ω)` with
`1 < p ≤ ∞`. Equivalent: (i) `u ∈ W^{1,p}(Ω)`; (ii) a dual bound on `∫ u ∂φ/∂x_i`; (iii) there
exists a constant `C` such that for all `ω ⊂⊂ Ω` and all `h ∈ ℝ^N` with `|h| < dist(ω, ∂Ω)`,
`‖τ_h u − u‖_{L^p(ω)} ≤ C|h|`. One `C` for all `ω` and `h`. "We can take `C = ‖∇u‖_{L^p(Ω)}`."
If `Ω = ℝ^N`: `‖τ_h u − u‖_{L^p(ℝ^N)} ≤ |h| ‖∇u‖_{L^p(ℝ^N)}`, for all `h`. Proof of (i) ⇒ (iii),
p. 268: for smooth `u` and `1 ≤ p < ∞` integrate `h·∇u(x + th)` over `t ∈ [0,1]`, then
density; "when `p = ∞`, apply the above (for `p < ∞`) and let `p → ∞`". (iii) ⇒ (ii) by testing
with `h = t e_i`; (ii) ⇒ (i) as in Proposition 8.3 (p. 206, range `1 < p ≤ ∞`, Riesz
representation including `(L^1)^* = L^∞`).

Evans, §5.8.2, Theorem 3, printed p. 292. (i): `1 ≤ p < ∞`, `u ∈ W^{1,p}(U)`, then for each
`V ⊂⊂ U`, `‖D^h u‖_{L^p(V)} ≤ C ‖Du‖_{L^p(U)}` for `0 < |h| < ½ dist(V, ∂U)`. (ii):
`1 < p < ∞`, `u ∈ L^p(V)`, `‖D^h u‖_{L^p(V)} ≤ C` for those `h`, then `u ∈ W^{1,p}(V)`. False
for `p = 1`. Coordinate difference quotients only, finite exponents only.

Expected torus form: `d`, `1 < p ≤ ∞`, `u ∈ L^p(𝕋^d)`; `u ∈ W^{1,p}(𝕋^d)` if and only if there
is `C` with `‖τ_h u − u‖_p ≤ C|h|` for all `h ∈ ℝ^d`, `|h|` Euclidean. `p = 1` excluded.

## Source against note

The note states: `d ∈ ℕ` (with `d = 0`), `1 < p ≤ ∞`, normalized Haar measure, `u ∈ L^p`; there
is `v ∈ W^{1,p}(𝕋^d)` with value `u` if and only if there is `C ≥ 0` such that for all
`h ∈ ℝ^d`, `‖u(· + q(h)) − u‖_p ≤ C ‖h‖_2`.

- This is Brezis (i) ⇔ (iii) with the same exponent range. The quantifier order
  `∃ C, ∀ h` is Brezis's; one constant serves every `h`.
- No `ω` and no restriction on `|h|`: the torus has no boundary, so `ω = Ω` and every `h` is
  admissible, as in Brezis's case `Ω = ℝ^N`. Asking for all `h` rather than small `h` is
  equivalent on the torus by telescoping
  (`τ_h u − u = Σ_{k<n} τ_{kh/n}(τ_{h/n} u − u)` and translations are `L^p` isometries), so
  neither direction is weakened.
- The note claims existence of `C` only, with no formula. Brezis's "we can take `C = ‖∇u‖`" is
  not claimed and not needed for the equivalence. The note says this.
- Evans is cited as a finite-exponent comparison only, correctly: (i) `1 ≤ p < ∞`, (ii)
  `1 < p < ∞`.
- Citations checked on the pages: Proposition 9.3 on pp. 267–268, including the unnumbered
  global estimate for `Ω = ℝ^N`; Proposition 8.3 on p. 206; §4.3 C(ii) on pp. 101–102. The
  note's account of how Brezis treats `p = ∞` (limit `p → ∞` for the estimate, dual
  representation for membership) is what the pages say.

## Note against Lean

Challenge (`Challenges/AnalysisBase/Sobolev/TorusDifferenceQuotients.lean`) and solution
(`lean/AnalysisBase/Sobolev/TorusDifferenceQuotients.lean`, line 823) carry the same signature:

```lean
theorem torus_sobolev_iff_translation_lipschitz {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (u : Lp ℝ p (torusMeasure d)) :
    (∃ v : Torus.W1p d p, Torus.value v = u) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ h : EuclideanSpace ℝ (Fin d),
        eLpNorm (fun x => u (x + torusQuotient d h) - u x) p (torusMeasure d) ≤
          ENNReal.ofReal (C * ‖h‖)
```

This is the note's statement. `‖h‖` on `EuclideanSpace ℝ (Fin d)` is the Euclidean norm, as the
note's `‖h‖_2`. `hp_top : p ≠ ⊤` is gone from both files, and nothing else changed in the
challenge (`git diff origin/main...HEAD`).

The generated block of the note still prints the old signature with `hp_top`. That block is
written by the export, and the hand-written statement, the challenge and the Lean agree, so I
don't count it against the statement; the recorder should see it refreshed before recording,
since the fingerprint is of the refreshed note.

## Binders

| Binder or hypothesis | Classification | Remark |
|---|---|---|
| `d : ℕ` | source | Brezis's `N`. `d = 0` is allowed and true: both sides hold. |
| `p : ℝ≥0∞` | source | The exponent. |
| `[Fact (1 ≤ p)]` | typing | Needed for the norm on `Lp` and for `Torus.W1p`. Implied by `hp`. |
| `hp : 1 < p` | source | Brezis `1 < p ≤ ∞`. Necessary: the reverse implication fails at `p = 1`. |
| no `p ≠ ⊤` hypothesis (endpoint included) | ruled (docs/SPEC_CHANGES.md, 5 December 2026 entry; pending_decisions.md, R12; plan.md section 14, "Endpoints") | Also Brezis's own range. Proof sketch below. |
| `u : Lp ℝ p (torusMeasure d)`: the torus with normalized Haar measure in place of open `Ω ⊂ ℝ^N` | ruled (plan.md section 14, "Sobolev spaces live on ... the torus") | Change of setting from the source. Proof sketch below. |
| `v : Torus.W1p d p` with `Torus.value v = u` (left side) | source | Brezis (i), `u ∈ W^{1,p}`, written as existence of a graph element over `u`. |
| `C : ℝ` (right side, existential) | source | "there exists a constant `C`". |
| `0 ≤ C` (right side) | standing | A bound on a norm. Harmless and needed with `ofReal`, see "Junk values". |
| `h : EuclideanSpace ℝ (Fin d)` (right side, universal) | source | Brezis's `h ∈ ℝ^N`, unrestricted as for `Ω = ℝ^N`. |
| `SmoothPeriodic.toFun` (tests in `Torus.W1p`) | ruled (plan.md section 14, "Sobolev spaces live on ... the torus") | Test functions on `ℝ^d` replacing `C_c^∞(Ω)`. |
| `SmoothPeriodic.smooth` | ruled (plan.md section 14, "Sobolev spaces live on ... the torus") | `C^∞`, as the source's tests. |
| `SmoothPeriodic.periodic` | ruled (plan.md section 14, "Sobolev spaces live on ... the torus") | Periodicity replaces compact support. |

No row is `excess`.

## My proof sketch of the ruled generalization (torus, `1 < p ≤ ∞`)

Write `τ_a u = u(· + q(a))`; Haar measure is translation invariant, so `τ_a` is an isometry of
`L^p` and is well defined on classes.

Forward, `1 < p < ∞`. Let `u ∈ W^{1,p}(𝕋^d)`. Mollify periodically: `u_ε = ρ_ε * u` is smooth
and periodic, `u_ε → u` and `∂_i u_ε = ρ_ε * ∂_i u → ∂_i u` in `L^p`. For smooth periodic `w`,
`w(x + h) − w(x) = ∫_0^1 h·∇w(x + th) dt`, so by Minkowski's integral inequality and invariance
`‖τ_h w − w‖_p ≤ |h| ‖ |∇w| ‖_p ≤ |h| Σ_i ‖∂_i w‖_p`. Pass to the limit `ε → 0` on both sides.
So `C = Σ_i ‖∂_i u‖_p` works.

Forward, `p = ∞`. Let `u ∈ W^{1,∞}(𝕋^d)`. The measure is a probability measure, so
`u ∈ W^{1,r}` for every finite `r`, with `‖∂_i u‖_r ≤ ‖∂_i u‖_∞`. The finite case gives
`‖τ_h u − u‖_r ≤ |h| Σ_i ‖∂_i u‖_∞` for every finite `r`, and
`‖f‖_∞ = lim_{r→∞} ‖f‖_r` on a probability space. So `‖τ_h u − u‖_∞ ≤ |h| Σ_i ‖∂_i u‖_∞`. This
is Brezis's own route ("let `p → ∞`"). Lean's constant `d · Σ_i ‖∂_i v‖` is larger, which is
fine since only existence is claimed.

Reverse, `1 < p ≤ ∞`. Given `C ≥ 0` with the bound for all `h`, take `h = t e_i`, `|t e_i| = |t|`:
`‖τ_{t e_i} u − u‖_p ≤ C|t|`. The quotients `w_n = (τ_{e_i/n} u − u)·n` are bounded by `C` in
`L^p`. For `p < ∞` use reflexivity; for `p = ∞` use that `L^∞ = (L^1)^*` with `L^1(𝕋^d)`
separable, so bounded sequences have weak-* convergent subsequences. Let `g_i` be a limit. For
smooth periodic `φ` (bounded, so in `L^{p'}` and `L^1`), invariance gives
`∫ w_n φ = ∫ u (φ(· − e_i/n) − φ)·n → −∫ u ∂_i φ`, since the quotient of `φ` converges uniformly
and `u ∈ L^1`. Hence `∫ g_i φ = −∫ u ∂_i φ`: `g_i ∈ L^p` is the weak derivative, and
`(u, g) ∈ W^{1,p}(𝕋^d)`.

`d = 0`: the left side holds (no derivative conditions) and the right holds with `C = 0`
(`h = 0` is the only vector).

The equivalence is therefore true on the whole range, including `p = ∞`. The Lean proof I read
(lines 829–877) uses `norm_torusTranslate_value_sub_le_top` for the forward endpoint (a
Lipschitz-representative route, in `TorusLipschitz.lean`, whose statement I read) and the
criterion `torus_differenceQuotient_criterion` for the reverse.

## Vacuity and junk values

- Neither side is always true or always false for `d ≥ 1`. Constants and `sin(2πx_1)` satisfy
  both. The indicator `u` of the half circle `[0, ½)` on `𝕋^1` is in `L^∞`, has
  `‖τ_h u − u‖_∞ = 1` for small `h ≠ 0`, so the right side fails, and `u` has no weak derivative
  in `L^∞` (its derivative is a difference of point masses), so the left fails. For finite
  `p > 1` the same `u` has `‖τ_h u − u‖_p = (2|h|)^{1/p}`, not `O(|h|)`. So the equivalence has
  content at every exponent in range.
- `p = 1` is correctly excluded: the same indicator has `‖τ_h u − u‖_1 = 2|h|` and is not in
  `W^{1,1}`.
- `ENNReal.ofReal (C * ‖h‖)` truncates negatives, and the explicit `0 ≤ C` prevents a negative
  `C` from being offered. Without it the right side would not become easier to satisfy in a way
  that breaks the theorem (a negative `C` forces `τ_h u = u` for all `h`, hence `u` constant,
  which is in `W^{1,p}`), so the conjunct is a faithful convention and not a hidden weakening.
  With `C ≥ 0` the inequality is the real inequality `‖τ_h u − u‖_p ≤ C‖h‖`, since the left
  side is finite.
- Representatives. `fun x => u (x + a) − u x` uses the chosen representative; translation
  preserves Haar measure, so the choice changes the function on a null set only and `eLpNorm`,
  including the essential supremum at `p = ⊤`, is unchanged.
- No division, `fderiv` or integral appears in the statement.
- `Torus.W1p d ⊤` is the genuine weak-derivative graph at `p = ∞`: the tests are paired at
  exponent `conjExponent ⊤ = 1`, and smooth periodic tests are integrable
  (`mem_weakGradientGraph_iff`, read). The left side is thus "`u` has weak partial derivatives
  in `L^∞`", which is Brezis's (i).

## Constants and witnesses

`C` is existential and may depend on `u`, `d` and `p`; Brezis's `C` likewise depends on `u`
(through `‖∇u‖`). No uniformity is claimed, which matches the source. `v` depends on `u` only,
and is unique because the weak gradient is.

## Definitions in the closure, readability, weak target

Read in `lean/AnalysisBase/Spec/`: `torusMeasure`, `torusQuotient`, `SmoothPeriodic`,
`IsPeriodic`, `partialDeriv`, `HasWeakDeriv`, `Torus.Ambient`, `Torus.weakGradientGraph`,
`Torus.W1p`, `Torus.value`. All have bodies; `IsPeriodic` and `HasWeakDeriv` are `Prop`-valued
with arguments. I found no `Prop` without arguments, no `sorry`, `axiom` or `Classical.choose`
in the spec files, the solution file, `TorusLipschitz.lean` or `LinftyWeakStar.lean` (text
search). `Torus-Measure` and `Torus-Sobolev-Space` have notes. The statement reads as standard
mathematics and is the full equivalence, not a weakened target.

## Mechanical warnings of `mfg.py coherence`

I didn't run `mfg.py coherence`; its output will be attached by the recorder. By reading, I
expect no warning of the "`Prop` with no arguments" kind, for the reason above.

## Other observations, not against the statement

- The note's generated block is stale (old signature with `hp_top`), as said above.
- The note's proof idea says "both cases allow `C = d Σ_i ‖∂_i v‖_{L^p}`". That is what the
  Lean uses and is true; the sharper `Σ_i ‖∂_i v‖_p` of my sketch is not claimed anywhere.
- Brezis p. 268 has two misprints in the proof of (i) ⇒ (iii): "This concludes the proof of
  (ii)" where (iii) is meant, and `dist(ω ∂Ω)` without its comma. I saw both on the page. They
  don't touch the statement, and `paper_registry/misprints/` has no Brezis file yet; the rule on
  misprints asks for a row.
- The note's last line, "The widened statement awaits independent audit", will be out of date
  once the panel passes.

Verdict: PASS

## Output of `mfg.py coherence` (attached by the recorder)

Run in this checkout at commit bef195aa on 2026-12-06T21:23Z.

No warning or problem names this note.

Last line: coherence: 1063 notes, 0 problems
