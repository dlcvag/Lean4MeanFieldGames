# Fidelity audit: Torus-Difference-Quotient-Criterion

Auditor: claude (the note is by codex). Fresh audit of the statement widened to `1 < p ≤ ∞` on
branch `work/P-INFTY-TORUS-DIFFERENCE-QUOTIENTS`. Nothing was compiled, and no fingerprint was
taken: the recorder takes it.

Source files. The clone has no `literature/` folder. I read the registered copies in the main
checkout, `literature/books/foundations/Brezis2011.pdf` (printed pp. 267–268, 206 and 101–102)
and `literature/books/foundations/Evans2010.pdf` (printed pp. 292–293).

## Premises, from the sources, written before reading the note or the Lean

Brezis, Proposition 9.3, printed p. 267. Standing: `Ω ⊂ ℝ^N` open, Lebesgue measure, real
functions, `p'` the conjugate exponent, `τ_h u(x) = u(x + h)`. Quantifiers: let `u ∈ L^p(Ω)`
with `1 < p ≤ ∞`. Equivalent: (i) `u ∈ W^{1,p}(Ω)`; (ii) there is `C` with
`|∫ u ∂φ/∂x_i| ≤ C ‖φ‖_{L^{p'}}` for all `φ ∈ C_c^∞(Ω)` and all `i = 1..N`; (iii) there is `C`
such that for all `ω ⊂⊂ Ω` and all `h ∈ ℝ^N` with `|h| < dist(ω, ∂Ω)`,
`‖τ_h u − u‖_{L^p(ω)} ≤ C|h|`. "Furthermore, we can take `C = ‖∇u‖_{L^p(Ω)}` in (ii) and (iii)."
If `Ω = ℝ^N`, `‖τ_h u − u‖_{L^p(ℝ^N)} ≤ |h| ‖∇u‖_{L^p(ℝ^N)}` for all `h`. The endpoint `p = ∞`
is inside the stated range. The proof of (iii) ⇒ (ii) tests against `φ`, moves the translation to
`φ`, and takes `h = t e_i`, `t → 0`, so only coordinate translations are used. (ii) ⇒ (i) refers
to Proposition 8.3 (p. 206), which extends the functional to `L^{p'}` (`p' < ∞`) and uses Riesz
representation, Theorems 4.11 and 4.14, the latter being `(L^1)^* = L^∞`.

Evans, §5.8.2, Theorem 3(ii), printed p. 292. Standing: `U ⊂ ℝ^n` open, `V ⊂⊂ U`,
`D_i^h u(x) = (u(x + h e_i) − u(x))/h`, `D^h u` the vector of these. Assume `1 < p < ∞`,
`u ∈ L^p(V)`, and a constant `C` with `‖D^h u‖_{L^p(V)} ≤ C` for all `0 < |h| < ½ dist(V, ∂U)`.
Then `u ∈ W^{1,p}(V)` with `‖Du‖_{L^p(V)} ≤ C`. "Assertion (ii) is false for `p = 1`." The proof
takes a weakly convergent subsequence of `D_i^{-h} u` and identifies the limit by the
difference-quotient integration by parts (10). The constant in the conclusion is the same `C` as
in the hypothesis and depends on nothing else. Evans excludes `p = ∞` without saying it fails.

Brezis, §4.3 C(ii), printed pp. 101–102: for `Ω ⊂ ℝ^N` measurable, a bounded sequence in
`L^∞(Ω)` has a subsequence converging weak-* in `σ(L^∞, L^1)`.

Expected torus form: `d`, `1 < p ≤ ∞`, `u ∈ L^p(𝕋^d)`, a constant `C ≥ 0` bounding the
coordinate translation differences by `C|h|`; conclusion `u ∈ W^{1,p}(𝕋^d)` with each
`‖∂_i u‖_p ≤ C`. `p = 1` must stay excluded.

## Source against note

The note states exactly this: `d ∈ ℕ` (with `d = 0`), `1 < p ≤ ∞`, normalized Haar measure,
`u ∈ L^p`, `C ≥ 0`, the bound `‖u(· + q(h e_i)) − u‖_p ≤ C|h|` for every coordinate `i` and every
real `h`, and the conclusion that some `v ∈ W^{1,p}(𝕋^d)` has value `u` and `‖∂_i v‖_p ≤ C` for
every `i`.

- Exponents. `1 < p ≤ ∞` is Brezis's range. Evans's is `1 < p < ∞`; the note says so. `p = 1`
  is excluded, as it must be (indicator of an arc on `𝕋^1` has `‖τ_h u − u‖_1 ≤ 2|h|` and is
  not in `W^{1,1}`).
- Hypothesis for all real `h`. The sources ask for small `h` only, because of the boundary. On
  the torus the two are equivalent: `τ_h u − u = Σ_{k<n} τ_{kh/n}(τ_{h/n} u − u)` and
  translations are isometries of `L^p`, so a bound for `|h| < δ` gives the same bound for all
  `h`. The stronger-looking hypothesis therefore doesn't weaken the theorem.
- Per-coordinate constant. Evans bounds the vector quotient and the vector gradient by one `C`.
  The note bounds each coordinate by `C` in hypothesis and conclusion. Each coordinate's
  conclusion uses only that coordinate's hypothesis, so this is the coordinate-wise form of
  Evans's statement and matches Brezis's (ii), which is also per coordinate. Stated in the note.
- Citations checked on the pages: Proposition 9.3 on pp. 267–268, Proposition 8.3 on p. 206
  with range `1 < p ≤ ∞`, §4.3 C(ii) on pp. 101–102, Evans Theorem 3(ii) on p. 292. All as the
  note says.

## Note against Lean

Challenge (`Challenges/AnalysisBase/Sobolev/TorusDifferenceQuotients.lean`) and solution
(`lean/AnalysisBase/Sobolev/TorusDifferenceQuotients.lean`, line 578) carry the same signature,
read side by side:

```lean
theorem torus_differenceQuotient_criterion {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (u : Lp ℝ p (torusMeasure d)) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ (i : Fin d) (h : ℝ),
      eLpNorm (fun x => u (x + torusQuotient d (h • EuclideanSpace.single i 1)) - u x)
        p (torusMeasure d) ≤ ENNReal.ofReal (C * |h|)) :
    ∃ v : Torus.W1p d p, Torus.value v = u ∧ ∀ i : Fin d, ‖Torus.gradient i v‖ ≤ C
```

This is the note's statement. `hp_top : p ≠ ⊤` is gone from both, and nothing else changed in
the challenge (`git diff origin/main...HEAD`).

The generated block of the note still prints the old signature with `hp_top`. That block is
written by the export and not by the author, and the hand-written statement, the challenge and
the Lean agree, so I don't count it against the statement; the recorder should see it refreshed
before the audit is recorded, since the fingerprint is of the refreshed note.

## Binders

| Binder or hypothesis | Classification | Remark |
|---|---|---|
| `d : ℕ` | source | Brezis's `N`, Evans's `n`. `d = 0` is allowed and is true: no hypotheses, empty gradient, the graph is everything. |
| `p : ℝ≥0∞` | source | The exponent. |
| `[Fact (1 ≤ p)]` | typing | Needed for the norm on `Lp` and for `Torus.W1p`. Implied by `hp`. |
| `hp : 1 < p` | source | Brezis `1 < p ≤ ∞`, Evans `1 < p`. Necessary: false at `p = 1`. |
| no `p ≠ ⊤` hypothesis (endpoint included) | ruled (docs/SPEC_CHANGES.md, 5 December 2026 entry; pending_decisions.md, R12; plan.md section 14, "Endpoints") | Also Brezis's own range. Proof sketch below. |
| `u : Lp ℝ p (torusMeasure d)`: the torus with normalized Haar measure in place of open `Ω ⊂ ℝ^N` | ruled (plan.md section 14, "Sobolev spaces live on ... the torus") | Change of setting from the sources. Proof sketch below. |
| `C : ℝ` | source | "there exists a constant `C`". Universally quantified here, which is the stronger form. |
| `hC : 0 ≤ C` | standing | A bound on a norm. Necessary in Lean, see "Junk values". |
| `hu` (for all `i : Fin d`, `h : ℝ`) | source | Brezis (iii) with `h = t e_i`, Evans (9), global on the torus. |
| `SmoothPeriodic.toFun` (tests in `Torus.W1p`) | ruled (plan.md section 14, "Sobolev spaces live on ... the torus") | Test functions on `ℝ^d` replacing `C_c^∞(Ω)`. |
| `SmoothPeriodic.smooth` | ruled (plan.md section 14, "Sobolev spaces live on ... the torus") | `C^∞`, as the sources' tests. |
| `SmoothPeriodic.periodic` | ruled (plan.md section 14, "Sobolev spaces live on ... the torus") | Periodicity replaces compact support. |

No row is `excess`.

## My proof sketch of the ruled generalization (torus, `1 < p ≤ ∞`)

Fix `i` and `h_n = 1/(n+1)`. Put `w_n = (τ_{h_n e_i} u − u)/h_n`, where `τ_a u = u(· + q(a))`.
Haar measure is translation invariant, so `τ_a u` is a well-defined class in `L^p` and the
hypothesis gives `‖w_n‖_p ≤ C`.

Compactness. If `1 < p < ∞`, `L^p(𝕋^d)` is reflexive, so a subsequence converges weakly to some
`g_i` with `‖g_i‖_p ≤ C` by weak lower semicontinuity of the norm. If `p = ∞`, `L^1(𝕋^d)` is
separable (the torus is a compact metric space with a finite Borel measure) and
`L^∞ = (L^1)^*`, so the closed ball of radius `C` is weak-* sequentially compact: a subsequence
has `∫ w_{n_k} ψ → ∫ g_i ψ` for every `ψ ∈ L^1`, with `‖g_i‖_∞ ≤ C`.

Identification. Let `φ` be smooth and periodic; it is bounded, so it is in `L^{p'}` and in
`L^1`. By invariance of Haar measure,
`∫ w_n φ = ∫ u(x) (φ(x − h_n e_i) − φ(x))/h_n dx`. The quotient of `φ` tends to `−∂_i φ`
uniformly, because the second derivatives of `φ` are bounded by periodicity, and `u ∈ L^1`
since the measure is finite and `p ≥ 1`. So `∫ w_n φ → −∫ u ∂_i φ`. Along the subsequence the
left side tends to `∫ g_i φ`. Hence `∫ g_i φ = −∫ u ∂_i φ` for every test `φ`: `g_i` is the
weak `i`th derivative of `u`, `g_i ∈ L^p`, and `‖g_i‖_p ≤ C`. With `v = (u, g_1, …, g_d)` this
is the conclusion. For `d = 0` there is nothing to prove.

The statement is therefore true on the whole range, including `p = ∞`. The Lean proof I read
(lines 584–657) follows this sketch: `exists_subseq_weakStar_tendsto_Linfty` at `p = ⊤`,
`exists_subseq_weakly_tendsto_lp` otherwise, and `tendsto_diffQuotLp_testPairing` for the
identification.

## Vacuity and junk values

- Not vacuous. For `d ≥ 1` a constant `u` satisfies `hu` with `C = 0`, and `u(x) = sin(2πx_1)`
  satisfies it with `C = 2π` and no smaller constant near `0`; the conclusion then has content.
  The hypothesis fails for the indicator of a half circle at every `p > 1`, so it isn't
  automatic.
- `eLpNorm … ≤ ENNReal.ofReal (C * |h|)`. `ofReal` truncates negatives to `0`, which is why
  `hC` is needed: with `C < 0` and `d ≥ 1`, a constant `u` satisfies `hu` (`0 ≤ 0`) while
  `‖∂_i v‖ ≤ C < 0` is impossible. So `hC` is a necessary hypothesis and not an unused one. With
  `C ≥ 0` the inequality is the real inequality `‖τu − u‖_p ≤ C|h|`, since the left side is
  finite.
- Representatives. `fun x => u (x + a) − u x` uses the chosen representative of `u`. Translation
  preserves Haar measure, so changing the representative on a null set changes this function on
  a null set, and `eLpNorm` is unchanged. At `p = ⊤` the seminorm is the essential supremum,
  with the same invariance. No dependence on the choice.
- `h = 0` gives `0 ≤ 0`. No division, `fderiv` or integral appears in the statement itself.
- `Torus.W1p d ⊤`. The graph is defined by pairings with exponent `conjExponent ⊤ = 1`, and
  smooth periodic tests are bounded hence in `L^1`, so at `p = ∞` membership is the genuine
  weak-derivative identity with `u, g_i ∈ L^∞` (`mem_weakGradientGraph_iff`, read). The
  definition's docstring only says "for `1 ≤ p < ∞` this is `W^{1,p}`", but nothing in the
  definition degenerates at `⊤`.
- The existential witness `v` is forced to have value `u`, and its gradient is the unique weak
  gradient, so the bound is on the weak derivative of `u` and not on some unrelated object.

## Constants and witnesses

The conclusion's constant is the hypothesis's `C`, unchanged: it doesn't depend on `d`, `p` or
`u`. This matches Evans ("with `‖Du‖_{L^p(V)} ≤ C`") coordinate by coordinate, and is consistent
with Brezis's "we can take `C = ‖∇u‖`". The witness `v` depends on `u` only.

## Definitions in the closure, readability, weak target

Read in `lean/AnalysisBase/Spec/`: `torusMeasure` (product of `AddCircle.haarAddCircle`),
`torusQuotient`, `SmoothPeriodic`, `IsPeriodic`, `partialDeriv`, `HasWeakDeriv`,
`Torus.Ambient`, `Torus.weakGradientGraph`, `Torus.W1p`, `Torus.value`, `Torus.gradient`. All
have bodies; `IsPeriodic` and `HasWeakDeriv` are `Prop`-valued with arguments. I found no `Prop`
without arguments, no `sorry`, `axiom` or `Classical.choose` in the spec files, the solution
file, `TorusLipschitz.lean` or `LinftyWeakStar.lean` (text search). `Torus-Measure` and
`Torus-Sobolev-Space` have notes. The statement is readable in standard language, and it isn't
a weak target: the hypothesis is the sources' and the conclusion carries the quantitative
bound.

## Mechanical warnings of `mfg.py coherence`

I didn't run `mfg.py coherence`; its output will be attached by the recorder. By reading, I
expect no warning of the "`Prop` with no arguments" kind, for the reason above.

## Other observations, not against the statement

- The note's generated block is stale (old signature with `hp_top`), as said above.
- Brezis p. 268 has two misprints in the proof of (i) ⇒ (iii): "This concludes the proof of
  (ii)" where (iii) is meant, and `dist(ω ∂Ω)` without its comma. I saw both on the page. They
  don't touch the statement, and `paper_registry/misprints/` has no Brezis file yet; the rule on
  misprints asks for a row.
- The note's last line, "The widened statement awaits independent audit", will be out of date
  once the panel passes.

Verdict: PASS

## Output of `mfg.py coherence` (attached by the recorder)

Run in this checkout at commit dd5d3913 on 2026-12-06T21:23Z.

No warning or problem names this note.

Last line: coherence: 1063 notes, 1 problems
