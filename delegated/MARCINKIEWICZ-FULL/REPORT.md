# MARCINKIEWICZ-FULL implementation report

Implemented on `work/MARCINKIEWICZ-FULL`. Only the four permitted Lean files and this report
have been changed.

## Proof status

All three targets are implemented and compile with their exact challenge signatures:

- `marcinkiewicz_interpolation_theorem`, including all four endpoint clauses;
- `marcinkiewicz_interpolation_bound`, with the printed finite-output constant;
- `marcinkiewicz_interpolation_bound_top`, without positive homogeneity.

The original complete challenge configuration reports PASS for all three targets. No
mathematical target remains open. These are implementation and challenge checks, not
independent approval audits.

No challenge statement, hypothesis, definition, or source file outside the allowed files was
changed. No admitted proof or new axiom is used.

## Following Folland

The printed formulas were checked visually in the supplied PDF: printed pp. 198–199 and
203–205. The proof uses Folland's clipped decomposition, not an indicator cutoff:
`hA` has norm `min ‖f‖ A`, and `gA = f - hA` has norm `max (‖f‖ - A) 0`.
The exact distribution identities, both estimates (6.29), layer cake (6.30), and the subadditive
distribution estimate (6.31) are separate lemmas.

Minkowski is applied to two real height variables with restricted Lebesgue measure. Thus no
σ-finiteness assumption on either original measure space is introduced. The two possible
orders of the finite output exponents are handled by the integrals over `(0, c)` and `(c, ∞)`.
The functions used to split the layer-cake integral need not be jointly measurable in the
original input space and height: measurability of the low-part norm follows from its
monotonicity in the clipping height.

The finite-input normalization explicitly handles `eLpNorm f p μ = 0` first. Such an input
belongs to either endpoint space with norm zero, and the finite-output endpoint weak bound
forces `T f = 0` almost everywhere. This does not assume that `T` respects almost-everywhere
equality. Positive homogeneity is used only for the subsequent normalization step. Case I
needs no homogeneity.

Cases II and III use the sharp estimates
`‖gA‖_r^r ≤ (r/p) A^(r-p) ‖f‖_p^p` and
`‖hA‖_r^r ≤ (r/p) A^(r-p) ‖f‖_p^p` in their respective ranges.
The normalized threshold is `A = (α/d)^σ`, where
`d = C∞ (p∞/p)^(1/p∞)` and `σ = p∞/(p∞-p)`.
The weighted change of height variable contributes precisely `d^(q-qfinite)`. For a general
positive input norm `N`, normalization followed by homogeneity restores the printed choice
`d_f = d N^(p/p∞) = C∞ (p∞ N^p/p)^(1/p∞)`.

For equal finite input exponents, the proof splits the layer-cake integral at height one, as in
Exercise 42. It retains the factor two from the scaled layer-cake identity and bounds
`λ_f(2α)` by `λ_f(α)`. It therefore obtains the requested constant directly, without first
isolating the sharper unscaled intermediate constant. This changes no hypothesis or conclusion
and uses the same two weak tail integrals.

## Constants and hand-checked endpoint behavior

Write `p = p(t)` and `q = q(t)` for the harmonic interpolants. The formulas used for the
estimates and the theorem's `B t` are:

1. Finite `q0,q1`:
   `B = 2 [q Σ_j Cj^qj (pj/p)^(qj/pj) / |q-qj|]^(1/q)`.
2. Case I, `p1=q1=∞`:
   `B = 2 [q C0^q0 C1^(q-q0) (p0/p)^(q0/p0)/(q-q0)]^(1/q)`.
   The opposite infinite-input endpoint is obtained by swapping indices and replacing `t`
   by `1-t`.
3. Finite input endpoints and `q1=∞`:
   `B = 2 [q C0^q0 C1^(q-q0) (p0/p)^(q0/p0)
   (p1/p)^((q-q0)/p1)/(q-q0)]^(1/q)`.
   This same expression covers either input ordering and equal input exponents. The case
   `q0=∞` is its index-swapped expression.

In Lean, `p(t)` and `q(t)` are defined as the inverses of the weighted inverse exponents.
`B t` is `Real.toNNReal` of the applicable formula, selected solely from the endpoint data.
On `(0,1)` the formulas are positive, so this conversion does not alter them. Values outside
that interval are immaterial to the contract. The choice precedes all measure spaces and
operators.

The following limits were checked by hand before formalizing the endpoint bounds and were
checked again independently within the author team:

- In the finite-output case, `B |p-pj|` tends to zero when `qj>1`, and is identically zero
  when the input endpoints coincide. If `q0=p0=1`, its limit at zero is
  `2 C0 (1-1/p1)/(1-1/q1)`; the other endpoint is symmetric.
- In Case I, `B` tends to `2 C1` at the infinite endpoint. At the finite endpoint,
  `B |p-p0|` tends to zero for `q0>1`, and to `2 C0` for `p0=q0=1`.
- With finite input endpoints and `q1=∞`, the constant equals
  `2 t^(-(1-t)/q0) C0^(1-t) C1^t
  (p0/p)^((1-t)/p0) (p1/p)^(t/p1)`.
  It tends to `2 C1` as `t→1`. At zero the finite-endpoint product tends to zero if
  `q0>1`, and otherwise to `2 C0 |1-1/p1|`. The `q0=∞` case is symmetric.
- Equal input exponents give zero endpoint products exactly, including one infinite output
  exponent.

The formal endpoint proofs use explicit upper bounds rather than proving these exact limits.
For finite inputs, a data-dependent `K/[t(1-t)]` bound suffices. For Case I, the bound is
`2 max(C0,C1)/t`, which is bounded near one. These are estimates on the stated constants,
not changes to either explicit-constant challenge.

## Reuse and source issues

The scaled layer-cake lemma and distribution arguments adapt private helpers of
`AnalysisBase.Lp.Marcinkiewicz`. The power integral over a bounded interval adapts the private
helper of `MarcinkiewiczTop`. The proof calls the existing public layer-cake theorem and
`lintegral_Lp_lintegral_le` in `MinkowskiIntegral`, and otherwise uses Mathlib APIs.
No Mathlib or TauCeti proof was copied, and no TauCeti module is imported.

The task names `origin/rulings/r2-marcinkiewicz`, but that ref is absent from this clone:
`git diff main origin/rulings/r2-marcinkiewicz -- lean/AnalysisBase/Lp/` reports a bad revision,
and the branch inventory confirms its absence. It was not fetched, merged, or cherry-picked.
The available earlier modules were used instead.

No source misprint or counterexample has been found. The extra formal details concern
measurability, zero norms, equality of actual decomposed functions, and endpoint bookkeeping;
no additional mathematical hypothesis is required.

## Validation and delivery

All builds were invoked through `python3 tools/mfg.py with-slot --purpose MARCINKIEWICZ-FULL`.
The wrapper reports that the sandbox cannot access the shared `build.lock` and then proceeds.
Local build/check commands were serialized; machine-wide lock acquisition was not confirmed.
`seed-build` initialized this clone from the main checkout's compiled artifacts.

The final combined build completed successfully (9062 jobs):

```text
lake build AnalysisBase.Lp.MarcinkiewiczFull Challenges.AnalysisBase.Lp.MarcinkiewiczFull \
  check_challenge check_axioms
```

The original, unmodified challenge configuration was checked with
`lake exe check_challenge Challenges/AnalysisBase/Lp/MarcinkiewiczFull.json`:

```text
PASS AnalysisBase.Lp.marcinkiewicz_interpolation_theorem
PASS AnalysisBase.Lp.marcinkiewicz_interpolation_bound
PASS AnalysisBase.Lp.marcinkiewicz_interpolation_bound_top
```

`python3 tools/mfg.py preflight` reports no problems. All four Lean files are below 1000 lines
(835, 907, 951, and 992 respectively for Full, Truncation, Finite, and Endpoint), with no line
above 100 columns. A text scan found none of the prohibited proof constructs. Git status shows
only the five permitted files.

`lake exe check_axioms AnalysisBase.Lp.MarcinkiewiczFull` reports
`check_axioms: OK (232 declarations)`. Only the permitted axioms are used.

All requested proof and validation work is complete. There is no unresolved mathematical
obstruction or known uncertainty. The sandbox blocked `git add` because it could not create
`.git/index.lock` (`Operation not permitted`), so all five files are left uncommitted on
`work/MARCINKIEWICZ-FULL`, as the task permits. Nothing has been pushed or landed.

Suggested commit when the owner records the work:

```text
feat(lp): prove full Marcinkiewicz interpolation theorem

Agent: codex
```
