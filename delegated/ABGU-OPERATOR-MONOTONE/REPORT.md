# Report: ABGU-OPERATOR-MONOTONE

## Result
All stated results are proved; no `sorry`, no axiom, no new dependency.

Build (in `examples/AlmadehBakaryanGomesUcer2026`):
`python3 <main>/tools/mfg.py with-slot --purpose "ABGU-OPERATOR-MONOTONE" -- lake build Papers.AlmadehBakaryanGomesUcer2026.Existence.Monotone`
-> `Build completed successfully (9080 jobs).` (only deprecation warnings for
`ContinuousLinearMap.sub_apply` etc., as in the earlier packet). `mfg.py check` not run.

## Proved (`Existence/Monotone.lean`, namespace `RankingMFPChallenge.Existence`)
- `regOperator_isMonotone` (Prop. 3.14): `IsMonotoneOperator (admissibleSet T hT (ofReal q) m₀ mT)
  (regOperator H hT m₀ mT (one_lt_of_growth hg hq) ε)`, hypotheses `hH hdata hg hT hq hε`.
- `perspPart_monotone` (on M₀⁺), `rankPart_apply_sub_self` (= 0) and `rankPart_monotone` (all of W),
  `regPart_monotone` (all of W, `0 ≤ ε`).
- Helpers: `Wt_sub_ae`, `Wx_sub_ae`, `Wv_sub_ae`, `perspPart_apply`, `rankPart_apply`.

## Agreed deviation from the paper
Perspective part: pointwise `perspective_monotone_nonneg_paper` integrated over Ω, with
`j = -(w_t+φ⁰_t)`, `m = w_x+φ⁰_x+ε > 0`, instead of the Gâteaux derivative of J (owner, 19 Nov 2026,
design question 10). The identification `max (w_x+φ⁰_x) 0 = w_x+φ⁰_x` a.e. uses membership in M₀⁺
(this is the only place M₀⁺ is used; ranking and regularizing parts hold on all of W, the
operator as a whole is not claimed monotone outside M₀⁺). Ranking and regularizing parts follow the
paper (`RectW1p0.integral_derivSnd_mul_value_eq_zero` needs `2 ≤ q`, from `two_le_of_growth`;
`RectW1p0.isMonotoneOperator_regularizer`).

## For later packets
`regOperator_isMonotone` plugs directly into `exists_strong_vi_regularized` (hypothesis
`hA_mono` with `K = admissibleSet ...`). `perspPart_apply`, `rankPart_apply` give integral formulas
for any `w`, `ζ`. Nothing left unproved.
