# Report: ABGU-OPERATOR-DEFINITION

## Result
Everything stated in `PROPOSAL.md` is defined and proved. No `sorry`, no axiom, no new dependency.

Build (in `examples/AlmadehBakaryanGomesUcer2026`):
`python3 <main>/tools/mfg.py with-slot --purpose "ABGU-OPERATOR-DEFINITION" -- lake build Papers.AlmadehBakaryanGomesUcer2026.Existence.OperatorBounds`
-> `Build completed successfully (9079 jobs).` Only linter warnings (deprecated `dif_pos`,
`ContinuousLinearMap.add_apply`/`smul_apply`, unused section variables). Three docstring lines were
re-wrapped (to 100 columns) after that build; no code changed. `mfg.py preflight`: no problems.
`mfg.py check` was not run (it rebuilds everything).

## Definitions (`Existence/Operator.lean`, namespace `RankingMFPChallenge.Existence`)
`Ftj`, `Ftm` (paper `par. der. F`), `projX`, `Gj`, `Gm`, `lpDual`, `lpDualOr`, `Wv`, `Wt`, `Wx`
(abbrevs: representatives of `w, w_t, w_x`), `perspPart`, `rankPart`, `regPart`, `regOperator`,
`regOperator_eq`, `lpDual_apply`, `lpDualOr_of_memLp`.

## Proved (`Existence/OperatorBounds.lean`)
Real lemmas: `rpow_le_one_add_rpow`, `rpow_add_le`, `rpow_sub_one_mul_self`, `abs_neg_sub`,
`abs_le_abs_of_mem_uIcc`, `rpow_bound`, `mul_conj_le`, `conj_le_self`.
Remark 3.9: `abs_lagrangian_sub_le`, `exists_bound_lagrangian_zero`, `abs_lagrangian_le`
(`|L| <= C|v|^l + C`, by the mean value inequality on `[0,v]` and Assumption 3, as the task said).
`abs_Fj_le`, `abs_Fm_le`, `Gj_eq`, `Gm_eq`, `abs_Gj_le`, `abs_Gm_le`.
Measurability: `continuousOn_Gj/Gm`, `continuous_Gj_v/Gm_v`, `aestronglyMeasurable_Gj/Gm`
(through `AnalysisBase.Lp.aestronglyMeasurable_nemytskii`).
Integrability: `memLp_Gj`, `memLp_Gm`, `memLp_rank`, `integrable_Gj_mul`, `integrable_Gm_mul`,
`integrable_rank_mul`.
Young: `abs_integral_mul_le`, then the paper's two bounds `bound_Ftj`, `bound_Ftm`.
Proposition 3.13: `regOperator_apply` (A_eps w is the functional of `reg. operator`, all three
integrals absolutely convergent, for every `w : W`); `Gj_ae_eq_Ftj`, `Gm_ae_eq_Ftm`,
`regOperator_apply_of_mem` (the paper's formula with `F~_j(t,x,w_t,w_x+eps)` for `w in M0+`).

## What later packets can use
- `regOperator H hT m0 mT hq eps : W hT (ENNReal.ofReal q) -> StrongDual ℝ (W hT (ENNReal.ofReal q))`
  with `hq : 1 < q` (from `one_lt_of_growth hg hq'`, `hq' : hg.l + 1 <= q`): this is the total map `A`
  of `AnalysisBase.Monotone.exists_strong_vi`, with `K = admissibleSet T hT (ofReal q) m0 mT`.
  Definitions need no paper hypothesis.
- `regOperator_eq` splits it as `perspPart + rankPart + regPart`; `regPart = eps • RectW1p0.regularizer`
  so monotone/coercive/hemicontinuous of `regPart` come from
  `RectW1p0.isMonotoneOperator_regularizer` etc.
- `regOperator_apply` / `regOperator_apply_of_mem` give the integral formula (with `Gj`, `Gm`,
  or `Ftj`, `Ftm` on `M0+`), `Wt Wx Wv` are the `Lp` representatives (abbrevs of the library coercions).
- Pointwise bounds `abs_Gj_le`, `abs_Gm_le`, `memLp_Gj/Gm`, measurability and continuity lemmas
  (`continuousOn_Gj`, `continuous_Gj_v`, ...) for the continuity/hemicontinuity packet
  (`AnalysisBase.Lp.tendsto_nemytskii` needs exactly these Caratheodory facts and the growth bound).
- `Gj_eq`, `Gm_eq`: `Gj = -(Fj H z.2 (-a - phi0_t) (max (b + phi0_x) 0 + eps))`, `Gm = Fm ...`;
  `perspective_monotone_nonneg_paper` (Perspective.lean) applies directly to these.

## Deviations / choices (please confirm)
1. **Extension outside `M0+`** (the open question): the density argument is
   `max (w_x + phi0_x) 0 + eps` (`projX`), not `w_x + eps`. On `M0+` it is the paper's operator
   (a.e. equal, `regOperator_apply_of_mem`); on all of `W` the density is `>= eps`, so `A_eps` is a
   bounded functional everywhere and the bounds hold for all `w`. Hemicontinuity on the convex set
   `M0+` is unaffected (the segment stays in `M0+`). The alternative "0 outside `M0+`" was not built.
2. `regOperator` is defined with `lpDualOr` (a `dite`: `0` if the coefficient is not in `L^{q'}`),
   so definitions need no hypotheses; the theorems show the fallback is never used. The alternative
   was to carry `hH hdata hg hq` into the definition.
3. `q : ℝ` (as the library regularizer: space exponent `ENNReal.ofReal q`), not `q : ℝ≥0∞`, with
   `[Fact (1 ≤ ENNReal.ofReal q)]`; this is what `RectW1p0.regularizer` and `exists_strong_vi_regularizer`
   need. `eps < 1` of the paper is not needed; only `eps > 0`.
4. The paper's bound with `C(eps)` and `C` is stated as `∃ C₁ C₂ ≥ 0` independent of `w, ζ`
   (they depend on `eps, c, l, q, mu(Omega)`); the factor `1/q'` of Young is absorbed in the constants,
   as in the paper.
5. The paper writes `|F~_j| <= c|(w_t+phi_t)/(w_x+phi_x+eps)|^(l-1) + c <= C(eps)|w_t+phi_t|^(l-1) + c`;
   the Lean does the same (`abs_Gj_le`, with `C(eps) = c/eps^(l-1)`).

## Findings
- `Spec/` did not block anything. `HypothesisLGrowth` with `x in [0,1]` is enough; `L(x,0)` bounded is
  from `contDiffOn_lagrangian`.
- `lpDual` (integration against an `L^{q'}` function as an element of `(L^q)'`) is reusable math in the
  same style as `AnalysisBase.Lp.dualityMap`; it is a few lines here but belongs in the library.
- Elaboration trap: `exact hF.comp hmap hmaps` against an expected function type times out for `Fm`
  (higher-order unification); the proofs bind the term with `have` first.
