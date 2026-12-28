# ABGU-MINTY: report

Proposition 3.22 (`existence of psi`) is stated and proved in
`Existence/Minty.lean` (`minty_inequality`) with the limits of the terms in
`Existence/MintyLimits.lean`. Both build; no `sorry`, no new axioms, no `maxHeartbeats`.

## Reused
Monotonicity (`regOperator_isMonotone`), `regOperator_apply_of_mem`, `Wt_sub_ae`, `SPlus.toW`,
`contDiffOn_Fj/Fm`, `traceTemp_traces_zero`, `traceLat_intervalIntegrable`, and the library's
`tendsto_integral_mul_deriv_t/x_of_zero_trace` (the pieces of `lem:limit_bv`), used with the given
trace data directly (so `rectangle_bv_traces_unique` was not needed).
`AnalysisBase/Monotone/VanishingRegularization.lean` was not used: it is abstract, while the
paper's argument is a direct limit of each term.

## Deviations from or gaps in the paper's argument
* The VI along the sequence is a hypothesis `hvi`, in the form of `exists_compactness_limit`
  (the bundle does not carry it). `hκ : 1 < κ` is a hypothesis (for `traceTemp_traces_zero`).
* Step 6 (`ε`-terms): the paper's argument works with `RectW1p0.regularizer`; it needs only that
  `ψ_k, ψ_{k,t}, ψ_{k,x}` are bounded in `L¹` (`L.Wv_le`, `Wt_le`, `Wx_le`) and that
  `|u|^{q-2} u` is continuous for `u = η̃, η̃_t, η̃_x`. The paper says "bounded in total variation";
  the `L¹` bounds of the derivatives are what is used. `q ≥ 2` (`two_le_of_growth`) is used.
* Step 3: the lib limit lemma needs only continuous coefficients (no `C¹`), so no obstruction.
  Uniform continuity is used on `Ω̄ × [0,1]` (equivalent to the paper's compact set
  `eq:compact-set`).
* The statement has `F̃_m(t,0,0,η̃_x) = L(0,0)` and `F̃_m(t,1,0,η̃_x) = L(1,0)` substituted
  (via `Fm_zero_j` and `partialT φ⁰ = 0` on the sides), and `∫ F̃_m dD_xψ`, `∫ (η̃+φ⁰) dD_xψ`
  split (integrability w.r.t. the Jordan parts comes from the library lemma applied to constant
  sequences).
* The traces `φL, φR` here are those of `ψ = L.lim` (the final packet must pass to `φ = ψ + φ⁰`,
  whose right trace is `φR + 1`).

## Not done
Nothing in the packet is left out.
