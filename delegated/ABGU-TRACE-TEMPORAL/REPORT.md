# ABGU-TRACE-TEMPORAL: report

Proved (builds, no sorry): `Existence/TraceTemporal.lean`, Proposition 3.21 second half
(l. 1333-1382): the traces of the limit at t = 0 and t = T vanish a.e.
Main results: `traceTemp_traces_zero` (IsBVRect form), `traceTemp_traces_zero_of_green`
(general Gauss-Green trace data), `traceTemp_core` (abstract strip form). Signatures in PROPOSAL.md
and the file.

Followed from the paper: eq:holder_time (Young form), the mass identity, the slice FTC in t for
the approximants (trace zero), Fub_seq (L¹ limit k -> infinity), h -> 0 and the differentiation
step. Both ends use the same core.

Deviations (owner to decide):
1. Hölder replaced by the scaled pointwise Young inequality (`est_young_pointwise`); bound
   (1/κ)s^{1-κ}C + O(sδ), s free; s -> infinity after h -> 0. Same exponent after optimizing s.
2. `eq:holder_time_lim` (lower semicontinuity) and `Fub_lim` were NOT proved or used: replaced by
   `rectangle_bv_traces_tendsto_strip_averages` (strip averages of the limit converge in L¹ to the
   trace), so Fub_seq alone suffices.
3. Only ψ is used, not ψ + φ⁰; φ⁰_t enters via sup|φ⁰_t|.

Library used: exists_rectangle_bv_traces-form Gauss-Green, strip-average theorem,
RectW1p0.ae_slice_integral_fst/snd. Nothing new in the library; no new definitions.
Not done: nothing outstanding. Unsure: none known; `mfg.py check` not run (per brief).
