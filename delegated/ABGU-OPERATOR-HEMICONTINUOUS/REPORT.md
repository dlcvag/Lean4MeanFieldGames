# Report: ABGU-OPERATOR-HEMICONTINUOUS

## Result
Proposition 3.16 is proved in full, no `sorry`, no axiom.
`isHemicontinuousOperator_regOperator` (for every `D ⊆ W`) and
`isHemicontinuousOperator_regOperator_admissibleSet` (`D = M₀⁺`), in the library's sense
`IsHemicontinuousOperator`. Signatures are in `PROPOSAL.md`.

Helpers: `hemi_tendsto_integral_mul`, `hemi_growth_real`, `hemi_growth`, `hemi_memLp_pair`,
`hemi_tendsto_pair`, `hemi_tendsto_nemytskii`, `hemi_continuous_Gj_pairing`,
`hemi_continuous_Gm_pairing`, `hemi_continuous_rank_pairing`.

## Deviation from the paper (please note)
The paper argues by dominated convergence along each segment. I instead prove that for every `ζ`
the maps `w ↦ ⟨𝒜_F̃ w, ζ⟩` and `w ↦ ⟨𝒜_g w, ζ⟩` are continuous on all of `W` (sequentially, via the
library's `AnalysisBase.Lp.tendsto_nemytskii` on `E = ℝ×ℝ`, `r = q`, `s = q'`, `r/s = q-1`), which is
stronger, then compose with the segment. The growth input is the paper's bound (`abs_Gj_le`,
`abs_Gm_le`), turned into `K + C‖v‖^{q-1}` using that `φ⁰_t` is bounded on `Ω̄`. The regularizing part
is `RectW1p0.isHemicontinuousOperator_regularizer`. Because of the `projX` extension of the
previous packet, `A_ε` is defined on all of `W`, so the result holds on every `D`, not only `M₀⁺`.
The paper's citation of hemicontinuity needs no extra step: `IsHemicontinuousOperator` follows directly.

## Build
`cd examples/AlmadehBakaryanGomesUcer2026 && python3 <main>/tools/mfg.py with-slot --purpose "ABGU-OPERATOR-HEMICONTINUOUS" -- lake build Papers.AlmadehBakaryanGomesUcer2026.Existence.Hemicontinuous`
-> `Build completed successfully (9080 jobs).` (only linter warnings: `show` vs `change`, `letI`).
`mfg.py check` was not run (rebuilds everything). Preflight: see the commit message check below.

## For the existence packet
`isHemicontinuousOperator_regOperator_admissibleSet hH hdata hg hT hq hε` gives the
`hhemi` input of `exists_strong_vi_regularized`, with `hq1 := one_lt_of_growth hg hq`.
Reusable math not in the library (a finding): `hemi_tendsto_integral_mul` (continuity of the
`L^{q'}`/`L^q` pairing in the `L^{q'}` variable).
