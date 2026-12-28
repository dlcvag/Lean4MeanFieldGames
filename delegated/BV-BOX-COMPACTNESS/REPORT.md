# Report: BV-BOX-COMPACTNESS

## Summary of Work

1. **Proposals (`docs/proposals/BV-BOX-COMPACTNESS.md`)**:
   - Proposed `BV-Box-Compactness` (`AnalysisBase.BoundedVariation.bv_box_compactness`) and
     `BV-Local-Compactness` (`AnalysisBase.BoundedVariation.bv_local_compactness`), citing
     `evansgariepy2015` (Section 5.2.3, Theorem 5.5, printed p. 203 = PDF p. 219, and
     Theorem 5.2, printed p. 199 = PDF p. 215).
   - Documented the restriction of Theorem 5.5 from bounded Lipschitz domains to open coordinate
     boxes `Q = {x : E d | ∀ i, x i ∈ Set.Ioo (a i) (b i)}` (as there is no reviewed
     Lipschitz-domain definition in `Spec/`) and listed the private copies of helpers from the
     unlanded `BV-B0` and `BV-B1` packets.

2. **Proofs (`lean/AnalysisBase/BoundedVariation/BoxCompactness.lean`)**:
   - **Private copies from `BV-B0` and `BV-B1`**: Included private copies of `compact_cutoff` and
     `div_scalar_single` from `BV-B0`, and `continuous_div`, `div_eq_zero_of_notMem_tsupport`,
     `integral_mul_div_eq_compact`, `tendsto_pairing`, and `variation_lowerSemicontinuous_priv`
     from `BV-B1`.
   - **Explicit compact exhaustion**: Constructed `openExhaustion Ω m := Metric.closedBall 0 m \
     Metric.thickening (1 / (m + 1)) Ωᶜ` for any open set `Ω ⊆ E d` and proved compactness,
     monotonicity, and that every compact subset `K ⊆ Ω` is contained in some `openExhaustion Ω m`.
   - **Interior coordinate- and vector-translation bounds**: Proved directly from the
     `UnitField` supremum definition of `variation Ω u` (via Fubini's theorem
     `intervalIntegral_integral_swap`, smooth `L¹` density `MemLp.exist_eLpNorm_sub_le`, and the
     smooth sign approximation `t / √(t² + δ²)`) that for any open `U' ⊆ Ω` whose segments along
     `s • e_i` remain in `Ω`,
     `(∫⁻ x in U', ‖u (x + s • e_i) - u x‖ₑ) ≤ ENNReal.ofReal |s| * variation Ω u`,
     and summed over the coordinate basis to obtain the full-vector translation bound.
   - **Local compactness (`bv_local_compactness`)**: Multiplied `u k` by smooth cutoffs `χ m`
     supported in `Ω` and equal to `1` on `openExhaustion Ω m`, verified total boundedness of
     `{χ m * u k}_k` in `Lp ℝ 1 volume` via `AnalysisBase.Lp.totallyBounded_iff_kolmogorov_riesz`,
     extracted a common diagonal subsequence via Tychonoff compactness (`isCompact_univ_pi` and
     `IsCompact.tendsto_subseq`), glued the compatible limits on `openExhaustion Ω m` into a single
     `v ∈ MemBV Ω`, and applied `variation_lowerSemicontinuous_priv`.
   - **Box compactness (`bv_box_compactness`)**: Applied `bv_local_compactness` on the open box `Q`
     and upgraded convergence on compact subsets `K_δ = {x : E d | ∀ i, x i ∈ Set.Icc (a i + δ)
     (b i - δ)}` to global `L¹(Q)` convergence by inductively peeling off the `2d` boundary strips
     of width `δ` along each coordinate `i : Fin d`, shifting the left strip by `+δ • e_i` and the
     right strip by `-δ • e_i` into the shrunk box, and bounding the shift differences by
     `2 * ENNReal.ofReal δ * variation Q (u (φ k) - v)`.

## Verification

- `lake build AnalysisBase.BoundedVariation.BoxCompactness check_axioms` passes.
- `lake exe check_axioms AnalysisBase.BoundedVariation.BoxCompactness` passes.
- `python3 tools/mfg.py check` passes.

## Notes and Surprises

- Proving the interior `L¹` translation bound directly by testing the variational definition of
  `variation Ω u` against shifted vector fields `(-ψ(y - t e_i)) • e_i` and smoothing the sign of
  `u(x + s e_i) - u(x)` avoided both Riesz–Markov representation of `Du` and the full strict
  approximation theorem from `BV-B1`.
- Similarly, on the open box `Q`, peeling off one coordinate direction at a time and shifting each
  width-`δ` boundary strip by `±δ e_i` into the interior reduced the boundary estimate to the
  interior translation bound without requiring extension or reflection of `BV` functions across
  `∂Q`.
