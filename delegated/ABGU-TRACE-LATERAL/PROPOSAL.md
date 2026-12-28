# Proposal: ABGU-TRACE-LATERAL

All in `Existence/TraceLateral.lean`, namespace `RankingMFPChallenge.Existence`; `L` is a
`CompactnessLimit T hT q m₀ mT ε ψ κ`.

1. `traceLat_Wx_ge`: `ψ_x ≥ -C` a.e. for `ψ` in the admissible set, if `φ⁰_x ≤ C` on the closed rectangle.
2. `traceLat_bounds`: `-C x ≤ ψ ≤ C (1 - x)` a.e. (library `RectW1p0.ae_bounds_of_derivSnd_ge_neg`).
3. `traceLat_limit_bounds`: the same for `L.lim` (via `L.tendsto_ae`).
4. `traceLat_lateral_of_green`: for any integrable `f_a f_b f_c f_d` satisfying the library's
   Gauss-Green identities for `L.lim, L.νt, L.νx` on `(0,T) × (0,1)`:
   `0 ≤ f_c` and `f_d ≤ 0` a.e. on `(0,T)`. This is the form of `exists_rectangle_bv_traces`
   output, so later packets obtain traces once and apply it.
5. `traceLat_lateral`: the same with the traces given by `IsBVRect T L.lim L.νt L.νx φ0 φT φL φR`
   (the final theorem's form): `0 ≤ φL` and `φR ≤ 0` a.e. on `(0,T)`. It converts the
   `IsBVRect` identities to the library's by splitting the interval integral.

Note: `φR ≤ 0` is for `ψ = φ - φ⁰`; for `φ` itself the final theorem needs `φR ≤ 1`.
