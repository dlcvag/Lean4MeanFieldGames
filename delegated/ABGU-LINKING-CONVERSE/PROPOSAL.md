# Proposal: results of ABGU-LINKING-CONVERSE

File: `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/LinkingConverse.lean`,
namespace `RankingMFPChallenge`. Throughout: `0 < T`, `HypothesisH H DpH`, `IsClassicalMFP T H DpH m₀ mT u m`,
`m > 0` on the closed rectangle. Signatures are those in the file (short forms below; the file is exact).

| Name | Readable statement | Paper |
|---|---|---|
| `converse_contDiffOn_partialX`, `converse_contDiffOn_partialT` | `u ∈ C²(Ω̄)` implies `u_x`, `u_t ∈ C¹(Ω̄)` | l. 586 |
| `converse_contDiffOn_flux` | `m * DpH x u_x` is `C¹` on `Ω̄` | l. 572-586 |
| `converse_flux_compat` | `m_t = (m DpH(x,u_x))_x` in `Ω` as within-rectangle partials | l. 572-577 |
| `converse_exists_potential` | exists `φ ∈ C²(Ω̄)`, `φ(0,0)=0`, `φ_x = m`, `φ_t = m DpH(x,u_x)` on `Ω̄` | `potential function` |
| `converse_Fj_eq`, `converse_Fm_eq` | `Fj(x,-(m DpH(x,p)),m) = -p`, `Fm(x,-(m DpH(x,p)),m) = -H(x,p)` | `eq:ux.from.phi`, `eq:legendre_perspective_relations` |
| `converse_FjAlong_eq`, `converse_FmAlong_eq` | along `φ`: `F_j = -u_x`, `F_m = -H(x,u_x)` on `Ω̄` | same |
| `converse_hamilton_jacobi_closed` | HJ equation holds on all of `Ω̄` (continuity) | l. 616 |
| `converse_hasDerivAt_integral` | derivative of `y ↦ ∫₀ʸ m(t,s)ds` is `m(t,x)` in `Ω` | |
| `converse_potential_equation` | the associated equation with witnesses `a`, `b` | `persp_HJ` |
| `converse_u_eq_reconstruct` | `u = reconstructU T H φ` on `Ω̄` | `eq:u_from_phi`, `u(t,0)_from_phi` |
| `converse_potential_boundary` | `φ = φ⁰` on `∂Ω` | l. 619-626 |
| `Theorems.linking_mfp_to_potential` | the target, exact signature | Lemma 2.4 (ii), l. 509 |
