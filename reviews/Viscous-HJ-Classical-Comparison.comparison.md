# Fidelity comparison: Viscous-HJ-Classical-Comparison

Auditor: codex (OpenAI). Date: 2026-11-29.

## Source premises and quantifiers

GPV, chapter 3 opening and Proposition 3.1, printed p. 19, checked in literature/books/GomesPimentelVoskanyan2016.pdf. T>0, ε≥0, periodic classical super- and subsolutions u,v on T^d×[0,T]. For every x and 0≤t<T, −u_t+H(x,Du)−εΔu≥0 and −v_t+H(x,Dv)−εΔv≤0. Assume u(x,T)≥v(x,T) for every x. Conclude u≥v throughout the time interval (and at T by assumption). Smooth enough means classical time derivative and two spatial derivatives, with continuity up to the terminal boundary. The Hamiltonian cancels where spatial gradients agree, so no Lipschitz estimate is needed for this classical argument. Its printed perturbation proof has sign/endpoint slips; the claimed comparison follows instead by making the supersolution strict with u+δ(T−t).

This source reconstruction was written before opening the implementation or challenge. Citation-discovery searches had exposed excerpts of note prose; the mathematical reconstruction above is based on the source passages themselves. No other comparison or seeded fixture was read.

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d | standing | Euclidean dimension of the torus. |
| T | source | Time horizon. |
| ε | standing | Nonnegative diffusion coefficient; includes first order. |
| hT | standing | Positive time horizon. |
| hε | standing | Nonnegative diffusion as in the source general setup. |
| H | source | Autonomous Hamiltonian; only equality at equal gradients is used. |
| u | source | Classical supersolution. |
| v | source | Classical subsolution. |
| hu_cont | standing | Classical continuity up to endpoints. |
| hv_cont | standing | Classical continuity up to endpoints. |
| hu_per | standing | Periodic lift of a torus function. |
| hv_per | standing | Periodic lift of a torus function. |
| hux | standing | Twice continuously differentiable spatial slices. |
| hvx | standing | Twice continuously differentiable spatial slices. |
| hut | standing | Classical time derivative, one-sided at 0. |
| hvt | standing | Classical time derivative, one-sided at 0. |
| hsup | source | Supersolution inequality (3.3). |
| hsub | source | Subsolution inequality (3.4). |
| hT_le | source | Terminal ordering. |
| t in hu_per | source | Periodicity at each time. |
| t∈[0,T] in hu_per | source | Periodicity at each time. |
| t in hv_per | source | Periodicity at each time. |
| t∈[0,T] in hv_per | source | Periodicity at each time. |
| k in each IsPeriodic | typing | Every integer lattice translation. |
| x in each IsPeriodic | standing | All representatives of each torus point. |
| t in hux | source | Spatial regularity before terminal time. |
| t∈[0,T) in hux | source | Spatial regularity before terminal time. |
| t in hvx | source | Spatial regularity before terminal time. |
| t∈[0,T) in hvx | source | Spatial regularity before terminal time. |
| x in hut | source | Every spatial point. |
| t in hut | source | Every nonterminal time. |
| t∈[0,T) in hut | source | Every nonterminal time. |
| x in hvt | source | Every spatial point. |
| t in hvt | source | Every nonterminal time. |
| t∈[0,T) in hvt | source | Every nonterminal time. |
| x in hsup | source | Every spatial point. |
| t in hsup | source | Pointwise PDE lifespan. |
| t∈[0,T) in hsup | source | Pointwise PDE lifespan. |
| x in hsub | source | Every spatial point. |
| t in hsub | source | Pointwise PDE lifespan. |
| t∈[0,T) in hsub | source | Pointwise PDE lifespan. |
| i in gradients and Laplacians | typing | Finite coordinate index; no normalized trace. |
| x in hT_le | source | Every terminal point. |
| x in conclusion | source | Every state. |
| t in conclusion | source | Every time. |
| t∈[0,T] in conclusion | source | Includes the given terminal ordering. |

## Comparison and adversarial checks

Inspected implementation ClassicalComparison.lean:374 and challenge :51; signatures agree, as does the note. There is no project bundle. IsPeriodic is equality under every integer shift; partialDeriv is the derivative applied to a unit basis vector. WithLp.toLp 2 assembles those coordinate derivatives into the ordinary Euclidean gradient, and the finite sum of diagonal second derivatives is exactly Δ, without a dimension factor. C² spatial slices guarantee the second derivatives are actual derivatives. The time derivatives are genuine by hut,hvt and unique differentiation within [0,T), since T>0. The statement requires no time derivative at T and concludes the given ordering there.

Independent proof: for δ>0, set U=u+δ(T−t). Its supersolution residual is at least δ; U(T)≥v(T). If U−v has a negative global minimum on the compact torus-time cylinder, it occurs before T. At that point spatial gradients agree and Δ(U−v)≥0. For an interior minimum the time derivative is zero; at t=0 its right derivative is ≥0. Thus −(U−v)_t−εΔ(U−v)≤0, contrary to its residual being ≥δ after the Hamiltonians cancel. Let δ decrease to zero. Alternatively apply this on interior-time slabs and pass to t=0 by continuity, as the implementation does. This uses neither continuity nor convexity of H, only its values at identical gradients; the explicit weak regularity suffices. For d=0 the same argument is scalar ODE comparison. For ε=0 it is the first-order version, so no unjustified positive-diffusion restriction remains.

Vacuity and dependency: H=0 and constant u≥v give examples for any T>0,ε≥0. No integrals, division, arbitrary choice, or existential constants appear in the conclusion. The barrier δ is an internal proof parameter; the ordering has no dependence on it. This is the full stated comparison result, not just a norm estimate.

Source errata: the local PDF p. 19 writes uδ=u+δt and then claims a strictly positive residual; that sign does not follow (take u=H=0). It also discusses a minimum on a half-open time cylinder as if attainment at T were automatic. The correct perturbation above and compact closed cylinder prove the stated proposition. These are proof slips, not a reason to weaken the theorem. No GPV misprint file was found among paper_registry/misprints; these observations are recorded here because the user restricted writes to comparison files.

Verdict: PASS — the classical comparison statement, signs, terminal data and endpoint behavior match the source.

Mechanical check: `python3 tools/mfg.py coherence` completed with 989 notes and 0 problems. Its five task-status warnings concern other notes; the aggregate notice of 388 undocumented upstream declarations is not a specific warning about this statement. No nullary-Prop warning was reported here. No build, audit-record command, or git write was performed.

Known traps: neither scalar L∞ duality nor L¹ weak sequential compactness is asserted. There is no compact-support/restricted-measure density claim. Euclidean target structure, integrability, endpoint derivatives and any infimum are checked above.
