# Fidelity comparison: Potential-Finite-State-Total-Hamiltonian-Conservation

Auditor: codex. Date: 2026-11-29.

## Source premises (recorded before opening target Lean)

Source availability checked before opening target Lean. The bibliography identifies Gomes (2011), Allerton pp.998-1001; Gomes-Mohr-Souza (2013), Applied Mathematics & Optimization 68,99-143; and (for KKT) Gomes-Mohr-Souza (2010), JMPA 93,308-328. None of these papers is present anywhere under literature/ (recursive filesystem inventory, including ignored files). Their cited premises and quantifiers therefore cannot honestly be reconstructed from a local source. This is an unresolved source-verification failure, not permission to infer premises from Lean. GPV printed p.67 Proposition 6.14 was read: it concerns smooth periodic PDE solutions -u_t+H=epsilon Delta u+Phi'(m), m_t-div(m D_p H)=epsilon Delta m and conserves integral Hm-Phi(m)+epsilon Du.Dm. It does not print a finite-state ODE theorem or either simplex assertion. Any mathematical verification below is independent, not a claimed reconstruction of the missing papers.

Verdict: FAIL

The equality is a valid consequence of the stated derivative hypotheses and matches the note, but the cited finite-state source is unavailable and the claimed source match cannot pass a fidelity audit.

## Binder and hypothesis accounting

The `excess` entries below mean that no checked source passage or applicable recorded ruling establishes their provenance. They are not assertions that these mathematically sensible premises are redundant. With the cited sources absent, a source-faithfulness PASS would be unjustified.

| Binder or hypothesis | Classification | Basis |
|---|---|---|
| universe u and ι : Type u | typing | An index type for coordinates; universe has no mathematical constraint. |
| [Fintype ι] | standing | Finite-state setting identified by the source titles; detailed source assumptions remain unavailable. |
| H₀ | typing | Autonomous scalar Hamiltonian family; no regularity bundled into its type. |
| Q | typing | Real coefficient array; its type does not impose a Markov generator. |
| Φ | typing | Real scalar potential on coordinate space. |
| F | typing | Real vector-valued coupling on coordinate space. |
| m₀ | typing | Real initial vector; its type does not require a probability distribution. |
| uT | typing | Terminal cost depending on terminal vector. |
| T | typing | Real terminal time. |
| u | typing | Real coordinate trajectory. |
| m | typing | Real coordinate trajectory. |
| hT : 0≤T | excess | Nonnegative horizon, but the cited source endpoint assumptions cannot be checked. |
| hSol | excess | Exact autonomous signed ODE predicate not verified against missing GMS2013. |
| hSol initial field: m(0)=m₀ | excess | Source initial condition unavailable; explicitly checked in Lean. |
| hSol terminal field: u(T)=uT(m(T)) | excess | Source terminal condition unavailable; explicitly checked in Lean. |
| hSol HJB field: derivative u_i=H₀_i(Δᵢu)-F_i(m) | excess | Exact sign and convention cannot be checked against missing finite-state paper. |
| hSol FP field: derivative m_i=Σⱼ mⱼ Qⱼ(Δⱼu)_i | excess | Source coefficient convention and admissibility unavailable. |
| hRow: ∀j p, Σᵢ Qⱼ(p)_i=0 | excess | Row-sum condition is meaningful but the cited finite-state definition is unavailable. |
| hGradH | excess | Derivative -ΣⱼQᵢ(Δᵢu)_j v_j within q_i=0; exact source/ruling unavailable. |
| hGradΦ | excess | Derivative ΣᵢF_i(m)v_i within constant-mass hyperplane; exact source/ruling unavailable. |
| t | typing | Real evaluation time. |
| ht : t∈[0,T] | excess | Admissible evaluation point; source endpoint conventions unavailable. |
| s and s∈[0,T] in hSol | excess | ODE at every time, with within derivatives at endpoints. |
| i in hSol | typing | Each finite state coordinate. |
| j and p in hRow | typing | Every row and momentum vector. |
| i in hGradH | typing | Every Hamiltonian component. |
| q in the hGradH domain | typing | All vectors whose i-th coordinate is zero. |
| μ in the hGradΦ domain | typing | All vectors with initial total mass. |
| stateDiff: coordinate vector u, base index i, target index j | standing | Explicit definition u_j-u_i; not a selected representative. |
| linear-map summation indices i,j | typing | Coordinates of continuous linear maps on a finite-dimensional space. |
| s in the energy function | typing | Real trajectory parameter. |
| s and s∈[0,T] in hGradH | excess | Requires the Hamiltonian derivative at every time on the closed interval. |
| s and s∈[0,T] in hGradΦ | excess | Requires the potential derivative at every time on the closed interval. |

## Source → note → Lean

Read `lean/MFG/Potential/FiniteState.lean` and `lean/MFG/Spec/FiniteState/Basic.lean`. The note's prose is an accurate expansion of the actual Lean statement, including both within-derivative domains and the minus sign in DH₀=-Q. The linked `IsFiniteStateMFGSolution` is a four-conjunct predicate, all four accounted for in the table. It does **not** include m≥0, mass one, or nonnegative off-diagonal Q. `stateDiff u i j=u j-u i` is explicit. Thus this is a valid algebraic ODE conservation statement, but the claimed match to GMS2013 Proposition 7 cannot be checked from any supplied local source. GPV Proposition 6.14 is a spatial PDE energy identity and is explicitly only an analogue. The note is not designated a source-free project lemma.

**Concrete countermodel to identifying the admitted objects with probability-valued MFG solutions:** use a singleton state space, T=1, m=m₀=-1, u=uT=0, H₀=Q=Φ=F=0. All four solution fields, hRow, both derivative hypotheses and the energy conclusion hold. The density is negative, so it is not a probability-valued source MFG. This is a counterexample to that stronger interpretation, not to the conservation equality. The conservation law remains true on signed trajectories. Missing source evidence by itself does not logically produce a counterexample to a true theorem, and none is fabricated.

## Independent mathematical check

Write A_i=H₀_i(Δᵢu), u̇_i=A_i-F_i(m), ṁ_i=ΣⱼmⱼQⱼ(Δⱼu)_i. Row sums zero imply conservation of Σᵢm_i, so the m trajectory really stays in the hyperplane used by hGradΦ. Every Δᵢu has i-th coordinate zero, so its trajectory stays in the hGradH domain. The chain/product rule therefore gives

E' = Σᵢ ṁ_i(A_i-F_i) - Σᵢⱼ m_i Q_i(Δᵢu)_j (u̇_j-u̇_i).

The first term is Σⱼᵢm_j Q_j(Δⱼu)_i u̇_i. Renaming indices cancels the terms involving u̇_j in the second sum; the remaining Σᵢm_i u̇_i ΣⱼQ_i(Δᵢu)_j vanishes by hRow. This establishes zero energy derivative for exactly the Lean hypotheses without assuming the conservation conclusion. No positivity or stochastic interpretation is used.

## Definitions, junk values, readability and scope

The within derivatives are genuine along the two actual trajectories; an arbitrary ambient extension of their linear maps in normal directions does not affect the chain rule. HasDerivWithinAt is asserted, rather than an equality of totalized derivatives. At T>0 it is an actual one-sided derivative at endpoints. At T=0 the set is a singleton and every derivative value is formally valid; the note explicitly mentions that degeneracy, so it is not hidden. There are no Bochner integrals or divisions.

For a probability-valued nonvacuous instance take a singleton, m=m₀=1 and all other data zero. Empty finite types are allowed; the empty sums and constant energy give a benign zero-dimensional case. No arbitrary choices or representatives enter the energy. There are no existential constants; the assertion is pointwise for the supplied data. The algebra and derivative assumptions are readable. None of the compact-support, L∞ duality, vector-target integration, or weak L1 convergence traps applies. The obsolete note claim that these definitions lie outside Spec should be corrected separately.

## Conservation conclusion and endpoint check

The actual declaration is `totalHamiltonian_eq_initial` at `FiniteState.lean:251`. Unlike the pointwise derivative theorem, hGradH and hGradΦ are universally quantified over all s∈[0,T], and hT supplies 0≤T. The independent cancellation above applies at every such s. The resulting within derivative gives continuity on the closed interval and zero ordinary derivative on its interior. The mean value principle then gives E(t)=E(0) for every t∈[0,T]. Substituting the actual initial field m(0)=m₀ gives the precise right-hand side in the note. This is a global conclusion, not merely a derivative-zero lemma being substituted for conservation. For T=0 it reduces to the initial equality even though within derivatives are degenerate. No constant may depend on a selected time: the value is exactly E(0), determined by H₀,Φ,m₀,u(0).

## Mechanical warnings and verification scope

`python3 tools/mfg.py coherence` without `--write` completed with 989 notes, 0 problems. Its five proved/open-task warnings concern other notes; the 388 unnoted-upstream-declarations notice is aggregate. There is no target-specific/nullary-Prop warning. The project predicates were unfolded directly rather than trusting their names. No other comparison or seeded fixture was read. This is not a fresh build certificate; no build, audit-record command or Git-writing command was run.
